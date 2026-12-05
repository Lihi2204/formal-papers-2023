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

public import Papers.arxiv_2307_12646.Defs
public import Papers.arxiv_2307_12646.BellmanFord
public import Papers.arxiv_2307_12646.ThreeCostTheory
import Mathlib.Data.Nat.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen

/-!
# Section 3 (DP Row Transition): Row-level DP primitives and complexity bounds

Row-level bottom-up dynamic programming primitives (`allLevels`, `dpGCell`, `dpHCell`, `dpCell`,
`dpRow`), their row-invariant correctness proofs, and their polynomial-time and bit-length
certificates (`computableInPolyTime_dpRow`, `length_encDPState_le_of_bounded`) for
*3-Cost Hamiltonian Activation 2-DP Augmentation* (§3 of `arXiv:2307.12646`, lines 625–667).
The top-level table builder and solver `solveThreeCostDP` live in `ThreeCostPolyTime`.

## Main definitions

* `allLevels`: uniform candidate level list `0 :: I.edges.flatMap fun e => [e.costU, e.costV]`.
* `dpGCell`, `dpHCell`, `dpCell`, `dpRow`: executable single-slice DP recurrence computing
  `f(i, j, l_i, l_j)` for a fixed right index `j`.
* `DPTableInv`, `DPStateBounded`: semantic and size invariants for bottom-up row construction.

## Main results

* `dpTableInv_step`: row-step correctness preservation for `dpRow`.
* `computableInPolyTime_dpRow`, `length_encDPState_le_of_bounded`: polynomial-time and
  polynomial-size certificates for each DP slice.
-/

public section

namespace Papers.arxiv_2307_12646

open Turing.MultiTapeTM ComputableInPolyTime
open ThreeCostInstance (betaCost)

/-! ### Candidate level list and DP data types -/

/-- A DP cell entry: `none` represents `+∞`, and `some (cost, edges)` records an achieved forced
cost together with the witnessing list of edge indices. -/
abbrev DPEntry := Option (ℕ × List ℕ)

/-- One DP slice for a fixed right index `j`, indexed as `row[i][a][b]` for `i < I.n`,
`a < L.length`, `b < L.length`. -/
abbrev DPRow := List (List (List DPEntry))

/-- Accumulated DP rows prepended in decreasing order of `j` (`j = n - 1, n - 2, ..., 1`). -/
abbrev DPState := List DPRow

/-- Encoding of `DPRow`. -/
abbrev encDPRow : DPRow ↪ List Bool := encList (encList (encList encBFEntry))

/-- Encoding of `DPState`. -/
abbrev encDPState : DPState ↪ List Bool := encList encDPRow

/-- Uniform superset of every vertex's candidate activation level list `I.levelsAt v`. -/
@[expose] def allLevels (I : ThreeCostInstance) : List ℕ :=
  0 :: I.edges.flatMap fun e => [e.costU, e.costV]

/-- Extended-natural value of a `DPEntry`. -/
def optToENat : DPEntry → ℕ∞
  | none => ⊤
  | some (d, _) => (d : ℕ∞)

/-- `optToENat none = ⊤`. -/
@[simp]
theorem optToENat_none : optToENat none = ⊤ := by rfl

/-- `optToENat (some (d, es)) = d`. -/
@[simp]
theorem optToENat_some (d : ℕ) (es : List ℕ) : optToENat (some (d, es)) = (d : ℕ∞) := by rfl

/-- `optToENat` maps `betterBF` to the `ℕ∞` minimum. -/
theorem optToENat_betterBF (a b : DPEntry) :
    optToENat (betterBF a b) = min (optToENat a) (optToENat b) := by
  cases a with
  | none => simp
  | some x =>
    cases b with
    | none => simp
    | some y =>
      rw [betterBF_some_some]
      split_ifs with h
      · exact (min_eq_right (Nat.cast_le.2 h.le)).symm
      · exact (min_eq_left (Nat.cast_le.2 (Nat.le_of_not_lt h))).symm

/-- Case split on `betterBF a b = some z`: the winner comes from either `a` or `b`. -/
theorem betterBF_eq_some_iff {a b : DPEntry} {z : ℕ × List ℕ}
    (h : betterBF a b = some z) : a = some z ∨ b = some z := by
  cases a with
  | none => exact Or.inr (by simpa using h)
  | some x =>
    cases b with
    | none => exact Or.inl (by simpa using h)
    | some y =>
      rw [betterBF_some_some] at h
      split_ifs at h
      · exact Or.inr h
      · exact Or.inl h

/-- Every level in `I.levelsAt v` appears in `allLevels I`. -/
theorem mem_allLevels_of_mem_levelsAt (I : ThreeCostInstance) (v l : ℕ)
    (hl : l ∈ I.levelsAt v) : l ∈ allLevels I := by
  rw [ThreeCostInstance.mem_levelsAt] at hl
  simp only [allLevels, List.mem_cons, List.mem_flatMap]
  rcases hl with rfl | ⟨e, he, _, rfl⟩
  · exact Or.inl rfl
  · by_cases h1 : v = e.u
    · rw [e.costAt_of_eq_u h1]; exact Or.inr ⟨e, he, by simp⟩
    · by_cases h2 : v = e.v
      · rw [e.costAt_of_ne_u_eq_v h1 h2]; exact Or.inr ⟨e, he, by simp⟩
      · rw [e.costAt_of_ne h1 h2]; exact Or.inl rfl

/-! ### Executable bottom-up DP recurrence -/

/-- One fold step of `dpGCell`: consider augmenting edge `ep = (e, eidx)` as a singleton
`(x, n)` candidate for `g(i, j, l_i, l_j)`. -/
@[expose] def dpGStep (I : ThreeCostInstance) (i j l_i l_j : ℕ) (acc : DPEntry)
    (ep : ThreeCostEdge × ℕ) : DPEntry :=
  let e := ep.1
  if decide (i ≤ e.u) && decide (e.u < j) && (e.v == I.n) &&
      decide (e.costAt i ≤ l_i) && decide (e.costAt j ≤ l_j) then
    betterBF acc (some (e.midCost + betaCost i e + e.costV + l_i + l_j, [ep.2]))
  else acc

/-- Singleton-branch value `g(i, j, l_i, l_j)` with edge witness. -/
@[expose] def dpGCell (I : ThreeCostInstance) (i j l_i l_j : ℕ) : DPEntry :=
  I.edges.zipIdx.foldl (dpGStep I i j l_i l_j) none

/-- Candidate pair list `(ep, lp)` for `dpHCell`. -/
@[expose] def dpHCandidates (I : ThreeCostInstance) (L : List ℕ) :
    List ((ThreeCostEdge × ℕ) × (ℕ × ℕ)) :=
  I.edges.zipIdx.flatMap fun ep => L.zipIdx.map fun lp => (ep, lp)

/-- One fold step of `dpHCell`: combine edge `ep = (e, eidx)` (`i ≤ e.u < j < e.v < n`) and
level `lp = (l_y, c)` with the previously computed subproblem `f(j, e.v, l_j, l_y)`. -/
@[expose] def dpHStep (I : ThreeCostInstance) (rows : DPState) (i j b l_i : ℕ) (acc : DPEntry)
    (cand : (ThreeCostEdge × ℕ) × (ℕ × ℕ)) : DPEntry :=
  let ep := cand.1
  let e := ep.1
  let lp := cand.2
  if decide (i ≤ e.u) && decide (e.u < j) && decide (j < e.v) && decide (e.v < I.n) &&
      decide (e.costAt i ≤ l_i) && decide (e.costAt e.v ≤ lp.1) then
    let sub := (((rows.getD (e.v - (j + 1)) []).getD j []).getD b []).getD lp.2 none
    sub.elim acc fun p =>
      betterBF acc (some (e.midCost + l_i + betaCost i e + p.1, ep.2 :: p.2))
  else acc

/-- Non-singleton-branch value `h(i, j, l_i, l_j)` with edge-list witness. -/
@[expose] def dpHCell (I : ThreeCostInstance) (rows : DPState) (L : List ℕ)
    (i j b l_i : ℕ) : DPEntry :=
  (dpHCandidates I L).foldl (dpHStep I rows i j b l_i) none

/-- Combined DP cell `f(i, j, l_i, l_j) = min (g(i, j, l_i, l_j)) (h(i, j, l_i, l_j))`. -/
@[expose] def dpCell (I : ThreeCostInstance) (rows : DPState) (L : List ℕ)
    (i j b l_i l_j : ℕ) : DPEntry :=
  betterBF (dpGCell I i j l_i l_j) (dpHCell I rows L i j b l_i)

/-- Compute the full DP slice for a fixed `j` given the already-computed rows for `y > j`. -/
@[expose] def dpRow (I : ThreeCostInstance) (rows : DPState) (L : List ℕ) (j : ℕ) : DPRow :=
  (List.range I.n).map fun i =>
    L.map fun l_i =>
      L.zipIdx.map fun lp =>
        dpCell I rows L i j lp.2 l_i lp.1

/-- Matrix dimensions of the `i`-th entry of `dpRow` when `i < I.n`. -/
theorem dpRow_getD_shape (I : ThreeCostInstance) (rows : DPState) (L : List ℕ)
    (j i : ℕ) (hi : i < I.n) :
    let mat := (dpRow I rows L j).getD i []
    mat.length = L.length ∧ ∀ a (ha : a < mat.length), (mat[a]'ha).length = L.length := by
  have hmat : (dpRow I rows L j).getD i [] =
      L.map fun l_i => L.zipIdx.map fun lp => dpCell I rows L i j lp.2 l_i lp.1 := by
    rw [dpRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]; simp
  refine ⟨by rw [hmat, List.length_map], fun a ha => ?_⟩
  have ha' : a < L.length := by rw [hmat, List.length_map] at ha; exact ha
  have hget : ((dpRow I rows L j).getD i [])[a]'ha =
      L.zipIdx.map fun lp => dpCell I rows L i j lp.2 (L[a]'ha') lp.1 := by
    simp only [hmat, List.getElem_map]
  rw [hget, List.length_map, List.length_zipIdx]

/-! ### Correctness and optimality proofs -/

/-- Exact forced-cost formula for a singleton edge `e = (x, n)` with `i ≤ x < j < n`. -/
private theorem forcedCost_singleton_eq {I : ThreeCostInstance} (hI : I.Valid)
    {i j : Fin (I.n + 1)} (hij : i.val < j.val) (hjn : j.val < I.n)
    {e : Fin I.edges.length} (heu_ge : i.val ≤ I.edges[e].u) (heu_lt : I.edges[e].u < j.val)
    (hev : I.edges[e].v = I.n) {l_i l_j : ℕ}
    (hli : I.edges[e].costAt i.val ≤ l_i) (hlj : I.edges[e].costAt j.val ≤ l_j) :
    I.forcedCost i j l_i l_j {e} =
      ((I.edges[e].midCost + betaCost i.val I.edges[e] + I.edges[e].costV +
        l_i + l_j : ℕ) : ℕ∞) := by
  have hval := hI.edges_valid I.edges[e] (List.getElem_mem e.isLt)
  have hli' : I.levelAt {e} i ≤ l_i := by rw [I.levelAt_singleton]; exact hli
  have hlj' : I.levelAt {e} j ≤ l_j := by rw [I.levelAt_singleton]; exact hlj
  rw [I.forcedCost_of_le hli' hlj', Nat.cast_inj]
  have hmid : I.midCostSum {e} = I.edges[e].midCost := by
    rw [I.midCostSum_eq_sum, Finset.sum_singleton]
  have hact : I.actCostOn {e} (Finset.univ \ {i, j}) =
      betaCost i.val I.edges[e] + I.edges[e].costV := by
    rw [I.actCostOn_eq_sum]
    let vn : Fin (I.n + 1) := ⟨I.n, Nat.lt_succ_self I.n⟩
    have hvn_v : vn.val = I.n := rfl
    have hvn_mem : vn ∈ Finset.univ \ ({i, j} : Finset (Fin (I.n + 1))) := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or, Fin.ext_iff, hvn_v]
      exact ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ hvn_mem]
    have hvn_val : I.levelAt {e} vn = I.edges[e].costV := by
      rw [I.levelAt_singleton]
      have hne : I.edges[e].u ≠ I.edges[e].v := by omega
      change I.edges[e].costAt I.n = I.edges[e].costV
      rw [← hev]; exact ThreeCostEdge.costAt_v _ hne
    by_cases hui : I.edges[e].u = i.val
    · have hbeta : betaCost i.val I.edges[e] = 0 := by
        unfold betaCost; simp only [hui, ↓reduceIte]
      have hrest : ∑ v ∈ (Finset.univ \ ({i, j} : Finset (Fin (I.n + 1)))).erase vn,
          I.levelAt {e} v = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or, Fin.ext_iff] at hv
        rw [I.levelAt_singleton]
        exact ThreeCostEdge.costAt_of_ne _ (by omega) (by omega)
      rw [hvn_val, hrest, hbeta]; omega
    · have hbeta : betaCost i.val I.edges[e] = I.edges[e].costU := by
        unfold betaCost; simp only [hui, ↓reduceIte]
      let vx : Fin (I.n + 1) := ⟨I.edges[e].u, by omega⟩
      have hvx_v : vx.val = I.edges[e].u := rfl
      have hvx_mem : vx ∈ (Finset.univ \ ({i, j} : Finset (Fin (I.n + 1)))).erase vn := by
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or, Fin.ext_iff, hvx_v]
        exact ⟨by omega, by omega, by omega⟩
      rw [← Finset.add_sum_erase _ _ hvx_mem]
      have hvx_val : I.levelAt {e} vx = I.edges[e].costU := by
        rw [I.levelAt_singleton]
        exact ThreeCostEdge.costAt_u _
      have hrest : ∑ v ∈ ((Finset.univ \ ({i, j} : Finset (Fin (I.n + 1)))).erase vn).erase vx,
          I.levelAt {e} v = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or, Fin.ext_iff] at hv
        rw [I.levelAt_singleton]
        exact ThreeCostEdge.costAt_of_ne _ (by omega) (by omega)
      rw [hvn_val, hvx_val, hrest, hbeta]; omega
  rw [hmid, hact]
  omega

/-- Soundness and optimality of `dpGCell`. -/
private theorem dpGCell_spec {I : ThreeCostInstance} (hI : I.Valid)
    {i j : Fin (I.n + 1)} (hij : i.val < j.val) (hjn : j.val < I.n) (l_i l_j : ℕ) :
    (∀ d es, dpGCell I i.val j.val l_i l_j = some (d, es) →
      I.FamilyF i.val j.val (I.edgeFinset es) ∧
      I.forcedCost i j l_i l_j (I.edgeFinset es) ≤ (d : ℕ∞)) ∧
    optToENat (dpGCell I i.val j.val l_i l_j) ≤ I.dpG i j l_i l_j := by
  let P (acc : DPEntry) : Prop :=
    ∀ d es, acc = some (d, es) →
      I.FamilyF i.val j.val (I.edgeFinset es) ∧
      I.forcedCost i j l_i l_j (I.edgeFinset es) ≤ (d : ℕ∞)
  have hfold : ∀ (l : List (ThreeCostEdge × ℕ)) (acc : DPEntry),
      (∀ ep ∈ l, ∃ h : ep.2 < I.edges.length, I.edges[ep.2]'h = ep.1) →
      P acc →
      P (l.foldl (dpGStep I i.val j.val l_i l_j) acc) ∧
      optToENat (l.foldl (dpGStep I i.val j.val l_i l_j) acc) ≤ optToENat acc ∧
      ∀ ep ∈ l,
        i.val ≤ ep.1.u → ep.1.u < j.val → ep.1.v = I.n →
        ep.1.costAt i.val ≤ l_i → ep.1.costAt j.val ≤ l_j →
        optToENat (l.foldl (dpGStep I i.val j.val l_i l_j) acc) ≤
          ((ep.1.midCost + betaCost i.val ep.1 + ep.1.costV + l_i + l_j : ℕ) : ℕ∞) := by
    intro l
    induction l with
    | nil =>
      intro acc _ hP
      exact ⟨hP, le_rfl, fun _ h => by simp at h⟩
    | cons ep rest ih =>
      intro acc hzip hP
      rw [List.foldl_cons]
      have hep := hzip ep (by simp)
      obtain ⟨hidx, he_eq⟩ := hep
      have hP' : P (dpGStep I i.val j.val l_i l_j acc ep) := by
        intro d es heq
        unfold dpGStep at heq
        dsimp only at heq
        split_ifs at heq with hcond
        · rcases betterBF_eq_some_iff heq with hacc | hnew
          · exact hP d es hacc
          · rcases Option.some.inj hnew with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            let eFin : Fin I.edges.length := ⟨ep.2, hidx⟩
            have hset : I.edgeFinset [ep.2] = {eFin} := by
              ext k; simp [eFin, Fin.ext_iff]
            rw [hset]
            have he_get : I.edges[eFin] = ep.1 := he_eq
            have hfam : I.FamilyF i.val j.val {eFin} :=
              (I.familyF_iff hI hij hjn {eFin}).2
                ⟨eFin, he_get ▸ hcond.1.1.1.1, he_get ▸ hcond.1.1.1.2,
                  Or.inl ⟨rfl, he_get ▸ hcond.1.1.2⟩⟩
            have hfc := forcedCost_singleton_eq hI hij hjn (e := eFin)
              (he_get ▸ hcond.1.1.1.1) (he_get ▸ hcond.1.1.1.2) (he_get ▸ hcond.1.1.2)
              (he_get ▸ hcond.1.2) (he_get ▸ hcond.2)
            rw [hfc, he_get]
            exact ⟨hfam, le_rfl⟩
        · exact hP d es heq
      have hle_step : optToENat (dpGStep I i.val j.val l_i l_j acc ep) ≤ optToENat acc := by
        unfold dpGStep
        dsimp only
        split_ifs
        · rw [optToENat_betterBF]; exact min_le_left _ _
        · exact le_rfl
      obtain ⟨hPres, hle_res, hmem_res⟩ := ih _ (fun q hq => hzip q (by simp [hq])) hP'
      refine ⟨hPres, hle_res.trans hle_step, fun q hq hu1 hu2 hv hli hlj => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq_rest
      · have hcond : (decide (i.val ≤ q.1.u) && decide (q.1.u < j.val) && (q.1.v == I.n) &&
            decide (q.1.costAt i.val ≤ l_i) && decide (q.1.costAt j.val ≤ l_j)) = true := by
          simp [hu1, hu2, hv, hli, hlj]
        have hstep_le : optToENat (dpGStep I i.val j.val l_i l_j acc q) ≤
            ((q.1.midCost + betaCost i.val q.1 + q.1.costV + l_i + l_j : ℕ) : ℕ∞) := by
          unfold dpGStep
          dsimp only
          simp only [hcond, ↓reduceIte, optToENat_betterBF, optToENat_some]
          exact min_le_right _ _
        exact hle_res.trans hstep_le
      · exact hmem_res q hq_rest hu1 hu2 hv hli hlj
  have hzip_all : ∀ ep ∈ I.edges.zipIdx, ∃ h : ep.2 < I.edges.length, I.edges[ep.2]'h = ep.1 := by
    intro ep hep
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hep
    rw [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add] at hget
    have h1 : ep.1 = I.edges[k]'hk := (congrArg Prod.fst hget).symm
    have h2 : ep.2 = k := (congrArg Prod.snd hget).symm
    exact ⟨h2 ▸ hk, by simp [h1, h2]⟩
  obtain ⟨hP, -, hcand⟩ := hfold I.edges.zipIdx none hzip_all (fun _ _ h => by cases h)
  refine ⟨hP, I.le_dpG fun e heu1 heu2 hev => ?_⟩
  by_cases hal : I.levelAt {e} i ≤ l_i ∧ I.levelAt {e} j ≤ l_j
  · rw [I.levelAt_singleton, I.levelAt_singleton] at hal
    have hfc := forcedCost_singleton_eq hI hij hjn (e := e) heu1 heu2 hev hal.1 hal.2
    rw [hfc]
    have hmem : (I.edges[e], e.val) ∈ I.edges.zipIdx := by
      have hk : e.val < I.edges.zipIdx.length := by rw [List.length_zipIdx]; exact e.isLt
      have hget : I.edges.zipIdx[e.val]'hk = (I.edges[e], e.val) := by
        simp [List.getElem_zipIdx]
      rw [← hget]
      exact List.getElem_mem hk
    exact hcand _ hmem heu1 heu2 hev hal.1 hal.2
  · rw [I.forcedCost_of_not_le hal]; exact le_top

/-- Row-table semantic invariant after `k` steps (`rows` covers right indices
`I.n - k, ..., I.n - 1`). -/
def DPTableInv (I : ThreeCostInstance) (k : ℕ) (rows : DPState) : Prop :=
  let L := allLevels I
  rows.length = k ∧
  ∀ (t : ℕ) (_ : t < k) (hy : I.n - k + t < I.n)
    (i : Fin (I.n + 1)) (a b : ℕ), i.val < I.n - k + t → a < L.length → b < L.length →
      let cell := (((rows.getD t []).getD i.val []).getD a []).getD b none
      (∀ d es, cell = some (d, es) →
        I.FamilyF i.val (I.n - k + t) (I.edgeFinset es) ∧
        I.forcedCost i ⟨I.n - k + t, by omega⟩ (L.getD a 0) (L.getD b 0)
          (I.edgeFinset es) ≤ (d : ℕ∞)) ∧
      optToENat cell ≤ I.dpVal i ⟨I.n - k + t, by omega⟩ (L.getD a 0) (L.getD b 0)

/-- Base case of `DPTableInv` for the empty table. -/
theorem dpTableInv_nil (I : ThreeCostInstance) : DPTableInv I 0 [] :=
  ⟨rfl, fun _ ht => by omega⟩

/-- Extract the per-cell semantic guarantee from `DPTableInv`. -/
theorem DPTableInv.entry {I : ThreeCostInstance} {k : ℕ} {rows : DPState}
    (h : DPTableInv I k rows) (t : ℕ) (ht : t < k) (hy : I.n - k + t < I.n)
    (i : Fin (I.n + 1)) (a b : ℕ) (hi : i.val < I.n - k + t)
    (ha : a < (allLevels I).length) (hb : b < (allLevels I).length) :
    let L := allLevels I
    let cell := (((rows.getD t []).getD i.val []).getD a []).getD b none
    (∀ d es, cell = some (d, es) →
      I.FamilyF i.val (I.n - k + t) (I.edgeFinset es) ∧
      I.forcedCost i ⟨I.n - k + t, by omega⟩ (L.getD a 0) (L.getD b 0)
        (I.edgeFinset es) ≤ (d : ℕ∞)) ∧
    optToENat cell ≤ I.dpVal i ⟨I.n - k + t, by omega⟩ (L.getD a 0) (L.getD b 0) :=
  h.2 t ht hy i a b hi ha hb

/-- Soundness and optimality of `dpHCell` assuming `DPTableInv I k rows` for `j = I.n - 1 - k`. -/
private theorem dpHCell_spec {I : ThreeCostInstance} (hI : I.Valid) {k : ℕ} (_ : k < I.n - 1)
    {rows : DPState} (hinv : DPTableInv I k rows)
    {i : Fin (I.n + 1)} {a b : ℕ}
    (hij : i.val < I.n - 1 - k) (hb : b < (allLevels I).length) :
    let L := allLevels I
    let j : Fin (I.n + 1) := ⟨I.n - 1 - k, by omega⟩
    (∀ d es, dpHCell I rows L i.val j.val b (L.getD a 0) = some (d, es) →
      I.FamilyF i.val j.val (I.edgeFinset es) ∧
      I.forcedCost i j (L.getD a 0) (L.getD b 0) (I.edgeFinset es) ≤ (d : ℕ∞)) ∧
    optToENat (dpHCell I rows L i.val j.val b (L.getD a 0)) ≤
      I.dpH i j (L.getD a 0) (L.getD b 0) := by
  intro L j
  have hjn : j.val < I.n := by dsimp [j]; omega
  let l_i := L.getD a 0
  let l_j := L.getD b 0
  let P (acc : DPEntry) : Prop :=
    ∀ d es, acc = some (d, es) →
      I.FamilyF i.val j.val (I.edgeFinset es) ∧
      I.forcedCost i j l_i l_j (I.edgeFinset es) ≤ (d : ℕ∞)
  have hfold : ∀ (cands : List ((ThreeCostEdge × ℕ) × (ℕ × ℕ))) (acc : DPEntry),
      (∀ cand ∈ cands,
        (∃ h : cand.1.2 < I.edges.length, I.edges[cand.1.2]'h = cand.1.1) ∧
        (∃ hc : cand.2.2 < L.length, L[cand.2.2]'hc = cand.2.1)) →
      P acc →
      P (cands.foldl (dpHStep I rows i.val j.val b l_i) acc) ∧
      optToENat (cands.foldl (dpHStep I rows i.val j.val b l_i) acc) ≤ optToENat acc ∧
      ∀ cand ∈ cands,
        i.val ≤ cand.1.1.u → cand.1.1.u < j.val → j.val < cand.1.1.v → cand.1.1.v < I.n →
        cand.1.1.costAt i.val ≤ l_i → cand.1.1.costAt cand.1.1.v ≤ cand.2.1 →
        optToENat (cands.foldl (dpHStep I rows i.val j.val b l_i) acc) ≤
          ((cand.1.1.midCost + l_i + betaCost i.val cand.1.1 : ℕ) : ℕ∞) +
            optToENat ((((rows.getD (cand.1.1.v - (j.val + 1)) []).getD j.val []).getD b []).getD
              cand.2.2 none) := by
    intro cands
    induction cands with
    | nil =>
      intro acc _ hP
      exact ⟨hP, le_rfl, fun _ h => by simp at h⟩
    | cons cand rest ih =>
      intro acc hcands hP
      rw [List.foldl_cons]
      obtain ⟨⟨hidx, he_eq⟩, ⟨hc_lt, hl_eq⟩⟩ := hcands cand (by simp)
      have hP' : P (dpHStep I rows i.val j.val b l_i acc cand) := by
        intro d es heq
        unfold dpHStep at heq
        dsimp only at heq
        split_ifs at heq with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          set sub := (((rows.getD (cand.1.1.v - (j.val + 1)) []).getD j.val []).getD b []).getD
            cand.2.2 none
          cases hsub : sub with
          | none =>
            rw [hsub] at heq; exact hP d es heq
          | some p =>
            rw [hsub] at heq
            rcases betterBF_eq_some_iff heq with hacc | hnew
            · exact hP d es hacc
            · rcases Option.some.inj hnew with ⟨rfl, rfl⟩
              let eFin : Fin I.edges.length := ⟨cand.1.2, hidx⟩
              have he_get : I.edges[eFin] = cand.1.1 := he_eq
              have hj_val : j.val = I.n - 1 - k := rfl
              let t := cand.1.1.v - (j.val + 1)
              have ht_lt : t < k := by dsimp [t]; rw [hj_val]; omega
              have hy_eq : I.n - k + t = cand.1.1.v := by dsimp [t]; rw [hj_val]; omega
              have hinv_t := hinv.2 t ht_lt (by omega) j b cand.2.2 (by rw [hj_val]; omega) hb hc_lt
              have hsub' : (((rows.getD t []).getD j.val []).getD b []).getD cand.2.2 none =
                  some p := hsub
              obtain ⟨hfam', hfc'⟩ := hinv_t.1 p.1 p.2 hsub'
              have hgetD_c : L.getD cand.2.2 0 = cand.2.1 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt]; exact hl_eq
              have hfam'' : I.FamilyF j.val I.edges[eFin].v (I.edgeFinset p.2) := by
                rwa [he_get, ← hy_eq]
              have he_not : eFin ∉ I.edgeFinset p.2 := fun hm => by
                have hcov := (I.familyF_iff_coversVerts hI (he_get ▸ hcond.1.1.1.2)
                  (he_get ▸ hcond.1.1.2) _).1 hfam''
                have := hcov.2.2 eFin hm
                rw [he_get] at this; omega
              have hset : I.edgeFinset (cand.1.2 :: p.2) = insert eFin (I.edgeFinset p.2) := by
                ext x; simp [eFin, Fin.ext_iff]
              rw [hset]
              have hfam : I.FamilyF i.val j.val (insert eFin (I.edgeFinset p.2)) :=
                (I.familyF_iff hI hij hjn _).2
                  ⟨eFin, he_get ▸ hcond.1.1.1.1.1, he_get ▸ hcond.1.1.1.1.2,
                    Or.inr ⟨he_get ▸ hcond.1.1.1.2, he_get ▸ hcond.1.1.2, I.edgeFinset p.2,
                      he_not, rfl, hfam''⟩⟩
              have he_al : I.AllowedEdge i.val I.edges[eFin].v l_i cand.2.1 eFin :=
                (I.allowedEdge_iff _ _ _ _ _).2 ⟨he_get ▸ hcond.1.2, he_get ▸ hcond.2⟩
              have hfc_ins := I.forcedCost_insert_le hI hij (e := eFin) (l_j := l_j)
                (he_get ▸ hcond.1.1.1.1.1) (he_get ▸ hcond.1.1.1.1.2)
                (he_get ▸ hcond.1.1.1.2) (he_get ▸ hcond.1.1.2) hfam'' he_al
              dsimp only at hfc_ins
              have hfin_eq : (⟨I.edges[eFin].v, by rw [he_get]; omega⟩ : Fin (I.n + 1)) =
                  ⟨I.n - k + t, by omega⟩ :=
                Fin.ext (by change I.edges[eFin].v = I.n - k + t; rw [he_get, hy_eq])
              rw [hfin_eq, ← hgetD_c] at hfc_ins
              refine ⟨hfam, hfc_ins.trans ?_⟩
              rw [he_get, Nat.cast_add]
              exact add_le_add le_rfl hfc'
        · exact hP d es heq
      have hle_step : optToENat (dpHStep I rows i.val j.val b l_i acc cand) ≤ optToENat acc := by
        unfold dpHStep
        dsimp only
        split_ifs
        · cases (((rows.getD (cand.1.1.v - (j.val + 1)) []).getD j.val []).getD b []).getD
            cand.2.2 none with
          | none => exact le_rfl
          | some p => simp only [Option.elim_some, optToENat_betterBF]; exact min_le_left _ _
        · exact le_rfl
      obtain ⟨hPres, hle_res, hmem_res⟩ :=
        ih _ (fun q hq => hcands q (by simp [hq])) hP'
      refine ⟨hPres, hle_res.trans hle_step, fun q hq hu1 hu2 hv1 hv2 hli hly => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq_rest
      · have hcond : (decide (i.val ≤ q.1.1.u) && decide (q.1.1.u < j.val) &&
            decide (j.val < q.1.1.v) && decide (q.1.1.v < I.n) &&
            decide (q.1.1.costAt i.val ≤ l_i) &&
            decide (q.1.1.costAt q.1.1.v ≤ q.2.1)) = true := by
          simp [hu1, hu2, hv1, hv2, hli, hly]
        have hstep_le : optToENat (dpHStep I rows i.val j.val b l_i acc q) ≤
            ((q.1.1.midCost + l_i + betaCost i.val q.1.1 : ℕ) : ℕ∞) +
              optToENat ((((rows.getD (q.1.1.v - (j.val + 1)) []).getD j.val []).getD b []).getD
                q.2.2 none) := by
          unfold dpHStep
          dsimp only
          simp only [hcond, ↓reduceIte]
          cases hsub : (((rows.getD (q.1.1.v - (j.val + 1)) []).getD j.val []).getD b []).getD
              q.2.2 none with
          | none => simp
          | some p =>
            simp only [Option.elim_some, optToENat_betterBF, optToENat_some]
            exact (min_le_right _ _).trans_eq (Nat.cast_add _ _)
        exact hle_res.trans hstep_le
      · exact hmem_res q hq_rest hu1 hu2 hv1 hv2 hli hly
  have hcands_ok : ∀ cand ∈ dpHCandidates I L,
      (∃ h : cand.1.2 < I.edges.length, I.edges[cand.1.2]'h = cand.1.1) ∧
      (∃ hc : cand.2.2 < L.length, L[cand.2.2]'hc = cand.2.1) := by
    intro cand hmem
    simp only [dpHCandidates, List.mem_flatMap, List.mem_map] at hmem
    obtain ⟨ep, hep, lp, hlp, rfl⟩ := hmem
    obtain ⟨idx, hidx, hget1⟩ := List.getElem_of_mem hep
    rw [List.length_zipIdx] at hidx
    simp only [List.getElem_zipIdx, Nat.zero_add] at hget1
    obtain ⟨c, hc, hget2⟩ := List.getElem_of_mem hlp
    rw [List.length_zipIdx] at hc
    simp only [List.getElem_zipIdx, Nat.zero_add] at hget2
    have h1a : ep.1 = I.edges[idx]'hidx := (congrArg Prod.fst hget1).symm
    have h1b : ep.2 = idx := (congrArg Prod.snd hget1).symm
    have h2a : lp.1 = L[c]'hc := (congrArg Prod.fst hget2).symm
    have h2b : lp.2 = c := (congrArg Prod.snd hget2).symm
    exact ⟨⟨h1b ▸ hidx, by simp [h1a, h1b]⟩, ⟨h2b ▸ hc, by simp [h2a, h2b]⟩⟩
  obtain ⟨hP, -, hcand⟩ := hfold (dpHCandidates I L) none hcands_ok (fun _ _ h => by cases h)
  refine ⟨hP, I.le_dpH fun e heu1 heu2 hev1 hev2 l_y hly_mem he_al => ?_⟩
  have hly_in_L : l_y ∈ L := mem_allLevels_of_mem_levelsAt I I.edges[e].v l_y hly_mem
  obtain ⟨c, hc, hLc⟩ := List.getElem_of_mem hly_in_L
  have hmem_ep : (I.edges[e], e.val) ∈ I.edges.zipIdx := by
    have hk' : e.val < I.edges.zipIdx.length := by rw [List.length_zipIdx]; exact e.isLt
    have hg : I.edges.zipIdx[e.val]'hk' = (I.edges[e], e.val) := by simp [List.getElem_zipIdx]
    rw [← hg]; exact List.getElem_mem hk'
  have hmem_lp : (l_y, c) ∈ L.zipIdx := by
    have hk' : c < L.zipIdx.length := by rw [List.length_zipIdx]; exact hc
    have hg : L.zipIdx[c]'hk' = (l_y, c) := by simp [List.getElem_zipIdx, hLc]
    rw [← hg]; exact List.getElem_mem hk'
  have hmem_cand : ((I.edges[e], e.val), (l_y, c)) ∈ dpHCandidates I L := by
    simp only [dpHCandidates, List.mem_flatMap, List.mem_map]
    exact ⟨(I.edges[e], e.val), hmem_ep, (l_y, c), hmem_lp, rfl⟩
  have he_al' := (I.allowedEdge_iff _ _ _ _ _).1 he_al
  have hle1 := hcand _ hmem_cand heu1 heu2 hev1 hev2 he_al'.1 he_al'.2
  have hj_val : j.val = I.n - 1 - k := rfl
  let t := I.edges[e].v - (j.val + 1)
  have ht_lt : t < k := by change I.edges[e].v - (j.val + 1) < k; rw [hj_val]; omega
  have hy_eq : I.n - k + t = I.edges[e].v := by
    change I.n - k + (I.edges[e].v - (j.val + 1)) = I.edges[e].v; rw [hj_val]; omega
  have hinv_t := (hinv.2 t ht_lt (by omega) j b c (by rw [hj_val]; omega) hb hc).2
  have hfin_eq : (⟨I.n - k + t, by omega⟩ : Fin (I.n + 1)) = ⟨I.edges[e].v, by omega⟩ :=
    Fin.ext hy_eq
  have hgetD_c : L.getD c 0 = l_y := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; exact hLc
  rw [hfin_eq, hgetD_c] at hinv_t
  exact hle1.trans (add_le_add le_rfl hinv_t)

/-- Preservation of `DPTableInv` when prepending row `j = I.n - 1 - k`. -/
theorem dpTableInv_step {I : ThreeCostInstance} (hI : I.Valid) {k : ℕ} (hk : k < I.n - 1)
    {rows : DPState} (hinv : DPTableInv I k rows) :
    DPTableInv I (k + 1) (dpRow I rows (allLevels I) (I.n - 1 - k) :: rows) := by
  let L := allLevels I
  refine ⟨by simp [hinv.1], ?_⟩
  intro t ht hy i a b hi ha hb
  cases t with
  | zero =>
    have hy_eq : I.n - (k + 1) + 0 = I.n - 1 - k := by omega
    have hfin_eq : (⟨I.n - (k + 1) + 0, by omega⟩ : Fin (I.n + 1)) =
        ⟨I.n - 1 - k, by omega⟩ := Fin.ext hy_eq
    have hcell :
        ((((dpRow I rows L (I.n - 1 - k) :: rows).getD 0 []).getD i.val []).getD a []).getD b none =
          dpCell I rows L i.val (I.n - 1 - k) b (L.getD a 0) (L.getD b 0) := by
      have hi_lt : i.val < I.n := by omega
      have hL1 : L.getD a 0 = L[a]'ha := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; rfl
      have hL2 : L.getD b 0 = L[b]'hb := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; rfl
      have h1 : (dpRow I rows L (I.n - 1 - k)).getD i.val [] =
          L.map fun l_i => L.zipIdx.map fun lp =>
            dpCell I rows L i.val (I.n - 1 - k) lp.2 l_i lp.1 := by
        rw [dpRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi_lt])]; simp
      have h2 : (L.map fun l_i => L.zipIdx.map fun lp =>
          dpCell I rows L i.val (I.n - 1 - k) lp.2 l_i lp.1).getD a [] =
          L.zipIdx.map fun lp => dpCell I rows L i.val (I.n - 1 - k) lp.2 (L[a]'ha) lp.1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [L] using ha)]; simp
      have h3 : (L.zipIdx.map fun lp =>
          dpCell I rows L i.val (I.n - 1 - k) lp.2 (L[a]'ha) lp.1).getD b none =
          dpCell I rows L i.val (I.n - 1 - k) b (L[a]'ha) (L[b]'hb) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [L] using hb)]; simp
      simp only [List.getD_cons_zero, h1, h2, h3, hL1, hL2]
    dsimp only
    rw [hcell, hfin_eq]
    have hij : i.val < I.n - 1 - k := by omega
    have hjn : I.n - 1 - k < I.n := by omega
    let jFin : Fin (I.n + 1) := ⟨I.n - 1 - k, by omega⟩
    have hG := dpGCell_spec hI (i := i) (j := jFin) hij hjn (L.getD a 0) (L.getD b 0)
    have hH := dpHCell_spec hI hk hinv (a := a) hij hb
    dsimp only at hH
    constructor
    · intro d es heq
      unfold dpCell at heq
      rcases betterBF_eq_some_iff heq with h1 | h2
      · have := hG.1 d es h1
        exact ⟨by simpa [hy_eq] using this.1, this.2⟩
      · have := hH.1 d es h2
        exact ⟨by simpa [hy_eq] using this.1, this.2⟩
    · unfold dpCell
      rw [optToENat_betterBF, I.dpVal_eq_min hI (i := i) (j := jFin) hij hjn]
      exact min_le_min hG.2 hH.2
  | succ t' =>
    have ht'_lt : t' < k := by omega
    have hy_eq : I.n - (k + 1) + (t' + 1) = I.n - k + t' := by omega
    have hfin_eq : (⟨I.n - (k + 1) + (t' + 1), by omega⟩ : Fin (I.n + 1)) =
        ⟨I.n - k + t', by omega⟩ := Fin.ext hy_eq
    have hinv' := hinv.2 t' ht'_lt (by omega) i a b (by omega) ha hb
    dsimp only at hinv' ⊢
    rw [hfin_eq]
    simp only [List.getD_cons_succ]
    exact ⟨fun d es h => by simpa [hy_eq] using hinv'.1 d es h, hinv'.2⟩

/-! ### Polynomial-time and bit-length certificates for DP slices -/

/-- Polynomial-time certificate for `allLevels`. -/
theorem computableInPolyTime_allLevels :
    ComputableInPolyTime allLevels encThreeCostInstance (encList encNat) := by
  unfold allLevels
  have hbody : ComputableInPolyTime
      (fun q : ThreeCostInstance × ThreeCostEdge => [q.2.costU, q.2.costV])
      (encPair encThreeCostInstance encThreeCostEdge) (encList encNat) :=
    cons' (encThreeCostEdge_costU_polyTime (snd _ _))
      (cons' (encThreeCostEdge_costV_polyTime (snd _ _)) (const []))
  exact cons' (const 0) (flatMapWith hbody id' (encThreeCostInstance_edges_polyTime id'))

private theorem computableInPolyTime_betaCost :
    ComputableInPolyTime (fun p : ℕ × ThreeCostEdge => betaCost p.1 p.2)
      (encPair encUnary encThreeCostEdge) encNat := by
  unfold betaCost
  have heq : ComputableInPolyTime (fun p : ℕ × ThreeCostEdge => decide (p.2.u = p.1))
      (encPair encUnary encThreeCostEdge) encBool := by
    have h := unary_beq (encThreeCostEdge_u_polyTime (snd encUnary encThreeCostEdge))
      (fst encUnary encThreeCostEdge)
    convert h using 1
  exact ite_decide heq (const 0) (encThreeCostEdge_costU_polyTime (snd encUnary encThreeCostEdge))

private theorem computableInPolyTime_dpGCell :
    ComputableInPolyTime
      (fun p : (ThreeCostInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
        dpGCell p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encThreeCostInstance (encPair encUnary encUnary))
        (encPair encNat encNat)) encBFEntry := by
  unfold dpGCell
  let encP := encPair (encPair encThreeCostInstance (encPair encUnary encUnary))
    (encPair encNat encNat)
  let encEP := encPair encThreeCostEdge encUnary
  let stepFn : ((ThreeCostInstance × (ℕ × ℕ)) × (ℕ × ℕ)) → DPEntry →
      (ThreeCostEdge × ℕ) → DPEntry :=
    fun p acc ep => dpGStep p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 acc ep
  have hlist : ComputableInPolyTime
      (fun p : (ThreeCostInstance × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.edges.zipIdx)
      encP (encList encEP) :=
    (ComputableInPolyTime.zipIdx encThreeCostEdge).comp
      (encThreeCostInstance_edges_polyTime ((fst _ _).comp (fst _ _)))
  have hstep : ComputableInPolyTime
      (fun q : (((ThreeCostInstance × (ℕ × ℕ)) × (ℕ × ℕ)) × DPEntry) × (ThreeCostEdge × ℕ) =>
        stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encP encBFEntry) encEP) encBFEntry := by
    dsimp only [stepFn]
    unfold dpGStep
    dsimp only
    let encQ := encPair (encPair encP encBFEntry) encEP
    have hp : ComputableInPolyTime (fun q => q.1.1) encQ encP := (fst _ _).comp (fst _ _)
    have hacc : ComputableInPolyTime (fun q => q.1.2) encQ encBFEntry := (snd _ _).comp (fst _ _)
    have hep : ComputableInPolyTime (fun q => q.2) encQ encEP := snd _ _
    have hI := (fst encThreeCostInstance (encPair encUnary encUnary)).comp ((fst _ _).comp hp)
    have hij := (snd encThreeCostInstance (encPair encUnary encUnary)).comp ((fst _ _).comp hp)
    have hi := (fst encUnary encUnary).comp hij
    have hj := (snd encUnary encUnary).comp hij
    have hli := (fst encNat encNat).comp ((snd _ _).comp hp)
    have hlj := (snd encNat encNat).comp ((snd _ _).comp hp)
    have he := (fst encThreeCostEdge encUnary).comp hep
    have heidx := (snd encThreeCostEdge encUnary).comp hep
    have heu := encThreeCostEdge_u_polyTime he
    have hev := encThreeCostEdge_v_polyTime he
    have hIn := encThreeCostInstance_n_polyTime hI
    have hci := computableInPolyTime_threeCostEdge_costAt.comp (he.prod hi)
    have hcj := computableInPolyTime_threeCostEdge_costAt.comp (he.prod hj)
    have hcond := bool_and' (bool_and' (bool_and' (bool_and'
      (unary_le' hi heu) (unary_lt' heu hj)) (unary_beq hev hIn))
      (binary_le' hci hli)) (binary_le' hcj hlj)
    have hmid := encThreeCostEdge_midCost_polyTime he
    have hbeta := computableInPolyTime_betaCost.comp (hi.prod he)
    have hcv := encThreeCostEdge_costV_polyTime he
    have hcost := binary_add' (binary_add' (binary_add' (binary_add' hmid hbeta) hcv) hli) hlj
    have hpair := hcost.prod (cons' heidx (const []))
    exact ite' hcond
      (computableInPolyTime_betterBF.comp (hacc.prod ((optionSome _).comp hpair))) hacc
  let boundFn : ((ThreeCostInstance × (ℕ × ℕ)) × (ℕ × ℕ)) → ℕ :=
    fun p => 16 * (encP p).length + 32
  have hpoly : PolyBounded (fun p => (encP p).length) boundFn :=
    ((PolyBounded.const 16).mul .self).add (.const 32)
  refine (foldlWith_spec (encA := encEP) (step := stepFn) id' hlist (const none) hstep
    (invariant := fun p _ acc => (encBFEntry acc).length ≤ boundFn p)
    (fun p => by simp [boundFn]) ?_ hpoly (fun _ _ _ _ h => h)).1
  intro p consumed acc ep hpref hacc
  have hmem : ep ∈ p.1.1.edges.zipIdx := hpref.subset (by simp)
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  rw [List.length_zipIdx] at hk
  simp only [List.getElem_zipIdx, Nat.zero_add] at hget
  dsimp only [stepFn]
  unfold dpGStep
  dsimp only
  split_ifs
  · cases hres : betterBF acc
        (some (ep.1.midCost + betaCost p.1.2.1 ep.1 + ep.1.costV + p.2.1 + p.2.2, [ep.2])) with
    | none => simp
    | some z =>
      rcases betterBF_eq_some_iff hres with h1 | h2
      · rw [← h1]; exact hacc
      · rcases Option.some.inj h2 with rfl
        have he_mem : ep.1 ∈ p.1.1.edges := by
          have : ep.1 = p.1.1.edges[k]'hk := (congrArg Prod.fst hget).symm
          rw [this]; exact List.getElem_mem hk
        have he_le : (encThreeCostEdge ep.1).length ≤
            (encList encThreeCostEdge p.1.1.edges).length :=
          length_le_encList_of_mem encThreeCostEdge he_mem
        have hI_le : (encList encThreeCostEdge p.1.1.edges).length ≤ (encP p).length :=
          (encThreeCostInstance_edges_length_le p.1.1).trans
            ((length_le_encPair_left _ _ p.1).trans (length_le_encPair_left _ _ p))
        have hli_le : (encNat p.2.1).length ≤ (encP p).length :=
          (length_le_encPair_left encNat encNat p.2).trans (length_le_encPair_right _ _ p)
        have hlj_le : (encNat p.2.2).length ≤ (encP p).length :=
          (length_le_encPair_right encNat encNat p.2).trans (length_le_encPair_right _ _ p)
        have hmid_le : (encNat ep.1.midCost).length ≤ (encP p).length :=
          (encThreeCostEdge_midCost_length_le ep.1).trans (he_le.trans hI_le)
        have hbeta_le : (encNat (betaCost p.1.2.1 ep.1)).length ≤ (encP p).length := by
          unfold betaCost
          split_ifs
          · simp
          · exact (encThreeCostEdge_costU_length_le ep.1).trans (he_le.trans hI_le)
        have hcv_le : (encNat ep.1.costV).length ≤ (encP p).length :=
          (encThreeCostEdge_costV_length_le ep.1).trans (he_le.trans hI_le)
        have hidx_le : ep.2 ≤ (encP p).length := by
          have h2' : ep.2 = k := (congrArg Prod.snd hget).symm
          have hlen_le := length_le_length_encList encThreeCostEdge p.1.1.edges
          omega
        have hsum_le : (encNat (ep.1.midCost + betaCost p.1.2.1 ep.1 +
            ep.1.costV + p.2.1 + p.2.2)).length ≤ 5 * (encP p).length + 4 := by
          simp only [encNat_apply, Nat.size_eq_bits_len] at hmid_le hbeta_le hcv_le hli_le hlj_le ⊢
          have s1 := Nat.size_add_le ep.1.midCost (betaCost p.1.2.1 ep.1)
          have s2 := Nat.size_add_le (ep.1.midCost + betaCost p.1.2.1 ep.1) ep.1.costV
          have s3 := Nat.size_add_le (ep.1.midCost + betaCost p.1.2.1 ep.1 + ep.1.costV) p.2.1
          have s4 := Nat.size_add_le
            (ep.1.midCost + betaCost p.1.2.1 ep.1 + ep.1.costV + p.2.1) p.2.2
          omega
        have hes_le : (encEdgeList [ep.2]).length ≤ 2 * ep.2 + 3 :=
          length_encEdgeList_singleton_le ep.2
        have hpair_le : (encPair encNat encEdgeList
            (ep.1.midCost + betaCost p.1.2.1 ep.1 + ep.1.costV + p.2.1 + p.2.2, [ep.2])).length ≤
            2 * (encNat (ep.1.midCost + betaCost p.1.2.1 ep.1 +
              ep.1.costV + p.2.1 + p.2.2)).length + 2 + (encEdgeList [ep.2]).length := by
          enc_len
        rw [length_encBFEntry_some]
        dsimp only [boundFn]
        omega
  · exact hacc

private theorem computableInPolyTime_dpHCandidates :
    ComputableInPolyTime (fun p : ThreeCostInstance × List ℕ => dpHCandidates p.1 p.2)
      (encPair encThreeCostInstance (encList encNat))
      (encList (encPair (encPair encThreeCostEdge encUnary) (encPair encNat encUnary))) := by
  unfold dpHCandidates
  let encEP := encPair encThreeCostEdge encUnary
  let encLP := encPair encNat encUnary
  have hez : ComputableInPolyTime (fun p : ThreeCostInstance × List ℕ => p.1.edges.zipIdx)
      (encPair encThreeCostInstance (encList encNat)) (encList encEP) :=
    (ComputableInPolyTime.zipIdx encThreeCostEdge).comp
      (encThreeCostInstance_edges_polyTime (fst _ _))
  have hlz : ComputableInPolyTime (fun p : ThreeCostInstance × List ℕ => p.2.zipIdx)
      (encPair encThreeCostInstance (encList encNat)) (encList encLP) :=
    (ComputableInPolyTime.zipIdx encNat).comp (snd _ _)
  have hbody : ComputableInPolyTime
      (fun q : (ThreeCostInstance × List ℕ) × (ThreeCostEdge × ℕ) =>
        q.1.2.zipIdx.map fun lp => (q.2, lp))
      (encPair (encPair encThreeCostInstance (encList encNat)) encEP)
      (encList (encPair encEP encLP)) :=
    mapWith (id' (encIn := encPair encEP encLP)) (snd _ _) (hlz.comp (fst _ _))
  exact flatMapWith hbody id' hez

private theorem computableInPolyTime_dpHCell :
    ComputableInPolyTime
      (fun p : ((ThreeCostInstance × DPState) × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) =>
        dpHCell p.1.1.1 p.1.1.2 p.1.2 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encPair (encPair (encPair encThreeCostInstance encDPState) (encList encNat))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encNat)) encBFEntry := by
  unfold dpHCell
  let encA := encPair (encPair encThreeCostInstance encDPState) (encList encNat)
  let encB := encPair (encPair (encPair encUnary encUnary) encUnary) encNat
  let encP := encPair encA encB
  let encEP := encPair encThreeCostEdge encUnary
  let encLP := encPair encNat encUnary
  let encCand := encPair encEP encLP
  let stepFn : (((ThreeCostInstance × DPState) × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) →
      DPEntry → ((ThreeCostEdge × ℕ) × (ℕ × ℕ)) → DPEntry :=
    fun p acc cand => dpHStep p.1.1.1 p.1.1.2 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2 acc cand
  have hlist : ComputableInPolyTime
      (fun p : ((ThreeCostInstance × DPState) × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) =>
        dpHCandidates p.1.1.1 p.1.2)
      encP (encList encCand) :=
    computableInPolyTime_dpHCandidates.comp
      (((fst encThreeCostInstance encDPState).comp ((fst _ _).comp (fst _ _))).prod
        ((snd _ _).comp (fst _ _)))
  have hstep : ComputableInPolyTime
      (fun q : ((((ThreeCostInstance × DPState) × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) × DPEntry) ×
          ((ThreeCostEdge × ℕ) × (ℕ × ℕ)) => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encP encBFEntry) encCand) encBFEntry := by
    dsimp only [stepFn]
    unfold dpHStep
    dsimp only
    let encQ := encPair (encPair encP encBFEntry) encCand
    have hp : ComputableInPolyTime (fun q => q.1.1) encQ encP := (fst _ _).comp (fst _ _)
    have hacc : ComputableInPolyTime (fun q => q.1.2) encQ encBFEntry := (snd _ _).comp (fst _ _)
    have hcand : ComputableInPolyTime (fun q => q.2) encQ encCand := snd _ _
    have hI := (fst encThreeCostInstance encDPState).comp ((fst _ _).comp ((fst _ _).comp hp))
    have hrows := (snd encThreeCostInstance encDPState).comp ((fst _ _).comp ((fst _ _).comp hp))
    have hij := (fst (encPair encUnary encUnary) encUnary).comp ((fst _ _).comp ((snd _ _).comp hp))
    have hi := (fst encUnary encUnary).comp hij
    have hj := (snd encUnary encUnary).comp hij
    have hb := (snd (encPair encUnary encUnary) encUnary).comp ((fst _ _).comp ((snd _ _).comp hp))
    have hli := (snd _ _).comp ((snd _ _).comp hp)
    have hep := (fst encEP encLP).comp hcand
    have hlp := (snd encEP encLP).comp hcand
    have he := (fst encThreeCostEdge encUnary).comp hep
    have heidx := (snd encThreeCostEdge encUnary).comp hep
    have hly := (fst encNat encUnary).comp hlp
    have hc := (snd encNat encUnary).comp hlp
    have heu := encThreeCostEdge_u_polyTime he
    have hev := encThreeCostEdge_v_polyTime he
    have hIn := encThreeCostInstance_n_polyTime hI
    have hci := computableInPolyTime_threeCostEdge_costAt.comp (he.prod hi)
    have hcv := computableInPolyTime_threeCostEdge_costAt.comp (he.prod hev)
    have hcond := bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
      (unary_le' hi heu) (unary_lt' heu hj)) (unary_lt' hj hev)) (unary_lt' hev hIn))
      (binary_le' hci hli)) (binary_le' hcv hly)
    have hidxRow := unary_sub' hev (unary_add.comp (hj.prod (const 1)))
    have hrow := listGetDWithInput hrows hidxRow []
    have hmat := listGetDWithInput hrow hj []
    have hvec := listGetDWithInput hmat hb []
    have hsub := listGetDWithInput hvec hc none
    have hbody : ComputableInPolyTime
        (fun r : (((((ThreeCostInstance × DPState) × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) × DPEntry) ×
            ((ThreeCostEdge × ℕ) × (ℕ × ℕ))) × (ℕ × List ℕ) =>
          betterBF r.1.1.2
            (some (r.1.2.1.1.midCost + r.1.1.1.2.2 + betaCost r.1.1.1.2.1.1.1 r.1.2.1.1 + r.2.1,
              r.1.2.1.2 :: r.2.2)))
        (encPair encQ (encPair encNat encEdgeList)) encBFEntry := by
      have hr1 := fst encQ (encPair encNat encEdgeList)
      have hr2 := snd encQ (encPair encNat encEdgeList)
      have hmid := encThreeCostEdge_midCost_polyTime (he.comp hr1)
      have hbeta := computableInPolyTime_betaCost.comp ((hi.comp hr1).prod (he.comp hr1))
      have hcost := binary_add' (binary_add' (binary_add' hmid (hli.comp hr1)) hbeta)
        ((fst encNat encEdgeList).comp hr2)
      have hcons := cons' (heidx.comp hr1) ((snd encNat encEdgeList).comp hr2)
      exact computableInPolyTime_betterBF.comp
        ((hacc.comp hr1).prod ((optionSome _).comp (hcost.prod hcons)))
    exact ite' hcond (optionElimWithInput hsub hacc hbody) hacc
  let boundFn : (((ThreeCostInstance × DPState) × List ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) → ℕ :=
    fun p => 16 * (encP p).length + 32
  have hpoly : PolyBounded (fun p => (encP p).length) boundFn :=
    ((PolyBounded.const 16).mul .self).add (.const 32)
  refine (foldlWith_spec (encA := encCand) (step := stepFn) id' hlist (const none) hstep
    (invariant := fun p _ acc => (encBFEntry acc).length ≤ boundFn p)
    (fun p => by simp [boundFn]) ?_ hpoly (fun _ _ _ _ h => h)).1
  intro p consumed acc cand hpref hacc
  have hmem : cand ∈ dpHCandidates p.1.1.1 p.1.2 := hpref.subset (by simp)
  simp only [dpHCandidates, List.mem_flatMap, List.mem_map] at hmem
  obtain ⟨ep, hep, lp, -, hcand_eq⟩ := hmem
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hep
  rw [List.length_zipIdx] at hk
  simp only [List.getElem_zipIdx, Nat.zero_add] at hget
  subst hcand_eq
  dsimp only [stepFn]
  unfold dpHStep
  dsimp only
  split_ifs
  · set sub := (((p.1.1.2.getD (ep.1.v - (p.2.1.1.2 + 1)) []).getD p.2.1.1.2 []).getD
      p.2.1.2 []).getD lp.2 none
    cases hsub : sub with
    | none => simpa [hsub] using hacc
    | some q =>
      simp only [Option.elim_some]
      cases hres : betterBF acc
          (some (ep.1.midCost + p.2.2 + betaCost p.2.1.1.1 ep.1 + q.1, ep.2 :: q.2)) with
      | none => simp
      | some z =>
        rcases betterBF_eq_some_iff hres with h1 | h2
        · rw [← h1]; exact hacc
        · rcases Option.some.inj h2 with rfl
          have hsub_le : (encBFEntry (some q)).length ≤ (encDPState p.1.1.2).length := by
            have h1 : ∀ {α : Type} (enc : α ↪ List Bool) (l : List α) (idx : ℕ) (d : α) (x : α),
                l.getD idx d = x → x = d ∨ (enc x).length ≤ (encList enc l).length := by
              intro α enc l idx d x hx
              cases hg : l[idx]? with
              | none =>
                rw [List.getD_eq_getElem?_getD, hg] at hx
                exact Or.inl hx.symm
              | some y =>
                rw [List.getD_eq_getElem?_getD, hg] at hx
                subst hx
                exact Or.inr (length_le_encList_of_mem enc (List.mem_of_getElem? hg))
            set r0 := List.getD p.1.1.2 (ep.1.v - (p.2.1.1.2 + 1)) []
            set r1 := List.getD r0 p.2.1.1.2 []
            set r2 := List.getD r1 p.2.1.2 []
            have hsub' : r2.getD lp.2 none = some q := hsub
            rcases h1 encBFEntry r2 lp.2 none (some q) hsub' with hnone | hl1
            · cases hnone
            · rcases h1 (encList encBFEntry) r1 p.2.1.2 [] r2 rfl with he1 | hl2
              · exfalso; rw [he1] at hsub'; cases hsub'
              · rcases h1 (encList (encList encBFEntry)) r0 p.2.1.1.2 [] r1 rfl with he2 | hl3
                · exfalso; simp [r2, he2] at hsub'
                · rcases h1 encDPRow p.1.1.2 (ep.1.v - (p.2.1.1.2 + 1)) [] r0 rfl with he3 | hl4
                  · exfalso; simp [r2, r1, he3] at hsub'
                  · exact hl1.trans (hl2.trans (hl3.trans hl4))
          have hrows_le : (encDPState p.1.1.2).length ≤ (encP p).length :=
            (length_le_encPair_right _ _ p.1.1).trans
              ((length_le_encPair_left _ _ p.1).trans (length_le_encPair_left _ _ p))
          have hq1_le : (encNat q.1).length ≤ (encP p).length := by
            have := length_le_encPair_left encNat encEdgeList q
            have h' := hsub_le.trans hrows_le
            rw [length_encBFEntry_some] at h'
            omega
          have hq2_le : (encEdgeList q.2).length ≤ (encP p).length := by
            have := length_le_encPair_right encNat encEdgeList q
            have h' := hsub_le.trans hrows_le
            rw [length_encBFEntry_some] at h'
            omega
          have he_mem : ep.1 ∈ p.1.1.1.edges := by
            have : ep.1 = p.1.1.1.edges[k]'hk := (congrArg Prod.fst hget).symm
            rw [this]; exact List.getElem_mem hk
          have he_le : (encThreeCostEdge ep.1).length ≤
              (encList encThreeCostEdge p.1.1.1.edges).length :=
            length_le_encList_of_mem encThreeCostEdge he_mem
          have hI_le : (encList encThreeCostEdge p.1.1.1.edges).length ≤ (encP p).length :=
            (encThreeCostInstance_edges_length_le p.1.1.1).trans
              ((length_le_encPair_left _ _ p.1.1).trans
                ((length_le_encPair_left _ _ p.1).trans (length_le_encPair_left _ _ p)))
          have hmid_le : (encNat ep.1.midCost).length ≤ (encP p).length :=
            (encThreeCostEdge_midCost_length_le ep.1).trans (he_le.trans hI_le)
          have hli_le : (encNat p.2.2).length ≤ (encP p).length :=
            (length_le_encPair_right _ _ p.2).trans (length_le_encPair_right _ _ p)
          have hbeta_le : (encNat (betaCost p.2.1.1.1 ep.1)).length ≤ (encP p).length := by
            unfold betaCost
            split_ifs
            · simp
            · exact (encThreeCostEdge_costU_length_le ep.1).trans (he_le.trans hI_le)
          have hidx_le : ep.2 ≤ (encP p).length := by
            have h2' : ep.2 = k := (congrArg Prod.snd hget).symm
            have hlen_le := length_le_length_encList encThreeCostEdge p.1.1.1.edges
            omega
          have hsum_le : (encNat (ep.1.midCost + p.2.2 + betaCost p.2.1.1.1 ep.1 + q.1)).length ≤
              4 * (encP p).length + 3 := by
            simp only [encNat_apply, Nat.size_eq_bits_len] at hmid_le hli_le hbeta_le hq1_le ⊢
            have s1 := Nat.size_add_le ep.1.midCost p.2.2
            have s2 := Nat.size_add_le (ep.1.midCost + p.2.2) (betaCost p.2.1.1.1 ep.1)
            have s3 := Nat.size_add_le (ep.1.midCost + p.2.2 + betaCost p.2.1.1.1 ep.1) q.1
            omega
          have hcons_le : (encEdgeList (ep.2 :: q.2)).length ≤
              2 * ep.2 + 2 + (encEdgeList q.2).length :=
            length_encEdgeList_cons_le ep.2 q.2
          have hpair_le : (encPair encNat encEdgeList
              (ep.1.midCost + p.2.2 + betaCost p.2.1.1.1 ep.1 + q.1, ep.2 :: q.2)).length ≤
              2 * (encNat (ep.1.midCost + p.2.2 + betaCost p.2.1.1.1 ep.1 + q.1)).length + 2 +
                (encEdgeList (ep.2 :: q.2)).length := by
            enc_len
          rw [length_encBFEntry_some]
          dsimp only [boundFn]
          omega
  · exact hacc

/-- Polynomial-time certificate for `dpRow`. -/
theorem computableInPolyTime_dpRow :
    ComputableInPolyTime
      (fun p : ((ThreeCostInstance × DPState) × List ℕ) × ℕ => dpRow p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encThreeCostInstance encDPState) (encList encNat)) encUnary)
      encDPRow := by
  unfold dpRow
  let encA := encPair (encPair encThreeCostInstance encDPState) (encList encNat)
  let encP := encPair encA encUnary
  let encLP := encPair encNat encUnary
  have hcell : ComputableInPolyTime
      (fun q : (((((ThreeCostInstance × DPState) × List ℕ) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        dpCell q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.2 q.1.1.1.2 q.2.2 q.1.2 q.2.1)
      (encPair (encPair (encPair encP encUnary) encNat) encLP) encBFEntry := by
    unfold dpCell
    let encQ := encPair (encPair (encPair encP encUnary) encNat) encLP
    have hp : ComputableInPolyTime (fun q => q.1.1.1) encQ encP :=
      (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hA : ComputableInPolyTime (fun q => q.1.1.1.1) encQ encA := (fst _ _).comp hp
    have hI := (fst encThreeCostInstance encDPState).comp ((fst _ _).comp hA)
    have hrows := (snd encThreeCostInstance encDPState).comp ((fst _ _).comp hA)
    have hj := (snd encA encUnary).comp hp
    have hi : ComputableInPolyTime (fun q => q.1.1.2) encQ encUnary :=
      (snd encP encUnary).comp ((fst (encPair encP encUnary) encNat).comp (fst _ _))
    have hli : ComputableInPolyTime (fun q => q.1.2) encQ encNat :=
      (snd (encPair encP encUnary) encNat).comp (fst _ _)
    have hlj : ComputableInPolyTime (fun q => q.2.1) encQ encNat :=
      (fst encNat encUnary).comp (snd _ _)
    have hb : ComputableInPolyTime (fun q => q.2.2) encQ encUnary :=
      (snd encNat encUnary).comp (snd _ _)
    have hG := computableInPolyTime_dpGCell.comp ((hI.prod (hi.prod hj)).prod (hli.prod hlj))
    have hH := computableInPolyTime_dpHCell.comp
      (hA.prod (((hi.prod hj).prod hb).prod hli))
    exact computableInPolyTime_betterBF.comp (hG.prod hH)
  have hlz : ComputableInPolyTime
      (fun q : (((ThreeCostInstance × DPState) × List ℕ) × ℕ) × ℕ => q.1.1.2.zipIdx)
      (encPair encP encUnary) (encList encLP) :=
    (ComputableInPolyTime.zipIdx encNat).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hinner : ComputableInPolyTime
      (fun q : ((((ThreeCostInstance × DPState) × List ℕ) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.2.zipIdx.map fun lp =>
          dpCell q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.1.1.2 lp.2 q.2 lp.1)
      (encPair (encPair encP encUnary) encNat) (encList encBFEntry) :=
    mapWith hcell id' (hlz.comp (fst _ _))
  have hmid : ComputableInPolyTime
      (fun q : (((ThreeCostInstance × DPState) × List ℕ) × ℕ) × ℕ =>
        q.1.1.2.map fun l_i =>
          q.1.1.2.zipIdx.map fun lp =>
            dpCell q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 q.1.2 lp.2 l_i lp.1)
      (encPair encP encUnary) (encList (encList encBFEntry)) :=
    mapWith hinner id' ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hrange : ComputableInPolyTime
      (fun p : ((ThreeCostInstance × DPState) × List ℕ) × ℕ => List.range p.1.1.1.n)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (encThreeCostInstance_n_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  exact mapWith hmid id' hrange

/-- Maximum scalar cost appearing on any edge of `I` (used for the `Valid`-free bit-length bound
in `computableInPolyTime_dpBuildTable`). -/
private def maxEdgeCost (I : ThreeCostInstance) : ℕ :=
  I.edges.foldl (fun acc e => max acc (max e.midCost (max e.costU e.costV))) 0

private theorem le_maxEdgeCost_of_mem {I : ThreeCostInstance} {e : ThreeCostEdge}
    (he : e ∈ I.edges) :
    e.midCost ≤ maxEdgeCost I ∧ e.costU ≤ maxEdgeCost I ∧ e.costV ≤ maxEdgeCost I := by
  have hfold : ∀ (l : List ThreeCostEdge) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a (max x.midCost (max x.costU x.costV))) acc ∧
      ∀ x ∈ l, max x.midCost (max x.costU x.costV) ≤
        l.foldl (fun a y => max a (max y.midCost (max y.costU y.costV))) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons y rest ih =>
      intro acc
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max acc (max y.midCost (max y.costU y.costV)))
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  have h := (hfold I.edges 0).2 e he
  exact ⟨(le_max_left _ _).trans h,
    ((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩

private theorem le_maxEdgeCost_of_mem_allLevels {I : ThreeCostInstance} {l : ℕ}
    (hl : l ∈ allLevels I) : l ≤ maxEdgeCost I := by
  simp only [allLevels, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | ⟨e, he, rfl | rfl⟩
  · exact Nat.zero_le _
  · exact (le_maxEdgeCost_of_mem he).2.1
  · exact (le_maxEdgeCost_of_mem he).2.2

private theorem size_maxEdgeCost_le (I : ThreeCostInstance) :
    (maxEdgeCost I).size ≤ (encThreeCostInstance I).length := by
  have hmem_or : maxEdgeCost I = 0 ∨ ∃ e ∈ I.edges,
      maxEdgeCost I = e.midCost ∨ maxEdgeCost I = e.costU ∨ maxEdgeCost I = e.costV := by
    have hfold : ∀ (l : List ThreeCostEdge) (acc : ℕ),
        let r := l.foldl (fun a x => max a (max x.midCost (max x.costU x.costV))) acc
        r = acc ∨ ∃ e ∈ l, r = e.midCost ∨ r = e.costU ∨ r = e.costV := by
      intro l
      induction l with
      | nil => intro acc; exact Or.inl rfl
      | cons y rest ih =>
        intro acc
        rw [List.foldl_cons]
        rcases ih (max acc (max y.midCost (max y.costU y.costV))) with heq | ⟨e, he, h⟩
        · rw [heq]
          rcases le_total acc (max y.midCost (max y.costU y.costV)) with h1 | h1
          · rw [max_eq_right h1]
            rcases le_total y.midCost (max y.costU y.costV) with h2 | h2
            · rw [max_eq_right h2]
              rcases le_total y.costU y.costV with h3 | h3
              · rw [max_eq_right h3]; exact Or.inr ⟨y, by simp, Or.inr (Or.inr rfl)⟩
              · rw [max_eq_left h3]; exact Or.inr ⟨y, by simp, Or.inr (Or.inl rfl)⟩
            · rw [max_eq_left h2]; exact Or.inr ⟨y, by simp, Or.inl rfl⟩
          · rw [max_eq_left h1]; exact Or.inl rfl
        · exact Or.inr ⟨e, by simp [he], h⟩
    exact hfold I.edges 0
  rcases hmem_or with h0 | ⟨e, he, h⟩
  · rw [h0]; simp
  · have hI_le := (length_le_encList_of_mem encThreeCostEdge he).trans
      (encThreeCostInstance_edges_length_le I)
    rcases h with heq | heq | heq <;> rw [heq]
    · have := encThreeCostEdge_midCost_length_le e
      simp only [encNat_apply, Nat.size_eq_bits_len] at this; omega
    · have := encThreeCostEdge_costU_length_le e
      simp only [encNat_apply, Nat.size_eq_bits_len] at this; omega
    · have := encThreeCostEdge_costV_length_le e
      simp only [encNat_apply, Nat.size_eq_bits_len] at this; omega

/-- `Valid`-free size invariant on `DPState` for the polynomial length bound of `dpBuildTable`. -/
def DPStateBounded (I : ThreeCostInstance) (k : ℕ) (rows : DPState) : Prop :=
  rows.length = k ∧
  ∀ row ∈ rows,
    row.length = I.n ∧
    ∀ mat ∈ row,
      mat.length = (allLevels I).length ∧
      ∀ vec ∈ mat,
        vec.length = (allLevels I).length ∧
        ∀ cell ∈ vec,
          ∀ d es, cell = some (d, es) →
            d ≤ k * (5 * maxEdgeCost I) ∧
            es.length ≤ k ∧
            ∀ idx ∈ es, idx < I.edges.length

/-- Base case of `DPStateBounded` for the empty table. -/
theorem dpStateBounded_nil (I : ThreeCostInstance) : DPStateBounded I 0 [] :=
  ⟨rfl, fun _ h => by simp at h⟩

private theorem dpStateBounded_mono {I : ThreeCostInstance} {k : ℕ} {rows : DPState}
    (h : DPStateBounded I k rows) :
    ∀ row ∈ rows,
      row.length = I.n ∧
      ∀ mat ∈ row,
        mat.length = (allLevels I).length ∧
        ∀ vec ∈ mat,
          vec.length = (allLevels I).length ∧
          ∀ cell ∈ vec,
            ∀ d es, cell = some (d, es) →
              d ≤ (k + 1) * (5 * maxEdgeCost I) ∧
              es.length ≤ k + 1 ∧
              ∀ idx ∈ es, idx < I.edges.length := by
  intro row hrow
  obtain ⟨hrlen, hmat⟩ := h.2 row hrow
  refine ⟨hrlen, fun mat hm => ?_⟩
  obtain ⟨hmlen, hvec⟩ := hmat mat hm
  refine ⟨hmlen, fun vec hv => ?_⟩
  obtain ⟨hvlen, hcell⟩ := hvec vec hv
  refine ⟨hvlen, fun cell hc d es hce => ?_⟩
  obtain ⟨hd, hlen, hidx⟩ := hcell cell hc d es hce
  exact ⟨hd.trans (Nat.mul_le_mul_right _ (Nat.le_succ k)), hlen.trans (Nat.le_succ k), hidx⟩

/-- Step preservation of `DPStateBounded` when prepending a slice `dpRow`. -/
theorem dpStateBounded_step (I : ThreeCostInstance) {k : ℕ} {rows : DPState}
    (h : DPStateBounded I k rows) (j : ℕ) :
    DPStateBounded I (k + 1) (dpRow I rows (allLevels I) j :: rows) := by
  refine ⟨by simp [h.1], fun row hrow => ?_⟩
  rcases List.mem_cons.1 hrow with rfl | hrow_old
  · refine ⟨by simp [dpRow], fun mat hmat => ?_⟩
    simp only [dpRow, List.mem_map, List.mem_range] at hmat
    obtain ⟨i, _, rfl⟩ := hmat
    refine ⟨by simp, fun vec hvec => ?_⟩
    simp only [List.mem_map] at hvec
    obtain ⟨l_i, hli_mem, rfl⟩ := hvec
    refine ⟨by simp, fun cell hcell d es hce => ?_⟩
    simp only [List.mem_map] at hcell
    obtain ⟨lp, hlp_mem, rfl⟩ := hcell
    have hli_le := le_maxEdgeCost_of_mem_allLevels hli_mem
    have hlj_le : lp.1 ≤ maxEdgeCost I := by
      obtain ⟨c, hc, hget⟩ := List.getElem_of_mem hlp_mem
      rw [List.length_zipIdx] at hc
      simp only [List.getElem_zipIdx, Nat.zero_add] at hget
      have h1 : lp.1 = (allLevels I)[c]'hc := (congrArg Prod.fst hget).symm
      exact le_maxEdgeCost_of_mem_allLevels (h1 ▸ List.getElem_mem hc)
    unfold dpCell at hce
    rcases betterBF_eq_some_iff hce with hG | hH
    · have hG_inv : ∀ (l : List (ThreeCostEdge × ℕ)) (acc : DPEntry),
          (∀ ep ∈ l, ep.1 ∈ I.edges ∧ ep.2 < I.edges.length) →
          (∀ d' es', acc = some (d', es') →
            d' ≤ (k + 1) * (5 * maxEdgeCost I) ∧ es'.length ≤ k + 1 ∧
            ∀ idx ∈ es', idx < I.edges.length) →
          ∀ d' es', l.foldl (dpGStep I i j l_i lp.1) acc = some (d', es') →
            d' ≤ (k + 1) * (5 * maxEdgeCost I) ∧ es'.length ≤ k + 1 ∧
            ∀ idx ∈ es', idx < I.edges.length := by
        intro l
        induction l with
        | nil => intro acc _ hP; exact hP
        | cons ep rest ih =>
          intro acc hzip hP
          rw [List.foldl_cons]
          refine ih _ (fun q hq => hzip q (by simp [hq])) fun d' es' heq => ?_
          unfold dpGStep at heq
          dsimp only at heq
          split_ifs at heq
          · rcases betterBF_eq_some_iff heq with h1 | h2
            · exact hP d' es' h1
            · rcases Option.some.inj h2 with ⟨rfl, rfl⟩
              obtain ⟨he_mem, he_lt⟩ := hzip ep (by simp)
              obtain ⟨hm, hu, hv⟩ := le_maxEdgeCost_of_mem he_mem
              have hbeta : betaCost i ep.1 ≤ maxEdgeCost I := by
                unfold betaCost; split_ifs; · exact Nat.zero_le _
                · exact hu
              refine ⟨?_, by simp, fun idx hidx => by simp only [List.mem_singleton] at hidx; omega⟩
              have h5 : ep.1.midCost + betaCost i ep.1 + ep.1.costV + l_i + lp.1 ≤
                  5 * maxEdgeCost I := by omega
              exact h5.trans (by nlinarith)
          · exact hP d' es' heq
      have hzip : ∀ ep ∈ I.edges.zipIdx, ep.1 ∈ I.edges ∧ ep.2 < I.edges.length := by
        intro ep hep
        obtain ⟨c, hc, hget⟩ := List.getElem_of_mem hep
        rw [List.length_zipIdx] at hc
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        have h1 : ep.1 = I.edges[c]'hc := (congrArg Prod.fst hget).symm
        have h2 : ep.2 = c := (congrArg Prod.snd hget).symm
        exact ⟨h1 ▸ List.getElem_mem hc, h2 ▸ hc⟩
      exact hG_inv I.edges.zipIdx none hzip (fun _ _ h => by cases h) d es hG
    · have hH_inv : ∀ (l : List ((ThreeCostEdge × ℕ) × (ℕ × ℕ))) (acc : DPEntry),
          (∀ cand ∈ l, cand.1.1 ∈ I.edges ∧ cand.1.2 < I.edges.length) →
          (∀ d' es', acc = some (d', es') →
            d' ≤ (k + 1) * (5 * maxEdgeCost I) ∧ es'.length ≤ k + 1 ∧
            ∀ idx ∈ es', idx < I.edges.length) →
          ∀ d' es', l.foldl (dpHStep I rows i j lp.2 l_i) acc = some (d', es') →
            d' ≤ (k + 1) * (5 * maxEdgeCost I) ∧ es'.length ≤ k + 1 ∧
            ∀ idx ∈ es', idx < I.edges.length := by
        intro l
        induction l with
        | nil => intro acc _ hP; exact hP
        | cons cand rest ih =>
          intro acc hcands hP
          rw [List.foldl_cons]
          refine ih _ (fun q hq => hcands q (by simp [hq])) fun d' es' heq => ?_
          unfold dpHStep at heq
          dsimp only at heq
          split_ifs at heq
          · set sub := (((rows.getD (cand.1.1.v - (j + 1)) []).getD j []).getD lp.2 []).getD
              cand.2.2 none
            cases hsub : sub with
            | none => rw [hsub] at heq; exact hP d' es' heq
            | some q =>
              rw [hsub] at heq
              rcases betterBF_eq_some_iff heq with h1 | h2
              · exact hP d' es' h1
              · rcases Option.some.inj h2 with ⟨rfl, rfl⟩
                have hq_ok : q.1 ≤ k * (5 * maxEdgeCost I) ∧ q.2.length ≤ k ∧
                    ∀ idx ∈ q.2, idx < I.edges.length := by
                  cases h1 : rows[cand.1.1.v - (j + 1)]? with
                  | none =>
                    exfalso
                    simp only [sub, List.getD_eq_getElem?_getD, h1, Option.getD_none,
                      List.getElem?_nil] at hsub
                    cases hsub
                  | some r0 =>
                    cases h2 : r0[j]? with
                    | none =>
                      exfalso
                      simp only [sub, List.getD_eq_getElem?_getD, h1, h2, Option.getD_some,
                        Option.getD_none, List.getElem?_nil] at hsub
                      cases hsub
                    | some m0 =>
                      cases h3 : m0[lp.2]? with
                      | none =>
                        exfalso
                        simp only [sub, List.getD_eq_getElem?_getD, h1, h2, h3, Option.getD_some,
                          Option.getD_none, List.getElem?_nil] at hsub
                        cases hsub
                      | some v0 =>
                        cases h4 : v0[cand.2.2]? with
                        | none =>
                          exfalso
                          simp only [sub, List.getD_eq_getElem?_getD, h1, h2, h3, h4,
                            Option.getD_some, Option.getD_none] at hsub
                          cases hsub
                        | some c0 =>
                          simp only [sub, List.getD_eq_getElem?_getD, h1, h2, h3, h4,
                            Option.getD_some] at hsub
                          exact ((((h.2 r0 (List.mem_of_getElem? h1)).2 m0
                            (List.mem_of_getElem? h2)).2 v0 (List.mem_of_getElem? h3)).2 c0
                            (List.mem_of_getElem? h4)) q.1 q.2 hsub
                obtain ⟨he_mem, he_lt⟩ := hcands cand (by simp)
                obtain ⟨hm, hu, -⟩ := le_maxEdgeCost_of_mem he_mem
                have hbeta : betaCost i cand.1.1 ≤ maxEdgeCost I := by
                  unfold betaCost; split_ifs; · exact Nat.zero_le _
                  · exact hu
                refine ⟨?_, by simp; omega, fun idx hidx => ?_⟩
                · have h3 : cand.1.1.midCost + l_i + betaCost i cand.1.1 ≤
                      5 * maxEdgeCost I := by omega
                  have := hq_ok.1
                  nlinarith
                · rcases List.mem_cons.1 hidx with rfl | hidx'
                  · exact he_lt
                  · exact hq_ok.2.2 idx hidx'
          · exact hP d' es' heq
      have hcands : ∀ cand ∈ dpHCandidates I (allLevels I),
          cand.1.1 ∈ I.edges ∧ cand.1.2 < I.edges.length := by
        intro cand hmem
        simp only [dpHCandidates, List.mem_flatMap, List.mem_map] at hmem
        obtain ⟨ep, hep, -, -, rfl⟩ := hmem
        obtain ⟨c, hc, hget⟩ := List.getElem_of_mem hep
        rw [List.length_zipIdx] at hc
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        have h1 : ep.1 = I.edges[c]'hc := (congrArg Prod.fst hget).symm
        have h2 : ep.2 = c := (congrArg Prod.snd hget).symm
        exact ⟨h1 ▸ List.getElem_mem hc, h2 ▸ hc⟩
      exact hH_inv (dpHCandidates I (allLevels I)) none hcands (fun _ _ h => by cases h) d es hH
  · exact dpStateBounded_mono h row hrow_old

/-- Polynomial encoding-length bound derived from `DPStateBounded I k rows` for `k ≤ I.n`. -/
theorem length_encDPState_le_of_bounded {I : ThreeCostInstance} {k : ℕ} {rows : DPState}
    (hk : k ≤ I.n) (hb : DPStateBounded I k rows) :
    let B := (encThreeCostInstance I).length
    (encDPState rows).length ≤ 512 * (B + 2) ^ 6 := by
  intro B
  have hIn_le : I.n ≤ B := by
    have h0 := encThreeCostInstance_n_length_le I
    have h1 : (encUnary I.n).length = I.n := List.length_replicate
    exact h1 ▸ h0
  have hm_le : I.edges.length ≤ B :=
    (length_le_length_encList encThreeCostEdge I.edges).trans
      (encThreeCostInstance_edges_length_le I)
  have hL_len : (allLevels I).length = 1 + 2 * I.edges.length := by
    have haux : ∀ l : List ThreeCostEdge,
        (l.flatMap fun e => [e.costU, e.costV]).length = 2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        omega
    simp only [allLevels, List.length_cons, haux]
    omega
  have hL_le : (allLevels I).length ≤ 2 * B + 1 := by omega
  have hM_size : (maxEdgeCost I).size ≤ B := size_maxEdgeCost_le I
  let C := 4 * (B + 2) ^ 2
  have hcell_le : ∀ row ∈ rows, ∀ mat ∈ row, ∀ vec ∈ mat, ∀ cell ∈ vec,
      (encBFEntry cell).length ≤ C := by
    intro row hrow mat hmat vec hvec cell hcell
    cases cell with
    | none => simp [C]
    | some p =>
      obtain ⟨hd, hlen, hidx⟩ :=
        ((((hb.2 row hrow).2 mat hmat).2 vec hvec).2 (some p) hcell) p.1 p.2 rfl
      have hp1_size : p.1.size ≤ 2 * B + 4 := by
        have hmul_le : p.1 ≤ (B + 1) * (5 * maxEdgeCost I) :=
          hd.trans (Nat.mul_le_mul_right _ (by omega))
        have hs1 : p.1.size ≤ ((B + 1) * (5 * maxEdgeCost I)).size :=
          Nat.size_le_size hmul_le
        have hs2 : ((B + 1) * (5 * maxEdgeCost I)).size ≤
            (B + 1).size + (5 * maxEdgeCost I).size := Nat.size_mul_le _ _
        have hs3 : (B + 1).size ≤ B + 1 := Nat.size_le_self (B + 1)
        have hs4 : (5 * maxEdgeCost I).size ≤ (5 : ℕ).size + (maxEdgeCost I).size :=
          Nat.size_mul_le 5 (maxEdgeCost I)
        have hs5 : (5 : ℕ).size = 3 := by decide
        omega
      have hp2_le : (encEdgeList p.2).length ≤ B * (2 * B + 1) := by
        have h1 := length_encList_le encUnary p.2 (b := B) fun idx hmem => by
          have hlen_u : (encUnary idx).length = idx := List.length_replicate
          exact hlen_u.le.trans ((hidx idx hmem).le.trans hm_le)
        exact h1.trans (Nat.mul_le_mul_right _ (hlen.trans (hk.trans hIn_le)))
      have hpair_le : (encPair encNat encEdgeList p).length ≤
          2 * (encNat p.1).length + 2 + (encEdgeList p.2).length := by enc_len
      have hp1_len : (encNat p.1).length = p.1.size := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
      rw [length_encBFEntry_some]
      dsimp only [C]
      nlinarith
  have hvec_le : ∀ row ∈ rows, ∀ mat ∈ row, ∀ vec ∈ mat,
      (encList encBFEntry vec).length ≤ (2 * B + 1) * (2 * C + 1) := by
    intro row hrow mat hmat vec hvec
    have hvlen := (((hb.2 row hrow).2 mat hmat).2 vec hvec).1
    have h1 := length_encList_le encBFEntry vec (b := C) (hcell_le row hrow mat hmat vec hvec)
    exact h1.trans (Nat.mul_le_mul_right _ (hvlen ▸ hL_le))
  let C1 := (2 * B + 1) * (2 * C + 1)
  have hmat_le : ∀ row ∈ rows, ∀ mat ∈ row,
      (encList (encList encBFEntry) mat).length ≤ (2 * B + 1) * (2 * C1 + 1) := by
    intro row hrow mat hmat
    have hmlen := ((hb.2 row hrow).2 mat hmat).1
    have h1 := length_encList_le (encList encBFEntry) mat (b := C1) (hvec_le row hrow mat hmat)
    exact h1.trans (Nat.mul_le_mul_right _ (hmlen ▸ hL_le))
  let C2 := (2 * B + 1) * (2 * C1 + 1)
  have hrow_le : ∀ row ∈ rows,
      (encDPRow row).length ≤ B * (2 * C2 + 1) := by
    intro row hrow
    have hrlen := (hb.2 row hrow).1
    have h1 := length_encList_le (encList (encList encBFEntry)) row (b := C2) (hmat_le row hrow)
    exact h1.trans (Nat.mul_le_mul_right _ (hrlen ▸ hIn_le))
  let C3 := B * (2 * C2 + 1)
  have hrows_le : (encDPState rows).length ≤ B * (2 * C3 + 1) := by
    have h1 := length_encList_le encDPRow rows (b := C3) hrow_le
    exact h1.trans (Nat.mul_le_mul_right _ (hb.1 ▸ (hk.trans hIn_le)))
  refine hrows_le.trans ?_
  have hB2 : 1 ≤ (B + 2) ^ 2 := by nlinarith
  have hB3 : 1 ≤ (B + 2) ^ 3 := by nlinarith
  have hB4 : 1 ≤ (B + 2) ^ 4 := by nlinarith
  have hB5 : 1 ≤ (B + 2) ^ 5 := by nlinarith
  have hC1 : C1 ≤ 18 * (B + 2) ^ 3 := by dsimp only [C1, C]; nlinarith
  have hC2 : C2 ≤ 74 * (B + 2) ^ 4 := by
    have h1 : 2 * B + 1 ≤ 2 * (B + 2) := by omega
    have h2 : 2 * C1 + 1 ≤ 37 * (B + 2) ^ 3 := by nlinarith
    calc C2 = (2 * B + 1) * (2 * C1 + 1) := rfl
      _ ≤ (2 * (B + 2)) * (37 * (B + 2) ^ 3) := Nat.mul_le_mul h1 h2
      _ = 74 * (B + 2) ^ 4 := by ring
  have hC3 : C3 ≤ 150 * (B + 2) ^ 5 := by
    have h1 : B ≤ B + 2 := by omega
    have h2 : 2 * C2 + 1 ≤ 150 * (B + 2) ^ 4 := by nlinarith
    calc C3 = B * (2 * C2 + 1) := rfl
      _ ≤ (B + 2) * (150 * (B + 2) ^ 4) := Nat.mul_le_mul h1 h2
      _ = 150 * (B + 2) ^ 5 := by ring
  have h1 : B ≤ B + 2 := by omega
  have h2 : 2 * C3 + 1 ≤ 301 * (B + 2) ^ 5 := by nlinarith
  calc B * (2 * C3 + 1) ≤ (B + 2) * (301 * (B + 2) ^ 5) := Nat.mul_le_mul h1 h2
    _ = 301 * (B + 2) ^ 6 := by ring
    _ ≤ 512 * (B + 2) ^ 6 := by nlinarith

end Papers.arxiv_2307_12646
