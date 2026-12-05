module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.HereditaryP2
public import Papers.arxiv_2301_01696.HereditaryTriW1

import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Section 3.2 (`⊕W[1]`-Hardness for `P_2`-Packings)

This module establishes `⊕W[1]`-hardness of `ParitySub ℋ` whenever `p2PackingClass ⊆ ℋ`
(`lem:P2_hardness`):

1. `subdivTorusGridCert`: explicit polynomial-time family of `k × k` grid-minor certificates
   inside `subdivGraph (torusGrid (k + 1))` for all `k ≥ 2`, yielding
   `ParityW1Hard (ParityCpHom 𝒬_P2)`.
2. `parityW1Hard_paritySub_p2Packings`: combines `parityCpHom_fptQueryList_paritySub_of_oddTopCoeff`
   with `odd_fractureCoeff_subdivGraph_p2Packing` on `torusGrid (k + 1)` (4-regular).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Polynomial-Time `subdivGraph` and `p2Packing` -/

theorem computableInPolyTime_subdivGraph :
    ComputableInPolyTime subdivGraph encGraph encGraph := by
  rw [subdivGraph_eq_fun]
  have hvs := Graph.computableInPolyTime_distinctVertices
  have hn := (ComputableInPolyTime.length (enc := encNat)).comp hvs
  have hes := Graph.computableInPolyTime_edgeList
  have hm := (ComputableInPolyTime.length (enc := encPair encNat encNat)).comp hes
  have hnm := ComputableInPolyTime.unary_add' hn hm
  have hverts := computableInPolyTime_range_nat.comp hnm
  have hedges : ComputableInPolyTime
      (fun H : Graph =>
        let vs := H.distinctVertices
        let n := vs.length
        let es := H.edgeList
        (List.range es.length).flatMap fun e =>
          let p := es.getD e (0, 0)
          [(vs.idxOf p.1, n + e), (vs.idxOf p.2, n + e)])
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput
      (f := fun H e =>
        let p := H.edgeList.getD e (0, 0)
        [(H.distinctVertices.idxOf p.1, H.distinctVertices.length + e),
          (H.distinctVertices.idxOf p.2, H.distinctVertices.length + e)])
      (ComputableInPolyTime.range.comp hm) ?_
    have hH := ComputableInPolyTime.fst encGraph encUnary
    have heU := ComputableInPolyTime.snd encGraph encUnary
    have hvs' := hvs.comp hH
    have hes' := hes.comp hH
    have hnB := ComputableInPolyTime.unary_to_binary.comp (hn.comp hH)
    have heB := ComputableInPolyTime.unary_to_binary.comp heU
    have hp := (ComputableInPolyTime.listGetD (encA := encPair encNat encNat)
      (encL := encList (encPair encNat encNat)) (0, 0)).comp (hes'.prod heU)
    have hp1 := (ComputableInPolyTime.fst encNat encNat).comp hp
    have hp2 := (ComputableInPolyTime.snd encNat encNat).comp hp
    have hi1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.idxOfWithInput hvs' hp1)
    have hi2 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.idxOfWithInput hvs' hp2)
    have hne := ComputableInPolyTime.binary_add' hnB heB
    have hlist := ComputableInPolyTime.cons' (hi1.prod hne)
      (ComputableInPolyTime.cons' (hi2.prod hne) (ComputableInPolyTime.const []))
    refine ComputableInPolyTime.of_enc_eq hlist fun p =>
      congrArg (encList (encPair encNat encNat)) rfl
  exact encGraph_mk_polyTime hverts hedges

theorem computableInPolyTime_p2Packing :
    ComputableInPolyTime p2Packing encUnary encGraph := by
  rw [p2Packing_eq_fun]
  have h3k := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.id' (encIn := encUnary)))
    (ComputableInPolyTime.id' (encIn := encUnary))
  have hverts : ComputableInPolyTime (fun k : ℕ => List.range (3 * k)) encUnary (encList encNat) :=
    ComputableInPolyTime.of_enc_eq (computableInPolyTime_range_nat.comp h3k) fun k => by
      congr 2; dsimp only [Function.comp_apply]; omega
  have hedges : ComputableInPolyTime
      (fun k : ℕ => (List.range k).flatMap fun i =>
        [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2)])
      encUnary (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
    have hi := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encUnary encUnary)
    have h3i := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hi
    have h3i1 := ComputableInPolyTime.binary_add' h3i (ComputableInPolyTime.const 1)
    have h3i2 := ComputableInPolyTime.binary_add' h3i (ComputableInPolyTime.const 2)
    have hlist := ComputableInPolyTime.cons' (h3i.prod h3i1)
      (ComputableInPolyTime.cons' (h3i1.prod h3i2) (ComputableInPolyTime.const []))
    exact ComputableInPolyTime.of_enc_eq hlist fun _ => rfl
  exact encGraph_mk_polyTime hverts hedges

/-! ### 2. `k × k` Grid-Minor Certificate inside `subdivGraph (torusGrid (k + 1))` -/

/-- Explicit `k × k` grid-minor certificate inside `subdivGraph (torusGrid (k + 1))` (`k ≥ 2`).
Bag `(i, j)` contains original vertex `i * (k + 1) + j`, plus the subdivision vertices of its
right edge (if `j + 1 < k`) and down edge (if `i + 1 < k`). -/
@[expose]
def subdivTorusGridCert (k : ℕ) : GridMinorCert :=
  let m := k + 1
  let H := torusGrid m
  let es := H.edgeList
  let n := m * m
  ⟨subdivGraph H, k,
    (List.range k).flatMap fun i =>
      (List.range k).flatMap fun j =>
        let u := i * m + j
        let rightList :=
          if j + 1 < k then [(n + edgeListIdx es u (i * m + (j + 1)), (i, j))] else []
        let downList :=
          if i + 1 < k then [(n + edgeListIdx es u ((i + 1) * m + j), (i, j))] else []
        [(u, (i, j))] ++ rightList ++ downList⟩

private theorem torusGrid_distinctVertices_eq (m : ℕ) :
    (torusGrid m).distinctVertices = List.range (m * m) := by
  have hnod : (torusGrid m).vertices.Nodup := List.nodup_range
  unfold Graph.distinctVertices selectDistinct
  have hfilt : ((torusGrid m).vertices.zipIdx.filter fun e =>
      (List.replicate (torusGrid m).vertices.length true).getD e.2 false &&
        decide ((torusGrid m).vertices.idxOf e.1 = e.2)) = (torusGrid m).vertices.zipIdx := by
    rw [List.filter_eq_self]
    rintro ⟨u, i⟩ hmem
    obtain ⟨hi, hu⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)
    rw [Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem?_getD,
      List.getElem?_replicate_of_lt hi]
    exact ⟨rfl, hu ▸ List.Nodup.idxOf_getElem hnod i hi⟩
  rw [hfilt]
  exact List.ext_getElem (by simp [torusGrid_def]) fun i hi _ => by simp [torusGrid_def]

private theorem torusGrid_idxOf_eq {m u : ℕ} (hu : u < m * m) :
    (torusGrid m).distinctVertices.idxOf u = u := by
  rw [torusGrid_distinctVertices_eq]
  have hu' : u < (List.range (m * m)).length := by rw [List.length_range]; exact hu
  have hget : (List.range (m * m))[u]'hu' = u := List.getElem_range hu'
  conv_lhs => rw [← hget]
  exact List.Nodup.idxOf_getElem List.nodup_range u hu'

private theorem torusGrid_right_adj {m : ℕ} (hm : 3 ≤ m) {i j : ℕ} (hi : i < m) (hj : j + 1 < m) :
    (torusGrid m).induced.Adj
      ⟨i * m + j, by simp only [torusGrid, List.mem_range]; exact pair_coord_lt_sq hi (by omega)⟩
      ⟨i * m + (j + 1), by
        simp only [torusGrid, List.mem_range]
        exact pair_coord_lt_sq hi hj⟩ := by
  rw [Graph.induced_adj, torusGrid_adj_iff hm]
  refine ⟨pair_coord_lt_sq hi (by omega), pair_coord_lt_sq hi hj, Or.inl ?_⟩
  rw [coord_div (by omega : j < m), coord_div hj, coord_mod (by omega : j < m), coord_mod hj]
  exact ⟨rfl, Or.inl (Nat.mod_eq_of_lt hj)⟩

private theorem torusGrid_down_adj {m : ℕ} (hm : 3 ≤ m) {i j : ℕ} (hi : i + 1 < m) (hj : j < m) :
    (torusGrid m).induced.Adj
      ⟨i * m + j, by simp only [torusGrid, List.mem_range]; exact pair_coord_lt_sq (by omega) hj⟩
      ⟨(i + 1) * m + j, by
        simp only [torusGrid, List.mem_range]
        exact pair_coord_lt_sq hi hj⟩ := by
  rw [Graph.induced_adj, torusGrid_adj_iff hm]
  refine ⟨pair_coord_lt_sq (by omega) hj, pair_coord_lt_sq hi hj, Or.inr ?_⟩
  rw [coord_div hj, coord_div hj, coord_mod hj, coord_mod hj]
  exact ⟨rfl, Or.inl (Nat.mod_eq_of_lt hi)⟩

theorem subdivTorusGridCert_isValid {k : ℕ} (hk : 2 ≤ k) : (subdivTorusGridCert k).IsValid := by
  set m := k + 1
  have hm_eq : m = k + 1 := rfl
  have hm : 3 ≤ m := by omega
  set H := torusGrid m
  set es := H.edgeList
  set n := m * m
  have hdv_len : H.distinctVertices.length = n := by
    rw [torusGrid_distinctVertices_eq, List.length_range]
  let bag (i j : ℕ) : List (ℕ × (ℕ × ℕ)) :=
    [(i * m + j, (i, j))] ++
    (if j + 1 < k then [(n + edgeListIdx es (i * m + j) (i * m + (j + 1)), (i, j))] else []) ++
    (if i + 1 < k then [(n + edgeListIdx es (i * m + j) ((i + 1) * m + j), (i, j))] else [])
  have hmem_bag : ∀ i j q p, (q, p) ∈ bag i j ↔
      p = (i, j) ∧
        (q = i * m + j ∨
         (j + 1 < k ∧ q = n + edgeListIdx es (i * m + j) (i * m + (j + 1))) ∨
         (i + 1 < k ∧ q = n + edgeListIdx es (i * m + j) ((i + 1) * m + j))) := by
    intro i j q p
    simp only [bag, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ((⟨rfl, rfl⟩ | hR) | hD)
      · exact ⟨rfl, Or.inl rfl⟩
      · split_ifs at hR with hlt
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hR
          exact ⟨hR.2, Or.inr (Or.inl ⟨hlt, hR.1⟩)⟩
        · cases hR
      · split_ifs at hD with hlt
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hD
          exact ⟨hD.2, Or.inr (Or.inr ⟨hlt, hD.1⟩)⟩
        · cases hD
    · rintro ⟨rfl, hq | ⟨hlt, hq⟩ | ⟨hlt, hq⟩⟩
      · exact Or.inl (Or.inl ⟨hq, rfl⟩)
      · exact Or.inl (Or.inr (by simp [hlt, hq]))
      · exact Or.inr (by simp [hlt, hq])
  have hmem_cell : ∀ q p, (q, p) ∈ (subdivTorusGridCert k).cell ↔
      p.1 < k ∧ p.2 < k ∧ (q, p) ∈ bag p.1 p.2 := by
    intro q ⟨i, j⟩
    change (q, (i, j)) ∈ ((List.range k).flatMap fun i' => (List.range k).flatMap fun j' =>
      bag i' j') ↔ _
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨i', hi', j', hj', hm'⟩
      have hp := ((hmem_bag i' j' q (i, j)).mp hm').1
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨hi', hj', hm'⟩
    · rintro ⟨hi, hj, hm'⟩
      exact ⟨i, hi, j, hj, hm'⟩
  -- Unique `(i, j)` decoding from any vertex `q` in `bag i j`:
  -- If `q < n`, `q = i * m + j`; if `n ≤ q`, `min(es[q - n]) = i * m + j`!
  have hdecode : ∀ {i j q : ℕ}, i < k → j < k → (q, (i, j)) ∈ bag i j →
      q < n + es.length ∧
      (if q < n then q else min (es.getD (q - n) (0, 0)).1 (es.getD (q - n) (0, 0)).2) =
        i * m + j := by
    intro i j q hi hj hmem
    rcases ((hmem_bag i j q (i, j)).mp hmem).2 with rfl | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
    · have hlt_n : i * m + j < n := pair_coord_lt_sq (by omega) (by omega)
      exact ⟨by omega, by simp [hlt_n]⟩
    · have hsp := edgeListIdx_spec
        (torusGrid_right_adj hm (by omega : i < m) (by omega : j + 1 < m))
      have hsp1 : edgeListIdx es (i * m + j) (i * m + (j + 1)) < es.length := hsp.1
      have hnot : ¬(n + edgeListIdx es (i * m + j) (i * m + (j + 1)) < n) := by omega
      have hsub : n + edgeListIdx es (i * m + j) (i * m + (j + 1)) - n =
          edgeListIdx es (i * m + j) (i * m + (j + 1)) := by omega
      refine ⟨by omega, ?_⟩
      simp only [hnot, ↓reduceIte, hsub]
      rcases hsp.2 with h | h
      · rw [h]; simp
      · rw [h]; simp
    · have hsp := edgeListIdx_spec
        (torusGrid_down_adj hm (by omega : i + 1 < m) (by omega : j < m))
      have hsp1 : edgeListIdx es (i * m + j) ((i + 1) * m + j) < es.length := hsp.1
      have hnot : ¬(n + edgeListIdx es (i * m + j) ((i + 1) * m + j) < n) := by omega
      have hsub : n + edgeListIdx es (i * m + j) ((i + 1) * m + j) - n =
          edgeListIdx es (i * m + j) ((i + 1) * m + j) := by omega
      refine ⟨by omega, ?_⟩
      simp only [hnot, ↓reduceIte, hsub]
      have hle : i * m + j ≤ (i + 1) * m + j := by nlinarith
      rcases hsp.2 with h | h
      · rw [h]; simp [min_eq_left hle]
      · rw [h]; simp [min_eq_right hle]
  have hadj_subdiv : ∀ {u v : ℕ} (hu : u < n) (hv : v < n)
      (huv : H.induced.Adj ⟨u, by simpa [H, torusGrid_def] using hu⟩
        ⟨v, by simpa [H, torusGrid_def] using hv⟩),
      (subdivGraph H).toSimpleGraph.Adj u (n + edgeListIdx es u v) ∧
      (subdivGraph H).toSimpleGraph.Adj v (n + edgeListIdx es u v) := by
    intro u v hu hv huv
    have hsp := edgeListIdx_spec huv
    constructor <;> (rw [subdivGraph_adj_iff]; refine ⟨edgeListIdx es u v, hsp.1,
      Or.inl ⟨hdv_len ▸ rfl, ?_⟩⟩)
    · rcases hsp.2 with h | h <;> rw [h]
      · exact Or.inl (torusGrid_idxOf_eq hu).symm
      · exact Or.inr (torusGrid_idxOf_eq hu).symm
    · rcases hsp.2 with h | h <;> rw [h]
      · exact Or.inr (torusGrid_idxOf_eq hv).symm
      · exact Or.inl (torusGrid_idxOf_eq hv).symm
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Nodup` of `cell.map Prod.fst`
    change (((List.range k).flatMap fun i => (List.range k).flatMap fun j => bag i j).map
      Prod.fst).Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    have hbag_nd : ∀ i < k, ∀ j < k, ((bag i j).map Prod.fst).Nodup := fun i hi j hj => by
      dsimp only [bag]
      have hu_lt : i * m + j < n := pair_coord_lt_sq (by omega) (by omega)
      have hne_RD : j + 1 < k → i + 1 < k →
          n + edgeListIdx es (i * m + j) (i * m + (j + 1)) ≠
          n + edgeListIdx es (i * m + j) ((i + 1) * m + j) := fun hR hD heq => by
        have h1 : edgeListIdx es (i * m + j) (i * m + (j + 1)) =
            edgeListIdx es (i * m + j) ((i + 1) * m + j) := by omega
        have hspR := edgeListIdx_spec
          (torusGrid_right_adj hm (by omega : i < m) (by omega : j + 1 < m))
        have hspD := edgeListIdx_spec
          (torusGrid_down_adj hm (by omega : i + 1 < m) (by omega : j < m))
        rw [h1] at hspR
        rcases hspR.2 with ha | ha <;> rcases hspD.2 with hb | hb <;>
          (have := ha.symm.trans hb; simp only [Prod.mk.injEq] at this; nlinarith)
      split_ifs with hR hD hD
      · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          Nat.add_left_cancel_iff, not_false_eq_true, List.nodup_nil, and_self, and_true]
        exact ⟨⟨by omega, by omega⟩, fun h => hne_RD hR hD (congrArg (n + ·) h)⟩
      · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_false_eq_true, List.nodup_nil, and_true]
        omega
      · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_false_eq_true, List.nodup_nil, and_true]
        omega
      · simp
    constructor
    · intro i hi
      rw [List.mem_range] at hi
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun j hj => hbag_nd i hi j (List.mem_range.mp hj), ?_⟩
      refine (List.nodup_range (n := k)).imp_of_mem fun {j₁ j₂} hj1 hj2 hne => ?_
      rw [List.mem_range] at hj1 hj2
      intro q hq1 hq2
      rw [List.mem_map] at hq1 hq2
      rcases hq1 with ⟨⟨q₁, p₁⟩, hm1, rfl⟩
      rcases hq2 with ⟨⟨q₂, p₂⟩, hm2, heq⟩
      have hp1 := ((hmem_bag i j₁ q₁ p₁).mp hm1).1
      have hp2 := ((hmem_bag i j₂ q₂ p₂).mp hm2).1
      subst hp1; subst hp2; subst heq
      have d1 := (hdecode hi hj1 hm1).2
      have d2 := (hdecode hi hj2 hm2).2
      have heq' : i * m + j₁ = i * m + j₂ := d1.symm.trans d2
      exact hne (by omega)
    · refine (List.nodup_range (n := k)).imp_of_mem fun {i₁ i₂} hi1 hi2 hne => ?_
      rw [List.mem_range] at hi1 hi2
      intro q hq1 hq2
      simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hq1 hq2
      rcases hq1 with ⟨⟨q₁, p₁⟩, ⟨j₁, hj1, hm1⟩, rfl⟩
      rcases hq2 with ⟨⟨q₂, p₂⟩, ⟨j₂, hj2, hm2⟩, heq⟩
      have hp1 := ((hmem_bag i₁ j₁ q₁ p₁).mp hm1).1
      have hp2 := ((hmem_bag i₂ j₂ q₂ p₂).mp hm2).1
      subst hp1; subst hp2; subst heq
      have d1 := (hdecode hi1 hj1 hm1).2
      have d2 := (hdecode hi2 hj2 hm2).2
      have heq' : i₁ * m + j₁ = i₂ * m + j₂ := d1.symm.trans d2
      exact hne (pair_coord_inj (by omega : j₁ < m) (by omega : j₂ < m) heq').1
  · -- Vertices valid and coords `< k`
    intro ⟨q, i, j⟩ hmem
    rcases (hmem_cell q (i, j)).mp hmem with ⟨hi, hj, hm'⟩
    have hd := hdecode hi hj hm'
    refine ⟨?_, hi, hj⟩
    change q ∈ List.range (H.distinctVertices.length + es.length)
    rw [List.mem_range, hdv_len]; exact hd.1
  · -- Nonempty bags
    intro i j hi hj
    exact ⟨i * m + j, (hmem_cell _ (i, j)).mpr ⟨hi, hj, (hmem_bag ..).mpr ⟨rfl, Or.inl rfl⟩⟩⟩
  · -- Connected bags
    intro i j q₁ q₂ h₁ h₂ hv₁ hv₂
    rcases (hmem_cell q₁ (i, j)).mp h₁ with ⟨hi, hj, _⟩
    set q0 := i * m + j
    have hq0_lt : q0 < n := pair_coord_lt_sq (by omega) (by omega)
    have h0_mem : (q0, (i, j)) ∈ (subdivTorusGridCert k).cell :=
      (hmem_cell q0 (i, j)).mpr ⟨hi, hj, (hmem_bag ..).mpr ⟨rfl, Or.inl rfl⟩⟩
    have h0_v : q0 ∈ (subdivGraph H).vertices := by
      change q0 ∈ List.range (H.distinctVertices.length + es.length)
      rw [List.mem_range, hdv_len]; omega
    have hreach0 : ∀ q (hq : (q, (i, j)) ∈ (subdivTorusGridCert k).cell)
        (hv : q ∈ (subdivGraph H).vertices),
        ((subdivGraph H).induced.induce {v | (v.1, (i,
          j)) ∈ (subdivTorusGridCert k).cell}).Reachable
          ⟨⟨q, hv⟩, hq⟩ ⟨⟨q0, h0_v⟩, h0_mem⟩ := fun q hq hv => by
      rcases ((hmem_bag i j q (i, j)).mp ((hmem_cell q (i, j)).mp hq).2.2).2 with
        rfl | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
      · exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ?_
        exact (hadj_subdiv hq0_lt (pair_coord_lt_sq (by omega) (by omega))
          (torusGrid_right_adj hm (by omega : i < m) (by omega))).1.symm
      · refine SimpleGraph.Adj.reachable ?_
        exact (hadj_subdiv hq0_lt (pair_coord_lt_sq (by omega) (by omega))
          (torusGrid_down_adj hm (by omega : i + 1 < m) (by omega))).1.symm
    exact (hreach0 q₁ h₁ hv₁).trans (hreach0 q₂ h₂ hv₂).symm
  · -- Horizontal adjacency
    intro i j hi hj
    change i < k at hi; change j + 1 < k at hj
    let q₁ := n + edgeListIdx es (i * m + j) (i * m + (j + 1))
    let q₂ := i * m + (j + 1)
    refine ⟨q₁, q₂,
      (hmem_cell q₁ (i, j)).mpr ⟨hi, by omega, (hmem_bag ..).mpr ⟨rfl, Or.inr (Or.inl ⟨hj, rfl⟩)⟩⟩,
      (hmem_cell q₂ (i, j + 1)).mpr ⟨hi, hj, (hmem_bag ..).mpr ⟨rfl, Or.inl rfl⟩⟩, ?_⟩
    exact (hadj_subdiv (pair_coord_lt_sq (by omega) (by omega))
      (pair_coord_lt_sq (by omega) (by omega))
      (torusGrid_right_adj hm (by omega : i < m) (by omega))).2.symm
  · -- Vertical adjacency
    intro i j hi hj
    change i + 1 < k at hi; change j < k at hj
    let q₁ := n + edgeListIdx es (i * m + j) ((i + 1) * m + j)
    let q₂ := (i + 1) * m + j
    refine ⟨q₁, q₂,
      (hmem_cell q₁ (i, j)).mpr ⟨by omega, hj, (hmem_bag ..).mpr ⟨rfl, Or.inr (Or.inr ⟨hi, rfl⟩)⟩⟩,
      (hmem_cell q₂ (i + 1, j)).mpr ⟨hi, hj, (hmem_bag ..).mpr ⟨rfl, Or.inl rfl⟩⟩, ?_⟩
    exact (hadj_subdiv (pair_coord_lt_sq (by omega) (by omega))
      (pair_coord_lt_sq (by omega) (by omega))
      (torusGrid_down_adj hm (by omega : i + 1 < m) (by omega))).2.symm

theorem computableInPolyTime_subdivTorusGridCert :
    ComputableInPolyTime subdivTorusGridCert encUnary encGridMinorCert := by
  unfold subdivTorusGridCert
  have hmU := ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
    (ComputableInPolyTime.const 1)
  have hH := computableInPolyTime_torusGrid.comp hmU
  have hS := computableInPolyTime_subdivGraph.comp hH
  have hes := Graph.computableInPolyTime_edgeList.comp hH
  have hkBin := ComputableInPolyTime.unary_to_binary
  have hcell : ComputableInPolyTime
      (fun k : ℕ =>
        let m := k + 1
        let es := (torusGrid m).edgeList
        let n := m * m
        (List.range k).flatMap fun i =>
          (List.range k).flatMap fun j =>
            let u := i * m + j
            let rightList :=
              if j + 1 < k then [(n + edgeListIdx es u (i * m + (j + 1)), (i, j))] else []
            let downList :=
              if i + 1 < k then [(n + edgeListIdx es u ((i + 1) * m + j), (i, j))] else []
            [(u, (i, j))] ++ rightList ++ downList)
      encUnary (encList (encPair encNat (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
    let encA := encPair encUnary encUnary
    have hkA := ComputableInPolyTime.fst encUnary encUnary
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hkA) ?_
    have haB := ComputableInPolyTime.fst encA encUnary
    have hkU := hkA.comp haB
    have hiU := (ComputableInPolyTime.snd encUnary encUnary).comp haB
    have hjU := ComputableInPolyTime.snd encA encUnary
    have hkB := ComputableInPolyTime.unary_to_binary.comp hkU
    have hiB := ComputableInPolyTime.unary_to_binary.comp hiU
    have hjB := ComputableInPolyTime.unary_to_binary.comp hjU
    have hmB := ComputableInPolyTime.binary_add' hkB (ComputableInPolyTime.const 1)
    have hnB := ComputableInPolyTime.binary_mul' hmB hmB
    have hesB := hes.comp hkU
    have him := ComputableInPolyTime.binary_mul' hiB hmB
    have hu := ComputableInPolyTime.binary_add' him hjB
    have hij := hiB.prod hjB
    have hI := hu.prod hij
    have hj1 := ComputableInPolyTime.binary_add' hjB (ComputableInPolyTime.const 1)
    have hvR := ComputableInPolyTime.binary_add' him hj1
    have hqR := ComputableInPolyTime.binary_add' hnB
      (computableInPolyTime_edgeListIdx.comp (hesB.prod (hu.prod hvR)))
    have hR := hqR.prod hij
    have hRcond := ComputableInPolyTime.binary_lt' hj1 hkB
    have hi1 := ComputableInPolyTime.binary_add' hiB (ComputableInPolyTime.const 1)
    have hvD := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hi1 hmB) hjB
    have hqD := ComputableInPolyTime.binary_add' hnB
      (computableInPolyTime_edgeListIdx.comp (hesB.prod (hu.prod hvD)))
    have hD := hqD.prod hij
    have hDcond := ComputableInPolyTime.binary_lt' hi1 hkB
    have htailD := ComputableInPolyTime.ite hDcond
      (ComputableInPolyTime.cons' hD (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
    have htailRD := ComputableInPolyTime.ite hRcond
      (ComputableInPolyTime.cons' hR htailD) htailD
    have hcomb := ComputableInPolyTime.cons' hI htailRD
    refine ComputableInPolyTime.of_enc_eq hcomb fun ⟨⟨k, i⟩, j⟩ => congrArg _ ?_
    dsimp only [Function.comp_apply]
    by_cases h1 : j + 1 < k <;> by_cases h2 : i + 1 < k <;> simp [h1, h2]
  exact encGridMinorCert_mk_polyTime hS hkBin hcell

/-! ### 3. `torusGrid` Regularity and `⊕W[1]`-Hardness for `P_2`-Packings -/

/-- Every vertex of `torusGrid m` (`m ≥ 3`) has degree `4`. -/
theorem torusGrid_degree {m : ℕ} (hm : 3 ≤ m) (v : {u // u ∈ (torusGrid m).vertices}) :
    (torusGrid m).induced.degree v = 4 := by
  classical
  have hv : v.1 < m * m := by simpa [torusGrid_def] using v.2
  have hru : v.1 / m < m := Nat.div_lt_of_lt_mul hv
  have hcu : v.1 % m < m := Nat.mod_lt v.1 (by omega)
  have hnbr_lt : ∀ i : Fin 4, torusGridNbr m v.1 i < m * m := fun i => by
    fin_cases i <;> dsimp only [torusGridNbr_0, torusGridNbr_1, torusGridNbr_2, torusGridNbr_3]
    · exact pair_coord_lt_sq hru (Nat.mod_lt _ (by omega))
    · exact pair_coord_lt_sq hru (Nat.mod_lt _ (by omega))
    · exact pair_coord_lt_sq (Nat.mod_lt _ (by omega)) hcu
    · exact pair_coord_lt_sq (Nat.mod_lt _ (by omega)) hcu
  have hnbr_adj : ∀ i : Fin 4,
      (torusGrid m).induced.Adj v
        ⟨torusGridNbr m v.1 i, by simp only [torusGrid_def, List.mem_range]; exact hnbr_lt i⟩ := by
    intro i
    rw [Graph.induced_adj, torusGrid_adj_iff hm]
    refine ⟨hv, hnbr_lt i, ?_⟩
    dsimp only
    fin_cases i <;> dsimp only
    · left
      rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, torusGridNbr_0,
        coord_div (Nat.mod_lt _ (by omega)), coord_mod (Nat.mod_lt _ (by omega))]
      exact ⟨rfl, Or.inl rfl⟩
    · left
      rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, torusGridNbr_1,
        coord_div (Nat.mod_lt _ (by omega)), coord_mod (Nat.mod_lt _ (by omega))]
      refine ⟨rfl, Or.inr ?_⟩
      by_cases h0 : v.1 % m = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
          Nat.sub_add_cancel (by omega), Nat.mod_self]
      · have h1 : (v.1 % m + m - 1) % m = v.1 % m - 1 := by
          rw [show v.1 % m + m - 1 = (v.1 % m - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hcu]
    · right
      rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, torusGridNbr_2, coord_div hcu, coord_mod hcu]
      exact ⟨rfl, Or.inl rfl⟩
    · right
      rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, torusGridNbr_3, coord_div hcu, coord_mod hcu]
      refine ⟨rfl, Or.inr ?_⟩
      by_cases h0 : v.1 / m = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
          Nat.sub_add_cancel (by omega), Nat.mod_self]
      · have hpos : 1 ≤ v.1 / m := Nat.pos_of_ne_zero h0
        have h1 : (v.1 / m + m - 1) % m = v.1 / m - 1 := by
          rw [show v.1 / m + m - 1 = (v.1 / m - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hru]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbi : {w : {u // u ∈ (torusGrid m).vertices} // (torusGrid m).induced.Adj v w} ≃ Fin 4 :=
    { toFun := fun ⟨w, hw⟩ => ((torusGrid_adj_iff_exists_nbr hm hv).mp hw).choose
      invFun := fun i =>
        ⟨⟨torusGridNbr m v.1 i, by simp only [torusGrid_def, List.mem_range]; exact hnbr_lt i⟩,
          hnbr_adj i⟩
      left_inv := fun ⟨w, hw⟩ => Subtype.ext (Subtype.ext
        ((torusGrid_adj_iff_exists_nbr hm hv).mp hw).choose_spec.1)
      right_inv := fun i =>
        (((torusGrid_adj_iff_exists_nbr hm hv).mp (hnbr_adj i)).choose_spec.2 i rfl).symm }
  have hcard : ((torusGrid m).induced.neighborFinset v).card =
      Fintype.card {w : {u // u ∈ (torusGrid m).vertices} // (torusGrid m).induced.Adj v w} := by
    rw [Fintype.card_subtype]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hcard, Fintype.card_congr hbi, Fintype.card_fin]

/-- **Section 3.2 `⊕W[1]`-Hardness (`lem:P2_hardness`)**:
if `ℋ` contains all `P_2`-packings (`p2PackingClass ⊆ ℋ`), then `ParitySub ℋ` is `⊕W[1]`-hard. -/
theorem parityW1Hard_paritySub_p2Packings
    {ℋ : Set Graph} (hP2 : p2PackingClass ⊆ ℋ) :
    ParityW1Hard (encSubInstanceOn ℋ) (paramSub ℋ) (ParitySub ℋ) := by
  let 𝒬 : Set Graph := {Q | ∃ k, 2 ≤ k ∧ Q = subdivGraph (torusGrid (k + 1))}
  have hW1_Q : FPTQueryListReduction encCliqueInstance (encCpHomInstanceOn 𝒬)
      CliqueInstance.m (paramCpHom 𝒬) ParityClique (ParityCpHom 𝒬) :=
    parityClique_fptQueryList_parityCpHom_of_gridMinorFamily
      computableInPolyTime_subdivTorusGridCert.isComputable
      fun k hk => ⟨subdivTorusGridCert_isValid hk, rfl, ⟨k, hk, rfl⟩⟩
  let patternOf (Q : Graph) : Graph := p2Packing (2 * Q.distinctVertices.length / 3)
  have hpat_poly : ComputableInPolyTime patternOf encGraph encGraph :=
    computableInPolyTime_p2Packing.comp
      (computableInPolyTime_twoMulDivThree.comp
        ((ComputableInPolyTime.length (enc := encNat)).comp
          Graph.computableInPolyTime_distinctVertices))
  have hpat_eq : ∀ {k : ℕ} (hk : 2 ≤ k),
      patternOf (subdivGraph (torusGrid (k + 1))) =
        p2Packing (2 * (torusGrid (k + 1)).distinctVertices.length) := by
    intro k hk
    dsimp only [patternOf]
    congr 1
    have hV : (subdivGraph (torusGrid (k + 1))).distinctVertices.length =
        (torusGrid (k + 1)).distinctVertices.length + (torusGrid (k + 1)).edgeList.length := by
      rw [Graph.length_distinctVertices, subdivGraph_def,
        List.toFinset_card_of_nodup List.nodup_range,
        List.length_range]
    have h2e := two_mul_edgeList_length_of_regular (torusGrid (k + 1)) 4
      (torusGrid_degree (by omega))
    rw [hV]
    omega
  have hred : FPTQueryListReduction (encCpHomInstanceOn 𝒬) (encSubInstanceOn ℋ)
      (paramCpHom 𝒬) (paramSub ℋ) (ParityCpHom 𝒬) (ParitySub ℋ) :=
    parityCpHom_fptQueryList_paritySub_of_oddTopCoeff
      (fun Q ⟨k, hk, hQ⟩ => hQ ▸ subdivGraph_noIsolated (by
        intro v
        have hcard : 0 < ((torusGrid (k + 1)).induced.neighborFinset v).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, torusGrid_degree (by omega) v]; decide
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
        exact ⟨w, (SimpleGraph.mem_neighborFinset ..).mp hw⟩))
      patternOf hpat_poly
      (fun m => 5 * m)
      (isComputable_nat_of_computable
        (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id).to_comp)
      (fun Q _ => hP2 (p2Packing_mem_p2PackingClass _))
      (fun Q _ => by
        refine (graphSize_le_vertices_add_edges _).trans ?_
        dsimp only [patternOf, p2Packing_def, graphSize_def]
        rw [List.length_range]
        have hflat : ((List.range (2 * Q.distinctVertices.length / 3)).flatMap fun i =>
            [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2)]).length =
            2 * (2 * Q.distinctVertices.length / 3) := by
          generalize 2 * Q.distinctVertices.length / 3 = r
          induction r with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.flatMap_append, List.length_append, ih,
              List.flatMap_singleton]; simp; omega
        rw [hflat]
        omega)
      (fun Q ⟨k, hk, hQ⟩ => by
        subst hQ
        rw [hpat_eq hk]
        exact odd_fractureCoeff_subdivGraph_p2Packing (torusGrid_degree (by omega)))
  exact (hW1_Q.trans hred).toFPTTuringReducible

end Papers.arxiv_2301_01696
