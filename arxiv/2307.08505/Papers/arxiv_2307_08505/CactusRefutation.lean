module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.CactusRefutationStructure

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Refutation of Lemma 6 (`BURN-GUESS-CACTUS`, `arXiv:2307.08505`)

Proves the complete unconditional refutation of **Lemma 6** (`\label{lemma6}`, `main.tex:351-366`):

* `burningNumber_roseGraph_le`: exhibits an explicit 224-round burning sequence for `roseGraph`,
  proving `roseGraph.burningNumber ≤ 224`.
* `not_lemma6_burnGuessCactus`: proves that for **every** root articulation point `r` of
  `roseGraph` and **every** valid Algorithm 1 oracle,
  `burnGuessCactus roseGraph 224 r oracle = none` (`BAD-GUESS`).
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph

section CounterexampleCactus

/-! ### Explicit 224-round burning sequence proving `roseGraph.burningNumber ≤ 224` -/

/-- Petal index type (`118` petals total: `27` `S3` petals and `91` `S1` petals). -/
private abbrev PetalId := Fin 27 ⊕ Fin 91

private def petalOf : RoseVert → Option PetalId
  | .hub => none
  | .s3 p _ => some (.inl p)
  | .s1 p _ => some (.inr p)

/-- The 27 `S3` radius triples `(rA, rC, rB)`. -/
private def s3Triples : List (ℕ × ℕ × ℕ) :=
  [(222, 221, 32), (220, 219, 34), (218, 217, 36), (216, 215, 38), (214, 213, 40),
   (212, 211, 42), (210, 209, 44), (208, 207, 46), (206, 205, 48), (204, 203, 50),
   (202, 201, 52), (200, 199, 54), (198, 197, 57), (196, 195, 61), (194, 193, 65),
   (192, 191, 69), (190, 189, 73), (188, 187, 77), (186, 185, 81), (184, 183, 85),
   (182, 181, 89), (180, 179, 93), (178, 177, 97), (176, 175, 101), (174, 173, 105),
   (172, 171, 109), (170, 169, 113)]

/-- The 21 `S1` radius pairs `(rA, rB)` for petals `55..75`. -/
private def s1Pairs : List (ℕ × ℕ) :=
  [(112, 2), (111, 3), (110, 4), (108, 6), (107, 7), (106, 8), (104, 10),
   (103, 11), (102, 12), (100, 14), (99, 15), (98, 16), (96, 18), (95, 19),
   (94, 20), (92, 22), (91, 23), (90, 24), (88, 26), (87, 27), (86, 28)]

/-- The 15 `S1` radius triples with center position `pC`: `(rA, rB, rC, pC)` for petals `76..90`. -/
private def s1Triples : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 29, 84, 309), (1, 30, 83, 310), (5, 31, 82, 311), (9, 25, 80, 321), (13, 21, 79, 330),
   (17, 33, 78, 315), (35, 37, 76, 317), (39, 41, 75, 318), (43, 45, 74, 319), (47, 49, 72, 321),
   (51, 53, 71, 322), (55, 56, 70, 323), (58, 59, 68, 325), (60, 62, 67, 326), (63, 64, 66, 327)]

/-- List of `(radius, center)` pairs covering all `224` radii `0..223`. -/
private def burnEntries : List (ℕ × RoseVert) :=
  [(223, .hub)] ++
  ((List.finRange 27).flatMap fun p ↦
    let (rA, rC, rB) := s3Triples.getD p.val (0, 0, 0)
    let cA : RoseVert := .s3 p (.cyc ⟨(223 + rA) % 1351, Nat.mod_lt _ (by decide)⟩)
    let cC : RoseVert := .s3 p (.cyc ⟨(1127 - rC) % 1351, Nat.mod_lt _ (by decide)⟩)
    let cB : RoseVert :=
      if 55 ≤ rB then .s3 p (.cyc ⟨675, by decide⟩)
      else .s3 p (.tail 1 ⟨(54 - rB) % 55, Nat.mod_lt _ (by decide)⟩)
    [(rA, cA), (rC, cC), (rB, cB)]) ++
  ((List.finRange 55).map fun i ↦
    (114 + i.val, RoseVert.s1 ⟨i.val, by omega⟩ (.cyc ⟨337, by decide⟩))) ++
  ((List.finRange 21).flatMap fun i ↦
    let (rA, rB) := s1Pairs.getD i.val (0, 0)
    let p : Fin 91 := ⟨55 + i.val, by omega⟩
    let cA : RoseVert := .s1 p (.cyc ⟨(223 + rA) % 675, Nat.mod_lt _ (by decide)⟩)
    let cB : RoseVert := .s1 p (.cyc ⟨(451 - rB) % 675, Nat.mod_lt _ (by decide)⟩)
    [(rA, cA), (rB, cB)]) ++
  ((List.finRange 15).flatMap fun i ↦
    let (rA, rB, rC, pC) := s1Triples.getD i.val (0, 0, 0, 338)
    let p : Fin 91 := ⟨76 + i.val, by omega⟩
    let cA : RoseVert := .s1 p (.cyc ⟨(223 + rA) % 675, Nat.mod_lt _ (by decide)⟩)
    let cB : RoseVert := .s1 p (.cyc ⟨(451 - rB) % 675, Nat.mod_lt _ (by decide)⟩)
    let cC : RoseVert := .s1 p (.cyc ⟨(pC - 1) % 675, Nat.mod_lt _ (by decide)⟩)
    [(rA, cA), (rB, cB), (rC, cC)])

/-- Burning sequence of length `224` on `roseGraph`: round `t` (having remaining radius `223 - t`)
activates the unique entry of `burnEntries` with radius `223 - t`. -/
private def roseBurningSeq (t : Fin 224) : RoseVert :=
  match burnEntries.find? (fun e ↦ e.1 == 223 - t.val) with
  | some (_, v) => v
  | none => .hub

private lemma burnEntries_radii_nodup : (burnEntries.map Prod.fst).Nodup := by
  have hmap : burnEntries.map Prod.fst =
      [223] ++
      (s3Triples.flatMap fun t ↦ [t.1, t.2.1, t.2.2]) ++
      ((List.finRange 55).map fun i ↦ 114 + i.val) ++
      (s1Pairs.flatMap fun p ↦ [p.1, p.2]) ++
      (s1Triples.flatMap fun t ↦ [t.1, t.2.1, t.2.2.1]) := by
    have h1 : ((List.finRange 27).flatMap fun p ↦
        let (rA, rC, rB) := s3Triples.getD p.val (0, 0, 0)
        [(rA, RoseVert.s3 p (.cyc ⟨(223 + rA) % 1351, Nat.mod_lt _ (by decide)⟩)),
         (rC, RoseVert.s3 p (.cyc ⟨(1127 - rC) % 1351, Nat.mod_lt _ (by decide)⟩)),
         (rB, if 55 ≤ rB then .s3 p (.cyc ⟨675, by decide⟩)
              else .s3 p (.tail 1 ⟨(54 - rB) % 55, Nat.mod_lt _ (by decide)⟩))]).map Prod.fst =
        s3Triples.flatMap fun t ↦ [t.1, t.2.1, t.2.2] := by
      simp only [List.map_flatMap, List.map_cons, List.map_nil]
      decide
    have h2 : ((List.finRange 55).map fun i ↦
        (114 + i.val, RoseVert.s1 ⟨i.val, by omega⟩ (.cyc ⟨337, by decide⟩))).map Prod.fst =
        (List.finRange 55).map fun i ↦ 114 + i.val := by
      simp [Function.comp_def]
    have h3 : ((List.finRange 21).flatMap fun i ↦
        let (rA, rB) := s1Pairs.getD i.val (0, 0)
        let p : Fin 91 := ⟨55 + i.val, by omega⟩
        let cA : RoseVert := .s1 p (.cyc ⟨(223 + rA) % 675, Nat.mod_lt _ (by decide)⟩)
        let cB : RoseVert := .s1 p (.cyc ⟨(451 - rB) % 675, Nat.mod_lt _ (by decide)⟩)
        [(rA, cA), (rB, cB)]).map Prod.fst =
        s1Pairs.flatMap fun p ↦ [p.1, p.2] := by
      simp only [List.map_flatMap, List.map_cons, List.map_nil]
      decide
    have h4 : ((List.finRange 15).flatMap fun i ↦
        let (rA, rB, rC, pC) := s1Triples.getD i.val (0, 0, 0, 338)
        let p : Fin 91 := ⟨76 + i.val, by omega⟩
        let cA : RoseVert := .s1 p (.cyc ⟨(223 + rA) % 675, Nat.mod_lt _ (by decide)⟩)
        let cB : RoseVert := .s1 p (.cyc ⟨(451 - rB) % 675, Nat.mod_lt _ (by decide)⟩)
        let cC : RoseVert := .s1 p (.cyc ⟨(pC - 1) % 675, Nat.mod_lt _ (by decide)⟩)
        [(rA, cA), (rB, cB), (rC, cC)]).map Prod.fst =
        s1Triples.flatMap fun t ↦ [t.1, t.2.1, t.2.2.1] := by
      simp only [List.map_flatMap, List.map_cons, List.map_nil]
      decide
    simp only [burnEntries, List.map_append, List.map_cons, List.map_nil]
    rw [h1, h2, h3, h4]
  rw [hmap]
  set L1 : List ℕ := s3Triples.flatMap fun t ↦ [t.1, t.2.1, t.2.2]
  set L2 : List ℕ := (List.finRange 55).map fun i ↦ 114 + i.val
  set L3 : List ℕ := s1Pairs.flatMap fun p ↦ [p.1, p.2]
  set L4 : List ℕ := s1Triples.flatMap fun t ↦ [t.1, t.2.1, t.2.2.1]
  have hn1 : L1.Nodup := by decide
  have hn2 : L2.Nodup :=
    (List.nodup_finRange 55).map fun a b h ↦ Fin.ext (by omega)
  have hn3 : L3.Nodup := by decide
  have hn4 : L4.Nodup := by decide
  have h01 : ∀ x ∈ L1, x ≠ 223 := by decide
  have h02 : ∀ x ∈ L2, x ≠ 223 := by
    intro x hx
    simp only [L2, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    omega
  have h03 : ∀ x ∈ L3, x ≠ 223 := by decide
  have h04 : ∀ x ∈ L4, x ≠ 223 := by decide
  have h12 : ∀ x ∈ L1, x ∉ L2 := by
    intro x hx hx2
    simp only [L2, List.mem_map] at hx2
    obtain ⟨i, -, rfl⟩ := hx2
    have hbd : ∀ y ∈ L1, y < 114 ∨ 169 ≤ y := by decide
    have := hbd _ hx
    omega
  have h13 : ∀ x ∈ L1, x ∉ L3 := by decide
  have h14 : ∀ x ∈ L1, x ∉ L4 := by decide
  have h23 : ∀ x ∈ L2, x ∉ L3 := by
    intro x hx2 hx3
    simp only [L2, List.mem_map] at hx2
    obtain ⟨i, -, rfl⟩ := hx2
    have hbd : ∀ y ∈ L3, y < 114 := by decide
    have := hbd _ hx3
    omega
  have h24 : ∀ x ∈ L2, x ∉ L4 := by
    intro x hx2 hx4
    simp only [L2, List.mem_map] at hx2
    obtain ⟨i, -, rfl⟩ := hx2
    have hbd : ∀ y ∈ L4, y < 114 := by decide
    have := hbd _ hx4
    omega
  have h34 : ∀ x ∈ L3, x ∉ L4 := by decide
  simp only [List.append_assoc, List.nodup_append, List.mem_append, List.mem_singleton]
  refine ⟨by simp, ⟨hn1, ⟨hn2, ⟨hn3, hn4, fun a ha b hb h ↦ h34 a ha (h ▸ hb)⟩,
    fun a ha b hb h ↦ ?_⟩, fun a ha b hb h ↦ ?_⟩, fun a ha b hb h ↦ ?_⟩
  · subst h
    rcases hb with hb3 | hb4
    · exact h23 a ha hb3
    · exact h24 a ha hb4
  · subst h
    rcases hb with hb2 | hb3 | hb4
    · exact h12 a ha hb2
    · exact h13 a ha hb3
    · exact h14 a ha hb4
  · subst ha; subst h
    rcases hb with hb1 | hb2 | hb3 | hb4
    · exact h01 223 hb1 rfl
    · exact h02 223 hb2 rfl
    · exact h03 223 hb3 rfl
    · exact h04 223 hb4 rfl

private lemma burnEntries_radii_lt : ∀ e ∈ burnEntries, e.1 < 224 := by
  intro e he
  simp only [burnEntries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map] at he
  rcases he with (((rfl | ⟨p, -, hmem⟩) | ⟨i, -, rfl⟩) | ⟨i, -, hmem⟩) | ⟨i, -, hmem⟩
  · decide
  · have hbd : ∀ p : Fin 27,
        let t := s3Triples.getD p.val (0, 0, 0)
        t.1 < 224 ∧ t.2.1 < 224 ∧ t.2.2 < 224 := by decide
    have hp := hbd p
    rcases hmem with rfl | rfl | rfl <;> [exact hp.1; exact hp.2.1; exact hp.2.2]
  · omega
  · have hbd : ∀ i : Fin 21,
        let t := s1Pairs.getD i.val (0, 0)
        t.1 < 224 ∧ t.2 < 224 := by decide
    have hi := hbd i
    rcases hmem with rfl | rfl <;> [exact hi.1; exact hi.2]
  · have hbd : ∀ i : Fin 15,
        let t := s1Triples.getD i.val (0, 0, 0, 338)
        t.1 < 224 ∧ t.2.1 < 224 ∧ t.2.2.1 < 224 := by decide
    have hi := hbd i
    rcases hmem with rfl | rfl | rfl <;> [exact hi.1; exact hi.2.1; exact hi.2.2]

private lemma roseBurningSeq_of_mem {r : ℕ} {v : RoseVert} (hmem : (r, v) ∈ burnEntries) :
    ∃ t : Fin 224, roseBurningSeq t = v ∧ 223 - t.val = r := by
  have hr_lt : r < 224 := burnEntries_radii_lt (r, v) hmem
  let t : Fin 224 := ⟨223 - r, by omega⟩
  refine ⟨t, ?_, by simp only [t]; omega⟩
  have ht_eq : 223 - t.val = r := by simp only [t]; omega
  unfold roseBurningSeq
  rw [ht_eq]
  cases hf : burnEntries.find? (fun e ↦ e.1 == r) with
  | none =>
    have hnone := List.find?_eq_none.mp hf (r, v) hmem
    simp at hnone
  | some e =>
    have hfe : e ∈ burnEntries ∧ e.1 = r := by
      have h1 := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf
      simp only [beq_iff_eq] at h2
      exact ⟨h1, h2⟩
    -- Uniqueness of `(r, ·)` in `burnEntries` from `burnEntries_radii_nodup`:
    have heq_pair : e = (r, v) := by
      obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hfe.1
      obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hmem
      have hmap_len : (burnEntries.map Prod.fst).length = burnEntries.length := by simp
      have hEq1 : (burnEntries.map Prod.fst)[i₁]'(by omega) =
          (burnEntries.map Prod.fst)[i₂]'(by omega) := by
        simp only [List.getElem_map, hget₁, hget₂, hfe.2]
      have hinj := (List.nodup_iff_injective_getElem.mp burnEntries_radii_nodup)
        (a₁ := ⟨i₁, by omega⟩) (a₂ := ⟨i₂, by omega⟩) hEq1
      have hi_eq : i₁ = i₂ := congrArg Fin.val hinj
      subst hi_eq
      exact hget₁.symm.trans hget₂
    rw [heq_pair]

private lemma s3Triples_valid : ∀ p : Fin 27,
    let t := s3Triples.getD p.val (0, 0, 0)
    85 ≤ t.1 ∧ t.1 ≤ 222 ∧ 85 ≤ t.2.1 ∧ t.2.1 ≤ 222 ∧ 28 ≤ t.2.2 ∧ t.2.2 ≤ 113 ∧
    (if 55 ≤ t.2.2 then 676 - t.2.2 ≤ 224 + 2 * t.1 + 1 ∧ 1128 - 2 * t.2.1 - 1 ≤ 676 + t.2.2
     else 676 - (2 * t.2.2 - 55) ≤ 224 + 2 * t.1 + 1 ∧
       1128 - 2 * t.2.1 - 1 ≤ 676 + (2 * t.2.2 - 55)) := by
  decide

private lemma s1Pairs_valid : ∀ i : Fin 21,
    let t := s1Pairs.getD i.val (0, 0)
    85 ≤ t.1 ∧ t.1 ≤ 113 ∧ t.2 ≤ 113 ∧ 114 ≤ t.1 + t.2 := by
  decide

private lemma s1Triples_valid : ∀ i : Fin 15,
    let t := s1Triples.getD i.val (0, 0, 0, 338)
    t.1 ≤ 84 ∧ t.2.1 ≤ 84 ∧ 55 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 84 ∧
    393 - t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 ≤ 283 + t.2.2.1 ∧
    t.2.2.2 - t.2.2.1 ≤ 224 + 2 * t.1 + 1 ∧ 452 - 2 * t.2.1 - 1 ≤ t.2.2.2 + t.2.2.1 := by
  decide

/-- `roseGraph` can be burned in at most `224` rounds (`roseGraph.burningNumber ≤ 224`). -/
theorem burningNumber_roseGraph_le : roseGraph.burningNumber ≤ 224 := by
  have : Nonempty RoseVert := ⟨.hub⟩
  rw [SimpleGraph.burningNumber_le_iff]
  refine ⟨roseBurningSeq, ?_⟩
  rw [SimpleGraph.Connected.isBurningSeq_iff rose_connected]
  intro u
  -- Helper: check hub (r = 223) first.
  have hhub_entry : (223, RoseVert.hub) ∈ burnEntries := by simp [burnEntries]
  obtain ⟨t_hub, ht_hub_v, ht_hub_r⟩ := roseBurningSeq_of_mem hhub_entry
  by_cases hnear : roseDistHub u ≤ 223
  · refine ⟨t_hub, ?_⟩
    rw [ht_hub_v, ht_hub_r, rose_dist_eq, roseDist_hub_left]
    omega
  cases u with
  | hub => rw [roseDistHub_hub] at hnear; omega
  | s3 p v =>
    set triple := s3Triples.getD p.val (0, 0, 0)
    set rA := triple.1
    set rC := triple.2.1
    set rB := triple.2.2
    obtain ⟨hA_lo, hA_hi, hC_lo, hC_hi, hB_lo, hB_hi, hB_cov⟩ := s3Triples_valid p
    change (if 55 ≤ rB then 676 - rB ≤ 224 + 2 * rA + 1 ∧ 1128 - 2 * rC - 1 ≤ 676 + rB
      else 676 - (2 * rB - 55) ≤ 224 + 2 * rA + 1 ∧
        1128 - 2 * rC - 1 ≤ 676 + (2 * rB - 55)) at hB_cov
    change 85 ≤ rA at hA_lo; change rA ≤ 222 at hA_hi
    change 85 ≤ rC at hC_lo; change rC ≤ 222 at hC_hi
    change 28 ≤ rB at hB_lo; change rB ≤ 113 at hB_hi
    let cA : RoseVert := .s3 p (.cyc ⟨(223 + rA) % 1351, Nat.mod_lt _ (by decide)⟩)
    let cC : RoseVert := .s3 p (.cyc ⟨(1127 - rC) % 1351, Nat.mod_lt _ (by decide)⟩)
    let cB : RoseVert :=
      if 55 ≤ rB then .s3 p (.cyc ⟨675, by decide⟩)
      else .s3 p (.tail 1 ⟨(54 - rB) % 55, Nat.mod_lt _ (by decide)⟩)
    have hmem_triple : (rA, cA) ∈ burnEntries ∧ (rC, cC) ∈ burnEntries ∧
      (rB, cB) ∈ burnEntries := by
      have hp_mem : p ∈ List.finRange 27 := List.mem_finRange p
      have hsub : ∀ x ∈ [(rA, cA), (rC, cC), (rB, cB)], x ∈ burnEntries := by
        intro x hx
        simp only [burnEntries, List.mem_append, List.mem_flatMap]
        left; left; left; right
        exact ⟨p, hp_mem, hx⟩
      exact ⟨hsub _ (by simp), hsub _ (by simp), hsub _ (by simp)⟩
    obtain ⟨tA, htA_v, htA_r⟩ := roseBurningSeq_of_mem hmem_triple.1
    obtain ⟨tC, htC_v, htC_r⟩ := roseBurningSeq_of_mem hmem_triple.2.1
    obtain ⟨tB, htB_v, htB_r⟩ := roseBurningSeq_of_mem hmem_triple.2.2
    have hmA : (223 + rA) % 1351 = 223 + rA := Nat.mod_eq_of_lt (by omega)
    have hmC : (1127 - rC) % 1351 = 1127 - rC := Nat.mod_eq_of_lt (by omega)
    cases v with
    | cyc k =>
      have hk := k.isLt
      simp only [roseDistHub_s3_cyc, cycArcDist_zero_left] at hnear
      have hk_range : 223 ≤ k.val ∧ k.val ≤ 1127 := by omega
      by_cases h1 : k.val + 1 ≤ 224 + 2 * rA
      · refine ⟨tA, ?_⟩
        rw [htA_v, htA_r, rose_dist_eq]
        simp only [cA, roseDist_s3_s3, ↓reduceIte, s3DistLocal_cyc_cyc, hmA, cycArcDist_eq_ite]
        split_ifs <;> omega
      · by_cases h2 : 1128 - 2 * rC ≤ k.val + 1
        · refine ⟨tC, ?_⟩
          rw [htC_v, htC_r, rose_dist_eq]
          simp only [cC, roseDist_s3_s3, ↓reduceIte, s3DistLocal_cyc_cyc, hmC, cycArcDist_eq_ite]
          split_ifs <;> omega
        · refine ⟨tB, ?_⟩
          rw [htB_v, htB_r, rose_dist_eq]
          by_cases h55 : 55 ≤ rB
          · simp only [h55, ↓reduceIte] at hB_cov
            simp only [cB, h55, ↓reduceIte, roseDist_s3_s3, s3DistLocal_cyc_cyc, cycArcDist_eq_ite]
            split_ifs <;> omega
          · simp only [h55, ↓reduceIte] at hB_cov
            have hmB : (54 - rB) % 55 = 54 - rB := Nat.mod_eq_of_lt (by omega)
            simp only [cB, h55, ↓reduceIte, roseDist_s3_s3, s3DistLocal_tail_cyc, hmB,
              s3Attach_one, cycArcDist_eq_ite]
            split_ifs <;> omega
    | tail a d =>
      have hd := d.isLt
      fin_cases a
      · -- `c2`-tail (`338`): burned by `cA`!
        refine ⟨tA, ?_⟩
        rw [htA_v, htA_r, rose_dist_eq]
        simp [cA, roseDist_s3_s3, s3DistLocal_cyc_tail, hmA, s3Attach_zero, cycArcDist_eq_ite]
        split_ifs <;> omega
      · -- `c1`-tail (`676`): burned by `cB`!
        refine ⟨tB, ?_⟩
        rw [htB_v, htB_r, rose_dist_eq]
        by_cases h55 : 55 ≤ rB
        · simp [cB, h55, roseDist_s3_s3, s3DistLocal_cyc_tail, s3Attach_one, cycArcDist_self]
          omega
        · have hmB : (54 - rB) % 55 = 54 - rB := Nat.mod_eq_of_lt (by omega)
          simp [cB, h55, roseDist_s3_s3, s3DistLocal_tail_tail, hmB]
          split_ifs <;> omega
      · -- `c3`-tail (`1014`): burned by `cC`!
        refine ⟨tC, ?_⟩
        rw [htC_v, htC_r, rose_dist_eq]
        simp [cC, roseDist_s3_s3, s3DistLocal_cyc_tail, hmC, s3Attach_two, cycArcDist_eq_ite]
        split_ifs <;> omega
  | s1 p v =>
    have hp := p.isLt
    by_cases hp1 : p.val < 55
    · -- Single-source `S1` petal (`r = 114 + p.val ≥ 114` at `mid1 = 338`).
      let idx : Fin 55 := ⟨p.val, hp1⟩
      have hmem : (114 + idx.val, RoseVert.s1 p (.cyc ⟨337, by decide⟩)) ∈ burnEntries := by
        simp only [burnEntries, List.mem_append, List.mem_map]
        left; left; right
        refine ⟨idx, List.mem_finRange idx, ?_⟩
        simp [idx]
      obtain ⟨t, ht_v, ht_r⟩ := roseBurningSeq_of_mem hmem
      refine ⟨t, ?_⟩
      rw [ht_v, ht_r, rose_dist_eq]
      cases v with
      | cyc k =>
        have hk := k.isLt
        simp only [roseDistHub_s1_cyc, cycArcDist_zero_left] at hnear
        simp only [roseDist_s1_s1, ↓reduceIte, s1DistLocal_cyc_cyc, cycArcDist_eq_ite, idx]
        split_ifs <;> omega
      | tail d =>
        have hd := d.isLt
        simp only [roseDist_s1_s1, ↓reduceIte, s1DistLocal_cyc_tail, cycArcDist_self, idx]
        omega
    · by_cases hp2 : p.val < 76
      · -- Two-source `S1` petal (`i = p.val - 55 : Fin 21`).
        let idx : Fin 21 := ⟨p.val - 55, by omega⟩
        set pr := s1Pairs.getD idx.val (0, 0)
        set rA := pr.1
        set rB := pr.2
        obtain ⟨hA_lo, hA_hi, hB_hi, hsum⟩ := s1Pairs_valid idx
        change 85 ≤ rA at hA_lo; change rA ≤ 113 at hA_hi
        change rB ≤ 113 at hB_hi; change 114 ≤ rA + rB at hsum
        let cA : RoseVert := .s1 p (.cyc ⟨(223 + rA) % 675, Nat.mod_lt _ (by decide)⟩)
        let cB : RoseVert := .s1 p (.cyc ⟨(451 - rB) % 675, Nat.mod_lt _ (by decide)⟩)
        have hmem_pair : (rA, cA) ∈ burnEntries ∧ (rB, cB) ∈ burnEntries := by
          have hpeq : (⟨55 + idx.val, by omega⟩ : Fin 91) = p := Fin.ext (by simp [idx]; omega)
          have hsub : ∀ x ∈ [(rA, cA), (rB, cB)], x ∈ burnEntries := by
            intro x hx
            simp only [burnEntries, List.mem_append, List.mem_flatMap]
            left; right
            refine ⟨idx, List.mem_finRange idx, ?_⟩
            simpa [hpeq, cA, cB, rA, rB, pr] using hx
          exact ⟨hsub _ (by simp), hsub _ (by simp)⟩
        obtain ⟨tA, htA_v, htA_r⟩ := roseBurningSeq_of_mem hmem_pair.1
        obtain ⟨tB, htB_v, htB_r⟩ := roseBurningSeq_of_mem hmem_pair.2
        have hmA : (223 + rA) % 675 = 223 + rA := Nat.mod_eq_of_lt (by omega)
        have hmB : (451 - rB) % 675 = 451 - rB := Nat.mod_eq_of_lt (by omega)
        cases v with
        | cyc k =>
          have hk := k.isLt
          simp only [roseDistHub_s1_cyc, cycArcDist_zero_left] at hnear
          have hk_range : 223 ≤ k.val ∧ k.val ≤ 451 := by omega
          by_cases h1 : k.val + 1 ≤ 224 + 2 * rA
          · refine ⟨tA, ?_⟩
            rw [htA_v, htA_r, rose_dist_eq]
            simp only [cA, roseDist_s1_s1, ↓reduceIte, s1DistLocal_cyc_cyc, hmA, cycArcDist_eq_ite]
            split_ifs <;> omega
          · refine ⟨tB, ?_⟩
            rw [htB_v, htB_r, rose_dist_eq]
            simp only [cB, roseDist_s1_s1, ↓reduceIte, s1DistLocal_cyc_cyc, hmB, cycArcDist_eq_ite]
            split_ifs <;> omega
        | tail d =>
          have hd := d.isLt
          refine ⟨tA, ?_⟩
          rw [htA_v, htA_r, rose_dist_eq]
          simp only [cA, roseDist_s1_s1, ↓reduceIte, s1DistLocal_cyc_tail, hmA, cycArcDist_eq_ite]
          split_ifs <;> omega
      · -- Three-source `S1` petal (`i = p.val - 76 : Fin 15`).
        let idx : Fin 15 := ⟨p.val - 76, by omega⟩
        set tr := s1Triples.getD idx.val (0, 0, 0, 338)
        set rA := tr.1
        set rB := tr.2.1
        set rC := tr.2.2.1
        set pC := tr.2.2.2
        obtain ⟨hA_hi, hB_hi, hC_lo, hC_hi, hpC_lo, hpC_hi, hgapL, hgapR⟩ := s1Triples_valid idx
        change rA ≤ 84 at hA_hi; change rB ≤ 84 at hB_hi
        change 55 ≤ rC at hC_lo; change rC ≤ 84 at hC_hi
        change 393 - rC ≤ pC at hpC_lo; change pC ≤ 283 + rC at hpC_hi
        change pC - rC ≤ 224 + 2 * rA + 1 at hgapL; change 452 - 2 * rB - 1 ≤ pC + rC at hgapR
        let cA : RoseVert := .s1 p (.cyc ⟨(223 + rA) % 675, Nat.mod_lt _ (by decide)⟩)
        let cB : RoseVert := .s1 p (.cyc ⟨(451 - rB) % 675, Nat.mod_lt _ (by decide)⟩)
        let cC : RoseVert := .s1 p (.cyc ⟨(pC - 1) % 675, Nat.mod_lt _ (by decide)⟩)
        have hmem_tr : (rA, cA) ∈ burnEntries ∧ (rB, cB) ∈ burnEntries ∧
          (rC, cC) ∈ burnEntries := by
          have hpeq : (⟨76 + idx.val, by omega⟩ : Fin 91) = p := Fin.ext (by simp [idx]; omega)
          have hsub : ∀ x ∈ [(rA, cA), (rB, cB), (rC, cC)], x ∈ burnEntries := by
            intro x hx
            simp only [burnEntries, List.mem_append, List.mem_flatMap]
            right
            refine ⟨idx, List.mem_finRange idx, ?_⟩
            simpa [hpeq, cA, cB, cC, rA, rB, rC, pC, tr] using hx
          exact ⟨hsub _ (by simp), hsub _ (by simp), hsub _ (by simp)⟩
        obtain ⟨tA, htA_v, htA_r⟩ := roseBurningSeq_of_mem hmem_tr.1
        obtain ⟨tB, htB_v, htB_r⟩ := roseBurningSeq_of_mem hmem_tr.2.1
        obtain ⟨tC, htC_v, htC_r⟩ := roseBurningSeq_of_mem hmem_tr.2.2
        have hmA : (223 + rA) % 675 = 223 + rA := Nat.mod_eq_of_lt (by omega)
        have hmB : (451 - rB) % 675 = 451 - rB := Nat.mod_eq_of_lt (by omega)
        have hmC : (pC - 1) % 675 = pC - 1 := Nat.mod_eq_of_lt (by omega)
        cases v with
        | cyc k =>
          have hk := k.isLt
          simp only [roseDistHub_s1_cyc, cycArcDist_zero_left] at hnear
          have hk_range : 223 ≤ k.val ∧ k.val ≤ 451 := by omega
          by_cases h1 : k.val + 1 ≤ 224 + 2 * rA
          · refine ⟨tA, ?_⟩
            rw [htA_v, htA_r, rose_dist_eq]
            simp only [cA, roseDist_s1_s1, ↓reduceIte, s1DistLocal_cyc_cyc, hmA, cycArcDist_eq_ite]
            split_ifs <;> omega
          · by_cases h2 : 452 - 2 * rB ≤ k.val + 1
            · refine ⟨tB, ?_⟩
              rw [htB_v, htB_r, rose_dist_eq]
              simp only [cB, roseDist_s1_s1, ↓reduceIte, s1DistLocal_cyc_cyc, hmB,
                cycArcDist_eq_ite]
              split_ifs <;> omega
            · refine ⟨tC, ?_⟩
              rw [htC_v, htC_r, rose_dist_eq]
              simp only [cC, roseDist_s1_s1, ↓reduceIte, s1DistLocal_cyc_cyc, hmC,
                cycArcDist_eq_ite]
              split_ifs <;> omega
        | tail d =>
          have hd := d.isLt
          refine ⟨tC, ?_⟩
          rw [htC_v, htC_r, rose_dist_eq]
          simp only [cC, roseDist_s1_s1, ↓reduceIte, s1DistLocal_cyc_tail, hmC, cycArcDist_eq_ite]
          split_ifs <;> omega

/-! ### Universal loop invariant: Algorithm 1 returns `BAD-GUESS` for every root and oracle -/

private def isTip : RoseVert → Bool
  | .s3 _ (.tail _ d) => d.val == 54
  | .s1 _ (.tail d) => d.val == 54
  | _ => false

private lemma roseDistHub_of_isTip {u : RoseVert} (hu : isTip u = true) :
    393 ≤ roseDistHub u := by
  cases u with
  | hub => simp [isTip] at hu
  | s3 p v =>
    cases v with
    | cyc _ => simp [isTip] at hu
    | tail a d =>
      simp only [isTip, beq_iff_eq] at hu
      fin_cases a <;>
        simp [roseDistHub_s3_tail, s3Attach_zero, s3Attach_one, s3Attach_two,
          cycArcDist_zero_left, hu]
  | s1 p v =>
    cases v with
    | cyc _ => simp [isTip] at hu
    | tail d =>
      simp only [isTip, beq_iff_eq] at hu
      simp [roseDistHub_s1_tail, hu]

private lemma roseDist_tips_ge {u v : RoseVert} (hu : isTip u = true) (hv : isTip v = true)
    (hne : u ≠ v) : 448 ≤ roseDist u v := by
  have hdu := roseDistHub_of_isTip hu
  have hdv := roseDistHub_of_isTip hv
  cases u with
  | hub => simp [isTip] at hu
  | s3 p₁ v₁ =>
    cases v₁ with
    | cyc _ => simp [isTip] at hu
    | tail a₁ d₁ =>
      simp only [isTip, beq_iff_eq] at hu
      cases v with
      | hub => simp [isTip] at hv
      | s1 _ _ => rw [roseDist_s3_s1]; omega
      | s3 p₂ v₂ =>
        cases v₂ with
        | cyc _ => simp [isTip] at hv
        | tail a₂ d₂ =>
          simp only [isTip, beq_iff_eq] at hv
          rw [roseDist_s3_s3]
          split_ifs with hp
          · subst hp
            have ha : a₁ ≠ a₂ := fun h ↦ hne (by
              subst h; congr 2; exact Fin.ext (hu.trans hv.symm))
            simp only [s3DistLocal_tail_tail, ha, ↓reduceIte, hu, hv]
            fin_cases a₁ <;> fin_cases a₂ <;>
              simp_all [s3Attach_zero, s3Attach_one, s3Attach_two, cycArcDist_eq_ite]
          · omega
  | s1 p₁ v₁ =>
    cases v₁ with
    | cyc _ => simp [isTip] at hu
    | tail d₁ =>
      simp only [isTip, beq_iff_eq] at hu
      cases v with
      | hub => simp [isTip] at hv
      | s3 _ _ => rw [roseDist_s1_s3]; omega
      | s1 p₂ v₂ =>
        cases v₂ with
        | cyc _ => simp [isTip] at hv
        | tail d₂ =>
          simp only [isTip, beq_iff_eq] at hv
          have hp : p₁ ≠ p₂ := fun h ↦ hne (by
            subst h; congr 2; exact Fin.ext (hu.trans hv.symm))
          simp only [roseDist_s1_s1, hp, ↓reduceIte]; omega

/-- No cut-vertex of `roseGraph` lies at distance `[56, 392]` from any tip `f`
(`isTip f = true`). -/
private lemma no_cutVertex_in_window_of_tip {f v : RoseVert} (hf : isTip f = true)
    (hv : roseGraph.IsCutVertex v) (hlo : 224 ≤ 4 * roseGraph.dist f v)
    (hhi : 4 * roseGraph.dist f v ≤ 7 * 224) : False := by
  rw [rose_dist_eq] at hlo hhi
  have hcand := rose_cutVertex_mem_candidates hv
  have hfd := roseDistHub_of_isTip hf
  cases f with
  | hub => simp [isTip] at hf
  | s3 pf vf =>
    cases vf with
    | cyc _ => simp [isTip] at hf
    | tail af df =>
      simp only [isTip, beq_iff_eq] at hf
      rcases hcand with rfl | ⟨pv, av, dv, rfl⟩ | ⟨pv, dv, rfl⟩ | ⟨pv, av, rfl⟩ | ⟨pv, rfl⟩
      · rw [roseDist_hub_right] at hhi; omega
      · rw [roseDist_s3_s3] at hlo hhi
        split_ifs at hlo hhi with hp
        · rw [s3DistLocal_tail_tail] at hlo hhi
          by_cases ha : af = av
          · simp only [ha, ↓reduceIte] at hlo hhi
            have := dv.isLt; split_ifs at hlo hhi <;> omega
          · simp only [ha, ↓reduceIte] at hlo hhi
            fin_cases af <;> fin_cases av <;>
              first
              | exact absurd rfl ha
              | (simp [s3Attach_zero, s3Attach_one, s3Attach_two, cycArcDist_eq_ite, hf] at hhi
                 omega)
        · omega
      · rw [roseDist_s3_s1] at hlo hhi; omega
      · rw [roseDist_s3_s3] at hlo hhi
        split_ifs at hlo hhi with hp
        · rw [s3DistLocal_tail_cyc] at hlo hhi
          fin_cases af <;> fin_cases av <;>
            simp [s3Attach_zero, s3Attach_one, s3Attach_two, cycArcDist_eq_ite, hf] at hlo hhi
        · omega
      · rw [roseDist_s3_s1] at hlo hhi; omega
  | s1 pf vf =>
    cases vf with
    | cyc _ => simp [isTip] at hf
    | tail df =>
      simp only [isTip, beq_iff_eq] at hf
      rcases hcand with rfl | ⟨pv, av, dv, rfl⟩ | ⟨pv, dv, rfl⟩ | ⟨pv, av, rfl⟩ | ⟨pv, rfl⟩
      · rw [roseDist_hub_right] at hhi; omega
      · rw [roseDist_s1_s3] at hlo hhi; omega
      · rw [roseDist_s1_s1] at hlo hhi
        split_ifs at hlo hhi with hp
        · rw [s1DistLocal_tail_tail] at hlo hhi
          have := dv.isLt; split_ifs at hlo hhi <;> omega
        · omega
      · rw [roseDist_s1_s3] at hlo hhi; omega
      · rw [roseDist_s1_s1] at hlo hhi
        split_ifs at hlo hhi with hp
        · simp only [s1DistLocal_tail_cyc, cycArcDist_self, hf] at hlo hhi; omega
        · omega

/-- On any `S3` petal, marking `c1-tip` with radius `446` marks every vertex `u` of that petal with
`393 ≤ roseDistHub u` except `c2-tip` and `c3-tip`. -/
private lemma s3_c1tip_covers_high_non_tips (p : Fin 27) (v : S3Local)
    (hhigh : 393 ≤ roseDistHub (.s3 p v)) (hnot : isTip (.s3 p v) = false) :
    roseDist (.s3 p (.tail 1 ⟨54, by decide⟩)) (.s3 p v) ≤ 446 := by
  simp only [roseDist_s3_s3, ↓reduceIte]
  cases v with
  | cyc k =>
    have hk := k.isLt
    simp only [roseDistHub_s3_cyc, cycArcDist_zero_left] at hhigh
    simp only [s3DistLocal_tail_cyc, s3Attach_one, cycArcDist_eq_ite]
    split_ifs <;> omega
  | tail a d =>
    have hd := d.isLt
    simp only [isTip, beq_eq_false_iff_ne] at hnot
    fin_cases a
    · simp [roseDistHub_s3_tail, s3Attach_zero, cycArcDist_zero_left] at hhigh; omega
    · simp [s3DistLocal_tail_tail]; split_ifs <;> omega
    · simp [roseDistHub_s3_tail, s3Attach_two, cycArcDist_zero_left] at hhigh; omega

/-- Every non-tip on an `S1` petal has `roseDistHub ≤ 392`. -/
private lemma s1_non_tip_hub_lt (p : Fin 91) (v : S1Local) (hnot : isTip (.s1 p v) = false) :
    roseDistHub (.s1 p v) ≤ 392 := by
  cases v with
  | cyc k =>
    have hk := k.isLt
    simp only [roseDistHub_s1_cyc, cycArcDist_zero_left]; omega
  | tail d =>
    have hd := d.isLt
    simp only [isTip, beq_eq_false_iff_ne] at hnot
    simp only [roseDistHub_s1_tail]; omega

/-- Every non-`c1-tip` vertex on an `S3` petal has `roseDistHub < 731 = roseDistHub c1-tip`. -/
private lemma s3_other_hub_lt_c1tip (p : Fin 27) (v : S3Local)
    (hne : v ≠ .tail 1 ⟨54, by decide⟩) : roseDistHub (.s3 p v) < 731 := by
  cases v with
  | cyc k =>
    have hk := k.isLt
    simp only [roseDistHub_s3_cyc, cycArcDist_zero_left]; omega
  | tail a d =>
    have hd := d.isLt
    fin_cases a
    · simp [roseDistHub_s3_tail, s3Attach_zero, cycArcDist_zero_left]; omega
    · have hd54 : d.val ≠ 54 := fun h ↦ hne (by congr 1; exact Fin.ext h)
      simp [roseDistHub_s3_tail, s3Attach_one, cycArcDist_zero_left]; omega
    · simp [roseDistHub_s3_tail, s3Attach_two, cycArcDist_zero_left]; omega

/-- **Refutation of Lemma 6 (`\label{lemma6}`, `main.tex:351-366`)**:
There exists a finite connected cactus graph `G` (`roseGraph`) with `G.burningNumber ≤ 224` and
at least one articulation point (`hub`), such that for **every** root articulation point `r` and
**every** valid Algorithm 1 oracle (`BurnGuessCactusOracle`, covering arbitrary farthest-vertex
tie-breaking and both separating and shortest-path `ARTICULATION-POINT` definitions), Algorithm 1
(`burnGuessCactus G 224 r oracle`) returns `none` (`BAD-GUESS`). -/
theorem not_lemma6_burnGuessCactus :
    ∃ (G : SimpleGraph RoseVert),
      G.Connected ∧ IsCactus G ∧ (∃ r, G.IsCutVertex r) ∧ G.burningNumber ≤ 224 ∧
      ∀ (r : RoseVert) (oracle : BurnGuessCactusOracle G 224 r),
        G.IsCutVertex r → burnGuessCactus G 224 r oracle = none := by
  classical
  refine ⟨roseGraph, rose_connected, rose_isCactus, ⟨.hub, isCutVertex_hub_roseGraph⟩,
    burningNumber_roseGraph_le, fun r oracle _ ↦ ?_⟩
  let P₀ : Option PetalId := petalOf r
  -- Construct `allTips` directly (`27 * 3 + 91 = 172` tips) without enumerating all `114,578`
  -- vertices of `RoseVert`, then set `T` to all tips on petals distinct from `P₀`.
  let allS3Tips : Finset RoseVert :=
    (Finset.univ : Finset (Fin 27 × Fin 3)).image fun x ↦ .s3 x.1 (.tail x.2 ⟨54, by decide⟩)
  let allS1Tips : Finset RoseVert :=
    (Finset.univ : Finset (Fin 91)).image fun p ↦ .s1 p (.tail ⟨54, by decide⟩)
  let allTips : Finset RoseVert := allS3Tips ∪ allS1Tips
  let T : Finset RoseVert := allTips.filter fun u ↦ petalOf u ≠ P₀
  have hmem_T : ∀ u ∈ T, isTip u = true ∧ petalOf u ≠ P₀ := by
    intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨?_, hu.2⟩
    rcases Finset.mem_union.mp hu.1 with h3 | h1
    · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h3; simp [isTip]
    · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1; simp [isTip]
  -- Count `T`: `27 * 3 + 91 = 172` tips total, at most `3` on `P₀`, so `169 ≤ T.card`!
  have hT_card : 169 ≤ T.card := by
    have hdisj : Disjoint allS3Tips allS1Tips := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [allS3Tips, allS1Tips, Finset.mem_image] at hu1 hu2
      obtain ⟨_, _, rfl⟩ := hu1
      obtain ⟨_, _, h⟩ := hu2
      cases h
    have hcard3 : allS3Tips.card = 81 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro x y h
        have h1 := RoseVert.s3.inj h
        have h2 := S3Local.tail.inj h1.2
        exact Prod.ext h1.1 h2.1
    have hcard1 : allS1Tips.card = 91 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro x y h; exact (RoseVert.s1.inj h).1
    have hall_card : allTips.card = 172 := by
      rw [Finset.card_union_of_disjoint hdisj, hcard3, hcard1]
    have hrem_card : (allTips.filter fun u ↦ petalOf u = P₀).card ≤ 3 := by
      cases hP : P₀ with
      | none =>
        have hemp : allTips.filter (fun u ↦ petalOf u = none) = ∅ := by
          ext u
          simp only [Finset.mem_filter, allTips, Finset.mem_union, allS3Tips, allS1Tips,
            Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
          rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp [petalOf]
        simp [hemp]
      | some pid =>
        cases pid with
        | inl p0 =>
          have hsub : allTips.filter (fun u ↦ petalOf u = some (.inl p0)) ⊆
              (Finset.univ : Finset (Fin 3)).image fun a ↦ .s3 p0 (.tail a ⟨54, by decide⟩) := by
            intro u hu
            simp only [Finset.mem_filter, allTips, Finset.mem_union, allS3Tips, allS1Tips,
              Finset.mem_image] at hu
            rcases hu with ⟨⟨⟨q, a⟩, -, rfl⟩ | ⟨q, -, rfl⟩, hpet⟩
            · simp only [petalOf, Option.some.injEq, Sum.inl.injEq] at hpet
              subst hpet
              exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
            · simp [petalOf] at hpet
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        | inr p0 =>
          have hsub : allTips.filter (fun u ↦ petalOf u = some (.inr p0)) ⊆
              {.s1 p0 (.tail ⟨54, by decide⟩)} := by
            intro u hu
            simp only [Finset.mem_filter, allTips, Finset.mem_union, allS3Tips, allS1Tips,
              Finset.mem_image] at hu
            rcases hu with ⟨⟨⟨q, a⟩, -, rfl⟩ | ⟨q, -, rfl⟩, hpet⟩
            · simp [petalOf] at hpet
            · simp only [petalOf, Option.some.injEq, Sum.inr.injEq] at hpet
              subst hpet
              simp
          exact (Finset.card_le_card hsub).trans (by simp)
    have hpart := Finset.card_filter_add_card_filter_not (s := allTips)
      (p := fun u ↦ petalOf u = P₀)
    change (allTips.filter fun u ↦ petalOf u = P₀).card + T.card = allTips.card at hpart
    omega
  -- Key invariant on `(M, b₂)` preserved by every step of `burnGuessCactusLoop`.
  let markedTips : Set RoseVert → Finset RoseVert := fun M ↦ T.filter fun u ↦ u ∈ M
  let Inv : Set RoseVert → ℕ → Prop := fun M b₂ ↦
    (markedTips M).card + b₂ ≤ 168 ∧
    ∀ (p : Fin 27), some (.inl p) ≠ P₀ →
      RoseVert.s3 p (.tail 1 ⟨54, by decide⟩) ∈ M →
      ∀ v : S3Local, 393 ≤ roseDistHub (.s3 p v) → isTip (.s3 p v) = false →
        RoseVert.s3 p v ∈ M
  -- Distance helper: for any `u` with `petalOf u ≠ P₀`, `roseDist r u = roseDistHub r + roseDistHub
  -- u`.
  have hdist_r_other : ∀ u, petalOf u ≠ P₀ → roseDist r u = roseDistHub r + roseDistHub u := by
    intro u hu
    dsimp only [P₀] at hu
    cases r with
    | hub => rw [roseDist_hub_left, roseDistHub_hub, zero_add]
    | s3 p₁ v₁ =>
      cases u with
      | hub => rw [roseDist_hub_right, roseDistHub_hub, add_zero]
      | s3 p₂ v₂ =>
        have hp : p₁ ≠ p₂ := fun h ↦ hu (by simp [petalOf, h])
        simp only [roseDist_s3_s3, hp, ↓reduceIte]
      | s1 p₂ v₂ => rw [roseDist_s3_s1]
    | s1 p₁ v₁ =>
      cases u with
      | hub => rw [roseDist_hub_right, roseDistHub_hub, add_zero]
      | s3 p₂ v₂ => rw [roseDist_s1_s3]
      | s1 p₂ v₂ =>
        have hp : p₁ ≠ p₂ := fun h ↦ hu (by simp [petalOf, h])
        simp only [roseDist_s1_s1, hp, ↓reduceIte]
  have hdist_other_any : ∀ u w, petalOf u ≠ petalOf w →
      roseDist u w = roseDistHub u + roseDistHub w := by
    intro u w hne
    cases u <;> cases w <;> simp [petalOf] at hne <;>
      simp [roseDist_hub_left, roseDist_hub_right, roseDistHub_hub,
        roseDist_s3_s3, roseDist_s1_s1, roseDist_s3_s1, roseDist_s1_s3, hne]
  -- Prove by induction on `fuel` that from any state satisfying `Inv M b₂`, the loop returns
  -- `none`!
  have hloop_none : ∀ (fuel : ℕ) (M : Set RoseVert) (b₁ b₂ : ℕ) (bs₁ bs₂ : List RoseVert),
      Inv M b₂ → burnGuessCactusLoop roseGraph 224 r oracle fuel M b₁ b₂ bs₁ bs₂ = none := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _; rfl
    | succ fuel ih =>
      intro M b₁ b₂ bs₁ bs₂ ⟨hcardM, hcovS3⟩
      -- Since `(T.filter (· ∈ M)).card ≤ 168 < 169 ≤ T.card`, some tip `u* ∈ T` is unmarked!
      have hex_tip : ∃ u ∈ T, u ∉ M := by
        by_contra hall
        push Not at hall
        have hEq : markedTips M = T := Finset.filter_true_of_mem hall
        rw [hEq] at hcardM
        omega
      obtain ⟨uStar, huStar_T, huStar_notM⟩ := hex_tip
      have hne : ∃ u, u ∉ M := ⟨uStar, huStar_notM⟩
      rw [burnGuessCactusLoop_succ]
      rw [dite_eq_left hne]
      dsimp only
      set f := oracle.pickFarthest M hne
      have hf_notM : f ∉ M := oracle.pickFarthest_notMem M hne
      have hf_max : ∀ u, u ∉ M → roseDist r u ≤ roseDist r f := fun u hu ↦ by
        have := oracle.pickFarthest_max M hne u hu
        rwa [rose_dist_eq, rose_dist_eq] at this
      have ⟨huStar_tip, huStar_pet⟩ := hmem_T uStar huStar_T
      have hf_ge : roseDistHub r + 393 ≤ roseDist r f := by
        have h1 := hf_max uStar huStar_notM
        rw [hdist_r_other uStar huStar_pet] at h1
        have h2 := roseDistHub_of_isTip huStar_tip
        omega
      -- Helper: `roseDist r f ≤ roseDistHub r + roseDistHub f`.
      have hrf_tri : roseDist r f ≤ roseDistHub r + roseDistHub f := by
        have h1 := rose_connected.dist_triangle (u := r) (v := .hub) (w := f)
        have hcomm : roseGraph.dist r .hub = roseGraph.dist .hub r := roseGraph.dist_comm
        rw [hcomm, rose_dist_eq, rose_dist_eq, rose_dist_eq,
          roseDist_hub_left, roseDist_hub_left] at h1
        omega
      have hf_hub_ge : 393 ≤ roseDistHub f := by omega
      -- Split on whether `f` is on `P₀` or on a petal `≠ P₀`.
      by_cases hfP0 : petalOf f = P₀
      · -- **Case 1: `f` lies on `P₀` (with `roseDistHub f ≥ 393`)**.
        -- Neither `BS₁` (`v_k` must also lie on `P₀` or `hub`, radius `392`) nor `BS₂` (center `f`,
        -- radius `446`) marks ANY vertex on any petal `≠ P₀` with `roseDistHub ≥ 393`!
        have hBS2_pres : ∀ b₂', b₂' ≤ b₂ →
            let M' := M ∪ {v | roseGraph.dist f v ≤ 2 * 224 - 2}
            Inv M' b₂' := by
          intro b₂' hb2' M'
          have hno_mark : ∀ u, petalOf u ≠ P₀ → 393 ≤ roseDistHub u →
              (u ∈ M' ↔ u ∈ M) := by
            intro u hup hud
            simp only [M', Set.mem_union, Set.mem_ofPred_eq, rose_dist_eq, or_iff_left_iff_imp]
            intro hle
            have hne_p : petalOf f ≠ petalOf u := by rw [hfP0]; exact hup.symm
            rw [hdist_other_any f u hne_p] at hle
            omega
          refine ⟨?_, ?_⟩
          · have hEqF : markedTips M' = markedTips M := by
              ext u
              simp only [markedTips, Finset.mem_filter]
              exact and_congr_right fun hu ↦
                hno_mark u (hmem_T u hu).2 (roseDistHub_of_isTip (hmem_T u hu).1)
            rw [hEqF]; omega
          · intro p hp hmem_c1 v hv_hi hv_nt
            have hc1M : RoseVert.s3 p (.tail 1 ⟨54, by decide⟩) ∈ M :=
              (hno_mark (.s3 p (.tail 1 ⟨54, by decide⟩)) hp
                (by simp [roseDistHub_s3_tail, s3Attach_one, cycArcDist_zero_left])).mp hmem_c1
            exact Or.inl (hcovS3 p hp hc1M v hv_hi hv_nt)
        cases hpa : oracle.pickArticulation f with
        | none =>
          dsimp only
          split_ifs with hb2
          · exact ih _ _ _ _ _ (hBS2_pres (b₂ - 1) (by omega))
          · rfl
        | some v_k =>
          dsimp only
          split_ifs with hb1 hb2
          · -- `BS₁` at `v_k` with radius `4 * dist v_k u ≤ 7 * 224` (`dist v_k u ≤ 392`).
            have ⟨_, _, hfv_hi⟩ := oracle.pickArticulation_some f v_k hpa
            rw [rose_dist_eq] at hfv_hi
            -- Since `roseDistHub f ≥ 393` and `roseDist f v_k ≤ 392`, `v_k` MUST satisfy
            -- `petalOf v_k = P₀ ∨ v_k = .hub`!
            have hvk_in_P0 : petalOf v_k = P₀ ∨ v_k = .hub := by
              by_contra hnot
              push Not at hnot
              have hne_p : petalOf f ≠ petalOf v_k := by rw [hfP0]; exact Ne.symm hnot.1
              rw [hdist_other_any f v_k hne_p] at hfv_hi
              omega
            set M' := M ∪ {v | 4 * roseGraph.dist v_k v ≤ 7 * 224}
            have hno_mark : ∀ u, petalOf u ≠ P₀ → 393 ≤ roseDistHub u →
                (u ∈ M' ↔ u ∈ M) := by
              intro u hup hud
              simp only [M', Set.mem_union, Set.mem_ofPred_eq, rose_dist_eq,
                or_iff_left_iff_imp]
              intro hle
              have hne_p : petalOf v_k ≠ petalOf u := by
                rcases hvk_in_P0 with h1 | rfl
                · rw [h1]; exact hup.symm
                · cases u with
                  | hub => rw [roseDistHub_hub] at hud; omega
                  | s3 _ _ => simp [petalOf]
                  | s1 _ _ => simp [petalOf]
              rw [hdist_other_any v_k u hne_p] at hle
              omega
            refine ih _ _ _ _ _ ⟨?_, ?_⟩
            · have hEqF : markedTips M' = markedTips M := by
                ext u
                simp only [markedTips, Finset.mem_filter]
                exact and_congr_right fun hu ↦
                  hno_mark u (hmem_T u hu).2 (roseDistHub_of_isTip (hmem_T u hu).1)
              rw [hEqF]; exact hcardM
            · intro p hp hmem_c1 v hv_hi hv_nt
              have hc1M : RoseVert.s3 p (.tail 1 ⟨54, by decide⟩) ∈ M :=
                (hno_mark (.s3 p (.tail 1 ⟨54, by decide⟩)) hp
                  (by simp [roseDistHub_s3_tail, s3Attach_one, cycArcDist_zero_left])).mp hmem_c1
              exact Or.inl (hcovS3 p hp hc1M v hv_hi hv_nt)
          · exact ih _ _ _ _ _ (hBS2_pres (b₂ - 1) (by omega))
          · rfl
      · -- **Case 2: `petalOf f ≠ P₀` (with `roseDistHub f ≥ 393`)**.
        -- First prove `isTip f = true`!
        have hf_tip : isTip f = true := by
          by_contra hnt
          have hnt' : isTip f = false := Bool.eq_false_iff.mpr hnt
          cases hf_eq : f with
          | hub => rw [hf_eq, roseDistHub_hub] at hf_hub_ge; omega
          | s1 pf vf =>
            rw [hf_eq] at hf_hub_ge hnt'
            have := s1_non_tip_hub_lt pf vf hnt'
            omega
          | s3 pf vf =>
            rw [hf_eq] at hf_hub_ge hnt' hfP0 hf_notM
            have hc1_notM : RoseVert.s3 pf (.tail 1 ⟨54, by decide⟩) ∉ M := fun hM ↦
              hf_notM (hcovS3 pf hfP0 hM vf hf_hub_ge hnt')
            have hc1_le := hf_max (.s3 pf (.tail 1 ⟨54, by decide⟩)) hc1_notM
            rw [hf_eq, hdist_r_other (.s3 pf (.tail 1 ⟨54, by decide⟩)) hfP0,
              hdist_r_other (.s3 pf vf) hfP0] at hc1_le
            have hvf_ne : vf ≠ .tail 1 ⟨54, by decide⟩ := by
              intro h; rw [h] at hnt'; simp [isTip] at hnt'
            have hlt := s3_other_hub_lt_c1tip pf vf hvf_ne
            have hc1_d : roseDistHub (.s3 pf (.tail 1 ⟨54, by decide⟩)) = 731 := by
              simp [roseDistHub_s3_tail, s3Attach_one, cycArcDist_zero_left]
            omega
        -- Therefore `oracle.pickArticulation f` MUST be `none`!
        have hpa_none : oracle.pickArticulation f = none := by
          cases hpa : oracle.pickArticulation f with
          | none => rfl
          | some v_k =>
            have ⟨hcut, hlo, hhi⟩ := oracle.pickArticulation_some f v_k hpa
            exact False.elim (no_cutVertex_in_window_of_tip hf_tip hcut hlo hhi)
        rw [hpa_none]
        dsimp only
        split_ifs with hb2
        · -- Takes `BS₂` at tip `f` (`b₂' = b₂ - 1`, `M' = M ∪ B(f, 446)`).
          set M' := M ∪ {v | roseGraph.dist f v ≤ 2 * 224 - 2}
          -- Only tip of `T` added to `M'` is `f` itself!
          have hT_sub : markedTips M' ⊆ insert f (markedTips M) := by
            intro u hu
            simp only [markedTips, Finset.mem_filter] at hu
            simp only [markedTips, Finset.mem_insert, Finset.mem_filter]
            by_cases huf : u = f
            · exact Or.inl huf
            · right
              refine ⟨hu.1, ?_⟩
              rcases hu.2 with huM | hball
              · exact huM
              · simp only [Set.mem_ofPred_eq, rose_dist_eq] at hball
                have htip_u := (hmem_T u hu.1).1
                have hfar := roseDist_tips_ge hf_tip htip_u (Ne.symm huf)
                omega
          have hcard_le : (markedTips M').card ≤ (markedTips M).card + 1 :=
            (Finset.card_le_card hT_sub).trans (Finset.card_insert_le _ _)
          refine ih _ _ _ _ _ ⟨by omega, ?_⟩
          intro p hp hc1_M' v hv_hi hv_nt
          rcases hc1_M' with hc1_M | hball
          · exact Or.inl (hcovS3 p hp hc1_M v hv_hi hv_nt)
          · -- `roseDist f (s3 p (tail 1 54)) ≤ 446` forces `f = s3 p (tail 1 54)`!
            simp only [Set.mem_ofPred_eq, rose_dist_eq] at hball
            have hf_eq_c1 : f = .s3 p (.tail 1 ⟨54, by decide⟩) := by
              by_contra hne_f
              have hfar := roseDist_tips_ge hf_tip (by simp [isTip]) hne_f
              omega
            right
            simp only [Set.mem_ofPred_eq, rose_dist_eq, hf_eq_c1]
            exact s3_c1tip_covers_high_non_tips p v hv_hi hv_nt
        · rfl
  -- Initial state `(M = ∅, b₂ = (3 * 224 + 3) / 4 = 168)` satisfies `Inv ∅ 168`!
  rw [burnGuessCactus_eq_loop]
  refine hloop_none _ ∅ _ _ [] [] ⟨?_, ?_⟩
  · simp [markedTips]
  · intro _ _ h; exact False.elim h

end CounterexampleCactus

end Papers.arxiv_2307_08505
