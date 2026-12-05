module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wetzels, Markus Anders, Christoph
   Garth, "Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive
   Deformation-based Edit Distance", arXiv:2308.08484, https://arxiv.org/abs/2308.08484.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08484.RawReduction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Completeness of the Deformation-Based Merge Tree Edit Distance

Completes the proof of Theorem 1 of `arXiv:2308.08484` (`main.tex:643-645, 868`): computing the
unconstrained deformation-based edit distance between edge-labeled merge trees is NP-complete.

Proves that the explicit topologically ordered `RawMergeTree` encodings `rawRedTree1` and
`rawRedTree2` are valid and isomorphic to the Section 3 gadget trees `redTree1` and `redTree2`,
establishes `reduceX3C C ∈ MergeTreeEditDecision ↔ C ∈ ThreeExactCover`, and combines
`computableInPolyTime_reduceX3C`, `ThreeExactCover_npHard`, and `mergeTreeEditDecision_mem_NP`
to obtain `mergeTreeEditDecision_npComplete`.

## Main results

* `reduceX3C_mem_iff`: `reduceX3C C ∈ MergeTreeEditDecision ↔ C ∈ ThreeExactCover`.
* `polyTimeReducible_threeExactCover_mergeTreeEditDecision`: polynomial-time many-one
  reducibility of `ThreeExactCover` to `MergeTreeEditDecision`.
* `mergeTreeEditDecision_npHard`: `MergeTreeEditDecision` is NP-hard.
* `mergeTreeEditDecision_npComplete`: **Theorem 1 (`main.tex:643-645, 868`)**:
  `MergeTreeEditDecision` is NP-complete under `encMergeTreeEditInstance`.
-/

public section

namespace Papers.arxiv_2308_08484

open Turing.MultiTapeTM Cslib.Complexity

/-! ### List indexing & deduplication helpers -/

section RawGadgetIsos

private theorem list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem mul_bound_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  rw [Nat.add_mul, one_mul] at h1
  omega

private theorem mul3_bound_lt {j n s t m : ℕ} (hj : j < n) (hs : s < 3) (ht : t < m) :
    (3 * j + s) * m + t < 3 * n * m :=
  mul_bound_lt (by omega : 3 * j + s < 3 * n) ht

private theorem flatMap_range_length {α : Type*} (A B : ℕ) (f : ℕ → List α)
    (hf : ∀ a < A, (f a).length = B) :
    ((List.range A).flatMap f).length = A * B := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih (fun a ha ↦ hf a (by omega)),
      hf A (Nat.lt_succ_self A)]
    ring

private theorem flatMap_range_getElem {α : Type*} (A B : ℕ) (f : ℕ → List α)
    (hf : ∀ a < A, (f a).length = B) {a b : ℕ} (ha : a < A) (hb : b < B)
    (hidx : a * B + b < ((List.range A).flatMap f).length) :
    ((List.range A).flatMap f)[a * B + b]'hidx = (f a)[b]'(by rw [hf a ha]; exact hb) := by
  induction A with
  | zero => omega
  | succ A ih =>
    have hpre_len : ((List.range A).flatMap f).length = A * B :=
      flatMap_range_length A B f (fun x hx ↦ hf x (by omega))
    have hsplit : (List.range (A + 1)).flatMap f = (List.range A).flatMap f ++ f A := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have hd : ∀ (l₁ l₂ : List α) (h : l₁ = l₂) (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
        l₁[i]'h1 = l₂[i]'h2 := by rintro l _ rfl _ _ _; rfl
    rw [hd _ _ hsplit _ hidx (by rw [← hsplit]; exact hidx)]
    by_cases haA : a < A
    · have hlt : a * B + b < ((List.range A).flatMap f).length := by
        rw [hpre_len]
        have : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B (by omega)
        nlinarith
      rw [List.getElem_append_left hlt]
      exact ih (fun x hx ↦ hf x (by omega)) haA hlt
    · have ha_eq : a = A := by omega
      subst ha_eq
      have hge : ((List.range a).flatMap f).length ≤ a * B + b := by rw [hpre_len]; omega
      rw [List.getElem_append_right hge]
      have hsub : a * B + b - ((List.range a).flatMap f).length = b := by rw [hpre_len]; omega
      congr 1

private theorem elemIndex_lt_three_mul {C : List (List ℕ)} {k : ℕ}
    (htrip : ∀ S ∈ C, S.length = 3 ∧ S.Nodup)
    (hm : (dedupList C.flatten).length = 3 * k)
    (j : Fin C.length) (s : Fin 3) :
    elemIndex C (dedupList C.flatten) j.1 s.1 < 3 * k := by
  have hlen3 := (htrip _ (List.getElem_mem j.2)).1
  rw [elemIndex_getElem j.2 (by omega), ← hm, List.idxOf_lt_length_iff, dedupList_mem_iff,
    List.mem_flatten]
  exact ⟨C[j.1]'j.2, List.getElem_mem j.2, List.getElem_mem (by omega)⟩

private theorem rawRedTree1_iso {C : List (List ℕ)} {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 ≤ C.length)
    (htrip : ∀ S ∈ C, S.length = 3 ∧ S.Nodup)
    (hm : (dedupList C.flatten).length = 3 * k) :
    let U := dedupList C.flatten
    let n := C.length
    let S : Fin n → Fin 3 → Fin (3 * k) := fun j s ↦
      ⟨elemIndex C U j.1 s.1, elemIndex_lt_three_mul htrip hm j s⟩
    ∃ hL : (rawRedTree1 C U k).isValid = true,
      Nonempty (EdgeMergeTree.Iso ((rawRedTree1 C U k).toEdgeMergeTree hL)
        (redTree1 k n hk hn S)) := by
  intro U n S
  let L := rawRedTree1 C U k
  let T := redTree1 k n hk hn S
  let b0 : RawMergeTree := [(0, 1)]
  let b1 : RawMergeTree := (List.range n).map fun _ ↦ (1, 1)
  let b2 : RawMergeTree := (List.range n).flatMap fun j ↦ (List.range 3).map fun _ ↦ (2 + j, 1)
  let b3 : RawMergeTree := (List.range n).flatMap fun j ↦ (List.range 3).map fun s ↦
    (2 + n + 3 * j + s, elemIndex C U j s + 1)
  let b4 : RawMergeTree := (List.range n).flatMap fun j ↦ (List.range 3).map fun s ↦
    (2 + 4 * n + 3 * j + s, 1)
  let b5 : RawMergeTree := (List.range n).flatMap fun j ↦ (List.range 3).flatMap fun s ↦
    (List.range (3 * k)).map fun t ↦
      let a := elemIndex C U j s
      if t == a then (2 + 4 * n + 3 * j + s, a + 1) else (2 + n + 3 * j + s, 2 * (t + 1))
  have hL_def : L = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 := rfl
  have hl0 : b0.length = 1 := rfl
  have hl1 : b1.length = n := by simp [b1]
  have hl2 : b2.length = 3 * n := by
    have := flatMap_range_length n 3 (fun j ↦ (List.range 3).map fun _ ↦ (2 + j, 1))
      (fun _ _ ↦ by simp)
    linarith
  have hl3 : b3.length = 3 * n := by
    have := flatMap_range_length n 3 (fun j ↦ (List.range 3).map fun s ↦
      (2 + n + 3 * j + s, elemIndex C U j s + 1)) (fun _ _ ↦ by simp)
    linarith
  have hl4 : b4.length = 3 * n := by
    have := flatMap_range_length n 3 (fun j ↦ (List.range 3).map fun s ↦
      (2 + 4 * n + 3 * j + s, 1)) (fun _ _ ↦ by simp)
    linarith
  have hl5 : b5.length = 9 * n * k := by
    have hinner : ∀ j < n, ((List.range 3).flatMap fun s ↦
        (List.range (3 * k)).map fun t ↦
          let a := elemIndex C U j s
          if t == a then (2 + 4 * n + 3 * j + s, a + 1)
          else (2 + n + 3 * j + s, 2 * (t + 1))).length = 9 * k := fun j _ ↦ by
      have := flatMap_range_length 3 (3 * k)
        (fun s ↦ (List.range (3 * k)).map fun t ↦
          let a := elemIndex C U j s
          if t == a then (2 + 4 * n + 3 * j + s, a + 1)
          else (2 + n + 3 * j + s, 2 * (t + 1))) (fun _ _ ↦ by simp)
      linarith
    have := flatMap_range_length n (9 * k) _ hinner
    linarith
  have hL_len : L.length = 1 + 10 * n + 9 * n * k := by
    rw [hL_def]; simp only [List.length_append, hl0, hl1, hl2, hl3, hl4, hl5]; ring
  let f : RedVert k n → ℕ := fun v ↦ match v with
    | RedVert.topRoot => 0
    | RedVert.mainRoot => 1
    | RedVert.setRoot j => 2 + j.1
    | RedVert.elemRoot j s => 2 + n + 3 * j.1 + s.1
    | RedVert.elemSplit j s => 2 + 4 * n + 3 * j.1 + s.1
    | RedVert.elemSplitLeaf j s => 2 + 7 * n + 3 * j.1 + s.1
    | RedVert.elemLeaf j s t => 2 + 10 * n + (3 * j.1 + s.1) * (3 * k) + t.1
    | _ => 0
  let g : ℕ → RedVert k n := fun u ↦
    if u = 0 then RedVert.topRoot
    else if u = 1 then RedVert.mainRoot
    else if h2 : u < 2 + n then RedVert.setRoot ⟨u - 2, by omega⟩
    else if h3 : u < 2 + 4 * n then
      let r := u - (2 + n)
      RedVert.elemRoot ⟨r / 3, by omega⟩ ⟨r % 3, Nat.mod_lt _ (by omega)⟩
    else if h4 : u < 2 + 7 * n then
      let r := u - (2 + 4 * n)
      RedVert.elemSplit ⟨r / 3, by omega⟩ ⟨r % 3, Nat.mod_lt _ (by omega)⟩
    else if h5 : u < 2 + 10 * n then
      let r := u - (2 + 7 * n)
      RedVert.elemSplitLeaf ⟨r / 3, by omega⟩ ⟨r % 3, Nat.mod_lt _ (by omega)⟩
    else if h6 : u < 2 + 10 * n + 9 * n * k then
      let r := u - (2 + 10 * n)
      let q := r / (3 * k)
      RedVert.elemLeaf ⟨q / 3, by
          have hr_lt : r < 3 * k * (3 * n) := by
            have h9 : 9 * n * k = 3 * k * (3 * n) := by ring
            omega
          have hq : q < 3 * n := Nat.div_lt_of_lt_mul hr_lt
          omega⟩
        ⟨q % 3, Nat.mod_lt _ (by omega)⟩
        ⟨r % (3 * k), Nat.mod_lt _ (by omega)⟩
    else RedVert.topRoot
  refine rawMergeTree_valid_and_iso_of_bij L T f g (by simp [T, f]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [hL_len]
    cases v with
    | topRoot => simp [f]
    | mainRoot => simp [f]
    | setRoot j => simp [f]; omega
    | elemRoot j s => simp [f]; omega
    | elemSplit j s => simp [f]; omega
    | elemSplitLeaf j s => simp [f]; omega
    | elemLeaf j s t =>
      simp only [f]
      have hbd := mul3_bound_lt j.2 s.2 t.2
      have h9 : 3 * n * (3 * k) = 9 * n * k := by ring
      omega
    | _ => rw [redTree1_verts, mem_redTree1Verts] at hv; simp at hv
  · intro u hu
    rw [hL_len] at hu
    dsimp only [g]
    split_ifs <;> (rw [redTree1_verts, mem_redTree1Verts]; simp)
  · intro v hv
    cases v with
    | topRoot => simp [f, g]
    | mainRoot => simp [f, g]
    | setRoot j =>
      have hj := j.2
      simp only [f, g]
      have c1 : ¬ 2 + j.1 = 1 := by omega
      have c2 : 2 + j.1 < 2 + n := by omega
      simp [c1, c2]
    | elemRoot j s =>
      have hj := j.2; have hs := s.2
      simp only [f, g]
      have c0 : ¬ 2 + n + 3 * j.1 + s.1 = 0 := by omega
      have c1 : ¬ 2 + n + 3 * j.1 + s.1 = 1 := by omega
      have c2 : ¬ 2 + n + 3 * j.1 + s.1 < 2 + n := by omega
      have c3 : 2 + n + 3 * j.1 + s.1 < 2 + 4 * n := by omega
      simp only [c0, c1, c2, c3, ↓reduceIte, ↓reduceDIte, RedVert.elemRoot.injEq]
      constructor <;> apply Fin.ext <;> dsimp only <;> omega
    | elemSplit j s =>
      have hj := j.2; have hs := s.2
      simp only [f, g]
      have c0 : ¬ 2 + 4 * n + 3 * j.1 + s.1 = 0 := by omega
      have c1 : ¬ 2 + 4 * n + 3 * j.1 + s.1 = 1 := by omega
      have c2 : ¬ 2 + 4 * n + 3 * j.1 + s.1 < 2 + n := by omega
      have c3 : ¬ 2 + 4 * n + 3 * j.1 + s.1 < 2 + 4 * n := by omega
      have c4 : 2 + 4 * n + 3 * j.1 + s.1 < 2 + 7 * n := by omega
      simp only [c0, c1, c2, c3, c4, ↓reduceIte, ↓reduceDIte, RedVert.elemSplit.injEq]
      constructor <;> apply Fin.ext <;> dsimp only <;> omega
    | elemSplitLeaf j s =>
      have hj := j.2; have hs := s.2
      simp only [f, g]
      have c0 : ¬ 2 + 7 * n + 3 * j.1 + s.1 = 0 := by omega
      have c1 : ¬ 2 + 7 * n + 3 * j.1 + s.1 = 1 := by omega
      have c2 : ¬ 2 + 7 * n + 3 * j.1 + s.1 < 2 + n := by omega
      have c3 : ¬ 2 + 7 * n + 3 * j.1 + s.1 < 2 + 4 * n := by omega
      have c4 : ¬ 2 + 7 * n + 3 * j.1 + s.1 < 2 + 7 * n := by omega
      have c5 : 2 + 7 * n + 3 * j.1 + s.1 < 2 + 10 * n := by omega
      simp only [c0, c1, c2, c3, c4, c5, ↓reduceIte, ↓reduceDIte, RedVert.elemSplitLeaf.injEq]
      constructor <;> apply Fin.ext <;> dsimp only <;> omega
    | elemLeaf j s t =>
      have hj := j.2; have hs := s.2; have ht := t.2
      simp only [f, g]
      have hlt6 : 2 + 10 * n + (3 * j.1 + s.1) * (3 * k) + t.1 < 2 + 10 * n + 9 * n * k := by
        have hbd := mul3_bound_lt hj hs ht
        have h9 : 3 * n * (3 * k) = 9 * n * k := by ring
        omega
      have c0 : ¬ 2 + 10 * n + (3 * j.1 + s.1) * (3 * k) + t.1 = 0 := by omega
      have c1 : ¬ 2 + 10 * n + (3 * j.1 + s.1) * (3 * k) + t.1 = 1 := by omega
      have c2 : ¬ 2 + 10 * n + (3 * j.1 + s.1) * (3 * k) + t.1 < 2 + n := by omega
      have c3 : ¬ 2 + 10 * n + (3 * j.1 + s.1) * (3 * k) + t.1 < 2 + 4 * n := by omega
      have c4 : ¬ 2 + 10 * n + (3 * j.1 + s.1) * (3 * k) + t.1 < 2 + 7 * n := by omega
      have c5 : ¬ 2 + 10 * n + (3 * j.1 + s.1) * (3 * k) + t.1 < 2 + 10 * n := by omega
      simp only [c0, c1, c2, c3, c4, c5, hlt6, ↓reduceIte, ↓reduceDIte, RedVert.elemLeaf.injEq]
      have hsub : 2 + 10 * n + (3 * j.1 + s.1) * (3 * k) + t.1 - (2 + 10 * n) =
          (3 * j.1 + s.1) * (3 * k) + t.1 := by omega
      have hdiv : ((3 * j.1 + s.1) * (3 * k) + t.1) / (3 * k) = 3 * j.1 + s.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
      have hmod : ((3 * j.1 + s.1) * (3 * k) + t.1) % (3 * k) = t.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      refine ⟨?_, ?_, ?_⟩ <;> apply Fin.ext <;> simp only [hsub, hdiv, hmod] <;> omega
    | _ => rw [redTree1_verts, mem_redTree1Verts] at hv; simp at hv
  · intro u hu
    rw [hL_len] at hu
    dsimp only [g]
    split_ifs with h0 h1 h2 h3 h4 h5 h6
    · simp [f, h0]
    · simp [f, h1]
    · simp only [f]; omega
    · simp only [f]; omega
    · simp only [f]; omega
    · simp only [f]; omega
    · simp only [f]
      have hdm1 := Nat.div_add_mod (u - (2 + 10 * n)) (3 * k)
      have hdm2 := Nat.div_add_mod ((u - (2 + 10 * n)) / (3 * k)) 3
      have hmul : (3 * ((u - (2 + 10 * n)) / (3 * k) / 3) +
          (u - (2 + 10 * n)) / (3 * k) % 3) * (3 * k) + (u - (2 + 10 * n)) % (3 * k) =
          u - (2 + 10 * n) := by
        rw [hdm2, Nat.mul_comm, hdm1]
      omega
    · omega
  · intro v hv hvr
    cases v with
    | topRoot => simp [T] at hvr
    | mainRoot => simp [T, f]
    | setRoot j => simp [T, f]; omega
    | elemRoot j s => have := j.2; simp [T, f]; omega
    | elemSplit j s => simp [T, f]; omega
    | elemSplitLeaf j s => simp [T, f]; omega
    | elemLeaf j s t =>
      by_cases ht : t = S j s <;>
        (simp only [T, redTree1_parent, redTree1Parent_elemLeaf, ht, ↓reduceIte, f]; omega)
    | _ => rw [redTree1_verts, mem_redTree1Verts] at hv; simp at hv
  · intro v hv hvr
    cases v with
    | topRoot => simp [T] at hvr
    | mainRoot =>
      have hlt : f RedVert.mainRoot - 1 < L.length := by rw [hL_len]; simp [f]
      have hval : L[f RedVert.mainRoot - 1]'hlt = (0, 1) := by
        rw [← list_getD_eq L (0, 0) hlt]
        rfl
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp [T]
    | setRoot j =>
      have hj := j.2
      have hlt : f (RedVert.setRoot j) - 1 < L.length := by rw [hL_len]; simp [f]; omega
      have hval : L[f (RedVert.setRoot j) - 1]'hlt = (1, 1) := by
        have h1 : L[f (RedVert.setRoot j) - 1]'hlt = b1[j.1]'(by rw [hl1]; exact hj) := by
          simp only [L, hL_def]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, f])]
          rw [List.getElem_append_right (by simp [hl0, f])]
          congr 1; simp [hl0, f]
        rw [h1]; simp only [b1, List.getElem_map]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp [T]
    | elemRoot j s =>
      have hj := j.2; have hs := s.2
      have hlt : f (RedVert.elemRoot j s) - 1 < L.length := by rw [hL_len]; simp [f]; omega
      have hval : L[f (RedVert.elemRoot j s) - 1]'hlt = (2 + j.1, 1) := by
        have h1 : L[f (RedVert.elemRoot j s) - 1]'hlt =
            b2[j.1 * 3 + s.1]'(by rw [hl2]; omega) := by
          simp only [L, hL_def]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, f]; omega)]
          rw [List.getElem_append_right (by simp [hl0, hl1, f]; omega)]
          congr 1; simp [hl0, hl1, f]; omega
        rw [h1]
        have hfm := flatMap_range_getElem n 3 (fun j' ↦ (List.range 3).map fun _ ↦ (2 + j', 1))
          (fun _ _ ↦ by simp) hj hs (by rw [hl2]; omega)
        dsimp only [b2]
        rw [hfm, List.getElem_map]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp [T]
    | elemSplit j s =>
      have hj := j.2; have hs := s.2
      have hlt : f (RedVert.elemSplit j s) - 1 < L.length := by rw [hL_len]; simp [f]; omega
      have hval : L[f (RedVert.elemSplit j s) - 1]'hlt =
          (2 + n + 3 * j.1 + s.1, elemIndex C U j.1 s.1 + 1) := by
        have h1 : L[f (RedVert.elemSplit j s) - 1]'hlt =
            b3[j.1 * 3 + s.1]'(by rw [hl3]; omega) := by
          simp only [L, hL_def]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, f]; omega)]
          rw [List.getElem_append_right (by simp [hl0, hl1, hl2, f]; omega)]
          congr 1; simp [hl0, hl1, hl2, f]; omega
        rw [h1]
        have hfm := flatMap_range_getElem n 3 (fun j' ↦ (List.range 3).map fun s' ↦
          (2 + n + 3 * j' + s', elemIndex C U j' s' + 1)) (fun _ _ ↦ by simp) hj hs
          (by rw [hl3]; omega)
        dsimp only [b3]
        rw [hfm, List.getElem_map, List.getElem_range]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp [T, S]
    | elemSplitLeaf j s =>
      have hj := j.2; have hs := s.2
      have hlt : f (RedVert.elemSplitLeaf j s) - 1 < L.length := by rw [hL_len]; simp [f]; omega
      have hval : L[f (RedVert.elemSplitLeaf j s) - 1]'hlt = (2 + 4 * n + 3 * j.1 + s.1, 1) := by
        have h1 : L[f (RedVert.elemSplitLeaf j s) - 1]'hlt =
            b4[j.1 * 3 + s.1]'(by rw [hl4]; omega) := by
          simp only [L, hL_def]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, f]; omega)]
          rw [List.getElem_append_right (by simp [hl0, hl1, hl2, hl3, f]; omega)]
          congr 1; simp [hl0, hl1, hl2, hl3, f]; omega
        rw [h1]
        have hfm := flatMap_range_getElem n 3 (fun j' ↦ (List.range 3).map fun s' ↦
          (2 + 4 * n + 3 * j' + s', 1)) (fun _ _ ↦ by simp) hj hs (by rw [hl4]; omega)
        dsimp only [b4]
        rw [hfm, List.getElem_map, List.getElem_range]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp [T]
    | elemLeaf j s t =>
      have hj := j.2; have hs := s.2; have ht := t.2
      have hbd := mul3_bound_lt hj hs ht
      have h9 : 3 * n * (3 * k) = 9 * n * k := by ring
      have hlt : f (RedVert.elemLeaf j s t) - 1 < L.length := by
        rw [hL_len]; simp only [f]; omega
      have hval : L[f (RedVert.elemLeaf j s t) - 1]'hlt =
          if t.1 == elemIndex C U j.1 s.1 then
            (2 + 4 * n + 3 * j.1 + s.1, elemIndex C U j.1 s.1 + 1)
          else (2 + n + 3 * j.1 + s.1, 2 * (t.1 + 1)) := by
        have hidx_eq : (3 * j.1 + s.1) * (3 * k) = j.1 * (9 * k) + s.1 * (3 * k) := by ring
        have hidx5 : j.1 * (9 * k) + (s.1 * (3 * k) + t.1) < b5.length := by
          rw [hl5]; omega
        have h1 : L[f (RedVert.elemLeaf j s t) - 1]'hlt =
            b5[j.1 * (9 * k) + (s.1 * (3 * k) + t.1)]'hidx5 := by
          simp only [L, hL_def]
          rw [List.getElem_append_right (by simp [hl0, hl1, hl2, hl3, hl4, f]; omega)]
          congr 1; simp only [List.length_append, hl0, hl1, hl2, hl3, hl4, f]
          omega
        rw [h1]
        have hinner_len : ∀ j' < n, ((List.range 3).flatMap fun s' ↦
            (List.range (3 * k)).map fun t' ↦
              let a := elemIndex C U j' s'
              if t' == a then (2 + 4 * n + 3 * j' + s', a + 1)
              else (2 + n + 3 * j' + s', 2 * (t' + 1))).length = 9 * k := fun j' _ ↦ by
          have := flatMap_range_length 3 (3 * k) (fun s' ↦ (List.range (3 * k)).map fun t' ↦
            let a := elemIndex C U j' s'
            if t' == a then (2 + 4 * n + 3 * j' + s', a + 1)
            else (2 + n + 3 * j' + s', 2 * (t' + 1))) (fun _ _ ↦ by simp)
          linarith
        have hst_lt : s.1 * (3 * k) + t.1 < 9 * k := by
          have := mul_bound_lt hs ht
          have h9k : 3 * (3 * k) = 9 * k := by ring
          omega
        have hfm1 := flatMap_range_getElem n (9 * k) _ hinner_len hj hst_lt hidx5
        have hfm2 := flatMap_range_getElem 3 (3 * k)
          (fun s' ↦ (List.range (3 * k)).map fun t' ↦
            let a := elemIndex C U j.1 s'
            if t' == a then (2 + 4 * n + 3 * j.1 + s', a + 1)
            else (2 + n + 3 * j.1 + s', 2 * (t' + 1)))
          (fun _ _ ↦ by simp) hs ht (by
            have := flatMap_range_length 3 (3 * k)
              (fun s' ↦ (List.range (3 * k)).map fun t' ↦
                let a := elemIndex C U j.1 s'
                if t' == a then (2 + 4 * n + 3 * j.1 + s', a + 1)
                else (2 + n + 3 * j.1 + s', 2 * (t' + 1))) (fun _ _ ↦ by simp)
            omega)
        dsimp only [b5]
        rw [hfm1, hfm2, List.getElem_map, List.getElem_range]
      have hbeq : (t.1 == elemIndex C U j.1 s.1) = decide (t = S j s) := by
        apply Bool.eq_iff_iff.mpr
        simp [S, Fin.ext_iff]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval, hbeq]
        by_cases hteq : t = S j s <;> simp [hteq, f, T]
      · rw [hval]; split_ifs <;> omega
      · rw [hval, hbeq]
        by_cases hteq : t = S j s
        · simp [hteq, T, S]
        · simp only [hteq, decide_false, Bool.false_eq_true, ↓reduceIte, T, redTree1_weight,
            redTree1Weight_elemLeaf]
          push_cast; ring
    | _ => rw [redTree1_verts, mem_redTree1Verts] at hv; simp at hv

private theorem rawRedTree2_iso {k n : ℕ} (hk : 1 ≤ k) :
    ∃ hL : (rawRedTree2 k n).isValid = true,
      Nonempty (EdgeMergeTree.Iso ((rawRedTree2 k n).toEdgeMergeTree hL) (redTree2 k n hk)) := by
  let L := rawRedTree2 k n
  let T := redTree2 k n hk
  let m := 3 * k
  let dCnt := n - k
  let offD := 2 + 3 * m + m * m
  let c0 : RawMergeTree := [(0, 1)]
  let c1 : RawMergeTree := (List.range m).map fun _ ↦ (1, 1)
  let c2 : RawMergeTree := (List.range m).map fun i ↦ (2 + i, i + 1)
  let c3 : RawMergeTree := (List.range m).map fun i ↦ (2 + m + i, 1)
  let c4 : RawMergeTree := (List.range m).flatMap fun i ↦ (List.range m).map fun t ↦
    if t == i then (2 + m + i, i + 1) else (2 + i, 2 * (t + 1))
  let c5 : RawMergeTree := (List.range dCnt).map fun _ ↦ (1, 1)
  let c6 : RawMergeTree :=
    (List.range dCnt).flatMap fun d ↦ (List.range 3).map fun _ ↦ (offD + d, 1)
  let c7 : RawMergeTree := (List.range dCnt).flatMap fun d ↦ (List.range 3).flatMap fun s ↦
    (List.range m).map fun t ↦ (offD + dCnt + 3 * d + s, 2 * (t + 1))
  have hL_def : L = c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 := rfl
  have hl0 : c0.length = 1 := rfl
  have hl1 : c1.length = m := by simp [c1]
  have hl2 : c2.length = m := by simp [c2]
  have hl3 : c3.length = m := by simp [c3]
  have hl4 : c4.length = m * m :=
    flatMap_range_length m m (fun i ↦ (List.range m).map fun t ↦
      if t == i then (2 + m + i, i + 1) else (2 + i, 2 * (t + 1))) (fun _ _ ↦ by simp)
  have hl5 : c5.length = dCnt := by simp [c5]
  have hl6 : c6.length = 3 * dCnt := by
    have := flatMap_range_length dCnt 3 (fun d ↦ (List.range 3).map fun _ ↦ (offD + d, 1))
      (fun _ _ ↦ by simp)
    linarith
  have hl7 : c7.length = 3 * dCnt * m := by
    have hinner : ∀ d < dCnt, ((List.range 3).flatMap fun s ↦ (List.range m).map fun t ↦
        (offD + dCnt + 3 * d + s, 2 * (t + 1))).length = 3 * m := fun d _ ↦
      flatMap_range_length 3 m _ (fun _ _ ↦ by simp)
    have := flatMap_range_length dCnt (3 * m) _ hinner
    linarith
  have hL_len : L.length = 1 + 3 * m + m * m + 4 * dCnt + 3 * dCnt * m := by
    rw [hL_def]; simp only [List.length_append, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]; ring
  let f : RedVert k n → ℕ := fun v ↦ match v with
    | RedVert.topRoot => 0
    | RedVert.mainRoot => 1
    | RedVert.t2ElemRoot i => 2 + i.1
    | RedVert.t2ElemSplit i => 2 + m + i.1
    | RedVert.t2ElemSplitLeaf i => 2 + 2 * m + i.1
    | RedVert.t2ElemLeaf i t => 2 + 3 * m + i.1 * m + t.1
    | RedVert.t2DummyRoot d => offD + d.1
    | RedVert.t2DummyElemRoot d s => offD + dCnt + 3 * d.1 + s.1
    | RedVert.t2DummyElemLeaf d s t => offD + 4 * dCnt + (3 * d.1 + s.1) * m + t.1
    | _ => 0
  let g : ℕ → RedVert k n := fun u ↦
    if u = 0 then RedVert.topRoot
    else if u = 1 then RedVert.mainRoot
    else if h2 : u < 2 + m then RedVert.t2ElemRoot ⟨u - 2, by omega⟩
    else if h3 : u < 2 + 2 * m then RedVert.t2ElemSplit ⟨u - (2 + m), by omega⟩
    else if h4 : u < 2 + 3 * m then RedVert.t2ElemSplitLeaf ⟨u - (2 + 2 * m), by omega⟩
    else if h5 : u < offD then
      let r := u - (2 + 3 * m)
      RedVert.t2ElemLeaf
        ⟨r / m, Nat.div_lt_of_lt_mul (by change r < m * m; dsimp only [offD] at h5; omega)⟩
        ⟨r % m, Nat.mod_lt _ (by omega)⟩
    else if h6 : u < offD + dCnt then RedVert.t2DummyRoot ⟨u - offD, by omega⟩
    else if h7 : u < offD + 4 * dCnt then
      let r := u - (offD + dCnt)
      RedVert.t2DummyElemRoot ⟨r / 3, by omega⟩ ⟨r % 3, Nat.mod_lt _ (by omega)⟩
    else if h8 : u < offD + 4 * dCnt + 3 * dCnt * m then
      let r := u - (offD + 4 * dCnt)
      let q := r / m
      RedVert.t2DummyElemLeaf
        ⟨q / 3, by
          have hr_lt : r < m * (3 * dCnt) := by
            have hcomm : 3 * dCnt * m = m * (3 * dCnt) := by ring
            omega
          have hq : q < 3 * dCnt := Nat.div_lt_of_lt_mul hr_lt
          omega⟩
        ⟨q % 3, Nat.mod_lt _ (by omega)⟩
        ⟨r % m, Nat.mod_lt _ (by omega)⟩
    else RedVert.topRoot
  refine rawMergeTree_valid_and_iso_of_bij L T f g (by simp [T, f]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [hL_len]
    cases v with
    | topRoot => simp [f]
    | mainRoot => simp [f]
    | t2ElemRoot i => simp [f]; omega
    | t2ElemSplit i => simp [f]; omega
    | t2ElemSplitLeaf i => simp [f]; omega
    | t2ElemLeaf i t =>
      simp only [f]
      have hbd : i.1 * m + t.1 < m * m := mul_bound_lt i.2 t.2
      omega
    | t2DummyRoot d => simp [f, offD]; omega
    | t2DummyElemRoot d s => simp [f, offD, dCnt]; omega
    | t2DummyElemLeaf d s t =>
      simp only [f, offD, dCnt, m]
      have hbd := mul3_bound_lt (d.2 : d.1 < n - k) s.2 (t.2 : t.1 < 3 * k)
      omega
    | _ => rw [redTree2_verts, mem_redTree2Verts] at hv; simp at hv
  · intro u hu
    rw [hL_len] at hu
    dsimp only [g]
    by_cases h0 : u = 0
    · simp only [h0, ↓reduceIte]; rw [redTree2_verts, mem_redTree2Verts]; simp
    simp only [h0, ↓reduceIte]
    by_cases h1 : u = 1
    · simp only [h1, ↓reduceIte]; rw [redTree2_verts, mem_redTree2Verts]; simp
    simp only [h1, ↓reduceIte]
    by_cases h2 : u < 2 + m
    · simp only [h2, ↓reduceDIte]; rw [redTree2_verts, mem_redTree2Verts]; simp
    simp only [h2, ↓reduceDIte]
    by_cases h3 : u < 2 + 2 * m
    · simp only [h3, ↓reduceDIte]; rw [redTree2_verts, mem_redTree2Verts]; simp
    simp only [h3, ↓reduceDIte]
    by_cases h4 : u < 2 + 3 * m
    · simp only [h4, ↓reduceDIte]; rw [redTree2_verts, mem_redTree2Verts]; simp
    simp only [h4, ↓reduceDIte]
    by_cases h5 : u < offD
    · simp only [h5, ↓reduceDIte]; rw [redTree2_verts, mem_redTree2Verts]; simp
    simp only [h5, ↓reduceDIte]
    by_cases h6 : u < offD + dCnt
    · simp only [h6, ↓reduceDIte]; rw [redTree2_verts, mem_redTree2Verts]; simp
    simp only [h6, ↓reduceDIte]
    by_cases h7 : u < offD + 4 * dCnt
    · simp only [h7, ↓reduceDIte]; rw [redTree2_verts, mem_redTree2Verts]; simp
    simp only [h7, ↓reduceDIte]
    by_cases h8 : u < offD + 4 * dCnt + 3 * dCnt * m
    · simp only [h8, ↓reduceDIte]; rw [redTree2_verts, mem_redTree2Verts]; simp
    simp only [h8, ↓reduceDIte]; rw [redTree2_verts, mem_redTree2Verts]; simp
  · intro v hv
    cases v with
    | topRoot => simp [f, g]
    | mainRoot => simp [f, g]
    | t2ElemRoot i =>
      have hi := i.2; simp only [f, g]
      have c1 : ¬ 2 + i.1 = 1 := by omega
      have c2 : 2 + i.1 < 2 + m := by omega
      simp [c1, c2]
    | t2ElemSplit i =>
      have hi := i.2; simp only [f, g]
      have c1 : ¬ 2 + m + i.1 = 1 := by omega
      have c2 : ¬ 2 + m + i.1 < 2 + m := by omega
      have c3 : 2 + m + i.1 < 2 + 2 * m := by omega
      simp [c1, c2, c3]
    | t2ElemSplitLeaf i =>
      have hi := i.2; simp only [f, g]
      have c1 : ¬ 2 + 2 * m + i.1 = 1 := by omega
      have c2 : ¬ 2 + 2 * m + i.1 < 2 + m := by omega
      have c3 : ¬ 2 + 2 * m + i.1 < 2 + 2 * m := by omega
      have c4 : 2 + 2 * m + i.1 < 2 + 3 * m := by omega
      simp [c1, c2, c3, c4]
    | t2ElemLeaf i t =>
      have hi : i.1 < m := i.2; have ht : t.1 < m := t.2; simp only [f, g]
      have hlt5 : 2 + 3 * m + i.1 * m + t.1 < offD := by
        have hbd := mul_bound_lt hi ht
        dsimp only [offD]; omega
      have c0 : ¬ 2 + 3 * m + i.1 * m + t.1 = 0 := by omega
      have c1 : ¬ 2 + 3 * m + i.1 * m + t.1 = 1 := by omega
      have c2 : ¬ 2 + 3 * m + i.1 * m + t.1 < 2 + m := by omega
      have c3 : ¬ 2 + 3 * m + i.1 * m + t.1 < 2 + 2 * m := by omega
      have c4 : ¬ 2 + 3 * m + i.1 * m + t.1 < 2 + 3 * m := by omega
      simp only [c0, c1, c2, c3, c4, hlt5, ↓reduceIte, ↓reduceDIte, RedVert.t2ElemLeaf.injEq]
      have hsub : 2 + 3 * m + i.1 * m + t.1 - (2 + 3 * m) = i.1 * m + t.1 := by omega
      have hdiv : (i.1 * m + t.1) / m = i.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
      have hmod : (i.1 * m + t.1) % m = t.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      constructor <;> apply Fin.ext <;> simp only [hsub, hdiv, hmod]
    | t2DummyRoot d =>
      have hd := d.2; simp only [f, g]
      have c0 : ¬ offD + d.1 = 0 := by dsimp only [offD]; omega
      have c1 : ¬ offD + d.1 = 1 := by dsimp only [offD]; omega
      have c2 : ¬ offD + d.1 < 2 + m := by dsimp only [offD]; omega
      have c3 : ¬ offD + d.1 < 2 + 2 * m := by dsimp only [offD]; omega
      have c4 : ¬ offD + d.1 < 2 + 3 * m := by dsimp only [offD]; omega
      have c5 : ¬ offD + d.1 < offD := by omega
      have c6 : offD + d.1 < offD + dCnt := by omega
      simp only [c0, c1, c2, c3, c4, c5, c6, ↓reduceIte, ↓reduceDIte, RedVert.t2DummyRoot.injEq]
      apply Fin.ext; dsimp only; omega
    | t2DummyElemRoot d s =>
      have hd := d.2; have hs := s.2; simp only [f, g]
      have c0 : ¬ offD + dCnt + 3 * d.1 + s.1 = 0 := by omega
      have c1 : ¬ offD + dCnt + 3 * d.1 + s.1 = 1 := by omega
      have c2 : ¬ offD + dCnt + 3 * d.1 + s.1 < 2 + m := by dsimp only [offD]; omega
      have c3 : ¬ offD + dCnt + 3 * d.1 + s.1 < 2 + 2 * m := by dsimp only [offD]; omega
      have c4 : ¬ offD + dCnt + 3 * d.1 + s.1 < 2 + 3 * m := by dsimp only [offD]; omega
      have c5 : ¬ offD + dCnt + 3 * d.1 + s.1 < offD := by omega
      have c6 : ¬ offD + dCnt + 3 * d.1 + s.1 < offD + dCnt := by omega
      have c7 : offD + dCnt + 3 * d.1 + s.1 < offD + 4 * dCnt := by omega
      simp only [c0, c1, c2, c3, c4, c5, c6, c7, ↓reduceIte, ↓reduceDIte,
        RedVert.t2DummyElemRoot.injEq]
      constructor <;> apply Fin.ext <;> dsimp only <;> omega
    | t2DummyElemLeaf d s t =>
      have hd := d.2; have hs := s.2; have ht : t.1 < m := t.2; simp only [f, g]
      have hlt8 : offD + 4 * dCnt + (3 * d.1 + s.1) * m + t.1 <
          offD + 4 * dCnt + 3 * dCnt * m := by
        have hbd : (3 * d.1 + s.1) * m + t.1 < 3 * dCnt * m := mul3_bound_lt hd hs ht
        omega
      have c0 : ¬ offD + 4 * dCnt + (3 * d.1 + s.1) * m + t.1 = 0 := by omega
      have c1 : ¬ offD + 4 * dCnt + (3 * d.1 + s.1) * m + t.1 = 1 := by omega
      have c2 : ¬ offD + 4 * dCnt + (3 * d.1 + s.1) * m + t.1 < 2 + m := by
        dsimp only [offD]; omega
      have c3 : ¬ offD + 4 * dCnt + (3 * d.1 + s.1) * m + t.1 < 2 + 2 * m := by
        dsimp only [offD]; omega
      have c4 : ¬ offD + 4 * dCnt + (3 * d.1 + s.1) * m + t.1 < 2 + 3 * m := by
        dsimp only [offD]; omega
      have c5 : ¬ offD + 4 * dCnt + (3 * d.1 + s.1) * m + t.1 < offD := by omega
      have c6 : ¬ offD + 4 * dCnt + (3 * d.1 + s.1) * m + t.1 < offD + dCnt := by omega
      have c7 : ¬ offD + 4 * dCnt + (3 * d.1 + s.1) * m + t.1 < offD + 4 * dCnt := by omega
      simp only [c0, c1, c2, c3, c4, c5, c6, c7, hlt8, ↓reduceIte, ↓reduceDIte,
        RedVert.t2DummyElemLeaf.injEq]
      have hsub : offD + 4 * dCnt + (3 * d.1 + s.1) * m + t.1 - (offD + 4 * dCnt) =
          (3 * d.1 + s.1) * m + t.1 := by omega
      have hdiv : ((3 * d.1 + s.1) * m + t.1) / m = 3 * d.1 + s.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
      have hmod : ((3 * d.1 + s.1) * m + t.1) % m = t.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      refine ⟨?_, ?_, ?_⟩ <;> apply Fin.ext <;> simp only [hsub, hdiv, hmod] <;> omega
    | _ => rw [redTree2_verts, mem_redTree2Verts] at hv; simp at hv
  · intro u hu
    rw [hL_len] at hu
    dsimp only [g]
    by_cases h0 : u = 0
    · simp only [h0, ↓reduceIte, f]
    simp only [h0, ↓reduceIte]
    by_cases h1 : u = 1
    · simp only [h1, ↓reduceIte, f]
    simp only [h1, ↓reduceIte]
    by_cases h2 : u < 2 + m
    · simp only [h2, ↓reduceDIte, f]; omega
    simp only [h2, ↓reduceDIte]
    by_cases h3 : u < 2 + 2 * m
    · simp only [h3, ↓reduceDIte, f]; omega
    simp only [h3, ↓reduceDIte]
    by_cases h4 : u < 2 + 3 * m
    · simp only [h4, ↓reduceDIte, f]; omega
    simp only [h4, ↓reduceDIte]
    by_cases h5 : u < offD
    · simp only [h5, ↓reduceDIte, f]
      have hdm := Nat.div_add_mod (u - (2 + 3 * m)) m
      rw [Nat.mul_comm] at hdm; omega
    simp only [h5, ↓reduceDIte]
    by_cases h6 : u < offD + dCnt
    · simp only [h6, ↓reduceDIte, f]; omega
    simp only [h6, ↓reduceDIte]
    by_cases h7 : u < offD + 4 * dCnt
    · simp only [h7, ↓reduceDIte, f]; omega
    simp only [h7, ↓reduceDIte]
    by_cases h8 : u < offD + 4 * dCnt + 3 * dCnt * m
    · simp only [h8, ↓reduceDIte, f]
      have hdm1 := Nat.div_add_mod (u - (offD + 4 * dCnt)) m
      have hdm2 := Nat.div_add_mod ((u - (offD + 4 * dCnt)) / m) 3
      have hmul : (3 * ((u - (offD + 4 * dCnt)) / m / 3) +
          (u - (offD + 4 * dCnt)) / m % 3) * m + (u - (offD + 4 * dCnt)) % m =
          u - (offD + 4 * dCnt) := by
        rw [hdm2, Nat.mul_comm, hdm1]
      omega
    · dsimp only [offD] at h8; omega
  · intro v hv hvr
    cases v with
    | topRoot => simp [T] at hvr
    | mainRoot => simp [T, f]
    | t2ElemRoot i => simp [T, f]; omega
    | t2ElemSplit i => simp [T, f]; omega
    | t2ElemSplitLeaf i => simp [T, f]; omega
    | t2ElemLeaf i t =>
      by_cases ht : t = i <;>
        (simp only [T, redTree2_parent, redTree2Parent_t2ElemLeaf, ht, ↓reduceIte, f]; omega)
    | t2DummyRoot d => simp [T, f, offD]; omega
    | t2DummyElemRoot d s => have := d.2; simp [T, f]; omega
    | t2DummyElemLeaf d s t => simp [T, f]; omega
    | _ => rw [redTree2_verts, mem_redTree2Verts] at hv; simp at hv
  · intro v hv hvr
    cases v with
    | topRoot => simp [T] at hvr
    | mainRoot =>
      have hlt : f RedVert.mainRoot - 1 < L.length := by rw [hL_len]; simp [f]
      have hval : L[f RedVert.mainRoot - 1]'hlt = (0, 1) := by
        rw [← list_getD_eq L (0, 0) hlt]
        rfl
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp [T]
    | t2ElemRoot i =>
      have hi : i.1 < m := i.2
      have hlt : f (RedVert.t2ElemRoot i) - 1 < L.length := by rw [hL_len]; simp [f]; omega
      have hval : L[f (RedVert.t2ElemRoot i) - 1]'hlt = (1, 1) := by
        have h1 : L[f (RedVert.t2ElemRoot i) - 1]'hlt = c1[i.1]'(by rw [hl1]; exact hi) := by
          simp only [L, hL_def]
          rw [List.getElem_append_left
            (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, f]; omega)]
          rw [List.getElem_append_left
            (by simp [hl0, hl1, hl2, hl3, hl4, hl5, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, f, hi])]
          rw [List.getElem_append_right (by simp [hl0, f])]
          congr 1; simp [hl0, f]
        rw [h1]; simp only [c1, List.getElem_map]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp [T]
    | t2ElemSplit i =>
      have hi : i.1 < m := i.2
      have hlt : f (RedVert.t2ElemSplit i) - 1 < L.length := by rw [hL_len]; simp [f]; omega
      have hval : L[f (RedVert.t2ElemSplit i) - 1]'hlt = (2 + i.1, i.1 + 1) := by
        have h1 : L[f (RedVert.t2ElemSplit i) - 1]'hlt = c2[i.1]'(by rw [hl2]; exact hi) := by
          simp only [L, hL_def]
          rw [List.getElem_append_left
            (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, f]; omega)]
          rw [List.getElem_append_left
            (by simp [hl0, hl1, hl2, hl3, hl4, hl5, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, f]; omega)]
          rw [List.getElem_append_right (by simp [hl0, hl1, f]; omega)]
          congr 1; simp [hl0, hl1, f]; omega
        rw [h1]; simp only [c2, List.getElem_map, List.getElem_range]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp [T]
    | t2ElemSplitLeaf i =>
      have hi : i.1 < m := i.2
      have hlt : f (RedVert.t2ElemSplitLeaf i) - 1 < L.length := by rw [hL_len]; simp [f]; omega
      have hval : L[f (RedVert.t2ElemSplitLeaf i) - 1]'hlt = (2 + m + i.1, 1) := by
        have h1 : L[f (RedVert.t2ElemSplitLeaf i) - 1]'hlt = c3[i.1]'(by rw [hl3]; exact hi) := by
          simp only [L, hL_def]
          rw [List.getElem_append_left
            (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, f]; omega)]
          rw [List.getElem_append_left
            (by simp [hl0, hl1, hl2, hl3, hl4, hl5, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, hl4, f]; omega)]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2, hl3, f]; omega)]
          rw [List.getElem_append_right (by simp [hl0, hl1, hl2, f]; omega)]
          congr 1; simp [hl0, hl1, hl2, f]; omega
        rw [h1]; simp only [c3, List.getElem_map, List.getElem_range]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp [T]
    | t2ElemLeaf i t =>
      have hi : i.1 < m := i.2; have ht : t.1 < m := t.2
      have hbd := mul_bound_lt hi ht
      have hlt : f (RedVert.t2ElemLeaf i t) - 1 < L.length := by
        rw [hL_len]; simp only [f]; omega
      have hval : L[f (RedVert.t2ElemLeaf i t) - 1]'hlt =
          if t.1 == i.1 then (2 + m + i.1, i.1 + 1) else (2 + i.1, 2 * (t.1 + 1)) := by
        have h1 : L[f (RedVert.t2ElemLeaf i t) - 1]'hlt =
            c4[i.1 * m + t.1]'(by rw [hl4]; exact hbd) := by
          simp only [L, hL_def]
          rw [List.getElem_append_left
            (by simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, f]; omega)]
          rw [List.getElem_append_left
            (by simp [hl0, hl1, hl2, hl3, hl4, hl5, f]; omega)]
          rw [List.getElem_append_left
            (by simp [hl0, hl1, hl2, hl3, hl4, f]; omega)]
          rw [List.getElem_append_right (by simp [hl0, hl1, hl2, hl3, f]; omega)]
          congr 1; simp [hl0, hl1, hl2, hl3, f]; omega
        rw [h1]
        have hfm := flatMap_range_getElem m m (fun i' ↦ (List.range m).map fun t' ↦
          if t' == i' then (2 + m + i', i' + 1) else (2 + i', 2 * (t' + 1)))
          (fun _ _ ↦ by simp) hi ht (by rw [hl4]; exact hbd)
        dsimp only [c4]
        rw [hfm, List.getElem_map, List.getElem_range]
      have hbeq : (t.1 == i.1) = decide (t = i) := by
        apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval, hbeq]; by_cases hteq : t = i <;> simp [hteq, f, T]
      · rw [hval]; split_ifs <;> omega
      · rw [hval, hbeq]
        by_cases hteq : t = i
        · simp [hteq, T]
        · simp only [hteq, decide_false, Bool.false_eq_true, ↓reduceIte, T, redTree2_weight,
            redTree2Weight_t2ElemLeaf]
          push_cast; ring
    | t2DummyRoot d =>
      have hd := d.2
      have hlt : f (RedVert.t2DummyRoot d) - 1 < L.length := by rw [hL_len]; simp [f, offD]; omega
      have hval : L[f (RedVert.t2DummyRoot d) - 1]'hlt = (1, 1) := by
        have h1 : L[f (RedVert.t2DummyRoot d) - 1]'hlt = c5[d.1]'(by rw [hl5]; exact hd) := by
          simp only [L, hL_def]
          have hlt6 : f (RedVert.t2DummyRoot d) - 1 <
              (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6).length := by
            simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, f, offD]; omega
          have hlt5 : f (RedVert.t2DummyRoot d) - 1 <
              (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5).length := by
            simp [hl0, hl1, hl2, hl3, hl4, hl5, f, offD]; omega
          have hge4 : (c0 ++ c1 ++ c2 ++ c3 ++ c4).length ≤ f (RedVert.t2DummyRoot d) - 1 := by
            simp [hl0, hl1, hl2, hl3, hl4, f, offD]; omega
          rw [List.getElem_append_left hlt6, List.getElem_append_left hlt5,
            List.getElem_append_right hge4]
          congr 1; simp [hl0, hl1, hl2, hl3, hl4, f, offD]; omega
        rw [h1]; simp only [c5, List.getElem_map]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp [T]
    | t2DummyElemRoot d s =>
      have hd := d.2; have hs := s.2
      have hlt : f (RedVert.t2DummyElemRoot d s) - 1 < L.length := by
        rw [hL_len]; simp [f, offD, dCnt]; omega
      have hval : L[f (RedVert.t2DummyElemRoot d s) - 1]'hlt = (offD + d.1, 1) := by
        have h1 : L[f (RedVert.t2DummyElemRoot d s) - 1]'hlt =
            c6[d.1 * 3 + s.1]'(by rw [hl6]; omega) := by
          simp only [L, hL_def]
          have hlt6 : f (RedVert.t2DummyElemRoot d s) - 1 <
              (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6).length := by
            simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, f, offD, dCnt]; omega
          have hge5 : (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5).length ≤
              f (RedVert.t2DummyElemRoot d s) - 1 := by
            simp [hl0, hl1, hl2, hl3, hl4, hl5, f, offD, dCnt]; omega
          rw [List.getElem_append_left hlt6, List.getElem_append_right hge5]
          congr 1; simp [hl0, hl1, hl2, hl3, hl4, hl5, f, offD, dCnt]; omega
        rw [h1]
        have hfm := flatMap_range_getElem dCnt 3
          (fun d' ↦ (List.range 3).map fun _ ↦ (offD + d', 1))
          (fun _ _ ↦ by simp) hd hs (by rw [hl6]; omega)
        dsimp only [c6]
        rw [hfm, List.getElem_map]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp [T]
    | t2DummyElemLeaf d s t =>
      have hd : d.1 < dCnt := d.2; have hs := s.2; have ht : t.1 < m := t.2
      have hbd := mul3_bound_lt hd hs ht
      have hidx_eq : (3 * d.1 + s.1) * m = d.1 * (3 * m) + s.1 * m := by ring
      have hlt : f (RedVert.t2DummyElemLeaf d s t) - 1 < L.length := by
        rw [hL_len]; simp only [f, offD]; omega
      have hidx7 : d.1 * (3 * m) + (s.1 * m + t.1) < c7.length := by rw [hl7]; omega
      have hval : L[f (RedVert.t2DummyElemLeaf d s t) - 1]'hlt =
          (offD + dCnt + 3 * d.1 + s.1, 2 * (t.1 + 1)) := by
        have h1 : L[f (RedVert.t2DummyElemLeaf d s t) - 1]'hlt =
            c7[d.1 * (3 * m) + (s.1 * m + t.1)]'hidx7 := by
          simp only [L, hL_def]
          have hge6 : (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6).length ≤
              f (RedVert.t2DummyElemLeaf d s t) - 1 := by
            simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, f, offD, dCnt]; omega
          rw [List.getElem_append_right hge6]
          congr 1
          simp only [List.length_append, hl0, hl1, hl2, hl3, hl4, hl5, hl6, f, offD, dCnt]
          omega
        rw [h1]
        have hinner_len : ∀ d' < dCnt, ((List.range 3).flatMap fun s' ↦
            (List.range m).map fun t' ↦ (offD + dCnt + 3 * d' + s', 2 * (t' + 1))).length =
            3 * m := fun d' _ ↦ flatMap_range_length 3 m _ (fun _ _ ↦ by simp)
        have hst_lt : s.1 * m + t.1 < 3 * m := mul_bound_lt hs ht
        have hfm1 := flatMap_range_getElem dCnt (3 * m) _ hinner_len hd hst_lt hidx7
        have hfm2 := flatMap_range_getElem 3 m
          (fun s' ↦ (List.range m).map fun t' ↦ (offD + dCnt + 3 * d.1 + s', 2 * (t' + 1)))
          (fun _ _ ↦ by simp) hs ht (by
            have := flatMap_range_length 3 m
              (fun s' ↦ (List.range m).map fun t' ↦ (offD + dCnt + 3 * d.1 + s', 2 * (t' + 1)))
              (fun _ _ ↦ by simp)
            omega)
        dsimp only [c7]
        rw [hfm1, hfm2, List.getElem_map, List.getElem_range]
      refine ⟨hlt, ?_, ?_, ?_⟩
      · rw [hval]; simp [f, T]
      · rw [hval]; omega
      · rw [hval]; simp only [T, redTree2_weight, redTree2Weight_t2DummyElemLeaf]; push_cast; ring
    | _ => rw [redTree2_verts, mem_redTree2Verts] at hv; simp at hv

end RawGadgetIsos

/-! ### Exact equivalence `reduceX3C C ∈ MergeTreeEditDecision ↔ C ∈ ThreeExactCover` -/

private theorem card_universe_eq_three_mul_of_isExactCover {C : List (List ℕ)}
    (htrip : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) {D : Finset (List ℕ)} (hD : IsExactCover C D) :
    (dedupList C.flatten).length = 3 * D.card ∧ D.card ≤ C.length := by
  have hU_nd := dedupList_nodup C.flatten
  have hpart : (dedupList C.flatten).toFinset = D.biUnion List.toFinset := by
    ext u
    rw [List.mem_toFinset, dedupList_mem_iff, Finset.mem_biUnion]
    constructor
    · intro hu
      have hcard1 := hD.2 u hu
      obtain ⟨S, hS⟩ := Finset.card_pos.mp (by omega : 0 < (D.filter (u ∈ ·)).card)
      rw [Finset.mem_filter] at hS
      exact ⟨S, hS.1, List.mem_toFinset.mpr hS.2⟩
    · rintro ⟨S, hSD, huS⟩
      exact List.mem_flatten.mpr ⟨S, hD.1 S hSD, List.mem_toFinset.mp huS⟩
  have hdisj : (D : Set (List ℕ)).PairwiseDisjoint List.toFinset := by
    intro S₁ hS₁ S₂ hS₂ hne
    change Disjoint S₁.toFinset S₂.toFinset
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hu_fl : u ∈ C.flatten :=
      List.mem_flatten.mpr ⟨S₁, hD.1 S₁ hS₁, List.mem_toFinset.mp hu₁⟩
    have hcard1 := hD.2 u hu_fl
    have hsub : ({S₁, S₂} : Finset (List ℕ)) ⊆ D.filter (u ∈ ·) := by
      intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX
      · exact Finset.mem_filter.mpr ⟨hS₁, List.mem_toFinset.mp hu₁⟩
      · rw [Finset.mem_singleton.mp hX]
        exact Finset.mem_filter.mpr ⟨hS₂, List.mem_toFinset.mp hu₂⟩
    have h2 : 2 ≤ (D.filter (u ∈ ·)).card := by
      calc 2 = ({S₁, S₂} : Finset (List ℕ)).card := (Finset.card_pair hne).symm
        _ ≤ (D.filter (u ∈ ·)).card := Finset.card_le_card hsub
    omega
  have hcard_eq : (dedupList C.flatten).length = 3 * D.card := by
    rw [← List.toFinset_card_of_nodup hU_nd, hpart, Finset.card_biUnion hdisj]
    have h3 : ∀ S ∈ D, S.toFinset.card = 3 := fun S hS ↦ by
      have ht := htrip S (hD.1 S hS)
      rw [List.toFinset_card_of_nodup ht.2, ht.1]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hD_le : D.card ≤ C.length := by
    have hsub : D ⊆ C.toFinset := fun S hS ↦ List.mem_toFinset.mpr (hD.1 S hS)
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le C)
  exact ⟨hcard_eq, hD_le⟩

private theorem hasExactCover_iff_exists_isExactCover {C : List (List ℕ)} {k : ℕ}
    (htrip : ∀ S ∈ C, S.length = 3 ∧ S.Nodup)
    (hm : (dedupList C.flatten).length = 3 * k) :
    let U := dedupList C.flatten
    let n := C.length
    let S : Fin n → Fin 3 → Fin (3 * k) := fun j s ↦
      ⟨elemIndex C U j.1 s.1, elemIndex_lt_three_mul htrip hm j s⟩
    HasExactCover S ↔ ∃ D : Finset (List ℕ), IsExactCover C D := by
  intro U n S
  have hU_nd : U.Nodup := dedupList_nodup C.flatten
  have hS_val : ∀ (j : Fin n) (s : Fin 3),
      U[(S j s).1]'(by rw [hm]; exact (S j s).2) =
        (C[j.1]'j.2)[s.1]'(by rw [(htrip _ (List.getElem_mem j.2)).1]; exact s.2) := by
    intro j s
    have hlen3 := (htrip _ (List.getElem_mem j.2)).1
    have helem : elemIndex C U j.1 s.1 = U.idxOf ((C[j.1]'j.2)[s.1]'(by omega)) :=
      elemIndex_getElem j.2 (by omega)
    have hidx_lt : U.idxOf ((C[j.1]'j.2)[s.1]'(by omega)) < U.length := by
      rw [← helem, hm]; exact (S j s).2
    simpa only [S, helem] using List.getElem_idxOf hidx_lt
  constructor
  · rintro ⟨I, hI_card, hI_cov⟩
    let D : Finset (List ℕ) := I.image fun j : Fin n ↦ C[j.1]'j.2
    refine ⟨D, fun L hL ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hL
      exact List.getElem_mem j.2
    · have huU : u ∈ U := (dedupList_mem_iff C.flatten u).mpr hu
      have hidx_lt : U.idxOf u < 3 * k := hm ▸ List.idxOf_lt_length_iff.mpr huU
      let i : Fin (3 * k) := ⟨U.idxOf u, hidx_lt⟩
      have hUi : U[i.1]'(by rw [hm]; exact i.2) = u := List.getElem_idxOf (by rw [hm]; exact i.2)
      obtain ⟨⟨j₀, s₀⟩, ⟨hj₀, hSj₀⟩, huniq⟩ := hI_cov i
      let L₀ := C[j₀.1]'j₀.2
      have hL₀_mem : L₀ ∈ D := Finset.mem_image_of_mem _ hj₀
      have hu_L₀ : u ∈ L₀ := by
        have hv := hS_val j₀ s₀
        rw [hSj₀, hUi] at hv
        rw [hv]
        exact List.getElem_mem _
      have hfilt_eq : D.filter (u ∈ ·) = {L₀} := by
        ext L
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hLD, huL⟩
          obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hLD
          obtain ⟨s, hs_lt, hse⟩ := List.getElem_of_mem huL
          have hlen3 := (htrip _ (List.getElem_mem j.2)).1
          let sf : Fin 3 := ⟨s, by omega⟩
          have hSjs : S j sf = i := by
            apply Fin.ext
            have h1 := hS_val j sf
            have h2 : (C[j.1]'j.2)[sf.1]'(by omega) = u := hse
            rw [h2] at h1
            exact (List.Nodup.getElem_inj_iff hU_nd).mp (h1.trans hUi.symm)
          have hpair_eq : (j, sf) = (j₀, s₀) := huniq (j, sf) ⟨hjI, hSjs⟩
          have hj_eq : j = j₀ := congrArg Prod.fst hpair_eq
          subst hj_eq; rfl
        · rintro rfl; exact ⟨hL₀_mem, hu_L₀⟩
      rw [hfilt_eq, Finset.card_singleton]
  · rintro ⟨D, hD⟩
    have hcard_D := (card_universe_eq_three_mul_of_isExactCover htrip hD).1
    have hD_card : D.card = k := by omega
    have hex_idx : ∀ L ∈ D, ∃ j : Fin n, C[j.1]'j.2 = L := fun L hL ↦ by
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hD.1 L hL)
      exact ⟨⟨j, hj⟩, hje⟩
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨∅, by simp, fun i ↦ Fin.elim0 i⟩
    · have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨L_wit, hL_wit⟩ := hD_ne
      have hn_pos : 0 < n := List.length_pos_of_mem (hD.1 L_wit hL_wit)
      let φ : List ℕ → Fin n := fun L ↦
        @dite _ (∃ j : Fin n, C[j.1]'j.2 = L) (Classical.propDecidable _)
          (fun h ↦ h.choose) (fun _ ↦ ⟨0, hn_pos⟩)
      have hφ_eq : ∀ L ∈ D, C[(φ L).1]'(φ L).2 = L := fun L hL ↦ by
        have hex := hex_idx L hL
        simp only [φ, hex, ↓reduceDIte]
        exact hex.choose_spec
      have hφ_inj : Set.InjOn φ ↑D := fun L₁ hL₁ L₂ hL₂ heq ↦ by
        rw [← hφ_eq L₁ hL₁, ← hφ_eq L₂ hL₂, heq]
      let I : Finset (Fin n) := D.image φ
      have hI_card : I.card = k := by
        rw [Finset.card_image_of_injOn hφ_inj, hD_card]
      refine ⟨I, hI_card, fun i ↦ ?_⟩
      let u := U[i.1]'(by rw [hm]; exact i.2)
      have hu_fl : u ∈ C.flatten := (dedupList_mem_iff C.flatten u).mp (List.getElem_mem _)
      have hfilt1 := hD.2 u hu_fl
      obtain ⟨L₀, hL₀_eq⟩ := Finset.card_eq_one.mp hfilt1
      have hL₀_mem : L₀ ∈ D ∧ u ∈ L₀ := by
        have hmem := hL₀_eq.symm ▸ Finset.mem_singleton_self L₀
        rw [Finset.mem_filter] at hmem
        exact hmem
      have hL₀_trip := htrip L₀ (hD.1 L₀ hL₀_mem.1)
      obtain ⟨s₀, hs₀_lt, hs₀_eq⟩ := List.getElem_of_mem hL₀_mem.2
      let j₀ : Fin n := φ L₀
      let s₀f : Fin 3 := ⟨s₀, by omega⟩
      have hS0 : S j₀ s₀f = i := by
        apply Fin.ext
        have h1 := hS_val j₀ s₀f
        have h2 : (C[j₀.1]'j₀.2)[s₀f.1]'(by rw [(htrip _ (List.getElem_mem j₀.2)).1]; exact s₀f.2) =
            u := by
          have hCeq : C[j₀.1]'j₀.2 = L₀ := hφ_eq L₀ hL₀_mem.1
          simpa only [hCeq, s₀f] using hs₀_eq
        rw [h2] at h1
        exact (List.Nodup.getElem_inj_iff hU_nd).mp h1
      refine ⟨(j₀, s₀f), ⟨Finset.mem_image_of_mem φ hL₀_mem.1, hS0⟩, ?_⟩
      rintro ⟨j, s⟩ ⟨hjI, hSjs⟩
      obtain ⟨L, hLD, rfl⟩ := Finset.mem_image.mp hjI
      have huL : u ∈ L := by
        have h1 := hS_val (φ L) s
        rw [hSjs] at h1
        have hCeq : C[(φ L).1]'(φ L).2 = L := hφ_eq L hLD
        have hmem : (C[(φ L).1]'(φ L).2)[s.1]'(by
            rw [(htrip _ (List.getElem_mem (φ L).2)).1]; exact s.2) ∈ C[(φ L).1]'(φ L).2 :=
          List.getElem_mem _
        rw [← h1, hCeq] at hmem
        exact hmem
      have hL_eq : L = L₀ := by
        have hm' : L ∈ D.filter (u ∈ ·) := Finset.mem_filter.mpr ⟨hLD, huL⟩
        rw [hL₀_eq, Finset.mem_singleton] at hm'
        exact hm'
      subst hL_eq
      have hs_eq : s = s₀f := by
        have h1 := hS_val j₀ s
        rw [hSjs] at h1
        have h2 := hS_val j₀ s₀f
        rw [hS0] at h2
        have hnd_L : (C[j₀.1]'j₀.2).Nodup := (htrip _ (List.getElem_mem j₀.2)).2
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_L).mp (h1.symm.trans h2))
      rw [hs_eq]

/-- **Reduction Equivalence (`main.tex:846`)**: `reduceX3C C` is a yes-instance of
`MergeTreeEditDecision` if and only if `C` is a yes-instance of `ThreeExactCover`. -/
theorem reduceX3C_mem_iff (C : List (List ℕ)) :
    reduceX3C C ∈ MergeTreeEditDecision ↔ C ∈ ThreeExactCover := by
  by_cases hall : C.all isTripleBool = true
  · have htrip : ∀ S ∈ C, S.length = 3 ∧ S.Nodup := fun S hS ↦
      (isTripleBool_iff S).mp (List.all_eq_true.mp hall S hS)
    set U := dedupList C.flatten
    set m := U.length
    set n := C.length
    by_cases hm0 : m = 0
    · rw [reduceX3C_of_zero hall hm0]
      simp only [yesMergeTreeInstance_mem, true_iff]
      have hC_nil : C = [] := by
        cases hC : C with
        | nil => rfl
        | cons S rest =>
          have hlen3 := (htrip S (by simp [hC])).1
          have hne : S ≠ [] := fun h ↦ by simp [h] at hlen3
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil S hne
          have hxU : x ∈ U := (dedupList_mem_iff C.flatten x).mpr
            (List.mem_flatten.mpr ⟨S, by simp [hC], hx⟩)
          have hpos := List.length_pos_of_mem hxU
          omega
      refine ⟨htrip, ∅, fun _ h ↦ absurd h (Finset.notMem_empty _), fun u hu ↦ ?_⟩
      simp [hC_nil] at hu
    · by_cases hmod : m % 3 = 0
      · set k := m / 3
        have hm_eq : m = 3 * k := by omega
        have hk1 : 1 ≤ k := by omega
        by_cases hkn : k ≤ n
        · by_cases hn1 : n = 1
          · rw [reduceX3C_of_one hall hm0 hmod hkn hn1]
            simp only [yesMergeTreeInstance_mem, true_iff]
            obtain ⟨S₀, hC_eq⟩ := List.length_eq_one_iff.mp hn1
            refine ⟨htrip, {S₀}, fun X hX ↦ ?_, fun u hu ↦ ?_⟩
            · rw [Finset.mem_singleton.mp hX, hC_eq]; simp
            · rw [hC_eq, List.flatten_cons, List.flatten_nil, List.append_nil] at hu
              simp [Finset.filter_singleton, hu]
          · rw [reduceX3C_main hall hm0 hmod hkn hn1]
            have hn2 : 2 ≤ n := by omega
            obtain ⟨hL1, ⟨e1⟩⟩ := rawRedTree1_iso hk1 hn2 htrip hm_eq
            obtain ⟨hL2, ⟨e2⟩⟩ := rawRedTree2_iso hk1
            let S : Fin n → Fin 3 → Fin (3 * k) := fun j s ↦
              ⟨elemIndex C U j.1 s.1, elemIndex_lt_three_mul htrip hm_eq j s⟩
            have hdist_eq : editDist ((rawRedTree1 C U k).toEdgeMergeTree hL1)
                ((rawRedTree2 k n).toEdgeMergeTree hL2) =
                editDist (redTree1 k n hk1 hn2 S) (redTree2 k n hk1) :=
              editDist_eq_of_iso_pair e1 e2
            have hcast : ((3 * n - 2 * k : ℕ) : ℝ) = 3 * (n : ℝ) - 2 * (k : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            calc ((rawRedTree1 C U k, rawRedTree2 k n), 3 * n - 2 * k) ∈ MergeTreeEditDecision
                ↔ editDist ((rawRedTree1 C U k).toEdgeMergeTree hL1)
                    ((rawRedTree2 k n).toEdgeMergeTree hL2) ≤ ((3 * n - 2 * k : ℕ) : ℝ) := by
                  rw [mem_mergeTreeEditDecision]
                  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hL1, hL2, h⟩⟩
              _ ↔ editDist (redTree1 k n hk1 hn2 S) (redTree2 k n hk1) ≤
                    3 * (n : ℝ) - 2 * (k : ℝ) := by rw [hdist_eq, hcast]
              _ ↔ HasExactCover S := editDist_redTree_le_iff hk1 hn2 hkn S
              _ ↔ ∃ D : Finset (List ℕ), IsExactCover C D :=
                  hasExactCover_iff_exists_isExactCover htrip hm_eq
              _ ↔ C ∈ ThreeExactCover := by
                  simp only [ThreeExactCover, Set.mem_ofPred_eq]
                  exact ⟨fun h ↦ ⟨htrip, h⟩, fun h ↦ h.2⟩
        · rw [reduceX3C_of_gt hall hm0 hmod (Nat.lt_of_not_ge hkn)]
          simp only [noMergeTreeInstance_notMem, false_iff]
          rintro ⟨_, D, hD⟩
          have ⟨h1, h2⟩ := card_universe_eq_three_mul_of_isExactCover htrip hD
          change m = 3 * D.card at h1
          change D.card ≤ n at h2
          omega
      · rw [reduceX3C_of_mod_ne_zero hall hm0 hmod]
        simp only [noMergeTreeInstance_notMem, false_iff]
        rintro ⟨_, D, hD⟩
        have h1 := (card_universe_eq_three_mul_of_isExactCover htrip hD).1
        change m = 3 * D.card at h1
        omega
  · have hall_f : C.all isTripleBool = false := Bool.eq_false_iff.mpr hall
    rw [reduceX3C_of_not_all hall_f]
    simp only [noMergeTreeInstance_notMem, false_iff]
    rintro ⟨htrip, _⟩
    have htrue : C.all isTripleBool = true :=
      List.all_eq_true.mpr fun S hS ↦ (isTripleBool_iff S).mpr (htrip S hS)
    rw [htrue] at hall_f
    exact Bool.noConfusion hall_f

/-! ### Main NP-Completeness Theorems (`main.tex:643-645, 868`) -/

/-- Polynomial-time many-one reduction from `ThreeExactCover` to `MergeTreeEditDecision`. -/
theorem polyTimeReducible_threeExactCover_mergeTreeEditDecision :
    PolyTimeReducible encNatSetList encMergeTreeEditInstance
      ThreeExactCover MergeTreeEditDecision :=
  ⟨reduceX3C, computableInPolyTime_reduceX3C, fun C ↦ (reduceX3C_mem_iff C).symm⟩

/-- **NP-Hardness (`main.tex:643-645`)**: the unconstrained deformation-based merge tree edit
distance decision problem is NP-hard. -/
theorem mergeTreeEditDecision_npHard :
    NPHard encMergeTreeEditInstance MergeTreeEditDecision :=
  ThreeExactCover_npHard.trans polyTimeReducible_threeExactCover_mergeTreeEditDecision

/-- **Theorem 1 (`main.tex:643-645, 868`)**: computing the unconstrained deformation-based edit
distance between edge-labeled merge trees is NP-complete. -/
theorem mergeTreeEditDecision_npComplete :
    NPComplete encMergeTreeEditInstance MergeTreeEditDecision :=
  ⟨mergeTreeEditDecision_mem_NP, mergeTreeEditDecision_npHard⟩

end Papers.arxiv_2308_08484
