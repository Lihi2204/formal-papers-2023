module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Dürr, Mathieu Mari, Ulrike
   Schmidt-Kraepelin, "On price-induced minmax matchings", arXiv:2302.11902,
   https://arxiv.org/abs/2302.11902. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11902.Keepable

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dynamic Edge Labeling and Refinement Characterization (Section 2, Lemma 2)

Formalization of Lemma 2 (`lem:refinement`, `main.tex:289-323`) of *On price-induced minmax
matchings* (Christoph Dürr, Mathieu Mari, Ulrike Schmidt-Kraepelin, `arXiv:2302.11902`):
characterizing keepable edge sets via iterative refinement of dynamic edge labels by a sequence
of vertex subsets $B_1, \ldots, B_b$.

## Main results

- `isKeepable_iff_exists_refinement` (`lem:refinement`): in a finite graph `G`, an edge subset
  `S ⊆ E(G)` is keepable iff there exists a sequence of vertex subsets `Bs` such that `S` equals
  `keptEdges G Bs` (the temporarily and definitely kept edges after refining by `Bs`).
-/

public section

namespace Papers.arxiv_2302_11902

open SimpleGraph

section RefinementCharacterization

variable {V : Type*}

private noncomputable def partIdx {m : ℕ} (A : Fin (2 * m) → Set V)
    (hA : IsOrderedPartition A) (v : V) : Fin (2 * m) :=
  (existsUnique_mem_of_isOrderedPartition hA v).choose

private lemma mem_partIdx {m : ℕ} (A : Fin (2 * m) → Set V) (hA : IsOrderedPartition A) (v : V) :
    v ∈ A (partIdx A hA v) :=
  (existsUnique_mem_of_isOrderedPartition hA v).choose_spec.1

private lemma partIdx_eq_of_mem {m : ℕ} {A : Fin (2 * m) → Set V} (hA : IsOrderedPartition A)
    {v : V} {i : Fin (2 * m)} (hv : v ∈ A i) : partIdx A hA v = i :=
  ((existsUnique_mem_of_isOrderedPartition hA v).choose_spec.2 i hv).symm

private noncomputable def partLabel {m : ℕ} (A : Fin (2 * m) → Set V)
    (hA : IsOrderedPartition A) : Sym2 V → EdgeLabel :=
  Sym2.lift ⟨fun u v ↦
    let lo := min (partIdx A hA u).val (partIdx A hA v).val
    let hi := max (partIdx A hA u).val (partIdx A hA v).val
    if lo % 2 = 1 then .evicted
    else if hi = lo + 1 then .tempKept
    else .defKept,
    fun u v ↦ by
      dsimp only
      rw [min_comm, max_comm]⟩

private lemma partLabel_mk {m : ℕ} (A : Fin (2 * m) → Set V) (hA : IsOrderedPartition A)
    (u v : V) :
    partLabel A hA s(u, v) =
      let lo := min (partIdx A hA u).val (partIdx A hA v).val
      let hi := max (partIdx A hA u).val (partIdx A hA v).val
      if lo % 2 = 1 then .evicted
      else if hi = lo + 1 then .tempKept
      else .defKept :=
  rfl

private lemma partLabel_ne_evicted_iff {m : ℕ} (A : Fin (2 * m) → Set V)
    (hA : IsOrderedPartition A) (u v : V) :
    partLabel A hA s(u, v) ≠ .evicted ↔
      Odd ((min (partIdx A hA u) (partIdx A hA v)).val + 1) := by
  rw [partLabel_mk]
  dsimp only
  have hmin : (min (partIdx A hA u) (partIdx A hA v)).val =
      min (partIdx A hA u).val (partIdx A hA v).val := by
    rcases le_total (partIdx A hA u) (partIdx A hA v) with h | h
    · rw [min_eq_left h, min_eq_left (show (partIdx A hA u).val ≤ (partIdx A hA v).val from h)]
    · rw [min_eq_right h, min_eq_right (show (partIdx A hA v).val ≤ (partIdx A hA u).val from h)]
  rw [hmin, Nat.odd_iff]
  split_ifs with h1 h2
  · simp only [ne_eq, not_true_eq_false, false_iff]; omega
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]; omega
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]; omega

private def refinePartition {m : ℕ} (A : Fin (2 * m) → Set V) (B : Set V) :
    Fin (2 * (2 * m)) → Set V := fun q ↦
  let i := q.val / 4
  match q.val % 4 with
  | 0 => A ⟨2 * i, by omega⟩ \ B
  | 1 => A ⟨2 * i + 1, by omega⟩ ∩ B
  | 2 => A ⟨2 * i, by omega⟩ ∩ B
  | _ => A ⟨2 * i + 1, by omega⟩ \ B

private lemma isOrderedPartition_refinePartition {m : ℕ} {A : Fin (2 * m) → Set V}
    (hA : IsOrderedPartition A) (B : Set V) :
    IsOrderedPartition (refinePartition A B) := by
  have hAdisj := (isOrderedPartition_iff.mp hA).1
  rw [isOrderedPartition_iff]
  constructor
  · intro q₁ q₂ hne
    rw [Set.disjoint_left]
    intro v hv1 hv2
    have hdisj : ∀ a b : Fin (2 * m), a.val ≠ b.val → v ∈ A a → v ∈ A b → False :=
      fun a b hab ha hb ↦ Set.disjoint_left.mp (hAdisj (fun h ↦ hab (congrArg Fin.val h))) ha hb
    have hneVal : q₁.val ≠ q₂.val := fun h ↦ hne (Fin.ext h)
    dsimp only [refinePartition] at hv1 hv2
    have hmod1 : q₁.val % 4 = 0 ∨ q₁.val % 4 = 1 ∨ q₁.val % 4 = 2 ∨ q₁.val % 4 = 3 := by omega
    have hmod2 : q₂.val % 4 = 0 ∨ q₂.val % 4 = 1 ∨ q₂.val % 4 = 2 ∨ q₂.val % 4 = 3 := by omega
    rcases hmod1 with r1 | r1 | r1 | r1 <;> rcases hmod2 with r2 | r2 | r2 | r2
    all_goals
      rw [r1] at hv1
      rw [r2] at hv2
    · exact hdisj _ _ (by dsimp only; omega) hv1.1 hv2.1
    · exact hv1.2 hv2.2
    · exact hv1.2 hv2.2
    · exact hdisj _ _ (by dsimp only; omega) hv1.1 hv2.1
    · exact hv2.2 hv1.2
    · exact hdisj _ _ (by dsimp only; omega) hv1.1 hv2.1
    · exact hdisj _ _ (by dsimp only; omega) hv1.1 hv2.1
    · exact hv2.2 hv1.2
    · exact hv2.2 hv1.2
    · exact hdisj _ _ (by dsimp only; omega) hv1.1 hv2.1
    · exact hdisj _ _ (by dsimp only; omega) hv1.1 hv2.1
    · exact hv2.2 hv1.2
    · exact hdisj _ _ (by dsimp only; omega) hv1.1 hv2.1
    · exact hv1.2 hv2.2
    · exact hv1.2 hv2.2
    · exact hdisj _ _ (by dsimp only; omega) hv1.1 hv2.1
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨j, hj, -⟩ := existsUnique_mem_of_isOrderedPartition hA v
    by_cases hp : j.val % 2 = 0
    · by_cases hvB : v ∈ B
      · refine ⟨⟨4 * (j.val / 2) + 2, by omega⟩, ?_⟩
        dsimp only [refinePartition]
        have hmod : (4 * (j.val / 2) + 2) % 4 = 2 := by omega
        rw [hmod]
        have hidx : (⟨2 * ((4 * (j.val / 2) + 2) / 4), by omega⟩ : Fin (2 * m)) = j :=
          Fin.ext (by dsimp only; omega)
        exact ⟨hidx.symm ▸ hj, hvB⟩
      · refine ⟨⟨4 * (j.val / 2), by omega⟩, ?_⟩
        dsimp only [refinePartition]
        have hmod : (4 * (j.val / 2)) % 4 = 0 := by omega
        rw [hmod]
        have hidx : (⟨2 * ((4 * (j.val / 2)) / 4), by omega⟩ : Fin (2 * m)) = j :=
          Fin.ext (by dsimp only; omega)
        exact ⟨hidx.symm ▸ hj, hvB⟩
    · by_cases hvB : v ∈ B
      · refine ⟨⟨4 * (j.val / 2) + 1, by omega⟩, ?_⟩
        dsimp only [refinePartition]
        have hmod : (4 * (j.val / 2) + 1) % 4 = 1 := by omega
        rw [hmod]
        have hidx : (⟨2 * ((4 * (j.val / 2) + 1) / 4) + 1, by omega⟩ : Fin (2 * m)) = j :=
          Fin.ext (by dsimp only; omega)
        exact ⟨hidx.symm ▸ hj, hvB⟩
      · refine ⟨⟨4 * (j.val / 2) + 3, by omega⟩, ?_⟩
        dsimp only [refinePartition]
        have hmod : (4 * (j.val / 2) + 3) % 4 = 3 := by omega
        rw [hmod]
        have hidx : (⟨2 * ((4 * (j.val / 2) + 3) / 4) + 1, by omega⟩ : Fin (2 * m)) = j :=
          Fin.ext (by dsimp only; omega)
        exact ⟨hidx.symm ▸ hj, hvB⟩

private lemma partIdx_refinePartition_val {m : ℕ} {A : Fin (2 * m) → Set V}
    (hA : IsOrderedPartition A) (B : Set V) (v : V) :
    let j := (partIdx A hA v).val
    let j' := (partIdx (refinePartition A B) (isOrderedPartition_refinePartition hA B) v).val
    (j % 2 = 0 → v ∈ B → j' = 4 * (j / 2) + 2) ∧
    (j % 2 = 0 → v ∉ B → j' = 4 * (j / 2)) ∧
    (j % 2 = 1 → v ∈ B → j' = 4 * (j / 2) + 1) ∧
    (j % 2 = 1 → v ∉ B → j' = 4 * (j / 2) + 3) := by
  dsimp only
  have hv := mem_partIdx A hA v
  set j := partIdx A hA v
  have hA' := isOrderedPartition_refinePartition hA B
  refine ⟨fun hp hvB ↦ ?_, fun hp hvB ↦ ?_, fun hp hvB ↦ ?_, fun hp hvB ↦ ?_⟩
  · have hmem : v ∈ refinePartition A B ⟨4 * (j.val / 2) + 2, by omega⟩ := by
      dsimp only [refinePartition]
      have hmod : (4 * (j.val / 2) + 2) % 4 = 2 := by omega
      rw [hmod]
      have hidx : (⟨2 * ((4 * (j.val / 2) + 2) / 4), by omega⟩ : Fin (2 * m)) = j :=
        Fin.ext (by dsimp only; omega)
      exact ⟨hidx.symm ▸ hv, hvB⟩
    exact congrArg Fin.val (partIdx_eq_of_mem hA' hmem)
  · have hmem : v ∈ refinePartition A B ⟨4 * (j.val / 2), by omega⟩ := by
      dsimp only [refinePartition]
      have hmod : (4 * (j.val / 2)) % 4 = 0 := by omega
      rw [hmod]
      have hidx : (⟨2 * ((4 * (j.val / 2)) / 4), by omega⟩ : Fin (2 * m)) = j :=
        Fin.ext (by dsimp only; omega)
      exact ⟨hidx.symm ▸ hv, hvB⟩
    exact congrArg Fin.val (partIdx_eq_of_mem hA' hmem)
  · have hmem : v ∈ refinePartition A B ⟨4 * (j.val / 2) + 1, by omega⟩ := by
      dsimp only [refinePartition]
      have hmod : (4 * (j.val / 2) + 1) % 4 = 1 := by omega
      rw [hmod]
      have hidx : (⟨2 * ((4 * (j.val / 2) + 1) / 4) + 1, by omega⟩ : Fin (2 * m)) = j :=
        Fin.ext (by dsimp only; omega)
      exact ⟨hidx.symm ▸ hv, hvB⟩
    exact congrArg Fin.val (partIdx_eq_of_mem hA' hmem)
  · have hmem : v ∈ refinePartition A B ⟨4 * (j.val / 2) + 3, by omega⟩ := by
      dsimp only [refinePartition]
      have hmod : (4 * (j.val / 2) + 3) % 4 = 3 := by omega
      rw [hmod]
      have hidx : (⟨2 * ((4 * (j.val / 2) + 3) / 4) + 1, by omega⟩ : Fin (2 * m)) = j :=
        Fin.ext (by dsimp only; omega)
      exact ⟨hidx.symm ▸ hv, hvB⟩
    exact congrArg Fin.val (partIdx_eq_of_mem hA' hmem)

private lemma partLabel_refinePartition {m : ℕ} (A : Fin (2 * m) → Set V)
    (hA : IsOrderedPartition A) (B : Set V) :
    partLabel (refinePartition A B) (isOrderedPartition_refinePartition hA B) =
      refineStep B (partLabel A hA) := by
  classical
  funext e
  induction e using Sym2.ind with
  | _ u v =>
    have hsym : ∀ a b : V, (partIdx A hA a).val ≤ (partIdx A hA b).val →
        partLabel (refinePartition A B) (isOrderedPartition_refinePartition hA B) s(a, b) =
          refineStep B (partLabel A hA) s(a, b) := by
      intro a b hab
      obtain ⟨ha01, ha00, ha11, ha10⟩ := partIdx_refinePartition_val hA B a
      obtain ⟨hb01, hb00, hb11, hb10⟩ := partIdx_refinePartition_val hA B b
      set ja := (partIdx A hA a).val
      set jb := (partIdx A hA b).val
      set ja' := (partIdx (refinePartition A B) (isOrderedPartition_refinePartition hA B) a).val
      set jb' := (partIdx (refinePartition A B) (isOrderedPartition_refinePartition hA B) b).val
      by_cases hja : ja % 2 = 1
      · have hold : partLabel A hA s(a, b) = .evicted := by
          rw [partLabel_mk]
          have hmin : min ja jb = ja := min_eq_left hab
          simp [ja, jb, hmin, hja]
        rw [refineStep_of_evicted hold, partLabel_mk]
        dsimp only
        have hja'_odd : ja' % 2 = 1 := by
          by_cases haB : a ∈ B
          · have := ha11 hja haB; omega
          · have := ha10 hja haB; omega
        have hle' : ja' ≤ jb' ∨ jb' % 2 = 1 := by
          by_cases hjb0 : jb % 2 = 0
          · left
            have hdiv : ja / 2 < jb / 2 := by omega
            have h1 : ja' ≤ 4 * (ja / 2) + 3 := by
              by_cases haB : a ∈ B
              · have := ha11 hja haB; omega
              · have := ha10 hja haB; omega
            have h2 : 4 * (jb / 2) ≤ jb' := by
              by_cases hbB : b ∈ B
              · have := hb01 hjb0 hbB; omega
              · have := hb00 hjb0 hbB; omega
            omega
          · right
            have hjb1 : jb % 2 = 1 := by omega
            by_cases hbB : b ∈ B
            · have := hb11 hjb1 hbB; omega
            · have := hb10 hjb1 hbB; omega
        have hmin_odd : min ja' jb' % 2 = 1 := by
          rcases hle' with hle | hodd
          · rw [min_eq_left hle]; exact hja'_odd
          · rcases le_total ja' jb' with h1 | h2
            · rw [min_eq_left h1]; exact hja'_odd
            · rw [min_eq_right h2]; exact hodd
        simp [ja', jb', hmin_odd]
      · have hja0 : ja % 2 = 0 := by omega
        by_cases htemp : jb = ja + 1
        · have hold : partLabel A hA s(a, b) = .tempKept := by
            rw [partLabel_mk]
            have hmin : min ja jb = ja := min_eq_left hab
            have hmax : max ja jb = jb := max_eq_right hab
            change (if min ja jb % 2 = 1 then EdgeLabel.evicted
              else if max ja jb = min ja jb + 1 then .tempKept else .defKept) = .tempKept
            rw [hmin, hmax]
            simp [hja, htemp]
          have hjb1 : jb % 2 = 1 := by omega
          have hdiv : jb / 2 = ja / 2 := by omega
          by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
          · rw [refineStep_mk_of_mem_mem hold haB hbB, partLabel_mk]
            have h1 := ha01 hja0 haB
            have h2 := hb11 hjb1 hbB
            have hodd : min ja' jb' % 2 = 1 := by omega
            simp [ja', jb', hodd]
          · rw [refineStep_mk_of_mem_notMem hold haB hbB, partLabel_mk]
            have h1 := ha01 hja0 haB
            have h2 := hb10 hjb1 hbB
            have hmin_even : min ja' jb' % 2 = 0 := by omega
            have hdiff : max ja' jb' = min ja' jb' + 1 := by omega
            simp [ja', jb', hmin_even, hdiff]
          · rw [refineStep_mk_of_notMem_mem hold haB hbB, partLabel_mk]
            have h1 := ha00 hja0 haB
            have h2 := hb11 hjb1 hbB
            have hmin_even : min ja' jb' % 2 = 0 := by omega
            have hdiff : max ja' jb' = min ja' jb' + 1 := by omega
            simp [ja', jb', hmin_even, hdiff]
          · rw [refineStep_mk_of_notMem_notMem hold haB hbB, partLabel_mk]
            have h1 := ha00 hja0 haB
            have h2 := hb10 hjb1 hbB
            have hmin_even : min ja' jb' % 2 = 0 := by omega
            have hdiff : max ja' jb' ≠ min ja' jb' + 1 := by omega
            simp [ja', jb', hmin_even, hdiff]
        · have hold : partLabel A hA s(a, b) = .defKept := by
            rw [partLabel_mk]
            have hmin : min ja jb = ja := min_eq_left hab
            have hmax : max ja jb = jb := max_eq_right hab
            change (if min ja jb % 2 = 1 then EdgeLabel.evicted
              else if max ja jb = min ja jb + 1 then .tempKept else .defKept) = .defKept
            rw [hmin, hmax]
            simp [hja, htemp]
          rw [refineStep_of_defKept hold, partLabel_mk]
          dsimp only
          have hja'_even : ja' % 2 = 0 := by
            by_cases haB : a ∈ B
            · have := ha01 hja0 haB; omega
            · have := ha00 hja0 haB; omega
          by_cases hsame : ja = jb
          · have hjb0 : jb % 2 = 0 := hsame ▸ hja0
            have hjb'_even : jb' % 2 = 0 := by
              by_cases hbB : b ∈ B
              · have := hb01 hjb0 hbB; omega
              · have := hb00 hjb0 hbB; omega
            have hmin_even : min ja' jb' % 2 = 0 := by
              rcases le_total ja' jb' with h1 | h2
              · rw [min_eq_left h1]; exact hja'_even
              · rw [min_eq_right h2]; exact hjb'_even
            have hmax_ne : max ja' jb' ≠ min ja' jb' + 1 := by
              rcases le_total ja' jb' with h1 | h2
              · rw [min_eq_left h1, max_eq_right h1]; omega
              · rw [min_eq_right h2, max_eq_left h2]; omega
            simp [ja', jb', hmin_even, hmax_ne]
          · have hdiv : ja / 2 < jb / 2 := by omega
            have hja'_le : ja' ≤ 4 * (ja / 2) + 2 := by
              by_cases haB : a ∈ B
              · have := ha01 hja0 haB; omega
              · have := ha00 hja0 haB; omega
            have hjb'_ge : 4 * (ja / 2) + 4 ≤ jb' := by
              by_cases hjb0 : jb % 2 = 0 <;> by_cases hbB : b ∈ B
              · have := hb01 hjb0 hbB; omega
              · have := hb00 hjb0 hbB; omega
              · have := hb11 (by omega) hbB; omega
              · have := hb10 (by omega) hbB; omega
            have hmin_even : min ja' jb' % 2 = 0 := by
              have : min ja' jb' = ja' := by omega
              rw [this]; exact hja'_even
            have hmax_ne : max ja' jb' ≠ min ja' jb' + 1 := by omega
            simp [ja', jb', hmin_even, hmax_ne]
    rcases le_total (partIdx A hA u).val (partIdx A hA v).val with h | h
    · exact hsym u v h
    · rw [Sym2.eq_swap]
      exact hsym v u h

private def firstPartition (B : Set V) : Fin (2 * 1) → Set V
  | ⟨0, _⟩ => Bᶜ
  | ⟨1, _⟩ => B

private lemma isOrderedPartition_firstPartition (B : Set V) :
    IsOrderedPartition (firstPartition B) := by
  rw [isOrderedPartition_iff]
  constructor
  · intro i j hne
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (hne rfl).elim
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hv : v ∈ B
    · exact ⟨⟨1, by decide⟩, hv⟩
    · exact ⟨⟨0, by decide⟩, hv⟩

private lemma partLabel_firstPartition (B : Set V) :
    partLabel (firstPartition B) (isOrderedPartition_firstPartition B) =
      refineStep B initLabel := by
  funext e
  induction e using Sym2.ind with
  | _ u v =>
    have hA := isOrderedPartition_firstPartition B
    have hidx : ∀ x : V, (x ∈ B → (partIdx (firstPartition B) hA x).val = 1) ∧
        (x ∉ B → (partIdx (firstPartition B) hA x).val = 0) := by
      intro x
      exact ⟨fun hx ↦ congrArg Fin.val (partIdx_eq_of_mem hA (i := ⟨1, by decide⟩) hx),
        fun hx ↦ congrArg Fin.val (partIdx_eq_of_mem hA (i := ⟨0, by decide⟩) hx)⟩
    by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
    · rw [refineStep_mk_of_mem_mem (initLabel_apply _) hu hv, partLabel_mk]
      simp [(hidx u).1 hu, (hidx v).1 hv]
    · rw [refineStep_mk_of_mem_notMem (initLabel_apply _) hu hv, partLabel_mk]
      simp [(hidx u).1 hu, (hidx v).2 hv]
    · rw [refineStep_mk_of_notMem_mem (initLabel_apply _) hu hv, partLabel_mk]
      simp [(hidx u).2 hu, (hidx v).1 hv]
    · rw [refineStep_mk_of_notMem_notMem (initLabel_apply _) hu hv, partLabel_mk]
      simp [(hidx u).2 hu, (hidx v).2 hv]

private lemma exists_partLabel_eq_refineSeq_cons (B : Set V) (Bs : List (Set V)) :
    ∃ (m : ℕ) (A : Fin (2 * m) → Set V) (hA : IsOrderedPartition A),
      partLabel A hA = refineSeq (B :: Bs) := by
  induction Bs using List.reverseRecOn with
  | nil =>
    refine ⟨1, firstPartition B, isOrderedPartition_firstPartition B, ?_⟩
    rw [refineSeq_singleton]
    exact partLabel_firstPartition B
  | append_singleton Bs' B' ih =>
    obtain ⟨m, A, hA, hEq⟩ := ih
    refine ⟨2 * m, refinePartition A B', isOrderedPartition_refinePartition hA B', ?_⟩
    rw [partLabel_refinePartition A hA B', hEq]
    change refineStep B' (refineSeq (B :: Bs')) = refineSeq ((B :: Bs') ++ [B'])
    rw [refineSeq_append_singleton]

private lemma exists_refineSeq_of_pow_two_partition :
    ∀ (k : ℕ) (C : Fin (2 * 2 ^ k) → Set V) (hC : IsOrderedPartition C),
      ∃ Bs : List (Set V), refineSeq Bs = partLabel C hC := by
  intro k
  induction k with
  | zero =>
    intro C hC
    have hCdisj := (isOrderedPartition_iff.mp hC).1
    refine ⟨[C ⟨1, by decide⟩], ?_⟩
    have hCeq : C = firstPartition (C ⟨1, by decide⟩) := by
      funext i
      fin_cases i
      · ext v
        simp only [firstPartition, Set.mem_compl_iff]
        constructor
        · intro hv0 hv1
          exact Set.disjoint_left.mp
            (hCdisj (by decide : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩)) hv0 hv1
        · intro hv1
          obtain ⟨j, hj, -⟩ := existsUnique_mem_of_isOrderedPartition hC v
          fin_cases j
          · exact hj
          · exact (hv1 hj).elim
      · rfl
    have hlab : partLabel (firstPartition (C ⟨1, by decide⟩))
        (isOrderedPartition_firstPartition (C ⟨1, by decide⟩)) = partLabel C hC := by
      congr 1
      exact hCeq.symm
    rw [refineSeq_singleton, ← hlab, partLabel_firstPartition]
  | succ k ih =>
    intro C hC
    have hCdisj := (isOrderedPartition_iff.mp hC).1
    have hpow : 2 * 2 ^ (k + 1) = 2 * (2 * 2 ^ k) := by ring
    let C' : Fin (2 * (2 * 2 ^ k)) → Set V := fun q ↦ C ⟨q.val, by omega⟩
    have hC' : IsOrderedPartition C' := by
      rw [isOrderedPartition_iff]
      constructor
      · intro i j hij
        have hne : (⟨i.val, by omega⟩ : Fin (2 * 2 ^ (k + 1))) ≠ ⟨j.val, by omega⟩ := fun h ↦
          hij (Fin.ext (by simpa using congrArg Fin.val h))
        exact hCdisj hne
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨i, hi, -⟩ := existsUnique_mem_of_isOrderedPartition hC v
        exact ⟨⟨i.val, by omega⟩, hi⟩
    have hC'disj := (isOrderedPartition_iff.mp hC').1
    let B : Set V := ⋃ (i : Fin (2 ^ k)),
      (C' ⟨4 * i.val + 1, by omega⟩ ∪ C' ⟨4 * i.val + 2, by omega⟩)
    let A : Fin (2 * 2 ^ k) → Set V := fun p ↦
      let i := p.val / 2
      if p.val % 2 = 0 then
        C' ⟨4 * i, by omega⟩ ∪ C' ⟨4 * i + 2, by omega⟩
      else
        C' ⟨4 * i + 1, by omega⟩ ∪ C' ⟨4 * i + 3, by omega⟩
    have hdisjC' : ∀ (a b : Fin (2 * (2 * 2 ^ k))) (v : V),
        a.val ≠ b.val → v ∈ C' a → v ∈ C' b → False :=
      fun a b v hab ha hb ↦ Set.disjoint_left.mp (hC'disj (fun h ↦ hab (congrArg Fin.val h))) ha hb
    have hA : IsOrderedPartition A := by
      rw [isOrderedPartition_iff]
      constructor
      · intro p₁ p₂ hne
        rw [Set.disjoint_left]
        intro v hv1 hv2
        dsimp only [A] at hv1 hv2
        have hneVal : p₁.val ≠ p₂.val := fun h ↦ hne (Fin.ext h)
        split_ifs at hv1 hv2 with h1 h2 h3
        all_goals
          rcases hv1 with ha | ha <;> rcases hv2 with hb | hb <;>
            exact hdisjC' _ _ v (by dsimp only; omega) ha hb
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨q, hq, -⟩ := existsUnique_mem_of_isOrderedPartition hC' v
        have hmod : q.val % 4 = 0 ∨ q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 := by omega
        rcases hmod with hr | hr | hr | hr
        · refine ⟨⟨2 * (q.val / 4), by omega⟩, ?_⟩
          dsimp only [A]
          split_ifs with he
          · have hidx : (⟨4 * ((2 * (q.val / 4)) / 2), by omega⟩ : Fin (2 * (2 * 2 ^ k))) = q :=
              Fin.ext (by dsimp only; omega)
            exact Or.inl (hidx.symm ▸ hq)
          · omega
        · refine ⟨⟨2 * (q.val / 4) + 1, by omega⟩, ?_⟩
          dsimp only [A]
          split_ifs with he
          · omega
          · have hidx : (⟨4 * ((2 * (q.val / 4) + 1) / 2) + 1, by omega⟩ :
                Fin (2 * (2 * 2 ^ k))) = q := Fin.ext (by dsimp only; omega)
            exact Or.inl (hidx.symm ▸ hq)
        · refine ⟨⟨2 * (q.val / 4), by omega⟩, ?_⟩
          dsimp only [A]
          split_ifs with he
          · have hidx : (⟨4 * ((2 * (q.val / 4)) / 2) + 2, by omega⟩ :
                Fin (2 * (2 * 2 ^ k))) = q := Fin.ext (by dsimp only; omega)
            exact Or.inr (hidx.symm ▸ hq)
          · omega
        · refine ⟨⟨2 * (q.val / 4) + 1, by omega⟩, ?_⟩
          dsimp only [A]
          split_ifs with he
          · omega
          · have hidx : (⟨4 * ((2 * (q.val / 4) + 1) / 2) + 3, by omega⟩ :
                Fin (2 * (2 * 2 ^ k))) = q := Fin.ext (by dsimp only; omega)
            exact Or.inr (hidx.symm ▸ hq)
    have hrefEq : refinePartition A B = C' := by
      funext q
      ext v
      dsimp only [refinePartition]
      have hmod : q.val % 4 = 0 ∨ q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 := by omega
      rcases hmod with hr | hr | hr | hr
      · rw [hr]
        change v ∈ A ⟨2 * (q.val / 4), by omega⟩ \ B ↔ v ∈ C' q
        dsimp only [A]
        split_ifs with he
        · constructor
          · rintro ⟨hv0 | hv2, hvB⟩
            · have hidx : (⟨4 * ((2 * (q.val / 4)) / 2), by omega⟩ : Fin (2 * (2 * 2 ^ k))) = q :=
                Fin.ext (by dsimp only; omega)
              exact hidx ▸ hv0
            · exfalso
              apply hvB
              refine Set.mem_iUnion.mpr ⟨⟨q.val / 4, by omega⟩, Or.inr ?_⟩
              have hidx : (⟨4 * ((2 * (q.val / 4)) / 2) + 2, by omega⟩ :
                  Fin (2 * (2 * 2 ^ k))) = ⟨4 * (q.val / 4) + 2, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              exact hidx ▸ hv2
          · intro hq
            have hidx : (⟨4 * ((2 * (q.val / 4)) / 2), by omega⟩ : Fin (2 * (2 * 2 ^ k))) = q :=
              Fin.ext (by dsimp only; omega)
            refine ⟨Or.inl (hidx.symm ▸ hq), fun hvB ↦ ?_⟩
            rcases Set.mem_iUnion.mp hvB with ⟨j, hj1 | hj2⟩
            · exact hdisjC' _ _ v (by dsimp only; omega) hq hj1
            · exact hdisjC' _ _ v (by dsimp only; omega) hq hj2
        · omega
      · rw [hr]
        change v ∈ A ⟨2 * (q.val / 4) + 1, by omega⟩ ∩ B ↔ v ∈ C' q
        dsimp only [A]
        split_ifs with he
        · omega
        · constructor
          · rintro ⟨hv1 | hv3, hvB⟩
            · have hidx : (⟨4 * ((2 * (q.val / 4) + 1) / 2) + 1, by omega⟩ :
                  Fin (2 * (2 * 2 ^ k))) = q := Fin.ext (by dsimp only; omega)
              exact hidx ▸ hv1
            · rcases Set.mem_iUnion.mp hvB with ⟨j, hj1 | hj2⟩
              · exact (hdisjC' _ _ v (by dsimp only; omega) hv3 hj1).elim
              · exact (hdisjC' _ _ v (by dsimp only; omega) hv3 hj2).elim
          · intro hq
            have hidx : (⟨4 * ((2 * (q.val / 4) + 1) / 2) + 1, by omega⟩ :
                Fin (2 * (2 * 2 ^ k))) = q := Fin.ext (by dsimp only; omega)
            have hidx2 : (⟨4 * (q.val / 4) + 1, by omega⟩ : Fin (2 * (2 * 2 ^ k))) = q :=
              Fin.ext (by dsimp only; omega)
            exact ⟨Or.inl (hidx.symm ▸ hq),
              Set.mem_iUnion.mpr ⟨⟨q.val / 4, by omega⟩, Or.inl (hidx2.symm ▸ hq)⟩⟩
      · rw [hr]
        change v ∈ A ⟨2 * (q.val / 4), by omega⟩ ∩ B ↔ v ∈ C' q
        dsimp only [A]
        split_ifs with he
        · constructor
          · rintro ⟨hv0 | hv2, hvB⟩
            · rcases Set.mem_iUnion.mp hvB with ⟨j, hj1 | hj2⟩
              · exact (hdisjC' _ _ v (by dsimp only; omega) hv0 hj1).elim
              · exact (hdisjC' _ _ v (by dsimp only; omega) hv0 hj2).elim
            · have hidx : (⟨4 * ((2 * (q.val / 4)) / 2) + 2, by omega⟩ :
                  Fin (2 * (2 * 2 ^ k))) = q := Fin.ext (by dsimp only; omega)
              exact hidx ▸ hv2
          · intro hq
            have hidx : (⟨4 * ((2 * (q.val / 4)) / 2) + 2, by omega⟩ :
                Fin (2 * (2 * 2 ^ k))) = q := Fin.ext (by dsimp only; omega)
            have hidx2 : (⟨4 * (q.val / 4) + 2, by omega⟩ : Fin (2 * (2 * 2 ^ k))) = q :=
              Fin.ext (by dsimp only; omega)
            exact ⟨Or.inr (hidx.symm ▸ hq),
              Set.mem_iUnion.mpr ⟨⟨q.val / 4, by omega⟩, Or.inr (hidx2.symm ▸ hq)⟩⟩
        · omega
      · rw [hr]
        change v ∈ A ⟨2 * (q.val / 4) + 1, by omega⟩ \ B ↔ v ∈ C' q
        dsimp only [A]
        split_ifs with he
        · omega
        · constructor
          · rintro ⟨hv1 | hv3, hvB⟩
            · exfalso
              apply hvB
              refine Set.mem_iUnion.mpr ⟨⟨q.val / 4, by omega⟩, Or.inl ?_⟩
              have hidx : (⟨4 * ((2 * (q.val / 4) + 1) / 2) + 1, by omega⟩ :
                  Fin (2 * (2 * 2 ^ k))) = ⟨4 * (q.val / 4) + 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              exact hidx ▸ hv1
            · have hidx : (⟨4 * ((2 * (q.val / 4) + 1) / 2) + 3, by omega⟩ :
                  Fin (2 * (2 * 2 ^ k))) = q := Fin.ext (by dsimp only; omega)
              exact hidx ▸ hv3
          · intro hq
            have hidx : (⟨4 * ((2 * (q.val / 4) + 1) / 2) + 3, by omega⟩ :
                Fin (2 * (2 * 2 ^ k))) = q := Fin.ext (by dsimp only; omega)
            refine ⟨Or.inr (hidx.symm ▸ hq), fun hvB ↦ ?_⟩
            rcases Set.mem_iUnion.mp hvB with ⟨j, hj1 | hj2⟩
            · exact hdisjC' _ _ v (by dsimp only; omega) hq hj1
            · exact hdisjC' _ _ v (by dsimp only; omega) hq hj2
    obtain ⟨Bs, hBs⟩ := ih A hA
    refine ⟨Bs ++ [B], ?_⟩
    rw [refineSeq_append_singleton, hBs, ← partLabel_refinePartition A hA B]
    have hlabC' : partLabel (refinePartition A B) (isOrderedPartition_refinePartition hA B) =
        partLabel C' hC' := by
      congr 1
    rw [hlabC']
    funext e
    induction e using Sym2.ind with
    | _ u v =>
      have hidxEq : ∀ x : V, (partIdx C' hC' x).val = (partIdx C hC x).val := by
        intro x
        have hx : x ∈ C' ⟨(partIdx C hC x).val, by omega⟩ := mem_partIdx C hC x
        exact congrArg Fin.val (partIdx_eq_of_mem hC' hx)
      rw [partLabel_mk, partLabel_mk, hidxEq u, hidxEq v]

/-- **Lemma 2** (`lem:refinement`, `main.tex:289-291`): In a finite graph `G`, an edge subset
`S ⊆ E(G)` is keepable if and only if there exists a sequence of vertex subsets `Bs` such that
`S` consists of all temporarily and definitely kept edges after refining by `Bs`. -/
theorem isKeepable_iff_exists_refinement [Finite V] {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hS : S ⊆ G.edgeSet) :
    IsKeepable G S ↔ ∃ Bs : List (Set V), S = keptEdges G Bs := by
  constructor
  · intro hkeep
    obtain ⟨m, A, hA, hpart⟩ := (isKeepable_iff_exists_orderedPartition hS).mp hkeep
    have hAdisj := (isOrderedPartition_iff.mp hA).1
    have hAunion := (isOrderedPartition_iff.mp hA).2
    by_cases hm : m = 0
    · subst hm
      refine ⟨[], ?_⟩
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        exfalso
        have hu : u ∈ ⋃ i : Fin 0, A i := hAunion ▸ Set.mem_univ u
        simp at hu
    · have hle : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      let C : Fin (2 * 2 ^ m) → Set V := fun q ↦
        if hq : q.val < 2 * m then A ⟨q.val, hq⟩ else ∅
      have hC : IsOrderedPartition C := by
        rw [isOrderedPartition_iff]
        constructor
        · intro i j hij
          rw [Set.disjoint_left]
          intro v hvi hvj
          dsimp only [C] at hvi hvj
          split_ifs at hvi hvj with hi hj
          · have hne : (⟨i.val, hi⟩ : Fin (2 * m)) ≠ ⟨j.val, hj⟩ := fun h ↦
              hij (Fin.ext (by simpa using congrArg Fin.val h))
            exact Set.disjoint_left.mp (hAdisj hne) hvi hvj
          · exact hvj
          · exact hvi
          · exact hvi
        · ext v
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          obtain ⟨i, hi, -⟩ := existsUnique_mem_of_isOrderedPartition hA v
          refine ⟨⟨i.val, by omega⟩, ?_⟩
          dsimp only [C]
          split_ifs with hlt
          · exact hi
          · exact (hlt i.isLt).elim
      obtain ⟨Bs, hBs⟩ := exists_refineSeq_of_pow_two_partition m C hC
      have hmemC : ∀ x : V, ∃ hx : (partIdx C hC x).val < 2 * m,
          x ∈ A ⟨(partIdx C hC x).val, hx⟩ := by
        intro x
        have hxC := mem_partIdx C hC x
        dsimp only [C] at hxC
        split_ifs at hxC with hlt
        · exact ⟨hlt, hxC⟩
        · exact hxC.elim
      refine ⟨Bs, ?_⟩
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_keptEdges, mem_edgeSet, hBs, partLabel_ne_evicted_iff]
        obtain ⟨huLt, huA⟩ := hmemC u
        obtain ⟨hvLt, hvA⟩ := hmemC v
        have hminEq : (min (partIdx C hC u) (partIdx C hC v)).val =
            (min (⟨(partIdx C hC u).val, huLt⟩ : Fin (2 * m))
              ⟨(partIdx C hC v).val, hvLt⟩).val := by
          rcases le_total (partIdx C hC u) (partIdx C hC v) with h1 | h2
          · have h1' : (⟨(partIdx C hC u).val, huLt⟩ : Fin (2 * m)) ≤
                ⟨(partIdx C hC v).val, hvLt⟩ := h1
            rw [min_eq_left h1, min_eq_left h1']
          · have h2' : (⟨(partIdx C hC v).val, hvLt⟩ : Fin (2 * m)) ≤
                ⟨(partIdx C hC u).val, huLt⟩ := h2
            rw [min_eq_right h2, min_eq_right h2']
        constructor
        · intro heS
          have huv : G.Adj u v := G.mem_edgeSet.mp (hS heS)
          exact ⟨huv, hminEq ▸ (hpart huv huA hvA).mp heS⟩
        · rintro ⟨huv, hodd⟩
          exact (hpart huv huA hvA).mpr (hminEq ▸ hodd)
  · rintro ⟨Bs, rfl⟩
    cases Bs with
    | nil =>
      rw [keptEdges_nil]
      exact isKeepable_edgeSet G
    | cons B rest =>
      obtain ⟨m, A, hA, hEq⟩ := exists_partLabel_eq_refineSeq_cons B rest
      rw [isKeepable_iff_exists_orderedPartition (keptEdges_subset_edgeSet G _)]
      refine ⟨m, A, hA, fun u v huv i j hui hvj ↦ ?_⟩
      rw [mem_keptEdges, mem_edgeSet, ← hEq, partLabel_ne_evicted_iff,
        partIdx_eq_of_mem hA hui, partIdx_eq_of_mem hA hvj]
      simp only [huv, true_and]

end RefinementCharacterization

end Papers.arxiv_2302_11902
