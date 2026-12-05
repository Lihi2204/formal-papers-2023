module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2307_05216.KernelNetwork

import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Odd Holes, Tethered Sets, and Wheel Graphs Without a Permis

Formalization of Section 4.2 and Appendix D of Maximilien Gadouleau and David C. Kutner,
*"Words fixing the kernel network and maximum independent sets in graphs"* (`arXiv:2307.05216v1`).

We establish the single-pass permutation update recurrence for the kernel network $\mathrm{K}(G)$
along duplicate-free words and permutation words, prove that no odd cycle $C_{2k+1}$ of length
$2k + 1 \ge 7$ admits a permis, formalize tethered vertex sets (homogeneous sets / modules with
respect to their exterior neighborhood) together with the induced-subgraph blocking criterion, and
deduce that complete joins with permis-free graphs and odd-rim wheel graphs $W_{2k+2}$
($2k + 2 \ge 8$) do not admit a permis.

## Main declarations

- **Single-pass permutation update recurrence**:
  `Papers.arxiv_2307_05216.updateWord_kernelNet_eq_true_iff_of_nodup`,
  `Papers.arxiv_2307_05216.updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt`,
  `Papers.arxiv_2307_05216.updateWord_kernelNet_eq_false_of_adj_of_lt_idxOf`,
  `Papers.arxiv_2307_05216.updateWord_kernelNet_eq_true_of_forall_adj`.
- **Odd holes $C_{2k+1}$ ($2k + 1 \ge 7$) without a permis**:
  `Papers.arxiv_2307_05216.not_fixes_kernelNet_of_six_path_segment`,
  `Papers.arxiv_2307_05216.exists_eq_succ_of_odd`,
  `Papers.arxiv_2307_05216.not_hasPermis_cycleGraph_odd`,
  `Papers.arxiv_2307_05216.proposition_bad_cycles`,
  `Papers.arxiv_2307_05216.not_hasPermis_cycleGraph_seven`.
- **Tethered sets and the blocking-set criterion**:
  `Papers.arxiv_2307_05216.IsTethered`,
  `Papers.arxiv_2307_05216.isTethered_iff_isModule`,
  `Papers.arxiv_2307_05216.exists_true_updateVertex_kernelNet`,
  `Papers.arxiv_2307_05216.exists_true_updateWord_kernelNet`,
  `Papers.arxiv_2307_05216.exists_true_of_not_mem_fixedPoints_of_suffixes`,
  `Papers.arxiv_2307_05216.restrictWord`,
  `Papers.arxiv_2307_05216.IsPermutationWord.restrictWord`,
  `Papers.arxiv_2307_05216.updateWord_kernelNet_induce_of_isTethered`,
  `Papers.arxiv_2307_05216.proposition_blocking_set`.
- **Complete joins and wheel graphs without a permis**:
  `Papers.arxiv_2307_05216.isTethered_range_inl_join`,
  `Papers.arxiv_2307_05216.isTethered_range_inr_join`,
  `Papers.arxiv_2307_05216.induceRangeInlJoinIso`,
  `Papers.arxiv_2307_05216.induceRangeInrJoinIso`,
  `Papers.arxiv_2307_05216.not_hasPermis_join_left`,
  `Papers.arxiv_2307_05216.not_hasPermis_join_right`,
  `Papers.arxiv_2307_05216.not_hasPermis_cycleGraph_odd_join`,
  `Papers.arxiv_2307_05216.not_hasPermis_cycleGraph_seven_join`,
  `Papers.arxiv_2307_05216.isTethered_range_some_wheelGraph`,
  `Papers.arxiv_2307_05216.induceRangeSomeWheelGraphIso`,
  `Papers.arxiv_2307_05216.wheelGraphIsoJoin`,
  `Papers.arxiv_2307_05216.not_hasPermis_wheelGraph_odd`,
  `Papers.arxiv_2307_05216.corollary_bad_wheels`,
  `Papers.arxiv_2307_05216.not_hasPermis_wheelGraph_seven`.

## Source correspondence

- Section 4.2 (Graphs without a permis):
  - Single-pass permutation update dynamics and orientation analysis (lines 530–670):
    `updateWord_kernelNet_eq_true_iff_of_nodup`,
    `updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt`,
    `updateWord_kernelNet_eq_false_of_adj_of_lt_idxOf`,
    `updateWord_kernelNet_eq_true_of_forall_adj`,
    `not_fixes_kernelNet_of_six_path_segment`,
    `exists_eq_succ_of_odd`.
  - Proposition 5 (`\label{proposition:bad_cycles}`, line 525):
    `not_hasPermis_cycleGraph_odd`, `proposition_bad_cycles`,
    `not_hasPermis_cycleGraph_seven`.
  - Tethered sets (line 680) and Proposition 6 (`\label{proposition:blocking_set}`, line 685,
    with full proof in Appendix D, lines 932–955):
    `IsTethered`, `exists_true_updateVertex_kernelNet`, `exists_true_updateWord_kernelNet`,
    `updateWord_kernelNet_induce_of_isTethered`, `proposition_blocking_set`.
  - Corollary 2 (`\label{corollary:bad_wheels}`, line 697) and complete joins with $C_7$
    (line 703):
    `not_hasPermis_join_left`, `not_hasPermis_join_right`,
    `not_hasPermis_cycleGraph_seven_join`, `not_hasPermis_wheelGraph_odd`,
    `corollary_bad_wheels`, `not_hasPermis_wheelGraph_seven`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_05216

open SimpleGraph

variable {V W : Type*}

/-! ### 1. Single-Pass Permutation Update Recurrence -/

/-- Along a duplicate-free word `w : List V`, any visited vertex `u ∈ w` is updated exactly once:
its final state $\mathrm{K}(G)^w(x)_u$ is `true` if and only if every neighbor `v` appearing later
than `u` in `w` (or not appearing in `w` at all) satisfies `x v = false` and every neighbor `v`
appearing earlier than `u` in `w` satisfies $\mathrm{K}(G)^w(x)_v = \mathrm{false}$. -/
theorem updateWord_kernelNet_eq_true_iff_of_nodup [DecidableEq V]
    {G : SimpleGraph V} {w : List V} (hw : w.Nodup) {u : V} (hu : u ∈ w) (x : V → Bool) :
    updateWord (kernelNet G) w x u = true ↔
      ∀ v, G.Adj u v →
        (w.idxOf u < w.idxOf v → x v = false) ∧
        (w.idxOf v < w.idxOf u → updateWord (kernelNet G) w x v = false) := by
  induction w generalizing x with
  | nil => simp at hu
  | cons a w ih =>
    rcases List.nodup_cons.mp hw with ⟨ha, hw'⟩
    let x' := updateVertex (kernelNet G) a x
    have hya : updateWord (kernelNet G) (a :: w) x a = x' a := by
      rw [updateWord_cons]
      exact updateWord_apply_of_not_mem_visited ha
    rcases List.mem_cons.mp hu with rfl | huw
    · rw [hya]
      dsimp [x']
      rw [updateVertex_self, kernelNet_eq_true_iff, List.idxOf_cons_self]
      refine forall_congr' fun v ↦ imp_congr_right fun hadj ↦ ?_
      have hva : v ≠ u := (G.ne_of_adj hadj).symm
      rw [List.idxOf_cons_ne _ hva.symm]
      have hpos : 0 < w.idxOf v + 1 := Nat.succ_pos _
      have hnotlt : ¬ (w.idxOf v + 1 < 0) := Nat.not_lt_zero _
      simp [hpos, hnotlt]
    · have hua : u ≠ a := fun h ↦ ha (h ▸ huw)
      rw [updateWord_cons, ih hw' huw x', List.idxOf_cons_ne _ hua.symm]
      refine forall_congr' fun v ↦ imp_congr_right fun hadj ↦ ?_
      by_cases hva : v = a
      · subst hva
        rw [List.idxOf_cons_self]
        have hlt_len : w.idxOf u < w.length := List.idxOf_lt_length_of_mem huw
        have hidx_a : w.idxOf v = w.length := List.idxOf_eq_length ha
        have hlt_w : w.idxOf u < w.idxOf v := hidx_a ▸ hlt_len
        have hnotlt_w : ¬ (w.idxOf v < w.idxOf u) := Nat.not_lt.mpr (le_of_lt hlt_w)
        have hpos : 0 < w.idxOf u + 1 := Nat.succ_pos _
        have hnotlt_0 : ¬ (w.idxOf u + 1 < 0) := Nat.not_lt_zero _
        rw [← updateWord_cons (kernelNet G) v w x, hya]
        simp [hlt_w, hnotlt_w, hpos, hnotlt_0]
      · rw [List.idxOf_cons_ne _ (Ne.symm hva), Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff]
        have hx'v : x' v = x v := updateVertex_of_ne (kernelNet G) x hva
        rw [hx'v]

/-- If `w` is a permutation word of `V`, `G.Adj u v`, `u` is updated before `v`
(`w.idxOf u < w.idxOf v`), and `x v = true`, then $\mathrm{K}(G)^w(x)_u = \mathrm{false}$. -/
theorem updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt [DecidableEq V]
    {G : SimpleGraph V} {w : List V} (hw : IsPermutationWord w) {x : V → Bool} {u v : V}
    (hadj : G.Adj u v) (hlt : w.idxOf u < w.idxOf v) (hxv : x v = true) :
    updateWord (kernelNet G) w x u = false := by
  rw [← Bool.not_eq_true, updateWord_kernelNet_eq_true_iff_of_nodup hw.nodup (hw.mem u)]
  intro h
  exact Bool.false_ne_true (((h v hadj).1 hlt).symm.trans hxv)

/-- If `w` is a permutation word of `V`, `G.Adj u v`, `v` is updated before `u`
(`w.idxOf v < w.idxOf u`), and $\mathrm{K}(G)^w(x)_v = \mathrm{true}$, then
$\mathrm{K}(G)^w(x)_u = \mathrm{false}$. -/
theorem updateWord_kernelNet_eq_false_of_adj_of_lt_idxOf [DecidableEq V]
    {G : SimpleGraph V} {w : List V} (hw : IsPermutationWord w) {x : V → Bool} {u v : V}
    (hadj : G.Adj u v) (hlt : w.idxOf v < w.idxOf u)
    (hyv : updateWord (kernelNet G) w x v = true) :
    updateWord (kernelNet G) w x u = false := by
  rw [← Bool.not_eq_true, updateWord_kernelNet_eq_true_iff_of_nodup hw.nodup (hw.mem u)]
  intro h
  exact Bool.false_ne_true (((h v hadj).2 hlt).symm.trans hyv)

/-- If `w` is a permutation word of `V` and every neighbor `v` of `u` has state `false` at the
time `u` is updated (`x v = false` when `w.idxOf u < w.idxOf v`, and
$\mathrm{K}(G)^w(x)_v = \mathrm{false}$ when `w.idxOf v < w.idxOf u`), then
$\mathrm{K}(G)^w(x)_u = \mathrm{true}$. -/
theorem updateWord_kernelNet_eq_true_of_forall_adj [DecidableEq V]
    {G : SimpleGraph V} {w : List V} (hw : IsPermutationWord w) {x : V → Bool} {u : V}
    (h : ∀ v, G.Adj u v →
      (w.idxOf u < w.idxOf v → x v = false) ∧
      (w.idxOf v < w.idxOf u → updateWord (kernelNet G) w x v = false)) :
    updateWord (kernelNet G) w x u = true :=
  (updateWord_kernelNet_eq_true_iff_of_nodup hw.nodup (hw.mem u) x).mpr h

private lemma idxOf_lt_or_idxOf_lt_of_ne [DecidableEq V] {w : List V}
    (hw : IsPermutationWord w) {u v : V} (hne : u ≠ v) :
    w.idxOf u < w.idxOf v ∨ w.idxOf v < w.idxOf u := by
  refine Nat.lt_or_gt_of_ne fun heq ↦ hne ?_
  have hu : w.idxOf u < w.length := List.idxOf_lt_length_of_mem (hw.mem u)
  have hv : w.idxOf v < w.length := List.idxOf_lt_length_of_mem (hw.mem v)
  have h1 : w[w.idxOf u] = u := List.getElem_idxOf hu
  have h2 : w[w.idxOf v] = v := List.getElem_idxOf hv
  rw [← h1, ← h2]
  simp [heq]

/-! ### 2. Odd Holes $C_{2k+1}$ ($2k + 1 \ge 7$) Have No Permis -/

/-- If `G.neighborSet c = {d, b}` and `y d = false`, `y c = false`, `y b = false`, then `y` is not
a fixed point of $\mathrm{K}(G)$ because `c` is neither active nor adjacent to an active vertex. -/
private lemma not_mem_fixedPoints_kernelNet_of_neighborSet_eq_pair
    {G : SimpleGraph V} {y : V → Bool} {d c b : V}
    (hnc : G.neighborSet c = {d, b}) (hyd : y d = false) (hyc : y c = false)
    (hyb : y b = false) :
    y ∉ fixedPoints (kernelNet G) := by
  intro hfp
  have hkc : kernelNet G y c = false := by
    rw [mem_fixedPoints_iff.mp hfp, hyc]
  obtain ⟨u, hadj, hyu⟩ := kernelNet_eq_false_iff.mp hkc
  have hu : u ∈ ({d, b} : Set V) := hnc ▸ hadj
  rcases hu with rfl | rfl
  · exact Bool.false_ne_true (hyd.symm.trans hyu)
  · exact Bool.false_ne_true (hyb.symm.trans hyu)

/-- Six-vertex induced degree-$2$ path obstruction to a permutation word fixing $\mathrm{K}(G)$:
if `f, e, d, c, b, a` satisfy `G.neighborSet c = {d, b}`, `G.neighborSet e = {f, d}`, `G.Adj b a`,
and `{b, a}` is disjoint from `{f, d}`, then no permutation word `w` with
`w.idxOf c < w.idxOf b < w.idxOf a` can fix $\mathrm{K}(G)$. -/
theorem not_fixes_kernelNet_of_six_path_segment [DecidableEq V]
    {G : SimpleGraph V} {w : List V} (hw : IsPermutationWord w)
    {f e d c b a : V}
    (hnc : G.neighborSet c = {d, b})
    (hne : G.neighborSet e = {f, d})
    (hba_adj : G.Adj b a)
    (hbd : b ≠ d) (had : a ≠ d) (hbf : b ≠ f) (haf : a ≠ f)
    (hcb : w.idxOf c < w.idxOf b) (hba : w.idxOf b < w.idxOf a) :
    ¬ Fixes (kernelNet G) w := by
  have hcd_adj : G.Adj c d := by
    have : d ∈ G.neighborSet c := by rw [hnc]; simp
    exact this
  have hcb_adj : G.Adj c b := by
    have : b ∈ G.neighborSet c := by rw [hnc]; simp
    exact this
  have hef_adj : G.Adj e f := by
    have : f ∈ G.neighborSet e := by rw [hne]; simp
    exact this
  have hed_adj : G.Adj e d := by
    have : d ∈ G.neighborSet e := by rw [hne]; simp
    exact this
  intro hfix
  rcases idxOf_lt_or_idxOf_lt_of_ne hw (G.ne_of_adj hcd_adj.symm) with hdc | hcd
  · -- Case 1: d → c → b → a
    let x : V → Bool := fun _ ↦ true
    have hyd : updateWord (kernelNet G) w x d = false :=
      updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt hw hcd_adj.symm hdc rfl
    have hyc : updateWord (kernelNet G) w x c = false :=
      updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt hw hcb_adj hcb rfl
    have hyb : updateWord (kernelNet G) w x b = false :=
      updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt hw hba_adj hba rfl
    exact not_mem_fixedPoints_kernelNet_of_neighborSet_eq_pair hnc hyd hyc hyb (hfix x)
  · rcases idxOf_lt_or_idxOf_lt_of_ne hw (G.ne_of_adj hed_adj.symm) with hde | hed
    · -- Case 2: c → d → e and c → b → a
      let x : V → Bool := fun _ ↦ true
      have hyd : updateWord (kernelNet G) w x d = false :=
        updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt hw hed_adj.symm hde rfl
      have hyc : updateWord (kernelNet G) w x c = false :=
        updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt hw hcd_adj hcd rfl
      have hyb : updateWord (kernelNet G) w x b = false :=
        updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt hw hba_adj hba rfl
      exact not_mem_fixedPoints_kernelNet_of_neighborSet_eq_pair hnc hyd hyc hyb (hfix x)
    · rcases idxOf_lt_or_idxOf_lt_of_ne hw (G.ne_of_adj hef_adj.symm) with hfe | hef
      · -- Case 3: f → e → d, c → d, and c → b → a
        let x : V → Bool := fun v ↦ decide (v ≠ d)
        have hxe : x e = true := decide_eq_true (G.ne_of_adj hed_adj)
        have hxd : x d = false := by simp [x]
        have hxb : x b = true := decide_eq_true hbd
        have hxa : x a = true := decide_eq_true had
        have hyf : updateWord (kernelNet G) w x f = false :=
          updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt hw hef_adj.symm hfe hxe
        have hye : updateWord (kernelNet G) w x e = true := by
          refine updateWord_kernelNet_eq_true_of_forall_adj hw fun v hv ↦ ?_
          have hmem : v ∈ ({f, d} : Set V) := hne ▸ hv
          rcases hmem with rfl | rfl
          · exact ⟨fun hlt ↦ absurd hlt (Nat.not_lt.mpr (le_of_lt hfe)), fun _ ↦ hyf⟩
          · exact ⟨fun _ ↦ hxd, fun hlt ↦ absurd hlt (Nat.not_lt.mpr (le_of_lt hed))⟩
        have hyd : updateWord (kernelNet G) w x d = false :=
          updateWord_kernelNet_eq_false_of_adj_of_lt_idxOf hw hed_adj.symm hed hye
        have hyc : updateWord (kernelNet G) w x c = false :=
          updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt hw hcb_adj hcb hxb
        have hyb : updateWord (kernelNet G) w x b = false :=
          updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt hw hba_adj hba hxa
        exact not_mem_fixedPoints_kernelNet_of_neighborSet_eq_pair hnc hyd hyc hyb (hfix x)
      · -- Case 4: e → f, e → d, c → d, and c → b → a
        let x : V → Bool := fun v ↦ decide (v ≠ f ∧ v ≠ d)
        have hxf : x f = false := by simp [x]
        have hxd : x d = false := by simp [x]
        have hxb : x b = true := decide_eq_true ⟨hbf, hbd⟩
        have hxa : x a = true := decide_eq_true ⟨haf, had⟩
        have hye : updateWord (kernelNet G) w x e = true := by
          refine updateWord_kernelNet_eq_true_of_forall_adj hw fun v hv ↦ ?_
          have hmem : v ∈ ({f, d} : Set V) := hne ▸ hv
          rcases hmem with rfl | rfl
          · exact ⟨fun _ ↦ hxf, fun hlt ↦ absurd hlt (Nat.not_lt.mpr (le_of_lt hef))⟩
          · exact ⟨fun _ ↦ hxd, fun hlt ↦ absurd hlt (Nat.not_lt.mpr (le_of_lt hed))⟩
        have hyd : updateWord (kernelNet G) w x d = false :=
          updateWord_kernelNet_eq_false_of_adj_of_lt_idxOf hw hed_adj.symm hed hye
        have hyc : updateWord (kernelNet G) w x c = false :=
          updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt hw hcb_adj hcb hxb
        have hyb : updateWord (kernelNet G) w x b = false :=
          updateWord_kernelNet_eq_false_of_adj_of_idxOf_lt hw hba_adj hba hxa
        exact not_mem_fixedPoints_kernelNet_of_neighborSet_eq_pair hnc hyd hyc hyb (hfix x)

/-- Odd-cycle parity lemma: on an odd cyclic group `Fin n`, no Boolean coloring `g : Fin n → Bool`
can alternate strictly at every step `i ↦ i + 1`; hence there exists `i : Fin n` with
`g i = g (i + 1)`. -/
theorem exists_eq_succ_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) (g : Fin n → Bool) :
    ∃ i : Fin n, g i = g (i + 1) := by
  open Fin.NatCast in
  by_contra! hne
  have hcast_succ : ∀ m : ℕ, ((m + 1 : ℕ) : Fin n) = (m : Fin n) + 1 := by
    intro m
    ext
    simp [Fin.val_add, Nat.add_mod]
  have hstep : ∀ m : ℕ, g ((m + 1 : ℕ) : Fin n) = !(g (m : Fin n)) := by
    intro m
    rw [hcast_succ m]
    exact Bool.eq_not_iff.mpr (hne (m : Fin n)).symm
  have heven : ∀ k : ℕ, g ((2 * k : ℕ) : Fin n) = g 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, hstep (2 * k + 1), hstep (2 * k), Bool.not_not, ih]
  rcases hodd with ⟨k, hn⟩
  have hcast_n : ((n : ℕ) : Fin n) = ((2 * k + 1 : ℕ) : Fin n) :=
    congrArg (fun m : ℕ ↦ (m : Fin n)) hn
  have hodd_n : g ((n : ℕ) : Fin n) = !(g 0) := by
    rw [hcast_n, hstep (2 * k), heven k]
  have hcast_self : ((n : ℕ) : Fin n) = 0 := Fin.natCast_self n
  rw [hcast_self] at hodd_n
  cases h0 : g 0 <;> rw [h0] at hodd_n <;> cases hodd_n

private lemma cycleGraph_neighborSet_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).neighborSet v = {v - 1, v + 1} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact SimpleGraph.cycleGraph_neighborSet

private lemma fin_small_ne_zero {n : ℕ} [NeZero n] (hn : 7 ≤ n) :
    (1 + 1 : Fin n) ≠ 0 ∧ (1 + 1 + 1 : Fin n) ≠ 0 ∧
      (1 + 1 + 1 + 1 : Fin n) ≠ 0 ∧ (1 + 1 + 1 + 1 + 1 : Fin n) ≠ 0 := by
  have h1 : (1 : Fin n).val = 1 := Fin.val_one_of_two_le (by omega)
  have h2 : (1 + 1 : Fin n).val = 2 := by
    rw [Fin.val_add_eq_ite, h1, ite_eq_right_iff.mpr (by omega)]
  have h3 : (1 + 1 + 1 : Fin n).val = 3 := by
    rw [Fin.val_add_eq_ite, h2, h1, ite_eq_right_iff.mpr (by omega)]
  have h4 : (1 + 1 + 1 + 1 : Fin n).val = 4 := by
    rw [Fin.val_add_eq_ite, h3, h1, ite_eq_right_iff.mpr (by omega)]
  have h5 : (1 + 1 + 1 + 1 + 1 : Fin n).val = 5 := by
    rw [Fin.val_add_eq_ite, h4, h1, ite_eq_right_iff.mpr (by omega)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    { have h0 := congrArg Fin.val h; simp only [Fin.val_zero] at h0; omega }

/-- No odd cycle `SimpleGraph.cycleGraph n` of order `n ≥ 7` has a permis. -/
theorem not_hasPermis_cycleGraph_odd {n : ℕ} (hodd : Odd n) (hn : 7 ≤ n) :
    ¬ HasPermis (SimpleGraph.cycleGraph n) := by
  have : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  rintro ⟨w, hw, hfix⟩
  let g : Fin n → Bool := fun i ↦ decide (w.idxOf i < w.idxOf (i + 1))
  obtain ⟨i, hi⟩ := exists_eq_succ_of_odd hodd g
  obtain ⟨h2ne, h3ne, h4ne, h5ne⟩ := fin_small_ne_zero hn
  cases hgi : g i
  · have hgi1 : g (i + 1) = false := hi.symm.trans hgi
    have hnot1 : ¬ (w.idxOf i < w.idxOf (i + 1)) := of_decide_eq_false hgi
    have hnot2 : ¬ (w.idxOf (i + 1) < w.idxOf (i + 1 + 1)) := of_decide_eq_false hgi1
    have hadj0 : (SimpleGraph.cycleGraph n).Adj i (i + 1) :=
      TauCeti.cycleGraph_adj_add_one hn3 i
    have hadj1 : (SimpleGraph.cycleGraph n).Adj (i + 1) (i + 1 + 1) :=
      TauCeti.cycleGraph_adj_add_one hn3 (i + 1)
    have hba : w.idxOf (i + 1) < w.idxOf i :=
      (idxOf_lt_or_idxOf_lt_of_ne hw ((SimpleGraph.cycleGraph n).ne_of_adj hadj0)).resolve_left
        hnot1
    have hcb : w.idxOf (i + 1 + 1) < w.idxOf (i + 1) :=
      (idxOf_lt_or_idxOf_lt_of_ne hw ((SimpleGraph.cycleGraph n).ne_of_adj hadj1)).resolve_left
        hnot2
    have hnc : (SimpleGraph.cycleGraph n).neighborSet (i + 1 + 1) =
        {i + 1 + 1 + 1, i + 1} := by
      rw [cycleGraph_neighborSet_of_three_le hn3 (i + 1 + 1), Set.pair_comm]
      have h1 : i + 1 + 1 - 1 = i + 1 := by abel
      rw [h1]
    have hne : (SimpleGraph.cycleGraph n).neighborSet (i + 1 + 1 + 1 + 1) =
        {i + 1 + 1 + 1 + 1 + 1, i + 1 + 1 + 1} := by
      rw [cycleGraph_neighborSet_of_three_le hn3 (i + 1 + 1 + 1 + 1), Set.pair_comm]
      have h1 : i + 1 + 1 + 1 + 1 - 1 = i + 1 + 1 + 1 := by abel
      rw [h1]
    have hbd : i + 1 ≠ i + 1 + 1 + 1 := fun h ↦ h2ne (by
      calc (1 + 1 : Fin n) = (i + 1 + 1 + 1) - (i + 1) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm)
    have had : i ≠ i + 1 + 1 + 1 := fun h ↦ h3ne (by
      calc (1 + 1 + 1 : Fin n) = (i + 1 + 1 + 1) - i := by abel
      _ = 0 := sub_eq_zero.mpr h.symm)
    have hbf : i + 1 ≠ i + 1 + 1 + 1 + 1 + 1 := fun h ↦ h4ne (by
      calc (1 + 1 + 1 + 1 : Fin n) = (i + 1 + 1 + 1 + 1 + 1) - (i + 1) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm)
    have haf : i ≠ i + 1 + 1 + 1 + 1 + 1 := fun h ↦ h5ne (by
      calc (1 + 1 + 1 + 1 + 1 : Fin n) = (i + 1 + 1 + 1 + 1 + 1) - i := by abel
      _ = 0 := sub_eq_zero.mpr h.symm)
    exact not_fixes_kernelNet_of_six_path_segment hw hnc hne hadj0.symm
      hbd had hbf haf hcb hba hfix
  · have hgi1 : g (i + 1) = true := hi.symm.trans hgi
    have hcb : w.idxOf i < w.idxOf (i + 1) := of_decide_eq_true hgi
    have hba : w.idxOf (i + 1) < w.idxOf (i + 1 + 1) := of_decide_eq_true hgi1
    have hadj1 : (SimpleGraph.cycleGraph n).Adj (i + 1) (i + 1 + 1) :=
      TauCeti.cycleGraph_adj_add_one hn3 (i + 1)
    have hnc : (SimpleGraph.cycleGraph n).neighborSet i = {i - 1, i + 1} :=
      cycleGraph_neighborSet_of_three_le hn3 i
    have hne : (SimpleGraph.cycleGraph n).neighborSet (i - 1 - 1) =
        {i - 1 - 1 - 1, i - 1} := by
      rw [cycleGraph_neighborSet_of_three_le hn3 (i - 1 - 1)]
      have h1 : i - 1 - 1 + 1 = i - 1 := by abel
      rw [h1]
    have hbd : i + 1 ≠ i - 1 := fun h ↦ h2ne (by
      calc (1 + 1 : Fin n) = (i + 1) - (i - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h)
    have had : i + 1 + 1 ≠ i - 1 := fun h ↦ h3ne (by
      calc (1 + 1 + 1 : Fin n) = (i + 1 + 1) - (i - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h)
    have hbf : i + 1 ≠ i - 1 - 1 - 1 := fun h ↦ h4ne (by
      calc (1 + 1 + 1 + 1 : Fin n) = (i + 1) - (i - 1 - 1 - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h)
    have haf : i + 1 + 1 ≠ i - 1 - 1 - 1 := fun h ↦ h5ne (by
      calc (1 + 1 + 1 + 1 + 1 : Fin n) = (i + 1 + 1) - (i - 1 - 1 - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h)
    exact not_fixes_kernelNet_of_six_path_segment hw hnc hne hadj1
      hbd had hbf haf hcb hba hfix

/-- For all $2k + 1 \ge 7$ (i.e. $k \ge 3$), the odd hole $C_{2k+1}$ does not have a permis. -/
theorem proposition_bad_cycles {k : ℕ} (hk : 3 ≤ k) :
    ¬ HasPermis (SimpleGraph.cycleGraph (2 * k + 1)) :=
  not_hasPermis_cycleGraph_odd ⟨k, rfl⟩ (by omega)

/-- The heptagon $C_7$ does not have a permis. -/
theorem not_hasPermis_cycleGraph_seven : ¬ HasPermis (SimpleGraph.cycleGraph 7) :=
  proposition_bad_cycles (k := 3) (by decide)

/-! ### 3. Tethered Sets and the Induced Blocking-Set Criterion -/

/-- A subset of vertices `S : Set V` is **tethered** in `G` if there is an edge between every
`s ∈ S` and every external neighbor `t ∈ G.setNeighborSet S \ S`. -/
def IsTethered (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ s ∈ S, ∀ t ∈ G.setNeighborSet S \ S, G.Adj s t

lemma isTethered_def (G : SimpleGraph V) (S : Set V) :
    IsTethered G S = (∀ s ∈ S, ∀ t ∈ G.setNeighborSet S \ S, G.Adj s t) := rfl

@[grind =]
lemma isTethered_iff {G : SimpleGraph V} {S : Set V} :
    IsTethered G S ↔ ∀ s ∈ S, ∀ t ∈ G.setNeighborSet S \ S, G.Adj s t := Iff.rfl

/-- A vertex subset `S` is tethered in `G` if and only if `S` is a graph module (homogeneous set)
of `G`. -/
theorem isTethered_iff_isModule {G : SimpleGraph V} {S : Set V} :
    IsTethered G S ↔ G.IsModule S := by
  constructor
  · intro ht x hx u v hu hv
    constructor
    · intro hxu
      exact (ht v hv x ⟨(G.mem_setNeighborSet S x).mpr ⟨u, hu, hxu.symm⟩, hx⟩).symm
    · intro hxv
      exact (ht u hu x ⟨(G.mem_setNeighborSet S x).mpr ⟨v, hv, hxv.symm⟩, hx⟩).symm
  · intro hM s hs t ⟨htN, htS⟩
    obtain ⟨s₀, hs₀, hadj⟩ := (G.mem_setNeighborSet S t).mp htN
    exact ((hM htS hs₀ hs).mp hadj.symm).symm

/-- Non-zero persistence under a single kernel-network vertex update: if `x` has at least one
`true` entry, then $\mathrm{K}(G)^v(x)$ also has at least one `true` entry. -/
theorem exists_true_updateVertex_kernelNet {G : SimpleGraph V} {x : V → Bool}
    (hx : ∃ u, x u = true) (v : V) :
    ∃ u, updateVertex (kernelNet G) v x u = true := by
  obtain ⟨u, hu⟩ := hx
  by_cases huv : u = v
  · subst huv
    cases hkv : kernelNet G x u
    · obtain ⟨w, hadj, hxw⟩ := kernelNet_eq_false_iff.mp hkv
      refine ⟨w, ?_⟩
      rw [updateVertex_of_ne (kernelNet G) x (G.ne_of_adj hadj).symm]
      exact hxw
    · exact ⟨u, by rw [updateVertex_self, hkv]⟩
  · exact ⟨u, by rw [updateVertex_of_ne (kernelNet G) x huv, hu]⟩

/-- Non-zero persistence under any word update in the kernel network: if `x` has at least one
`true` entry, then $\mathrm{K}(G)^w(x)$ also has at least one `true` entry. -/
theorem exists_true_updateWord_kernelNet {G : SimpleGraph V} {x : V → Bool}
    (hx : ∃ u, x u = true) (w : List V) :
    ∃ u, updateWord (kernelNet G) w x u = true := by
  induction w generalizing x with
  | nil => exact hx
  | cons v w ih =>
    exact ih (exists_true_updateVertex_kernelNet hx v)

/-- If `w` suffixes $\mathrm{K}(G)$ and $\mathrm{K}(G)^w(x) \notin \mathrm{Fix}(\mathrm{K}(G))$,
then `x` is not the all-false configuration (`∃ u, x u = true`). -/
theorem exists_true_of_not_mem_fixedPoints_of_suffixes {G : SimpleGraph V} {w : List V}
    (hw : Suffixes G w) {x : V → Bool}
    (hnot : updateWord (kernelNet G) w x ∉ fixedPoints (kernelNet G)) :
    ∃ u, x u = true := by
  by_contra! hall
  have hones : ones x = ∅ := by
    ext u
    simp [hall u]
  have hind : G.IsIndepSet (ones x) := by
    rw [hones]
    exact Set.pairwise_empty _
  exact hnot (mem_fixedPoints_kernelNet_iff_isIndepDominatingSet.mpr (hw x hind))

/-- Subsequence of a word `w : List V` restricted to a vertex subset `S : Set V`, viewed as a
word in the subtype `S`. -/
noncomputable def restrictWord (S : Set V) : List V → List S
  | [] => []
  | v :: w =>
    by classical exact
      if hv : v ∈ S then ⟨v, hv⟩ :: restrictWord S w else restrictWord S w

@[simp]
lemma restrictWord_nil (S : Set V) : restrictWord S [] = [] := rfl

lemma restrictWord_cons_of_mem {S : Set V} {v : V} (hv : v ∈ S) (w : List V) :
    restrictWord S (v :: w) = ⟨v, hv⟩ :: restrictWord S w := by
  classical simp [restrictWord, hv]

lemma restrictWord_cons_of_not_mem {S : Set V} {v : V} (hv : v ∉ S) (w : List V) :
    restrictWord S (v :: w) = restrictWord S w := by
  classical simp [restrictWord, hv]

@[simp]
lemma mem_restrictWord_iff {S : Set V} {w : List V} {s : S} :
    s ∈ restrictWord S w ↔ (s : V) ∈ w := by
  induction w with
  | nil => simp
  | cons v w ih =>
    by_cases hv : v ∈ S
    · rw [restrictWord_cons_of_mem hv, List.mem_cons, List.mem_cons, ih, Subtype.ext_iff]
    · rw [restrictWord_cons_of_not_mem hv, ih, List.mem_cons]
      have hne : (s : V) ≠ v := fun h ↦ hv (h ▸ s.2)
      simp [hne]

lemma nodup_restrictWord {S : Set V} {w : List V} (hw : w.Nodup) :
    (restrictWord S w).Nodup := by
  induction w with
  | nil => exact List.nodup_nil
  | cons v w ih =>
    rcases List.nodup_cons.mp hw with ⟨hv_not_mem, hw'⟩
    by_cases hv : v ∈ S
    · rw [restrictWord_cons_of_mem hv, List.nodup_cons]
      exact ⟨fun hmem ↦ hv_not_mem (mem_restrictWord_iff.mp hmem), ih hw'⟩
    · rw [restrictWord_cons_of_not_mem hv]
      exact ih hw'

/-- Restricting a permutation word of `V` to any subset `S : Set V` yields a permutation word of
`S`. -/
theorem IsPermutationWord.restrictWord {w : List V} (hw : IsPermutationWord w) (S : Set V) :
    IsPermutationWord (Papers.arxiv_2307_05216.restrictWord S w) :=
  ⟨nodup_restrictWord hw.nodup, fun s ↦ mem_restrictWord_iff.mpr (hw.mem s)⟩

/-- When `x` agrees with `x_S` on `S` and vanishes on `G.setNeighborSet S \ S`, the kernel-network
evaluation on `G` at any `s : S` coincides with the kernel-network evaluation on `G.induce S`. -/
theorem kernelNet_eq_kernelNet_induce_of_zero_on_boundary {G : SimpleGraph V} {S : Set V}
    {x : V → Bool} {x_S : S → Bool}
    (h_agree : ∀ s : S, x s = x_S s)
    (h_zero : ∀ t ∈ G.setNeighborSet S \ S, x t = false) (s : S) :
    kernelNet G x s = kernelNet (G.induce S) x_S s := by
  rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
  constructor
  · intro h u hadj
    rw [← h_agree u]
    exact h u hadj
  · intro h u hadj
    by_cases hu : u ∈ S
    · rw [h_agree ⟨u, hu⟩]
      exact h ⟨u, hu⟩ hadj
    · exact h_zero u ⟨(G.mem_setNeighborSet S u).mpr ⟨s, s.2, hadj⟩, hu⟩

/-- Inductive simulation of $\mathrm{K}(G)^w(x)$ on a tethered set `S`: if `x` agrees with `x_S`
on `S`, `x` is `false` on the exterior neighborhood $T = N(S) \setminus S$, and `x_S` has at least
one `true` entry, then throughout the execution of any word `w`, the state on $T$ remains `false`
and the state on $S$ matches $\mathrm{K}(G[S])^{\hat{w}}(x_S)$. -/
theorem updateWord_kernelNet_induce_of_isTethered {G : SimpleGraph V} {S : Set V}
    (ht : IsTethered G S) (w : List V) {x : V → Bool} {x_S : S → Bool}
    (h_agree : ∀ s : S, x s = x_S s)
    (h_zero : ∀ t ∈ G.setNeighborSet S \ S, x t = false)
    (h_ne_zero : ∃ s : S, x_S s = true) :
    (∀ s : S, updateWord (kernelNet G) w x s =
      updateWord (kernelNet (G.induce S)) (restrictWord S w) x_S s) ∧
    (∀ t ∈ G.setNeighborSet S \ S, updateWord (kernelNet G) w x t = false) := by
  induction w generalizing x x_S with
  | nil => exact ⟨h_agree, h_zero⟩
  | cons v w ih =>
    let x' := updateVertex (kernelNet G) v x
    by_cases hv : v ∈ S
    · rw [restrictWord_cons_of_mem hv, updateWord_cons, updateWord_cons]
      let v_S : S := ⟨v, hv⟩
      let x_S' := updateVertex (kernelNet (G.induce S)) v_S x_S
      have h_agree' : ∀ s : S, x' s = x_S' s := by
        intro s
        by_cases hsv : s = v_S
        · subst hsv
          dsimp [x', x_S', v_S]
          rw [updateVertex_self, updateVertex_self]
          exact kernelNet_eq_kernelNet_induce_of_zero_on_boundary h_agree h_zero ⟨v, hv⟩
        · have hsv_val : (s : V) ≠ v := fun h ↦ hsv (Subtype.ext h)
          dsimp [x', x_S']
          rw [updateVertex_of_ne (kernelNet G) x hsv_val,
            updateVertex_of_ne (kernelNet (G.induce S)) x_S hsv, h_agree s]
      have h_zero' : ∀ t ∈ G.setNeighborSet S \ S, x' t = false := by
        intro t ht_mem
        have htv : t ≠ v := fun h ↦ ht_mem.2 (h ▸ hv)
        dsimp [x']
        rw [updateVertex_of_ne (kernelNet G) x htv]
        exact h_zero t ht_mem
      have h_ne_zero' : ∃ s : S, x_S' s = true :=
        exists_true_updateVertex_kernelNet h_ne_zero v_S
      exact ih h_agree' h_zero' h_ne_zero'
    · rw [restrictWord_cons_of_not_mem hv, updateWord_cons]
      have h_agree' : ∀ s : S, x' s = x_S s := by
        intro s
        have hsv : (s : V) ≠ v := fun h ↦ hv (h ▸ s.2)
        dsimp [x']
        rw [updateVertex_of_ne (kernelNet G) x hsv, h_agree s]
      have h_zero' : ∀ t ∈ G.setNeighborSet S \ S, x' t = false := by
        intro t ht_mem
        by_cases htv : t = v
        · subst htv
          dsimp [x']
          rw [updateVertex_self, kernelNet_eq_false_iff]
          obtain ⟨s, hs⟩ := h_ne_zero
          exact ⟨s, (ht s s.2 t ht_mem).symm, (h_agree s).trans hs⟩
        · dsimp [x']
          rw [updateVertex_of_ne (kernelNet G) x htv]
          exact h_zero t ht_mem
      exact ih h_agree' h_zero' h_ne_zero

/-- If a graph `G` has a tethered set of vertices `S` such that the induced subgraph `G.induce S`
has no permis, then `G` has no permis. -/
theorem proposition_blocking_set {G : SimpleGraph V} {S : Set V}
    (ht : IsTethered G S) (hS : ¬ HasPermis (G.induce S)) :
    ¬ HasPermis G := by
  rintro ⟨w, hw, hfix⟩
  have hw_S : IsPermutationWord (restrictWord S w) := hw.restrictWord S
  have hnot_fix_S : ¬ Fixes (kernelNet (G.induce S)) (restrictWord S w) :=
    fun hfix_S ↦ hS ⟨restrictWord S w, hw_S, hfix_S⟩
  rw [fixes_def, not_forall] at hnot_fix_S
  obtain ⟨x_S, hx_S⟩ := hnot_fix_S
  have h_ne_zero : ∃ s : S, x_S s = true :=
    exists_true_of_not_mem_fixedPoints_of_suffixes hw_S.suffixes hx_S
  let x : V → Bool := fun v ↦ by classical exact if hv : v ∈ S then x_S ⟨v, hv⟩ else false
  have h_agree : ∀ s : S, x s = x_S s := by
    intro ⟨v, hv⟩
    classical simp [x, hv]
  have h_zero : ∀ t ∈ G.setNeighborSet S \ S, x t = false := by
    intro t ht_mem
    classical simp [x, ht_mem.2]
  obtain ⟨hy_agree, hy_zero⟩ :=
    updateWord_kernelNet_induce_of_isTethered ht w h_agree h_zero h_ne_zero
  have hfp := mem_fixedPoints_iff.mp (hfix x)
  refine hx_S (mem_fixedPoints_iff.mpr (funext fun s ↦ ?_))
  rw [← kernelNet_eq_kernelNet_induce_of_zero_on_boundary hy_agree hy_zero s,
    congrFun hfp s, hy_agree s]

/-! ### 4. Complete Joins and Wheel Graphs Without a Permis -/

/-- In the complete join `G₁.join G₂`, the left summand `Set.range Sum.inl` is tethered. -/
theorem isTethered_range_inl_join (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    IsTethered (G₁.join G₂) (Set.range Sum.inl) := by
  rintro _ ⟨u, rfl⟩ t ⟨_, ht⟩
  cases t with
  | inl u' => exact False.elim (ht ⟨u', rfl⟩)
  | inr w => trivial

/-- In the complete join `G₁.join G₂`, the right summand `Set.range Sum.inr` is tethered. -/
theorem isTethered_range_inr_join (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    IsTethered (G₁.join G₂) (Set.range Sum.inr) := by
  rintro _ ⟨w, rfl⟩ t ⟨_, ht⟩
  cases t with
  | inl u => trivial
  | inr w' => exact False.elim (ht ⟨w', rfl⟩)

/-- For any induced graph embedding `f : H ↪g G`, the subgraph `G.induce (Set.range f)` induced
on the image of `f` is canonically isomorphic to `H`. -/
noncomputable def induceRangeIso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) :
    G.induce (Set.range f) ≃g H where
  toEquiv := (Equiv.ofInjective f f.injective).symm
  map_rel_iff' {x y} := by
    obtain ⟨u, hu⟩ := x.2
    obtain ⟨v, hv⟩ := y.2
    have hx : (Equiv.ofInjective f f.injective).symm x = u :=
      (Equiv.ofInjective f f.injective).injective (by simp [hu])
    have hy : (Equiv.ofInjective f f.injective).symm y = v :=
      (Equiv.ofInjective f f.injective).injective (by simp [hv])
    rw [hx, hy, ← f.map_rel_iff]
    change G.Adj (f u) (f v) ↔ G.Adj x.1 y.1
    rw [hu, hv]

/-- Canonical graph isomorphism `(G₁.join G₂).induce (Set.range Sum.inl) ≃g G₁`. -/
noncomputable def induceRangeInlJoinIso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    (G₁.join G₂).induce (Set.range Sum.inl) ≃g G₁ :=
  induceRangeIso (Embedding.joinInl (G := G₁) (H := G₂))

/-- Canonical graph isomorphism `(G₁.join G₂).induce (Set.range Sum.inr) ≃g G₂`. -/
noncomputable def induceRangeInrJoinIso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    (G₁.join G₂).induce (Set.range Sum.inr) ≃g G₂ :=
  induceRangeIso (Embedding.joinInr (G := G₁) (H := G₂))

/-- If `G₁` does not have a permis, then for any graph `G₂`, the complete join `G₁.join G₂` does
not have a permis. -/
theorem not_hasPermis_join_left {G₁ : SimpleGraph V} (G₂ : SimpleGraph W)
    (hG₁ : ¬ HasPermis G₁) :
    ¬ HasPermis (G₁.join G₂) :=
  proposition_blocking_set (isTethered_range_inl_join G₁ G₂) fun h ↦
    hG₁ ((Iso.hasPermis_iff (induceRangeInlJoinIso G₁ G₂)).mp h)

/-- If `G₂` does not have a permis, then for any graph `G₁`, the complete join `G₁.join G₂` does
not have a permis. -/
theorem not_hasPermis_join_right (G₁ : SimpleGraph V) {G₂ : SimpleGraph W}
    (hG₂ : ¬ HasPermis G₂) :
    ¬ HasPermis (G₁.join G₂) :=
  proposition_blocking_set (isTethered_range_inr_join G₁ G₂) fun h ↦
    hG₂ ((Iso.hasPermis_iff (induceRangeInrJoinIso G₁ G₂)).mp h)

/-- For any odd `n ≥ 7` and any graph `H`, the complete join `(SimpleGraph.cycleGraph n).join H`
does not have a permis. -/
theorem not_hasPermis_cycleGraph_odd_join {n : ℕ} (hodd : Odd n) (hn : 7 ≤ n)
    (H : SimpleGraph W) :
    ¬ HasPermis ((SimpleGraph.cycleGraph n).join H) :=
  not_hasPermis_join_left H (not_hasPermis_cycleGraph_odd hodd hn)

/-- For any graph `H`, the complete join $K_2(C_7, H) = C_7 \mathbin{\bar{\cup}} H$ of the
heptagon with `H` does not have a permis. -/
theorem not_hasPermis_cycleGraph_seven_join (H : SimpleGraph W) :
    ¬ HasPermis ((SimpleGraph.cycleGraph 7).join H) :=
  not_hasPermis_join_left H not_hasPermis_cycleGraph_seven

/-- In the wheel graph `SimpleGraph.wheelGraph n` on `Option (Fin n)`, the rim vertex set
`Set.range Option.some` is tethered. -/
theorem isTethered_range_some_wheelGraph (n : ℕ) :
    IsTethered (SimpleGraph.wheelGraph n) (Set.range Option.some) := by
  rintro _ ⟨i, rfl⟩ t ⟨_, ht⟩
  cases t with
  | none => trivial
  | some j => exact False.elim (ht ⟨j, rfl⟩)

/-- Canonical graph isomorphism identifying the rim of `SimpleGraph.wheelGraph n` with
`SimpleGraph.cycleGraph n`. -/
noncomputable def induceRangeSomeWheelGraphIso (n : ℕ) :
    (SimpleGraph.wheelGraph n).induce (Set.range Option.some) ≃g SimpleGraph.cycleGraph n :=
  induceRangeIso (SimpleGraph.Embedding.wheelGraphRim n)

/-- Canonical graph isomorphism $W_{n+1} \cong K_2(C_n, K_1)$ between `SimpleGraph.wheelGraph n`
and `(SimpleGraph.cycleGraph n).join (⊤ : SimpleGraph Unit)`. -/
def wheelGraphIsoJoin (n : ℕ) :
    SimpleGraph.wheelGraph n ≃g (SimpleGraph.cycleGraph n).join (⊤ : SimpleGraph Unit) where
  toFun
    | some i => Sum.inl i
    | none => Sum.inr ()
  invFun
    | Sum.inl i => some i
    | Sum.inr () => none
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | ⟨⟩ <;> rfl
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp

/-- For any odd `n ≥ 7`, the wheel graph `SimpleGraph.wheelGraph n` (on `n + 1` vertices) does
not have a permis. -/
theorem not_hasPermis_wheelGraph_odd {n : ℕ} (hodd : Odd n) (hn : 7 ≤ n) :
    ¬ HasPermis (SimpleGraph.wheelGraph n) :=
  proposition_blocking_set (isTethered_range_some_wheelGraph n) fun h ↦
    not_hasPermis_cycleGraph_odd hodd hn
      ((Iso.hasPermis_iff (induceRangeSomeWheelGraphIso n)).mp h)

/-- For all $2k + 2 \ge 8$ (i.e. $k \ge 3$), the wheel graph $W_{2k+2}$
(`SimpleGraph.wheelGraph (2 * k + 1)`, with hub `none` and $(2k + 1)$-cycle rim) does not have a
permis. -/
theorem corollary_bad_wheels {k : ℕ} (hk : 3 ≤ k) :
    ¬ HasPermis (SimpleGraph.wheelGraph (2 * k + 1)) :=
  not_hasPermis_wheelGraph_odd ⟨k, rfl⟩ (by omega)

/-- The $8$-vertex wheel graph $W_8$ (`SimpleGraph.wheelGraph 7`) does not have a permis. -/
theorem not_hasPermis_wheelGraph_seven : ¬ HasPermis (SimpleGraph.wheelGraph 7) :=
  corollary_bad_wheels (k := 3) (by decide)

end Papers.arxiv_2307_05216
