module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2312_02805.SpecialPartitions
public import TauCeti.Combinatorics.TreeWalk.Leading
import all TauCeti.Combinatorics.TreeWalk.Leading

/-!
# Special Symmetric Partitions and the Closed-Walk Tree Bijection

Section 3.1 combinatorial core of `arXiv:2312.02805v1` under standard Lean axioms: Remark 3.2
(`not_isTree_walkGraph_of_unique_step`), Properties 1–3, Lemma 3.3, Proposition 3.5
(`gammaPiEquivLooplessTreeWalk`), vertex degrees of `partitionGraph π` on `NC_2(2m)`, and the
rooted planar tree / `ClosedTreeWalk` isomorphism bridge (`Proposition 2.2(a)`).
-/

public section

namespace Papers.arxiv_2312_02805

open Finset

/-! ### Step-edge helpers and Remark 3.2 -/

private def walkVert {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) (j : Fin k) : σ.parts :=
  ⟨σ.part j, σ.part_mem.2 (mem_univ j)⟩

private theorem walkVert_eq_of_mem {k : ℕ} {σ : Finpartition (univ : Finset (Fin k))}
    {U : σ.parts} {j : Fin k} (hj : j ∈ U.1) : walkVert σ j = U :=
  Subtype.ext (σ.part_eq_of_mem U.2 hj)

private def stepEdge {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) (j : Fin k) :
    Sym2 σ.parts := s(walkVert σ j, walkVert σ (cyclicShiftPerm k j))

private theorem stepEdge_eq_iff {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) (i j : Fin k) :
    stepEdge σ i = stepEdge σ j ↔
      s(σ.part i, σ.part (cyclicShiftPerm k i)) = s(σ.part j, σ.part (cyclicShiftPerm k j)) := by
  simp only [stepEdge, Sym2.eq_iff, Subtype.ext_iff, walkVert]

private theorem adj_walkVert_step {k : ℕ} {σ : Finpartition (univ : Finset (Fin k))}
    (hloop : IsLooplessWalk σ) (j : Fin k) :
    (walkGraph σ).Adj (walkVert σ j) (walkVert σ (cyclicShiftPerm k j)) :=
  (walkGraph_adj σ _ _).2 ⟨fun h => (isLooplessWalk_def σ).1 hloop j (congrArg Subtype.val h), j,
    Or.inl ⟨σ.mem_part (mem_univ j), σ.mem_part (mem_univ _)⟩⟩

private theorem exists_stepEdge_of_mem_edgeSet {k : ℕ} {σ : Finpartition (univ : Finset (Fin k))}
    {e : Sym2 σ.parts} (he : e ∈ (walkGraph σ).edgeSet) : ∃ j : Fin k, stepEdge σ j = e := by
  induction e using Sym2.ind with
  | _ U W =>
    obtain ⟨_, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (walkGraph_adj σ _ _).1 ((SimpleGraph.mem_edgeSet _).1 he)
    · exact ⟨j, by rw [stepEdge, walkVert_eq_of_mem h1, walkVert_eq_of_mem h2]⟩
    · exact ⟨j, by rw [stepEdge, walkVert_eq_of_mem h1, walkVert_eq_of_mem h2, Sym2.eq_swap]⟩

private theorem cyclicShiftPerm_iterate_val {k : ℕ} (j : Fin k) (n : ℕ) :
    (((cyclicShiftPerm k) ^ n) j).val = (j.val + n) % k := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_cyclicShiftPerm, ih, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod, Nat.add_assoc]

private theorem zpow_invariance {α β : Type*} (f : Equiv.Perm α) (g : α → β)
    (hg : ∀ x, g (f x) = g x) (z : ℤ) : ∀ x : α, g ((f ^ z) x) = g x := by
  refine Int.induction_on z (fun _ => by simp) (fun _ ih x => ?_) (fun _ ih x => ?_)
  · rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hg]
  · rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih, ← hg (f⁻¹ x)]; simp

private theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem card_filter_Ico_zmod2 {k : ℕ} (S : Finset (Fin k)) {a b : ℕ} (hab : a ≤ b) :
    ((S.filter fun u : Fin k => a ≤ u.val ∧ u.val < b).card : ZMod 2) =
      ((S.filter fun u : Fin k => u.val < b).card : ZMod 2) -
      ((S.filter fun u : Fin k => u.val < a).card : ZMod 2) := by
  have hdisj : Disjoint (S.filter fun u : Fin k => u.val < a)
      (S.filter fun u : Fin k => a ≤ u.val ∧ u.val < b) :=
    disjoint_left.2 fun u h1 h2 => (mem_filter.1 h1).2.not_ge (mem_filter.1 h2).2.1
  have hu : (S.filter fun u : Fin k => u.val < b) = (S.filter fun u : Fin k => u.val < a) ∪
      (S.filter fun u : Fin k => a ≤ u.val ∧ u.val < b) := by
    ext u; simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hS, hb⟩ => (lt_or_ge u.val a).elim (fun h => Or.inl ⟨hS, h⟩)
      (fun h => Or.inr ⟨hS, h, hb⟩), fun h => h.elim (fun ⟨hS, ha⟩ => ⟨hS, ha.trans_le hab⟩)
      (fun ⟨hS, _, hb⟩ => ⟨hS, hb⟩)⟩
  rw [hu, card_union_of_disjoint hdisj, Nat.cast_add]; ring

private theorem card_filter_lt_zmod2_eq {k : ℕ} (S : Finset (Fin k)) (g : ℕ → ZMod 2)
    (hstep : ∀ m (hm : m < k), g (m + 1) - g m = if (⟨m, hm⟩ : Fin k) ∈ S then 1 else 0)
    {n : ℕ} (hn : n ≤ k) :
    ((S.filter fun j : Fin k => j.val < n).card : ZMod 2) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm : m < k := Nat.lt_of_succ_le hn; let jm : Fin k := ⟨m, hm⟩; have hs := hstep m hm
    by_cases hjm : jm ∈ S
    · have hins : (S.filter fun j : Fin k => j.val < m + 1) =
          insert jm (S.filter fun j : Fin k => j.val < m) := by
        ext j; simp only [mem_filter, mem_insert, Fin.ext_iff, Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun ⟨hj, h⟩ => h.elim (fun hlt => Or.inr ⟨hj, hlt⟩) Or.inl, fun h =>
          h.elim (fun he => ⟨Fin.ext he ▸ hjm, Or.inr he⟩) (fun ⟨hj, hlt⟩ => ⟨hj, Or.inl hlt⟩)⟩
      rw [ite_eq_left_iff.2 (fun h => (h hjm).elim)] at hs
      have hnm : jm ∉ S.filter fun j : Fin k => j.val < m := fun h => lt_irrefl m (mem_filter.1 h).2
      rw [hins, card_insert_of_notMem hnm, Nat.cast_add, Nat.cast_one, ih hm.le, ← hs]; ring
    · have hsame : (S.filter fun j : Fin k => j.val < m + 1) =
          S.filter fun j : Fin k => j.val < m := by
        ext j; simp only [mem_filter, Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun ⟨hj, h⟩ => ⟨hj, h.resolve_right fun he => hjm ((Fin.ext he : j = jm) ▸ hj)⟩,
          fun ⟨hj, h⟩ => ⟨hj, Or.inl h⟩⟩
      rw [ite_eq_right_iff.2 (fun h => (hjm h).elim)] at hs; rw [hsame, ih hm.le, sub_eq_zero.1 hs]

private theorem card_filter_Ico_zmod2_eq {k : ℕ} (S : Finset (Fin k)) (g : ℕ → ZMod 2)
    (hstep : ∀ m (hm : m < k), g (m + 1) - g m = if (⟨m, hm⟩ : Fin k) ∈ S then 1 else 0)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    ((S.filter fun j : Fin k => a ≤ j.val ∧ j.val < b).card : ZMod 2) = g b - g a := by
  rw [card_filter_Ico_zmod2 S hab, card_filter_lt_zmod2_eq S g hstep hb,
    card_filter_lt_zmod2_eq S g hstep (hab.trans hb)]; ring

private theorem finpartition_eq_of_le_of_card_parts_eq {α : Type*} [LinearOrder α]
    {a : Finset α} {σ τ : Finpartition a} (hle : σ ≤ τ) (hcard : #σ.parts = #τ.parts) :
    σ = τ := by
  let f : σ.parts → τ.parts := fun W =>
    ⟨τ.part (W.1.min' (σ.nonempty_of_mem_parts W.2)), τ.part_mem.2 (σ.le W.2 (min'_mem _ _))⟩
  have hf_eq : ∀ (W : σ.parts) {Y}, Y ∈ τ.parts → W.1 ⊆ Y → (f W).1 = Y :=
    fun W _ hY hWY => τ.part_eq_of_mem hY (hWY (min'_mem _ _))
  have hf_inj : Function.Injective f := (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq (by simp [hcard]))).2 fun Y => by
      obtain ⟨y, hy⟩ := τ.nonempty_of_mem_parts Y.2
      obtain ⟨W, hW, hyW⟩ := σ.exists_mem (τ.le Y.2 hy); obtain ⟨Y', hY', hWY'⟩ := hle hW
      exact ⟨⟨W, hW⟩, Subtype.ext (hf_eq ⟨W, hW⟩ Y.2
        (τ.eq_of_mem_parts hY' Y.2 (hWY' hyW) hy ▸ hWY'))⟩
  refine Finpartition.ext (Finset.eq_of_subset_of_card_le (fun U hU => ?_) hcard.ge)
  obtain ⟨V, hV, hUV⟩ := hle hU
  have heq : U = V := subset_antisymm hUV fun x hxV => by
    obtain ⟨U', hU', hxU'⟩ := σ.exists_mem (τ.le hV hxV); obtain ⟨V', hV', hU'V'⟩ := hle hU'
    have hU'eq : U' = U := Subtype.ext_iff.1 (hf_inj (Subtype.ext
      ((hf_eq ⟨U', hU'⟩ hV (τ.eq_of_mem_parts hV' hV (hU'V' hxU') hxV ▸ hU'V')).trans
        (hf_eq ⟨U, hU⟩ hV hUV).symm)))
    exact hU'eq ▸ hxU'
  exact heq ▸ hV

/-- Remark 3.2: if a loopless closed walk traverses some edge at only one step, `walkGraph σ` is
not a tree. -/
theorem not_isTree_walkGraph_of_unique_step {k : ℕ} (hk : 0 < k)
    {σ : Finpartition (univ : Finset (Fin k))} (hloop : IsLooplessWalk σ) (j₀ : Fin k)
    (huniq : ∀ j : Fin k,
      s(σ.part j, σ.part (cyclicShiftPerm k j)) = s(σ.part j₀, σ.part (cyclicShiftPerm k j₀)) →
        j = j₀) :
    ¬ (walkGraph σ).IsTree := fun htree => by
  have hnr : ¬ ((walkGraph σ).deleteEdges {stepEdge σ j₀}).Reachable
      (walkVert σ j₀) (walkVert σ (cyclicShiftPerm k j₀)) :=
    SimpleGraph.isBridge_iff.1
      ((SimpleGraph.isAcyclic_iff_forall_isBridge.1 htree.isAcyclic) (adj_walkVert_step hloop j₀))
  have hwalk : ∀ n < k, ((walkGraph σ).deleteEdges {stepEdge σ j₀}).Reachable
      (walkVert σ (cyclicShiftPerm k j₀)) (walkVert σ (((cyclicShiftPerm k) ^ (n + 1)) j₀)) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; refine (ih (Nat.lt_of_succ_lt hm)).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.deleteEdges_adj, pow_succ' _ (m + 1), Equiv.Perm.mul_apply]
      refine ⟨adj_walkVert_step hloop _, fun hmem => ?_⟩
      have hval := congrArg Fin.val
        (huniq _ ((stepEdge_eq_iff σ _ j₀).1 (Set.mem_singleton_iff.1 hmem)))
      rw [cyclicShiftPerm_iterate_val] at hval
      by_cases h1 : j₀.val + (m + 1) < k
      · rw [Nat.mod_eq_of_lt h1] at hval; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hback := hwalk (k - 1) (Nat.sub_lt hk Nat.zero_lt_one)
  have hpow : ((cyclicShiftPerm k) ^ k) j₀ = j₀ := by
    ext; rw [cyclicShiftPerm_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
  rw [Nat.sub_add_cancel hk, hpow] at hback; exact hnr hback.symm

/-! ### Edge-traversal partition and forward direction (loopless tree walk → `SS(k)`) -/

private theorem dist_step_mod_two {k : ℕ} (hk : 0 < k)
    {σ : Finpartition (univ : Finset (Fin k))} (hloop : IsLooplessWalk σ)
    (htree : (walkGraph σ).IsTree) (n : ℕ) :
    (walkGraph σ).dist (walkVert σ ⟨0, hk⟩) (walkVert σ (((cyclicShiftPerm k) ^ n) ⟨0, hk⟩)) % 2 =
      n % 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hadj : (walkGraph σ).Adj (walkVert σ (((cyclicShiftPerm k) ^ m) ⟨0, hk⟩))
        (walkVert σ (((cyclicShiftPerm k) ^ (m + 1)) ⟨0, hk⟩)) := by
      rw [pow_succ', Equiv.Perm.mul_apply]; exact adj_walkVert_step hloop _
    rcases htree.dist_eq_dist_add_one_of_adj (walkVert σ ⟨0, hk⟩) hadj with h | h <;> omega

/-- A loopless closed walk whose collapsed graph is a tree must have even length `k`. -/
theorem even_length_of_isLooplessWalk_isTree {k : ℕ} (hk : 0 < k)
    {σ : Finpartition (univ : Finset (Fin k))} (hloop : IsLooplessWalk σ)
    (htree : (walkGraph σ).IsTree) : Even k := by
  have h := dist_step_mod_two hk hloop htree k
  have hpow : ((cyclicShiftPerm k) ^ k) ⟨0, hk⟩ = ⟨0, hk⟩ := by
    ext; rw [cyclicShiftPerm_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  rw [hpow, SimpleGraph.dist_self] at h; exact even_iff_two_dvd.2 (Nat.dvd_of_mod_eq_zero h.symm)

/-- Property 1: in a loopless tree walk, every block of `σ` has uniform parity modulo `2`. -/
theorem parity_eq_of_isLooplessWalk_isTree {k : ℕ}
    {σ : Finpartition (univ : Finset (Fin k))} (hloop : IsLooplessWalk σ)
    (htree : (walkGraph σ).IsTree) {U : Finset (Fin k)} (hU : U ∈ σ.parts) {a b : Fin k}
    (ha : a ∈ U) (hb : b ∈ U) : a.val % 2 = b.val % 2 := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => (hk0 ▸ a).elim0
  have hpow : ∀ x : Fin k, ((cyclicShiftPerm k) ^ x.val) ⟨0, hk⟩ = x := fun x => by
    ext; rw [cyclicShiftPerm_iterate_val]; simp [Nat.mod_eq_of_lt x.isLt]
  have hva : walkVert σ a = walkVert σ b :=
    Subtype.ext ((σ.part_eq_of_mem hU ha).trans (σ.part_eq_of_mem hU hb).symm)
  have h1 := dist_step_mod_two hk hloop htree a.val
  have h2 := dist_step_mod_two hk hloop htree b.val
  rw [hpow a, hva] at h1; rw [hpow b] at h2; exact h1.symm.trans h2

/-- Counterexample showing `IsLooplessWalk` is required in Property 1: for `k = 2` and `π = ⊥`,
`partitionGraph π` is a one-vertex tree while `gammaPi π = ⊤` mixes even and odd indices. -/
theorem loopless_needed_for_parity_counterexample :
    let π : Finpartition (univ : Finset (Fin 2)) := ⊥
    (partitionGraph π).IsTree ∧ ¬ IsLooplessWalk (gammaPi π) ∧
      ∃ U ∈ (gammaPi π).parts, ∃ a ∈ U, ∃ b ∈ U, a.val % 2 ≠ b.val % 2 := by
  dsimp only
  have hgp : gammaPi (⊥ : Finpartition (univ : Finset (Fin 2))) = ⊤ := by
    apply Finpartition.ext_of_part; intro x _; ext y
    rw [mem_part_gammaPi_iff, Finpartition.part_top (mem_univ x), shiftPartPerm_def,
      partPerm_eq_formPerm, Finpartition.formPerm_bot, mul_one, cyclicShiftPerm_def]
    simp only [mem_univ, iff_true]
    fin_cases x <;> fin_cases y <;>
      first | exact Equiv.Perm.SameCycle.refl _ _ | exact ⟨1, by decide⟩
  have hne_bot : (univ : Finset (Fin 2)) ≠ ⊥ := by decide
  have : Subsingleton (gammaPi (⊥ : Finpartition (univ : Finset (Fin 2)))).parts := by
    rw [hgp, Finpartition.parts_top hne_bot]; infer_instance
  have : Nonempty (gammaPi (⊥ : Finpartition (univ : Finset (Fin 2)))).parts :=
    ⟨⟨(gammaPi ⊥).part 0, (gammaPi ⊥).part_mem.2 (mem_univ 0)⟩⟩
  refine ⟨SimpleGraph.IsTree.of_subsingleton,
    fun hloop => (isLooplessWalk_def _).1 hloop 0 (by rw [hgp]; simp), univ,
    by rw [hgp, Finpartition.parts_top hne_bot]; simp, 0, mem_univ 0, 1, mem_univ 1, by decide⟩

private def ofKer {k : ℕ} {α : Type*} [DecidableEq α] (f : Fin k → α) :
    Finpartition (univ : Finset (Fin k)) :=
  let _inst : DecidableRel (Setoid.ker f) := fun a b => inferInstanceAs (Decidable (f a = f b))
  Finpartition.ofSetoid (Setoid.ker f)

private theorem mem_part_ofKer_iff {k : ℕ} {α : Type*} [DecidableEq α] (f : Fin k → α)
    {i j : Fin k} : j ∈ (ofKer f).part i ↔ f i = f j := by
  let _inst : DecidableRel (Setoid.ker f).r := fun a b => inferInstanceAs (Decidable (f a = f b))
  exact Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker f) (a := i) (b := j)

private theorem part_ofKer_eq_iff {k : ℕ} {α : Type*} [DecidableEq α] (f : Fin k → α)
    {i j : Fin k} : (ofKer f).part i = (ofKer f).part j ↔ f i = f j := by
  rw [← (ofKer f).mem_part_iff_part_eq_part (mem_univ i) (mem_univ j), mem_part_ofKer_iff, eq_comm]

/-- The edge-traversal partition of `Fin k` induced by `σ`, grouping steps `j` that traverse the
same undirected edge `s(σ.part j, σ.part (cyclicShiftPerm k j))`. -/
def edgePartition {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) :
    Finpartition (univ : Finset (Fin k)) :=
  ofKer fun j => s(σ.part j, σ.part (cyclicShiftPerm k j))

theorem edgePartition_def {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) :
    edgePartition σ =
      let f : Fin k → Sym2 (Finset (Fin k)) := fun j => s(σ.part j, σ.part (cyclicShiftPerm k j))
      let _inst : DecidableRel (Setoid.ker f) := fun a b => inferInstanceAs (Decidable (f a = f b))
      Finpartition.ofSetoid (Setoid.ker f) := by rfl

@[simp]
theorem mem_part_edgePartition_iff {k : ℕ} (σ : Finpartition (univ : Finset (Fin k)))
    {i j : Fin k} :
    j ∈ (edgePartition σ).part i ↔
      s(σ.part i, σ.part (cyclicShiftPerm k i)) = s(σ.part j, σ.part (cyclicShiftPerm k j)) :=
  mem_part_ofKer_iff _

/-- Two indices share a block of `edgePartition σ` iff they traverse the same unordered edge. -/
theorem part_edgePartition_eq_iff {k : ℕ} (σ : Finpartition (univ : Finset (Fin k)))
    {i j : Fin k} :
    (edgePartition σ).part i = (edgePartition σ).part j ↔
      s(σ.part i, σ.part (cyclicShiftPerm k i)) = s(σ.part j, σ.part (cyclicShiftPerm k j)) :=
  part_ofKer_eq_iff _

private theorem card_edgeFinset_walkGraph_eq_card_edgePartition {k : ℕ}
    {σ : Finpartition (univ : Finset (Fin k))} (hloop : IsLooplessWalk σ) :
    #(walkGraph σ).edgeFinset = #(edgePartition σ).parts :=
  (Finset.card_bij (fun V hV => stepEdge σ (V.min' ((edgePartition σ).nonempty_of_mem_parts hV)))
    (fun _ _ => SimpleGraph.mem_edgeFinset.2 (adj_walkVert_step hloop _))
    (fun V₁ hV₁ V₂ hV₂ heq => by
      rw [← (edgePartition σ).part_eq_of_mem hV₁ (min'_mem V₁
        ((edgePartition σ).nonempty_of_mem_parts hV₁)),
        ← (edgePartition σ).part_eq_of_mem hV₂ (min'_mem V₂
        ((edgePartition σ).nonempty_of_mem_parts hV₂)), part_edgePartition_eq_iff]
      exact (stepEdge_eq_iff σ _ _).1 heq)
    (fun e he => by
      obtain ⟨j, rfl⟩ := exists_stepEdge_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he)
      refine ⟨(edgePartition σ).part j, (edgePartition σ).part_mem.2 (mem_univ j), ?_⟩
      exact (stepEdge_eq_iff σ _ _).2 ((mem_part_edgePartition_iff σ).1 (min'_mem _ _)).symm)).symm

private noncomputable def stepSide {k : ℕ} (σ : Finpartition (univ : Finset (Fin k)))
    (j₀ : Fin k) (w : σ.parts) : ZMod 2 := by
  classical exact if ((walkGraph σ).deleteEdges {stepEdge σ j₀}).Reachable (walkVert σ j₀) w
    then 0 else 1

private theorem stepSide_adj_iff {k : ℕ} {σ : Finpartition (univ : Finset (Fin k))}
    (hloop : IsLooplessWalk σ) (htree : (walkGraph σ).IsTree) (j₀ j : Fin k) :
    stepSide σ j₀ (walkVert σ j) ≠ stepSide σ j₀ (walkVert σ (cyclicShiftPerm k j)) ↔
      j ∈ (edgePartition σ).part j₀ := by
  classical
  have hnr : ¬ ((walkGraph σ).deleteEdges {stepEdge σ j₀}).Reachable
      (walkVert σ j₀) (walkVert σ (cyclicShiftPerm k j₀)) :=
    SimpleGraph.isBridge_iff.1 ((SimpleGraph.isAcyclic_iff_forall_isBridge.1 htree.isAcyclic)
      (adj_walkVert_step hloop j₀))
  rw [mem_part_edgePartition_iff, ← stepEdge_eq_iff, eq_comm]
  refine ⟨fun hne => by_contra fun hne_e => ?_, fun heq => ?_⟩
  · have hadj' : ((walkGraph σ).deleteEdges {stepEdge σ j₀}).Adj
        (walkVert σ j) (walkVert σ (cyclicShiftPerm k j)) :=
      SimpleGraph.deleteEdges_adj.2
        ⟨adj_walkVert_step hloop j, fun h => hne_e (Set.mem_singleton_iff.1 h)⟩
    have hiff : ((walkGraph σ).deleteEdges {stepEdge σ j₀}).Reachable
          (walkVert σ j₀) (walkVert σ j) ↔
        ((walkGraph σ).deleteEdges {stepEdge σ j₀}).Reachable
          (walkVert σ j₀) (walkVert σ (cyclicShiftPerm k j)) :=
      ⟨fun h => h.trans hadj'.reachable, fun h => h.trans hadj'.symm.reachable⟩
    exact hne (by dsimp only [stepSide]; simp only [hiff])
  · rw [stepEdge, stepEdge, Sym2.eq_iff] at heq
    have hr := SimpleGraph.Reachable.refl
      (G := (walkGraph σ).deleteEdges {stepEdge σ j₀}) (walkVert σ j₀)
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · dsimp only [stepSide]; rw [h1, h2, ite_eq_left_iff.2 (fun h => (h hr).elim),
        ite_eq_right_iff.2 (fun h => (hnr h).elim)]; decide

private def walkVertAt {k : ℕ} (hk : 0 < k) (σ : Finpartition (univ : Finset (Fin k))) (n : ℕ) :
    σ.parts := walkVert σ ⟨n % k, Nat.mod_lt n hk⟩

private theorem walkVertAt_val {k : ℕ} (hk : 0 < k) (σ : Finpartition (univ : Finset (Fin k)))
    (j : Fin k) : walkVertAt hk σ j.val = walkVert σ j := by
  dsimp only [walkVertAt]; congr 1; ext; exact Nat.mod_eq_of_lt j.isLt

private theorem walkVertAt_succ {k : ℕ} (hk : 0 < k) (σ : Finpartition (univ : Finset (Fin k)))
    (j : Fin k) : walkVertAt hk σ (j.val + 1) = walkVert σ (cyclicShiftPerm k j) := by
  dsimp only [walkVertAt]; congr 1; ext; exact (val_cyclicShiftPerm j).symm

private theorem walkVertAt_self {k : ℕ} (hk : 0 < k) (σ : Finpartition (univ : Finset (Fin k))) :
    walkVertAt hk σ k = walkVertAt hk σ 0 := by dsimp only [walkVertAt]; congr 1; ext; simp

private theorem stepSide_walkVertAt_step {k : ℕ} (hk : 0 < k)
    {σ : Finpartition (univ : Finset (Fin k))} (hloop : IsLooplessWalk σ)
    (htree : (walkGraph σ).IsTree) (j₀ : Fin k) (m : ℕ) (hm : m < k) :
    stepSide σ j₀ (walkVertAt hk σ (m + 1)) - stepSide σ j₀ (walkVertAt hk σ m) =
      if (⟨m, hm⟩ : Fin k) ∈ (edgePartition σ).part j₀ then 1 else 0 := by
  rw [walkVertAt_val hk σ ⟨m, hm⟩, walkVertAt_succ hk σ ⟨m, hm⟩]
  have hiff := stepSide_adj_iff hloop htree j₀ ⟨m, hm⟩
  split_ifs with hjm
  · have hne := (hiff.2 hjm).symm
    revert hne; generalize stepSide _ _ _ = a; generalize stepSide _ _ _ = b
    fin_cases a <;> fin_cases b <;> intro h <;> first | exact (h rfl).elim | decide
  · rw [by_contra fun hne => hjm (hiff.1 fun h => hne h.symm), sub_self]

/-- Lemma 3.3: in a loopless tree walk, every block of `edgePartition σ` has even cardinality. -/
theorem even_card_of_isLooplessWalk_isTree {k : ℕ}
    {σ : Finpartition (univ : Finset (Fin k))} (hloop : IsLooplessWalk σ)
    (htree : (walkGraph σ).IsTree) {V : Finset (Fin k)} (hV : V ∈ (edgePartition σ).parts) :
    Even #V := by
  obtain ⟨j₀, hj₀⟩ := (edgePartition σ).nonempty_of_mem_parts hV
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => (hk0 ▸ j₀).elim0
  have hVeq : V = ((edgePartition σ).part j₀).filter fun j : Fin k => j.val < k := by
    rw [← (edgePartition σ).part_eq_of_mem hV hj₀]; ext j; simp
  rw [hVeq, ← ZMod.natCast_eq_zero_iff_even, card_filter_lt_zmod2_eq _ _
    (stepSide_walkVertAt_step hk hloop htree j₀) le_rfl, walkVertAt_self, sub_self]

private theorem partPerm_wrap_bounds {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    {x : Fin k} (hlt : ¬ x < partPerm π x) : ∀ z ∈ π.part x, partPerm π x ≤ z ∧ z ≤ x :=
  ((π.formPerm_apply_eq_iff (mem_univ x)).1
    (partPerm_eq_formPerm π ▸ rfl : π.formPerm x = partPerm π x)).2.2 (not_lt.1 hlt)

private theorem walkVert_partPerm_edgePartition_eq {k : ℕ}
    {σ : Finpartition (univ : Finset (Fin k))} (hloop : IsLooplessWalk σ)
    (htree : (walkGraph σ).IsTree) (x : Fin k) :
    walkVert σ (partPerm (edgePartition σ) x) = walkVert σ (cyclicShiftPerm k x) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => (hk0 ▸ x).elim0
  have hside : stepSide σ x (walkVert σ (partPerm (edgePartition σ) x)) =
      stepSide σ x (walkVert σ (cyclicShiftPerm k x)) := by
    by_cases hlt : x < partPerm (edgePartition σ) x
    · obtain ⟨_, _, hab, hmid⟩ := (isSuccessiveIn_def _ _ _).1
        (isSuccessiveIn_partPerm_of_lt (edgePartition σ) hlt)
      have hemp : (((edgePartition σ).part x).filter fun j : Fin k =>
          x.val + 1 ≤ j.val ∧ j.val < (partPerm (edgePartition σ) x).val) = ∅ :=
        eq_empty_of_forall_notMem fun j hj =>
          hmid j (Fin.lt_def.2 (by have := (mem_filter.1 hj).2.1; omega))
            (Fin.lt_def.2 (mem_filter.1 hj).2.2) (mem_filter.1 hj).1
      have hsum := card_filter_Ico_zmod2_eq _ _ (stepSide_walkVertAt_step hk hloop htree x)
        (Nat.succ_le_of_lt hab) (partPerm (edgePartition σ) x).isLt.le
      rw [hemp, card_empty, Nat.cast_zero, walkVertAt_succ, walkVertAt_val] at hsum
      exact sub_eq_zero.1 hsum.symm
    · have hwrap := partPerm_wrap_bounds hlt
      have hlo_emp : (((edgePartition σ).part x).filter fun j : Fin k =>
          j.val < (partPerm (edgePartition σ) x).val) = ∅ :=
        eq_empty_of_forall_notMem fun j hj =>
          (Fin.lt_def.2 (mem_filter.1 hj).2).not_ge (hwrap j (mem_filter.1 hj).1).1
      have hhi_emp : (((edgePartition σ).part x).filter fun j : Fin k =>
          x.val + 1 ≤ j.val ∧ j.val < k) = ∅ :=
        eq_empty_of_forall_notMem fun j hj =>
          (Fin.lt_def.2 (by have := (mem_filter.1 hj).2.1; omega : x.val < j.val)).not_ge
            (hwrap j (mem_filter.1 hj).1).2
      have hlo := card_filter_lt_zmod2_eq _ _ (stepSide_walkVertAt_step hk hloop htree x)
        (partPerm (edgePartition σ) x).isLt.le
      have hhi := card_filter_Ico_zmod2_eq _ _ (stepSide_walkVertAt_step hk hloop htree x)
        (Nat.succ_le_of_lt x.isLt) le_rfl
      rw [hlo_emp, card_empty, Nat.cast_zero, walkVertAt_val] at hlo
      rw [hhi_emp, card_empty, Nat.cast_zero, walkVertAt_succ, walkVertAt_self] at hhi
      exact (sub_eq_zero.1 hlo.symm).trans (sub_eq_zero.1 hhi.symm)
  have hstep := (stepEdge_eq_iff σ x (partPerm (edgePartition σ) x)).2
    ((mem_part_edgePartition_iff σ).1 (partPerm_mem_part (edgePartition σ) x))
  rw [stepEdge, stepEdge, Sym2.eq_iff] at hstep
  rcases hstep with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact (((stepSide_adj_iff hloop htree x x).2 ((edgePartition σ).mem_part (mem_univ x)))
      (h1.symm ▸ hside)).elim
  · exact h2.symm

/-- Proposition 3.5 (forward): for any loopless tree walk `σ`, `edgePartition σ ∈ SS(k)`. -/
theorem edgePartition_mem_specialSymmetricFinset {k : ℕ}
    {σ : Finpartition (univ : Finset (Fin k))} (hloop : IsLooplessWalk σ)
    (htree : (walkGraph σ).IsTree) : edgePartition σ ∈ specialSymmetricFinset k := by
  rw [mem_specialSymmetricFinset, isSpecialSymmetricPartition_def]
  refine ⟨fun V hV => even_card_of_isLooplessWalk_isTree hloop htree hV,
    fun V hV a b hs W hW => ?_⟩
  obtain ⟨_, _, hab, _⟩ := (isSuccessiveIn_def _ _ _).1 hs
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => (hk0 ▸ a).elim0
  obtain ⟨j₀, hj₀⟩ := (edgePartition σ).nonempty_of_mem_parts hW
  have hW_eq : W.filter (fun x => a < x ∧ x < b) =
      ((edgePartition σ).part j₀).filter fun j : Fin k => a.val + 1 ≤ j.val ∧ j.val < b.val := by
    rw [← (edgePartition σ).part_eq_of_mem hW hj₀]; ext j
    simp only [mem_filter, Fin.lt_def]; exact and_congr_right fun _ => by omega
  have h1 := card_filter_Ico_zmod2_eq _ _ (stepSide_walkVertAt_step hk hloop htree j₀)
    (Nat.succ_le_of_lt hab) b.isLt.le
  have hsame : walkVert σ b = walkVert σ (cyclicShiftPerm k a) :=
    partPerm_eq_of_isSuccessiveIn hV hs ▸ walkVert_partPerm_edgePartition_eq hloop htree a
  rw [hW_eq, ← ZMod.natCast_eq_zero_iff_even, h1, walkVertAt_succ, walkVertAt_val, hsame, sub_self]

/-! ### Converse direction (`SS(k)` → loopless tree walk) and `gammaPiEquivLooplessTreeWalk` -/

private def blockParityCocycle {k : ℕ} (π : Finpartition (univ : Finset (Fin k)))
    (j : Fin k) (B : π.parts) : ZMod 2 :=
  ((B.1.filter fun u : Fin k => u.val < j.val).card : ZMod 2)

private theorem card_filter_eq_zmod2 {k : ℕ} (π : Finpartition (univ : Finset (Fin k)))
    (B : π.parts) (a : Fin k) :
    ((B.1.filter (· = a)).card : ZMod 2) = if B.1 = π.part a then 1 else 0 := by
  by_cases ha : a ∈ B.1
  · have hf : B.1.filter (· = a) = {a} := by
      ext u; simp only [mem_filter, mem_singleton]; exact ⟨(·.2), fun h => ⟨h ▸ ha, h⟩⟩
    rw [hf, card_singleton, Nat.cast_one,
      ite_eq_left_iff.2 (fun h => (h (π.part_eq_of_mem B.2 ha).symm).elim)]
  · have hBne : B.1 ≠ π.part a := fun h => ha (h ▸ π.mem_part (mem_univ a))
    have hf : B.1.filter (· = a) = ∅ :=
      eq_empty_of_forall_notMem fun u hu => ha ((mem_filter.1 hu).2 ▸ (mem_filter.1 hu).1)
    rw [hf, card_empty, Nat.cast_zero, ite_eq_right_iff.2 (fun h => (hBne h).elim)]

private theorem blockParityCocycle_step {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    (hπ : π ∈ specialSymmetricFinset k) (j : Fin k) (B : π.parts) :
    blockParityCocycle π (cyclicShiftPerm k j) B - blockParityCocycle π j B =
      if B.1 = π.part j then (1 : ZMod 2) else 0 := by
  by_cases hlt : j.val + 1 < k
  · rw [cyclicShiftPerm_of_lt hlt, blockParityCocycle, blockParityCocycle,
      ← card_filter_Ico_zmod2 B.1 (Nat.le_succ j.val)]
    have hf : (B.1.filter fun u : Fin k => j.val ≤ u.val ∧ u.val < j.val + 1) =
        B.1.filter (· = j) := by
      ext u; simp only [mem_filter, Fin.ext_iff]; exact and_congr_right fun _ => by omega
    rw [hf, card_filter_eq_zmod2]
  · have hlast : cyclicShiftPerm k j = ⟨0, by omega⟩ := by
      ext; rw [val_cyclicShiftPerm]; change (j.val + 1) % k = 0
      rw [show j.val + 1 = k by omega, Nat.mod_self]
    have hzero : (B.1.filter fun x : Fin k => x.val < 0) = ∅ :=
      eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero x.val (mem_filter.1 hx).2
    have hdisj : Disjoint (B.1.filter fun u : Fin k => u.val < j.val) (B.1.filter (· = j)) :=
      disjoint_left.2 fun u h1 h2 => (mem_filter.1 h1).2.ne (congrArg Fin.val (mem_filter.1 h2).2)
    have htot : (B.1.filter fun u : Fin k => u.val < j.val) ∪ (B.1.filter (· = j)) = B.1 := by
      ext u; simp only [mem_union, mem_filter, Fin.ext_iff]
      exact ⟨fun h => h.elim (·.1) (·.1), fun hu => (lt_or_eq_of_le (by omega : u.val ≤ j.val)).elim
        (fun h => Or.inl ⟨hu, h⟩) (fun h => Or.inr ⟨hu, h⟩)⟩
    have hadd : ((#(B.1.filter fun u : Fin k => u.val < j.val) : ZMod 2)) +
        ((#(B.1.filter (· = j)) : ZMod 2)) = 0 := by
      rw [← Nat.cast_add, ← card_union_of_disjoint hdisj, htot, ZMod.natCast_eq_zero_iff_even]
      exact ((isSpecialSymmetricPartition_def π).1 (mem_specialSymmetricFinset.1 hπ)).1 B.1 B.2
    rw [hlast, blockParityCocycle, blockParityCocycle, hzero, card_empty, Nat.cast_zero,
      ← card_filter_eq_zmod2, ← hadd]; ring

private theorem blockParityCocycle_succ_sub {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    (hπ : π ∈ specialSymmetricFinset k) {a b : Fin k} (hs : IsSuccessiveIn (π.part a) a b)
    (B : π.parts) :
    blockParityCocycle π b B - blockParityCocycle π a B =
      if B.1 = π.part a then (1 : ZMod 2) else 0 := by
  obtain ⟨_, _, hab, _⟩ := (isSuccessiveIn_def _ _ _).1 hs
  rw [blockParityCocycle, blockParityCocycle, ← card_filter_Ico_zmod2 B.1 hab.le]
  have hdisj : Disjoint (B.1.filter (· = a)) (B.1.filter fun u => a < u ∧ u < b) :=
    disjoint_left.2 fun u h1 h2 => (mem_filter.1 h2).2.1.ne' (mem_filter.1 h1).2
  have hu : (B.1.filter fun u : Fin k => a.val ≤ u.val ∧ u.val < b.val) =
      (B.1.filter (· = a)) ∪ (B.1.filter fun u => a < u ∧ u < b) := by
    ext u; simp only [mem_filter, mem_union, Fin.lt_def, Fin.ext_iff]
    exact ⟨fun ⟨hB, hua, hub⟩ => (lt_or_eq_of_le hua).elim (fun h => Or.inr ⟨hB, h, hub⟩)
      (fun h => Or.inl ⟨hB, h.symm⟩), fun h => h.elim (fun ⟨hB, hua⟩ => ⟨hB, hua.ge, hua ▸ hab⟩)
      (fun ⟨hB, hua, hub⟩ => ⟨hB, hua.le, hub⟩)⟩
  have hmid := ((isSpecialSymmetricPartition_def π).1 (mem_specialSymmetricFinset.1 hπ)).2
    (π.part a) (π.part_mem.2 (mem_univ a)) a b hs B.1 B.2
  rw [hu, card_union_of_disjoint hdisj, Nat.cast_add, ZMod.natCast_eq_zero_iff_even.2 hmid,
    add_zero, card_filter_eq_zmod2]

private theorem blockParityCocycle_partPerm_sub {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    (hπ : π ∈ specialSymmetricFinset k) (x : Fin k) (B : π.parts) :
    blockParityCocycle π (partPerm π x) B - blockParityCocycle π x B =
      if B.1 = π.part x then (1 : ZMod 2) else 0 := by
  by_cases hlt : x < partPerm π x
  · exact blockParityCocycle_succ_sub hπ (isSuccessiveIn_partPerm_of_lt π hlt) B
  · have hwrap := partPerm_wrap_bounds hlt
    have hdiff : ∀ n (t : Fin k), t ∈ π.part x → #((π.part x).filter (· < t)) = n →
        blockParityCocycle π t B - blockParityCocycle π (partPerm π x) B =
          if B.1 = π.part x then (n : ZMod 2) else 0 := by
      intro n; induction n with
      | zero =>
        intro t ht h0
        have htm : t = partPerm π x := le_antisymm (not_lt.1 fun hlt' => by
          have : 0 < #((π.part x).filter (· < t)) :=
            card_pos.2 ⟨partPerm π x, mem_filter.2 ⟨partPerm_mem_part π x, hlt'⟩⟩
          omega) (hwrap t ht).1
        rw [htm, sub_self, Nat.cast_zero, ite_self]
      | succ m ih =>
        intro t ht hm
        have hne : ((π.part x).filter (· < t)).Nonempty := card_pos.1 (by omega)
        let s := ((π.part x).filter (· < t)).max' hne
        have ⟨hsV, hst⟩ := mem_filter.1 (max'_mem _ hne)
        have hs_succ : IsSuccessiveIn (π.part x) s t := (isSuccessiveIn_def _ _ _).2
          ⟨hsV, ht, hst, fun c hsc hct hcV => hsc.not_ge (le_max' _ c (mem_filter.2 ⟨hcV, hct⟩))⟩
        have hins : (π.part x).filter (· < t) = insert s ((π.part x).filter (· < s)) := by
          ext u; simp only [mem_filter, mem_insert]
          exact ⟨fun ⟨huV, hut⟩ => (lt_or_eq_of_le (le_max' _ u (mem_filter.2 ⟨huV, hut⟩))).elim
            (fun h => Or.inr ⟨huV, h⟩) Or.inl, fun h =>
              h.elim (fun he => ⟨he ▸ hsV, he ▸ hst⟩) (fun ⟨huV, hus⟩ => ⟨huV, hus.trans hst⟩)⟩
        have hnm : s ∉ (π.part x).filter (· < s) := fun h => lt_irrefl s (mem_filter.1 h).2
        rw [hins, card_insert_of_notMem hnm] at hm
        have hps : π.part s = π.part x := π.part_eq_of_mem (π.part_mem.2 (mem_univ x)) hsV
        have h1 := hps ▸ blockParityCocycle_succ_sub hπ (hps.symm ▸ hs_succ) B
        rw [show blockParityCocycle π t B - blockParityCocycle π (partPerm π x) B =
            (blockParityCocycle π t B - blockParityCocycle π s B) +
            (blockParityCocycle π s B - blockParityCocycle π (partPerm π x) B) by ring,
          h1, ih s hsV (by omega)]
        split_ifs <;> simp [add_comm]
    have hflt : (π.part x).filter (· < x) = (π.part x).erase x := by
      ext u; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨huV, hux⟩ => ⟨hux.ne, huV⟩,
        fun ⟨hne, huV⟩ => ⟨huV, lt_of_le_of_ne (hwrap u huV).2 hne⟩⟩
    have htot := hdiff (#(π.part x) - 1) x (π.mem_part (mem_univ x))
      (by rw [hflt, card_erase_of_mem (π.mem_part (mem_univ x))])
    have hodd : ((#(π.part x) - 1 : ℕ) : ZMod 2) = 1 := by
      have hpos := (π.nonempty_of_mem_parts (π.part_mem.2 (mem_univ x))).card_pos
      obtain ⟨r, hr⟩ := ((isSpecialSymmetricPartition_def π).1
        (mem_specialSymmetricFinset.1 hπ)).1 (π.part x) (π.part_mem.2 (mem_univ x))
      rw [show #(π.part x) - 1 = 2 * (r - 1) + 1 by omega]; simp [show (2 : ZMod 2) = 0 by decide]
    rw [hodd, zmod2_sub_eq_add, add_comm, ← zmod2_sub_eq_add] at htot; exact htot

private theorem blockParityCocycle_shiftPartPerm {k : ℕ}
    {π : Finpartition (univ : Finset (Fin k))} (hπ : π ∈ specialSymmetricFinset k)
    (x : Fin k) (B : π.parts) :
    blockParityCocycle π (shiftPartPerm π x) B = blockParityCocycle π x B := by
  have hstep := part_partPerm π x ▸ blockParityCocycle_step hπ (partPerm π x) B
  apply sub_eq_zero.1
  rw [show blockParityCocycle π (shiftPartPerm π x) B - blockParityCocycle π x B =
    (blockParityCocycle π (cyclicShiftPerm k (partPerm π x)) B -
      blockParityCocycle π (partPerm π x) B) +
    (blockParityCocycle π (partPerm π x) B - blockParityCocycle π x B) by
      rw [shiftPartPerm_apply]; ring, hstep, blockParityCocycle_partPerm_sub hπ x B]
  split_ifs <;> decide

private theorem blockParityCocycle_eq_of_part_gammaPi_eq {k : ℕ}
    {π : Finpartition (univ : Finset (Fin k))} (hπ : π ∈ specialSymmetricFinset k)
    {x y : Fin k} (hxy : (gammaPi π).part x = (gammaPi π).part y) (B : π.parts) :
    blockParityCocycle π x B = blockParityCocycle π y B := by
  obtain ⟨z, rfl⟩ := (part_gammaPi_eq_iff π).1 hxy
  exact (zpow_invariance (shiftPartPerm π) (fun a => blockParityCocycle π a B)
    (fun a => blockParityCocycle_shiftPartPerm hπ a B) z x).symm

/-- Key cycle identity on `SS(k)`: `partPerm π x` and `cyclicShiftPerm k x` share a `gammaPi π`
block. -/
theorem part_gammaPi_partPerm_eq_cyclicShiftPerm {k : ℕ}
    {π : Finpartition (univ : Finset (Fin k))} (hπ : π ∈ specialSymmetricFinset k) (x : Fin k) :
    (gammaPi π).part (partPerm π x) = (gammaPi π).part (cyclicShiftPerm k x) := by
  have hle : ∀ d (t y : Fin k), y.val - t.val = d → t ≤ y →
      (∀ B : π.parts, blockParityCocycle π t B = blockParityCocycle π y B) →
      (gammaPi π).part y = (gammaPi π).part t := by
    intro d; induction d using Nat.strongRecOn with
    | _ d ih =>
      intro t y hd hty hEq; rcases lt_or_eq_of_le hty with hlt | rfl
      · let Bt : π.parts := ⟨π.part t, π.part_mem.2 (mem_univ t)⟩
        have hev : Even #(Bt.1.filter fun u : Fin k => t.val ≤ u.val ∧ u.val < y.val) := by
          rw [← ZMod.natCast_eq_zero_iff_even, card_filter_Ico_zmod2 Bt.1 hlt.le]
          change blockParityCocycle π y Bt - blockParityCocycle π t Bt = 0
          rw [hEq Bt, sub_self]
        have hgt : 1 < #(Bt.1.filter fun u : Fin k => t.val ≤ u.val ∧ u.val < y.val) := by
          obtain ⟨r, hr⟩ := hev
          have : 0 < #(Bt.1.filter fun u : Fin k => t.val ≤ u.val ∧ u.val < y.val) :=
            card_pos.2 ⟨t, mem_filter.2 ⟨π.mem_part (mem_univ t), le_rfl, hlt⟩⟩
          omega
        obtain ⟨u₀, hu₀, hu₀ne⟩ := Finset.exists_mem_ne hgt t
        obtain ⟨hu₀p, htu₀le, hu₀y⟩ := mem_filter.1 hu₀
        have htu₀ : t < u₀ := lt_of_le_of_ne (Fin.le_def.2 htu₀le) hu₀ne.symm
        have hne : ((π.part t).filter (t < ·)).Nonempty := ⟨u₀, mem_filter.2 ⟨hu₀p, htu₀⟩⟩
        have hpeq : partPerm π t = ((π.part t).filter (t < ·)).min' hne := by
          rw [partPerm_def, dite_eq_left_of_eq_true (eq_true hne)]
        have hpt_gt : t < partPerm π t := hpeq ▸ (mem_filter.1 (min'_mem _ hne)).2
        have hpt_lt : partPerm π t < y :=
          (hpeq ▸ min'_le _ u₀ (mem_filter.2 ⟨hu₀p, htu₀⟩)).trans_lt (Fin.lt_def.2 hu₀y)
        have hlt_k : (partPerm π t).val + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hpt_lt) y.isLt
        have hsh : shiftPartPerm π t = ⟨(partPerm π t).val + 1, hlt_k⟩ := by
          rw [shiftPartPerm_apply, cyclicShiftPerm_of_lt hlt_k]
        exact (ih _ (by
            have := Fin.lt_def.1 hpt_gt; have := Fin.lt_def.1 hpt_lt
            have : (shiftPartPerm π t).val = (partPerm π t).val + 1 := congrArg Fin.val hsh; omega)
          (shiftPartPerm π t) y rfl
          (by rw [hsh, Fin.le_def]; exact Nat.succ_le_of_lt (Fin.lt_def.1 hpt_lt))
          fun B => (blockParityCocycle_shiftPartPerm hπ t B).trans (hEq B)).trans
          (part_gammaPi_shiftPartPerm π t)
      · rfl
  have hcoc : ∀ B : π.parts,
      blockParityCocycle π (partPerm π x) B = blockParityCocycle π (cyclicShiftPerm k x) B :=
    fun B => sub_left_inj.1 ((blockParityCocycle_partPerm_sub hπ x B).trans
      (blockParityCocycle_step hπ x B).symm)
  exact (le_total (partPerm π x) (cyclicShiftPerm k x)).elim
    (fun h => (hle _ _ _ rfl h hcoc).symm) (fun h => hle _ _ _ rfl h fun B => (hcoc B).symm)

/-- For every `π ∈ SS(k)`, `gammaPi π` gives a loopless closed walk (`IsLooplessWalk (gammaPi π)`).
-/
theorem isLooplessWalk_gammaPi {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    (hπ : π ∈ specialSymmetricFinset k) : IsLooplessWalk (gammaPi π) := by
  rw [isLooplessWalk_def]; intro j hEq
  have h0 := blockParityCocycle_eq_of_part_gammaPi_eq hπ hEq ⟨π.part j, π.part_mem.2 (mem_univ j)⟩
  have h1 := blockParityCocycle_step hπ j ⟨π.part j, π.part_mem.2 (mem_univ j)⟩
  rw [ite_eq_left_iff.2 (fun h => (h rfl).elim), ← h0, sub_self] at h1; exact absurd h1 (by decide)

/-- For every `π ∈ SS(k)`, `edgePartition (gammaPi π) = π`. -/
theorem edgePartition_gammaPi_eq {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    (hπ : π ∈ specialSymmetricFinset k) : edgePartition (gammaPi π) = π := by
  apply Finpartition.ext_of_part; intro i _; ext j; rw [mem_part_edgePartition_iff]
  constructor
  · intro hsym; let Bi : π.parts := ⟨π.part i, π.part_mem.2 (mem_univ i)⟩
    have hB : blockParityCocycle π (cyclicShiftPerm k j) Bi - blockParityCocycle π j Bi =
        blockParityCocycle π (cyclicShiftPerm k i) Bi - blockParityCocycle π i Bi := by
      rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [blockParityCocycle_eq_of_part_gammaPi_eq hπ h1,
          blockParityCocycle_eq_of_part_gammaPi_eq hπ h2]
      · rw [blockParityCocycle_eq_of_part_gammaPi_eq hπ h1,
          blockParityCocycle_eq_of_part_gammaPi_eq hπ h2, zmod2_sub_eq_add, zmod2_sub_eq_add,
          add_comm]
    rw [blockParityCocycle_step hπ j Bi, blockParityCocycle_step hπ i Bi,
      ite_eq_left_iff.2 (fun h => (h rfl).elim)] at hB
    by_cases hpi : π.part i = π.part j
    · exact (π.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)).2 hpi.symm
    · rw [ite_eq_right_iff.2 (fun h => (hpi h).elim)] at hB; exact absurd hB (by decide)
  · intro hj; obtain ⟨z, rfl⟩ := (sameCycle_partPerm_iff π).2 hj
    exact (zpow_invariance (partPerm π)
      (fun x => s((gammaPi π).part x, (gammaPi π).part (cyclicShiftPerm k x)))
      (fun x => by
        rw [part_gammaPi_partPerm_eq_cyclicShiftPerm hπ x,
          part_gammaPi_cyclicShiftPerm_partPerm π x, Sym2.eq_swap]) z i).symm

/-- For every `π ∈ SS(k)`, the number of edges of `partitionGraph π` equals `#π.parts`. -/
theorem card_edgeFinset_partitionGraph {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    (hπ : π ∈ specialSymmetricFinset k) : #(partitionGraph π).edgeFinset = #π.parts := by
  have heq : (partitionGraph π).edgeFinset = (walkGraph (gammaPi π)).edgeFinset := by
    ext e; simp [SimpleGraph.mem_edgeFinset, partitionGraph_def]
  rw [heq, card_edgeFinset_walkGraph_eq_card_edgePartition (isLooplessWalk_gammaPi hπ),
    edgePartition_gammaPi_eq hπ]

/-- Proposition 3.5 (converse): for `0 < k` and `π ∈ SS(k)`, `partitionGraph π` is a tree. -/
theorem isTree_partitionGraph {k : ℕ} (hk : 0 < k) {π : Finpartition (univ : Finset (Fin k))}
    (hπ : π ∈ specialSymmetricFinset k) : (partitionGraph π).IsTree := by
  rw [partitionGraph_def]; have hedge := edgePartition_gammaPi_eq hπ
  refine ⟨connected_walkGraph hk (gammaPi π), SimpleGraph.isAcyclic_iff_forall_isBridge.2 ?_⟩
  intro e he; induction e using Sym2.ind with
  | _ U W =>
    obtain ⟨j₀, hstep⟩ := exists_stepEdge_of_mem_edgeSet he
    rw [SimpleGraph.isBridge_iff]; intro ⟨p⟩
    let B₀ : π.parts := ⟨π.part j₀, π.part_mem.2 (mem_univ j₀)⟩
    let col : (gammaPi π).parts → ZMod 2 := fun X =>
      blockParityCocycle π (X.1.min' ((gammaPi π).nonempty_of_mem_parts X.2)) B₀
    have hcv : ∀ x : Fin k, col (walkVert (gammaPi π) x) = blockParityCocycle π x B₀ := fun x =>
      blockParityCocycle_eq_of_part_gammaPi_eq hπ
        ((gammaPi π).part_eq_of_mem ((gammaPi π).part_mem.2 (mem_univ x)) (min'_mem _ _)) B₀
    have hcd : ∀ X Y : (gammaPi π).parts,
        ((walkGraph (gammaPi π)).deleteEdges {s(U, W)}).Adj X Y → col X = col Y := fun X Y h => by
      rw [SimpleGraph.deleteEdges_adj] at h
      obtain ⟨j, hj⟩ := exists_stepEdge_of_mem_edgeSet
        ((SimpleGraph.mem_edgeSet (walkGraph (gammaPi π))).2 h.1)
      have hne_B : B₀.1 ≠ π.part j := fun hEq => h.2 <| Set.mem_singleton_iff.2 <|
        hj.symm.trans <| ((stepEdge_eq_iff (gammaPi π) j j₀).2
          ((mem_part_edgePartition_iff (gammaPi π)).1 (hedge.symm ▸
            (π.mem_part_iff_part_eq_part (mem_univ j) (mem_univ j₀)).2 hEq.symm)).symm).trans hstep
      have h0 := blockParityCocycle_step hπ j B₀
      rw [ite_eq_right_iff.2 (fun h' => (hne_B h').elim)] at h0
      have hc : col (walkVert (gammaPi π) (cyclicShiftPerm k j)) =
          col (walkVert (gammaPi π) j) := by rw [hcv, hcv]; exact sub_eq_zero.1 h0
      rw [stepEdge, Sym2.eq_iff] at hj; rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [← h1, ← h2, hc]
    have hcw : ∀ {A B}, ((walkGraph (gammaPi π)).deleteEdges {s(U, W)}).Walk A B → col A = col B :=
      fun q => by induction q with | nil => rfl | cons h _ ih => exact (hcd _ _ h).trans ih
    have h1 := blockParityCocycle_step hπ j₀ B₀
    rw [ite_eq_left_iff.2 (fun h => (h rfl).elim)] at h1
    have hne_c : col (walkVert (gammaPi π) (cyclicShiftPerm k j₀)) ≠
        col (walkVert (gammaPi π) j₀) := fun h => by
      rw [hcv, hcv] at h; rw [h, sub_self] at h1; exact absurd h1 (by decide)
    rw [stepEdge, Sym2.eq_iff] at hstep
    rcases hstep with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact hne_c.symm (by rw [h1', h2']; exact hcw p)
    · exact hne_c (by rw [h1', h2']; exact hcw p)

/-- For `0 < k` and `π ∈ SS(k)`, the number of blocks of `gammaPi π` is `#π.parts + 1`. -/
theorem card_gammaPi_parts {k : ℕ} (hk : 0 < k) {π : Finpartition (univ : Finset (Fin k))}
    (hπ : π ∈ specialSymmetricFinset k) : #(gammaPi π).parts = #π.parts + 1 := by
  have hce := (isTree_partitionGraph hk hπ).card_edgeFinset
  rw [Fintype.card_coe, card_edgeFinset_partitionGraph hπ] at hce; exact hce.symm

/-- For every loopless tree walk `σ`, `gammaPi (edgePartition σ) = σ`. -/
theorem gammaPi_edgePartition_eq {k : ℕ} {σ : Finpartition (univ : Finset (Fin k))}
    (hloop : IsLooplessWalk σ) (htree : (walkGraph σ).IsTree) :
    gammaPi (edgePartition σ) = σ := by
  have hk : 0 < k := by
    cases k with
    | zero => exact htree.connected.nonempty.elim fun U =>
        (σ.nonempty_of_mem_parts U.2).elim fun x _ => x.elim0
    | succ n => exact Nat.succ_pos n
  have hshift_eq : ∀ x : Fin k, σ.part (shiftPartPerm (edgePartition σ) x) = σ.part x := fun x => by
    have hxy := (stepEdge_eq_iff σ x (partPerm (edgePartition σ) x)).2
      ((mem_part_edgePartition_iff σ).1 (partPerm_mem_part (edgePartition σ) x))
    rw [stepEdge, stepEdge, Sym2.eq_iff] at hxy
    rcases hxy with ⟨h2a, _⟩ | ⟨h2a, _⟩
    · exact ((isLooplessWalk_def σ).1 hloop x (Subtype.ext_iff.1
        (h2a.trans (walkVert_partPerm_edgePartition_eq hloop htree x)))).elim
    · rw [shiftPartPerm_apply]; exact Subtype.ext_iff.1 h2a.symm
  have hle : gammaPi (edgePartition σ) ≤ σ := fun U hU => by
    obtain ⟨x, hx⟩ := (gammaPi (edgePartition σ)).nonempty_of_mem_parts hU
    refine ⟨σ.part x, σ.part_mem.2 (mem_univ x), ?_⟩
    rw [← (gammaPi (edgePartition σ)).part_eq_of_mem hU hx]
    intro y hy; obtain ⟨z, rfl⟩ := (mem_part_gammaPi_iff (edgePartition σ)).1 hy
    exact (zpow_invariance (shiftPartPerm (edgePartition σ)) σ.part hshift_eq z x) ▸
      σ.mem_part (mem_univ _)
  have hcard_eq : #(gammaPi (edgePartition σ)).parts = #σ.parts := by
    rw [card_gammaPi_parts hk (edgePartition_mem_specialSymmetricFinset hloop htree)]
    have hce := htree.card_edgeFinset
    rwa [Fintype.card_coe, card_edgeFinset_walkGraph_eq_card_edgePartition hloop] at hce
  exact finpartition_eq_of_le_of_card_parts_eq hle hcard_eq

/-- Property 2: in `π ∈ SS(k)`, any two successive elements of a block have opposite parity. -/
theorem parity_ne_of_isSuccessiveIn {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    (hπ : π ∈ specialSymmetricFinset k) {V : Finset (Fin k)} (hV : V ∈ π.parts)
    {a b : Fin k} (hs : IsSuccessiveIn V a b) : a.val % 2 ≠ b.val % 2 := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => (hk0 ▸ a).elim0
  have hloop := isLooplessWalk_gammaPi hπ
  have htree : (walkGraph (gammaPi π)).IsTree := partitionGraph_def π ▸ isTree_partitionGraph hk hπ
  have hsame : (gammaPi π).part b = (gammaPi π).part (cyclicShiftPerm k a) :=
    partPerm_eq_of_isSuccessiveIn hV hs ▸ part_gammaPi_partPerm_eq_cyclicShiftPerm hπ a
  have hpar := parity_eq_of_isLooplessWalk_isTree hloop htree
    ((gammaPi π).part_mem.2 (mem_univ b)) ((gammaPi π).mem_part (mem_univ b))
    (hsame.symm ▸ (gammaPi π).mem_part (mem_univ (cyclicShiftPerm k a)))
  rw [val_cyclicShiftPerm_mod_two (even_length_of_isLooplessWalk_isTree hk hloop htree) a] at hpar
  omega

/-- Property 3: for `π ∈ SS(k)` and `idx ∈ tupleFiber N (gammaPi π)`, cyclic neighbors differ. -/
theorem idx_ne_cyclicShiftPerm_of_mem_tupleFiber {k N : ℕ}
    {π : Finpartition (univ : Finset (Fin k))} (hπ : π ∈ specialSymmetricFinset k)
    {idx : Fin k → Fin N} (hidx : idx ∈ tupleFiber N (gammaPi π)) (j : Fin k) :
    idx j ≠ idx (cyclicShiftPerm k j) := fun h =>
  (isLooplessWalk_def _).1 (isLooplessWalk_gammaPi hπ) j
    ((mem_tupleFiber.1 hidx j (cyclicShiftPerm k j)).1 h)

/-- Bijection between `SS(k)` and loopless closed walks whose walk graph is a tree. -/
def gammaPiEquivLooplessTreeWalk {k : ℕ} (hk : 0 < k) :
    specialSymmetricFinset k ≃
      {σ : Finpartition (univ : Finset (Fin k)) // IsLooplessWalk σ ∧ (walkGraph σ).IsTree} where
  toFun π :=
    ⟨gammaPi π.1, isLooplessWalk_gammaPi π.2, partitionGraph_def π.1 ▸ isTree_partitionGraph hk π.2⟩
  invFun σ := ⟨edgePartition σ.1, edgePartition_mem_specialSymmetricFinset σ.2.1 σ.2.2⟩
  left_inv π := Subtype.ext (edgePartition_gammaPi_eq π.2)
  right_inv σ := Subtype.ext (gammaPi_edgePartition_eq σ.2.1 σ.2.2)

@[simp]
theorem gammaPiEquivLooplessTreeWalk_apply_coe {k : ℕ} (hk : 0 < k)
    (π : specialSymmetricFinset k) :
    ((gammaPiEquivLooplessTreeWalk hk π).1 : Finpartition (univ : Finset (Fin k))) =
      gammaPi π.1 := by rfl

@[simp]
theorem gammaPiEquivLooplessTreeWalk_symm_apply_coe {k : ℕ} (hk : 0 < k)
    (σ : {σ : Finpartition (univ : Finset (Fin k)) // IsLooplessWalk σ ∧ (walkGraph σ).IsTree}) :
    ((gammaPiEquivLooplessTreeWalk hk).symm σ).1 = edgePartition σ.1 := by rfl

/-! ### Vertex degrees on `NC_2(2m)` and rooted planar tree / `ClosedTreeWalk` bridge -/

private theorem mem_specialSymmetric_and_card_of_noncrossingPairing {m : ℕ}
    {π : Finpartition (univ : Finset (Fin (2 * m)))}
    (hπ : π ∈ noncrossingPairingFinset (2 * m)) :
    π ∈ specialSymmetricFinset (2 * m) ∧ #π.parts = m :=
  mem_filter.1 (filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset m ▸ hπ)

private theorem partPerm_ne_self_of_isPairing {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    (hpair : π.IsPairing) (j : Fin k) : partPerm π j ≠ j := fun h => by
  have hle : #(π.part j) ≤ 1 := by
    rw [← π.formPerm_apply_eq_self_iff, ← partPerm_eq_formPerm]; exact h
  have := Finpartition.isPairing_iff_part.1 hpair j (mem_univ j); omega

/-- For `π ∈ NC_2(2m)`, the degree of each vertex `U` in `partitionGraph π` equals `#U.1`. -/
theorem degree_partitionGraph_eq_card_of_mem_noncrossingPairingFinset {m : ℕ}
    {π : Finpartition (univ : Finset (Fin (2 * m)))} (hπ : π ∈ noncrossingPairingFinset (2 * m))
    (U : (gammaPi π).parts) :
    (partitionGraph π).degree U = #U.1 := by
  have hss := (mem_specialSymmetric_and_card_of_noncrossingPairing hπ).1
  have hpair := (mem_noncrossingPairingFinset.1 hπ).2
  have hloop := isLooplessWalk_gammaPi hss; rw [SimpleGraph.degree]
  refine (Finset.card_bij (fun j _ => walkVert (gammaPi π) (cyclicShiftPerm (2 * m) j))
    (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).2 <| by
      rw [partitionGraph_def, ← walkVert_eq_of_mem hj]; exact adj_walkVert_step hloop j)
    (fun j₁ hj₁ j₂ hj₂ heq => by
      have hj2 : j₂ ∈ π.part j₁ := by
        rw [← edgePartition_gammaPi_eq hss, mem_part_edgePartition_iff, ← stepEdge_eq_iff,
          stepEdge, stepEdge, walkVert_eq_of_mem hj₁, walkVert_eq_of_mem hj₂, heq]
      have hpart : π.part j₁ = {j₁, partPerm π j₁} := (eq_of_subset_of_card_le
        (insert_subset (π.mem_part (mem_univ j₁)) (singleton_subset_iff.2 (partPerm_mem_part π j₁)))
        (by rw [Finpartition.isPairing_iff_part.1 hpair j₁ (mem_univ j₁),
          card_pair (partPerm_ne_self_of_isPairing hpair j₁).symm])).symm
      rcases mem_insert.1 (hpart ▸ hj2) with rfl | h2
      · rfl
      · exfalso; rw [mem_singleton.1 h2] at hj₂
        exact (isLooplessWalk_def _).1 hloop j₁ (((gammaPi π).part_eq_of_mem U.2 hj₁).trans
          (((gammaPi π).part_eq_of_mem U.2 hj₂).symm.trans
            (part_gammaPi_partPerm_eq_cyclicShiftPerm hss j₁))))
    (fun W hW => by
      obtain ⟨_, j, ⟨hjU, hjW⟩ | ⟨hjW, hjU⟩⟩ :=
        (partitionGraph_adj π _ _).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hW)
      · exact ⟨j, hjU, walkVert_eq_of_mem hjW⟩
      · refine ⟨partPerm π j, ?_, Subtype.ext ((part_gammaPi_cyclicShiftPerm_partPerm π j).trans
            ((gammaPi π).part_eq_of_mem W.2 hjW))⟩
        have hmem : partPerm π j ∈ (gammaPi π).part (cyclicShiftPerm (2 * m) j) :=
          part_gammaPi_partPerm_eq_cyclicShiftPerm hss j ▸ (gammaPi π).mem_part (mem_univ _)
        rwa [(gammaPi π).part_eq_of_mem U.2 hjU] at hmem)).symm

/-- First-visit vertex finset `{v ∈ range (2 * m + 1) | w.1 v = v}` of `w : ClosedTreeWalk m`. -/
def closedTreeWalkVerts {m : ℕ} (w : TauCeti.TreeWalk.ClosedTreeWalk m) : Finset ℕ :=
  (Finset.range (2 * m + 1)).filter fun v => w.1 v = v

theorem closedTreeWalkVerts_def {m : ℕ} (w : TauCeti.TreeWalk.ClosedTreeWalk m) :
    closedTreeWalkVerts w = (Finset.range (2 * m + 1)).filter fun v => w.1 v = v := by rfl

/-- Simple tree graph on `closedTreeWalkVerts w` with edges `{w.1 j, w.1 (j + 1)}` (`j < 2 * m`).
-/
def closedTreeWalkGraph {m : ℕ} (w : TauCeti.TreeWalk.ClosedTreeWalk m) :
    SimpleGraph (closedTreeWalkVerts w) where
  Adj u v := u ≠ v ∧ ∃ j < 2 * m,
    (w.1 j = u.1 ∧ w.1 (j + 1) = v.1) ∨ (w.1 j = v.1 ∧ w.1 (j + 1) = u.1)
  symm := ⟨fun _ _ ⟨hne, j, hj, h⟩ => ⟨hne.symm, j, hj, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem closedTreeWalkGraph_def {m : ℕ} (w : TauCeti.TreeWalk.ClosedTreeWalk m)
    (u v : closedTreeWalkVerts w) :
    (closedTreeWalkGraph w).Adj u v ↔ u ≠ v ∧ ∃ j < 2 * m,
      (w.1 j = u.1 ∧ w.1 (j + 1) = v.1) ∨ (w.1 j = v.1 ∧ w.1 (j + 1) = u.1) := by rfl

@[simp]
theorem closedTreeWalkGraph_adj {m : ℕ} (w : TauCeti.TreeWalk.ClosedTreeWalk m)
    (u v : closedTreeWalkVerts w) :
    (closedTreeWalkGraph w).Adj u v ↔ u ≠ v ∧ ∃ j < 2 * m,
      (w.1 j = u.1 ∧ w.1 (j + 1) = v.1) ∨ (w.1 j = v.1 ∧ w.1 (j + 1) = u.1) := by rfl

private def cyclicWalkVert {m : ℕ} (hm : 0 < m) (π : Finpartition (univ : Finset (Fin (2 * m))))
    (i : Fin (2 * m + 1)) : (gammaPi π).parts :=
  walkVert (gammaPi π) ⟨i.val % (2 * m), Nat.mod_lt _ (by omega)⟩

private theorem cyclicWalkVert_castSucc {m : ℕ} (hm : 0 < m)
    (π : Finpartition (univ : Finset (Fin (2 * m)))) (a : Fin (2 * m)) :
    cyclicWalkVert hm π a.castSucc = walkVert (gammaPi π) a := by
  dsimp only [cyclicWalkVert]; congr 1; ext; exact Nat.mod_eq_of_lt a.isLt

private theorem cyclicWalkVert_succ {m : ℕ} (hm : 0 < m)
    (π : Finpartition (univ : Finset (Fin (2 * m)))) (a : Fin (2 * m)) :
    cyclicWalkVert hm π a.succ = walkVert (gammaPi π) (cyclicShiftPerm (2 * m) a) := by
  dsimp only [cyclicWalkVert]; congr 1; ext; exact (val_cyclicShiftPerm a).symm

private theorem mem_closedTreeWalkVerts_of_lt {m : ℕ} (w : TauCeti.TreeWalk.ClosedTreeWalk m)
    {j : ℕ} (hj : j < 2 * m) : w.1 j ∈ closedTreeWalkVerts w :=
  mem_filter.2 ⟨mem_range.2 ((w.2.1.le_self j hj.le).trans_lt (Nat.lt_succ_of_lt hj)),
    w.2.1.idem hj.le⟩

private theorem lt_two_mul_of_mem_closedTreeWalkVerts {m : ℕ} (hm : 0 < m)
    {w : TauCeti.TreeWalk.ClosedTreeWalk m} {v : ℕ} (hv : v ∈ closedTreeWalkVerts w) :
    v < 2 * m := by
  obtain ⟨hvlt, hvw⟩ := mem_filter.1 hv; have := mem_range.1 hvlt
  by_contra hge; rw [show v = 2 * m by omega, w.2.1.closed] at hvw; omega

private theorem closedTreeWalk_shift_val {m : ℕ} (w : TauCeti.TreeWalk.ClosedTreeWalk m)
    (i : Fin (2 * m)) : w.1 (cyclicShiftPerm (2 * m) i).val = w.1 (i.val + 1) := by
  rw [val_cyclicShiftPerm]
  by_cases hlt : i.val + 1 < 2 * m
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [show i.val + 1 = 2 * m by omega, Nat.mod_self, w.2.1.root, w.2.1.closed]

private noncomputable def noncrossingPairingEquivClosedTreeWalkPos {m : ℕ} (hm : 0 < m) :
    noncrossingPairingFinset (2 * m) ≃ TauCeti.TreeWalk.ClosedTreeWalk m := by
  have : NeZero m := ⟨hm.ne'⟩
  let toFun : noncrossingPairingFinset (2 * m) → TauCeti.TreeWalk.ClosedTreeWalk m := fun π =>
    ⟨TauCeti.TreeWalk.canonicalWalk (cyclicWalkVert hm π.1), by
      obtain ⟨hss, hcard_π⟩ := mem_specialSymmetric_and_card_of_noncrossingPairing π.2
      have h_no_sing : ∀ i : Fin (2 * m), ∃ j ≠ i,
          s(walkVert (gammaPi π.1) j, walkVert (gammaPi π.1) (finRotate (2 * m) j)) =
          s(walkVert (gammaPi π.1) i, walkVert (gammaPi π.1) (finRotate (2 * m) i)) := fun i =>
        ⟨partPerm π.1 i, partPerm_ne_self_of_isPairing (mem_noncrossingPairingFinset.1 π.2).2 i,
          by simpa only [cyclicShiftPerm_def, Sym2.eq_iff, Subtype.ext_iff, walkVert] using
            ((mem_part_edgePartition_iff (gammaPi π.1)).1
              ((edgePartition_gammaPi_eq hss).symm ▸ partPerm_mem_part π.1 i)).symm⟩
      have himage : #(univ.image (walkVert (gammaPi π.1))) = m + 1 := by
        have hsurj : univ.image (walkVert (gammaPi π.1)) = univ := by
          ext U; simp only [mem_image, mem_univ, true_and, iff_true]
          exact ((gammaPi π.1).nonempty_of_mem_parts U.2).elim fun x hx =>
            ⟨x, walkVert_eq_of_mem hx⟩
        rw [hsurj, card_univ, Fintype.card_coe, card_gammaPi_parts (by omega) hss, hcard_π]
      exact ⟨TauCeti.TreeWalk.isTreeWalk_canonicalWalk_cyclic (walkVert (gammaPi π.1))
        h_no_sing himage, fun i hi => TauCeti.TreeWalk.canonicalWalk_eq_zero _ hi⟩⟩
  have hinj : Function.Injective toFun := fun π₁ π₂ hEq => Subtype.ext <| by
    have hval : ∀ t, TauCeti.TreeWalk.canonicalWalk (cyclicWalkVert hm π₁.1) t =
        TauCeti.TreeWalk.canonicalWalk (cyclicWalkVert hm π₂.1) t :=
      fun t => congrFun (congrArg Subtype.val hEq) t
    rw [← edgePartition_gammaPi_eq (mem_specialSymmetric_and_card_of_noncrossingPairing π₁.2).1,
      ← edgePartition_gammaPi_eq (mem_specialSymmetric_and_card_of_noncrossingPairing π₂.2).1]
    apply Finpartition.ext_of_part; intro i _; ext j
    rw [mem_part_edgePartition_iff, mem_part_edgePartition_iff]
    have hiff : ∀ π : Finpartition (univ : Finset (Fin (2 * m))),
        s((gammaPi π).part i, (gammaPi π).part (cyclicShiftPerm (2 * m) i)) =
          s((gammaPi π).part j, (gammaPi π).part (cyclicShiftPerm (2 * m) j)) ↔
        s(TauCeti.TreeWalk.canonicalWalk (cyclicWalkVert hm π) i.castSucc.val,
            TauCeti.TreeWalk.canonicalWalk (cyclicWalkVert hm π) i.succ.val) =
          s(TauCeti.TreeWalk.canonicalWalk (cyclicWalkVert hm π) j.castSucc.val,
            TauCeti.TreeWalk.canonicalWalk (cyclicWalkVert hm π) j.succ.val) := fun π => by
      simp only [Sym2.eq_iff, TauCeti.TreeWalk.canonicalWalk_eq_iff, cyclicWalkVert_castSucc,
        cyclicWalkVert_succ, Subtype.ext_iff, walkVert]
    rw [hiff π₁.1, hiff π₂.1, hval, hval, hval, hval]
  let _ : Fintype (TauCeti.TreeWalk.ClosedTreeWalk m) :=
    Fintype.ofEquiv _ (TauCeti.TreeWalk.closedTreeWalkEquiv m).symm
  have hcard : Fintype.card (noncrossingPairingFinset (2 * m)) =
      Fintype.card (TauCeti.TreeWalk.ClosedTreeWalk m) := by
    rw [Fintype.card_coe, card_noncrossingPairingFinset, ← Nat.card_eq_fintype_card,
      TauCeti.TreeWalk.card_closedTreeWalk]
  exact Equiv.ofBijective toFun
    ⟨hinj, (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).1 hinj⟩

/-- Bijection between `NC_2(2m)` and canonical closed tree walks `ClosedTreeWalk m`. -/
noncomputable def noncrossingPairingEquivClosedTreeWalk :
    (m : ℕ) → noncrossingPairingFinset (2 * m) ≃ TauCeti.TreeWalk.ClosedTreeWalk m
  | 0 =>
    { toFun := fun _ => ⟨fun _ => 0, ⟨rfl, rfl, fun _ _ => Nat.zero_le _, by decide,
        fun _ hi => by omega⟩, fun _ _ => rfl⟩
      invFun := fun _ => ⟨⊥, mem_noncrossingPairingFinset.2 ⟨Finpartition.isNoncrossing_bot,
        Finpartition.isPairing_iff.2 fun B hB =>
          ((⊥ : Finpartition (univ : Finset (Fin 0))).nonempty_of_mem_parts hB).elim
            fun x _ => x.elim0⟩⟩
      left_inv := fun _ => Subtype.ext (Finpartition.ext_of_part fun x _ => x.elim0)
      right_inv := fun w => Subtype.ext <| funext fun i => by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · exact w.2.1.root.symm
        · exact (w.2.2 i h).symm }
  | m + 1 => noncrossingPairingEquivClosedTreeWalkPos (Nat.succ_pos m)

/-- For `0 < m` and `π ∈ NC_2(2m)`, `partitionGraph π` is isomorphic to
`closedTreeWalkGraph (noncrossingPairingEquivClosedTreeWalk m π)`. -/
noncomputable def partitionGraphIsoClosedTreeWalkGraph {m : ℕ} (hm : 0 < m)
    (π : noncrossingPairingFinset (2 * m)) :
    partitionGraph π.1 ≃g closedTreeWalkGraph (noncrossingPairingEquivClosedTreeWalk m π) := by
  let w := noncrossingPairingEquivClosedTreeWalk m π; let v := cyclicWalkVert hm π.1
  have hw_eq : w.1 = TauCeti.TreeWalk.canonicalWalk v := by
    cases m with | zero => exact (lt_irrefl 0 hm).elim | succ _ => rfl
  let toFun : (gammaPi π.1).parts → closedTreeWalkVerts w := fun U =>
    ⟨w.1 (U.1.min' ((gammaPi π.1).nonempty_of_mem_parts U.2)).val,
      mem_closedTreeWalkVerts_of_lt w (U.1.min' _).isLt⟩
  let invFun : closedTreeWalkVerts w → (gammaPi π.1).parts := fun x =>
    v ⟨x.1, mem_range.1 (mem_filter.1 x.2).1⟩
  have htoFun : ∀ i : Fin (2 * m), (toFun (walkVert (gammaPi π.1) i)).1 = w.1 i.val := fun i => by
    dsimp only [toFun, walkVert]; rw [hw_eq]
    have hne := (gammaPi π.1).nonempty_of_mem_parts ((gammaPi π.1).part_mem.2 (mem_univ i))
    have hveq : v (((gammaPi π.1).part i).min' hne).castSucc = v i.castSucc := by
      dsimp only [v]; rw [cyclicWalkVert_castSucc, cyclicWalkVert_castSucc]
      exact walkVert_eq_of_mem (min'_mem _ hne)
    simpa only [Fin.val_castSucc] using (TauCeti.TreeWalk.canonicalWalk_eq_iff v _ _).2 hveq
  have hleft : ∀ U : (gammaPi π.1).parts, invFun (toFun U) = U := fun U => by
    obtain ⟨j, hj⟩ := (gammaPi π.1).nonempty_of_mem_parts U.2
    rw [← walkVert_eq_of_mem hj]; dsimp only [invFun]
    have hcw : w.1 (toFun (walkVert (gammaPi π.1) j)).1 = w.1 j.val := by
      rw [htoFun j, w.2.1.idem j.isLt.le]
    rw [hw_eq] at hcw
    exact ((TauCeti.TreeWalk.canonicalWalk_eq_iff v
      ⟨(toFun (walkVert (gammaPi π.1) j)).1, mem_range.1 (mem_filter.1 (toFun _).2).1⟩
      j.castSucc).1 hcw).trans (cyclicWalkVert_castSucc hm π.1 j)
  have hinj := Function.LeftInverse.injective hleft
  have hmem : ∀ (j : Fin (2 * m)) (A : (gammaPi π.1).parts),
      w.1 j.val = (toFun A).1 ↔ j ∈ A.1 := fun j A => by
    rw [← htoFun j, ← Subtype.ext_iff, hinj.eq_iff]
    exact ⟨fun h => Subtype.ext_iff.1 h ▸ (gammaPi π.1).mem_part (mem_univ j), walkVert_eq_of_mem⟩
  have hstep : ∀ (j : Fin (2 * m)) (A B : (gammaPi π.1).parts),
      (w.1 j.val = (toFun A).1 ∧ w.1 (j.val + 1) = (toFun B).1) ↔
        (j ∈ A.1 ∧ cyclicShiftPerm (2 * m) j ∈ B.1) := fun j A B =>
    and_congr (hmem j A)
      (by rw [← closedTreeWalk_shift_val w j]; exact hmem (cyclicShiftPerm (2 * m) j) B)
  exact
    { toFun := toFun, invFun := invFun, left_inv := hleft
      right_inv := fun x => Subtype.ext <| by
        have hx2m := lt_two_mul_of_mem_closedTreeWalkVerts hm x.2
        have hinv : invFun x = walkVert (gammaPi π.1) ⟨x.1, hx2m⟩ :=
          cyclicWalkVert_castSucc hm π.1 ⟨x.1, hx2m⟩
        rw [hinv, htoFun ⟨x.1, hx2m⟩, (mem_filter.1 x.2).2]
      map_rel_iff' := fun {U W} => by
        change (closedTreeWalkGraph w).Adj (toFun U) (toFun W) ↔ (partitionGraph π.1).Adj U W
        rw [closedTreeWalkGraph_adj, partitionGraph_adj, ne_eq, ne_eq, hinj.eq_iff]
        exact and_congr_right fun _ =>
          ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, (or_congr (hstep ⟨j, hj⟩ U W) (hstep ⟨j, hj⟩ W U)).1 h⟩,
            fun ⟨j, h⟩ => ⟨j.val, j.isLt, (or_congr (hstep j U W) (hstep j W U)).2 h⟩⟩ }

end Papers.arxiv_2312_02805
