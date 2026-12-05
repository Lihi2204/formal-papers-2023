module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.MaximalBounds

import Mathlib.Tactic.Ring

/-!
# Edge-Maximal Doubly Eulerian Graphs of Order n ≡ 3 (mod 6) for arXiv:2304.11021

This module formalizes Theorem `thm:3mod6` from Section 2 (`sec:maximal`) of G. Erskine,
T. Griggs, R. Lewis, and J. Tuite, *Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`),
together with a reusable vertex-transitive circulant doubly Eulerian criterion:

- `isDoublyEulerian_circulantGraph_of_zero`: a finite Eulerian circulant graph over an
  `AddCommGroup` is doubly Eulerian as soon as vertex `0` admits a pair of avoiding Eulerian
  circuits.
- `completeMinusTrianglesGraph_isRegularOfDegree`, `completeMinusTrianglesGraph_isDoublyEulerian`,
  and `thm_3mod6`: for every `n ≡ 3 [MOD 6]` with `9 ≤ n`, `completeMinusTrianglesGraph n` is an
  edge-maximal `(n - 3)`-regular doubly Eulerian graph of order `n`.

## Main declarations

- `Papers.arxiv_2304_11021.isDoublyEulerian_circulantGraph_of_zero`
- `Papers.arxiv_2304_11021.completeMinusTrianglesGraph_isRegularOfDegree`
- `Papers.arxiv_2304_11021.completeMinusTrianglesGraph_two_mul_card_edgeFinset`
- `Papers.arxiv_2304_11021.completeMinusTrianglesGraph_isDoublyEulerian`
- `Papers.arxiv_2304_11021.thm_3mod6`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 2, lines 142-157):
- `\label{thm:3mod6}`: `Papers.arxiv_2304_11021.thm_3mod6` via
  `completeMinusTrianglesGraph_isDoublyEulerian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Vertex-transitivity helper for circulant graphs -/

section CirculantHelper

private lemma isAvoidingPair_copy {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u u' : V} {C₁ C₂ : G.Walk u u} (h : G.IsAvoidingPair C₁ C₂) (hu : u = u') :
    G.IsAvoidingPair (C₁.copy hu hu) (C₂.copy hu hu) := by
  subst hu; exact h

/-- A finite Eulerian circulant graph `circulantGraph s` over an `AddCommGroup` is doubly Eulerian
whenever vertex `0` admits a pair of avoiding Eulerian circuits. -/
theorem isDoublyEulerian_circulantGraph_of_zero {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] (s : Set V) [DecidableRel (circulantGraph s).Adj]
    (heul : (circulantGraph s).IsEulerianGraph)
    (h0 : ∃ C₁ C₂ : (circulantGraph s).Walk 0 0, (circulantGraph s).IsAvoidingPair C₁ C₂) :
    (circulantGraph s).IsDoublyEulerian := by
  refine ⟨heul, fun v ↦ ?_⟩
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := h0
  let φ : circulantGraph s ≃g circulantGraph s :=
    { toFun := fun x ↦ x + v
      invFun := fun x ↦ x - v
      left_inv := fun x ↦ add_sub_cancel_right x v
      right_inv := fun x ↦ sub_add_cancel x v
      map_rel_iff' := by
        intro a b
        simp [circulantGraph_adj] }
  have hφ0 : φ 0 = v := zero_add v
  refine ⟨(C₁.map φ.toHom).copy hφ0 hφ0, (C₂.map φ.toHom).copy hφ0 hφ0, ?_⟩
  exact isAvoidingPair_copy ⟨h1.map_iso φ, h2.map_iso φ, hav.map_iso φ⟩ hφ0

end CirculantHelper

/-! ### Theorem `thm:3mod6`: `completeMinusTrianglesGraph n` for `n ≡ 3 [MOD 6]`, `n ≥ 9` -/

section Thm3Mod6

private lemma zmod_val_eq_self {n : ℕ} {k : ℕ} (hk : k < n) :
    ((k : ℕ) : ZMod n).val = k := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

private lemma zmod_ne_of_lt {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    ((a : ℕ) : ZMod n) ≠ ((b : ℕ) : ZMod n) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [zmod_val_eq_self ha, zmod_val_eq_self hb] at hv
  exact hab hv

private lemma completeMinusTriangles_q_props {n : ℕ} (hn9 : 9 ≤ n) (hn6 : n % 6 = 3) :
    let q := n / 3
    let qZ : ZMod n := (q : ℕ)
    3 * q = n ∧ 3 ≤ q ∧ Odd n ∧ qZ ≠ 0 ∧ 2 * qZ ≠ 0 ∧ qZ ≠ -qZ ∧
      -qZ = ((2 * q : ℕ) : ZMod n) ∧ 3 * qZ = 0 := by
  have : NeZero n := ⟨by omega⟩
  intro q qZ
  have hq3 : 3 * q = n := by omega
  have hq_ge : 3 ≤ q := by omega
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have hq_lt : q < n := by omega
  have h2q_lt : 2 * q < n := by omega
  have hq_ne0 : qZ ≠ 0 := by
    simpa [qZ] using zmod_ne_of_lt hq_lt (by omega : 0 < n) (by omega)
  have h3qZ : 3 * qZ = 0 := by
    dsimp [qZ]
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, hq3, ZMod.natCast_self]
  have hneg : -qZ = ((2 * q : ℕ) : ZMod n) := by
    refine (neg_eq_iff_add_eq_zero.mpr ?_).symm.symm
    dsimp [qZ]
    rw [← Nat.cast_add, show q + 2 * q = n by omega, ZMod.natCast_self]
  have h2q_ne0 : 2 * qZ ≠ 0 := by
    dsimp [qZ]
    rw [← Nat.cast_ofNat, ← Nat.cast_mul]
    simpa using zmod_ne_of_lt h2q_lt (by omega : 0 < n) (by omega)
  have hq_ne_neg : qZ ≠ -qZ := by
    rw [hneg]
    dsimp [qZ]
    exact zmod_ne_of_lt hq_lt h2q_lt (by omega)
  exact ⟨hq3, hq_ge, hodd, hq_ne0, h2q_ne0, hq_ne_neg, hneg, h3qZ⟩

private lemma completeMinusTriangles_neighborFinset {n : ℕ} [NeZero n]
    [DecidableRel (completeMinusTrianglesGraph n).Adj] (u : ZMod n) :
    (completeMinusTrianglesGraph n).neighborFinset u =
      ({u, u + ((n / 3 : ℕ) : ZMod n), u - ((n / 3 : ℕ) : ZMod n)} : Finset (ZMod n))ᶜ := by
  ext v
  simp only [mem_neighborFinset, completeMinusTrianglesGraph_adj, Finset.mem_compl,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨hne, h1, h2⟩
    refine ⟨hne.symm, fun h ↦ h2 ?_, fun h ↦ h1 ?_⟩
    · rw [h]; ring
    · rw [h]; ring
  · rintro ⟨hne, h1, h2⟩
    refine ⟨Ne.symm hne, fun h ↦ h2 ?_, fun h ↦ h1 ?_⟩
    · linear_combination -h
    · linear_combination -h

/-- For `n ≡ 3 [MOD 6]` with `9 ≤ n`, `completeMinusTrianglesGraph n` is `(n - 3)`-regular. -/
theorem completeMinusTrianglesGraph_isRegularOfDegree {n : ℕ} (hn9 : 9 ≤ n) (hn6 : n % 6 = 3)
    [NeZero n] [DecidableRel (completeMinusTrianglesGraph n).Adj] :
    (completeMinusTrianglesGraph n).IsRegularOfDegree (n - 3) := by
  intro u
  obtain ⟨-, -, -, hq0, h2q0, -, -, -⟩ := completeMinusTriangles_q_props hn9 hn6
  let qZ : ZMod n := ((n / 3 : ℕ) : ZMod n)
  have h12 : u + qZ ≠ u - qZ := fun h ↦ h2q0 (by
    have hsub : (u + qZ) - (u - qZ) = 0 := sub_eq_zero.mpr h
    have h2 : 2 * qZ = (u + qZ) - (u - qZ) := by ring
    rw [h2, hsub])
  have h01 : u ≠ u + qZ := fun h ↦ hq0 (by
    have hsub : (u + qZ) - u = 0 := sub_eq_zero.mpr h.symm
    simpa using hsub)
  have h02 : u ≠ u - qZ := fun h ↦ hq0 (by
    have hsub : u - (u - qZ) = 0 := sub_eq_zero.mpr h
    simpa using hsub)
  have hcard3 : ({u, u + qZ, u - qZ} : Finset (ZMod n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
    simp [h01, h02]
  rw [← card_neighborFinset_eq_degree, completeMinusTriangles_neighborFinset u,
    Finset.card_compl, hcard3, ZMod.card]

/-- `completeMinusTrianglesGraph n` has `2 * |E| = n * (n - 3)` for `n ≡ 3 [MOD 6]`, `9 ≤ n`. -/
theorem completeMinusTrianglesGraph_two_mul_card_edgeFinset {n : ℕ} (hn9 : 9 ≤ n)
    (hn6 : n % 6 = 3) [NeZero n] [DecidableRel (completeMinusTrianglesGraph n).Adj] :
    2 * (completeMinusTrianglesGraph n).edgeFinset.card = n * (n - 3) := by
  rw [← sum_degrees_eq_twice_card_edges]
  have hreg := completeMinusTrianglesGraph_isRegularOfDegree hn9 hn6
  simp_rw [hreg _]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ZMod.card]

private lemma isEulerian_of_perm_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂} (hp : p.IsEulerian)
    (hperm : q.edges.Perm p.edges) : q.IsEulerian := by
  have htrail : q.IsTrail := ⟨hperm.nodup_iff.mpr hp.isTrail.edges_nodup⟩
  exact htrail.isEulerian_of_forall_mem fun e he ↦
    hperm.mem_iff.mpr (hp.mem_edges_iff.mpr he)

private lemma perm_append_three {α : Type*} (a b c d : α) (L₁ L₂ : List α) :
    (a :: (L₁ ++ b :: c :: (L₂ ++ [d]))).Perm ([a, b, c, d] ++ (L₁ ++ L₂)) := by
  refine List.Perm.cons a ?_
  have h1 := List.perm_middle (a := b) (l₁ := L₁) (l₂ := c :: (L₂ ++ [d]))
  have h2 := List.perm_middle (a := c) (l₁ := L₁) (l₂ := L₂ ++ [d])
  have h3 := List.perm_middle (a := d) (l₁ := L₁ ++ L₂) (l₂ := [])
  simp only [List.append_nil] at h3
  have h4 : (L₁ ++ (L₂ ++ [d])).Perm (d :: (L₁ ++ L₂)) := by
    rw [← List.append_assoc]; exact h3
  exact h1.trans ((h2.trans (h4.cons c)).cons b)

private lemma take_copy_length {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (k : ℕ) (hk : k ≤ p.length) (hget : p.getVert k = w) :
    ((p.take k).copy rfl hget).length = k := by
  rw [Walk.length_copy, Walk.take_length, Nat.min_eq_left hk]

private lemma drop_reverse_copy_length {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (k : ℕ) (hget : p.getVert k = w) :
    ((p.drop k).copy hget rfl).reverse.length = p.length - k := by
  rw [Walk.length_reverse, Walk.length_copy, Walk.drop_length]

private lemma perm_take_append_drop_reverse {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (k : ℕ) (hget : p.getVert k = w) :
    (((p.take k).copy rfl hget).edges ++ ((p.drop k).copy hget rfl).reverse.edges).Perm
      p.edges := by
  rw [Walk.edges_copy, Walk.edges_reverse, Walk.edges_copy]
  have hrev : (p.drop k).edges.reverse.Perm (p.drop k).edges := List.reverse_perm _
  have happ := List.Perm.append (List.Perm.refl (p.take k).edges) hrev
  have hsplit : (p.take k).edges ++ (p.drop k).edges = p.edges := by
    rw [← Walk.edges_append, Walk.append_take_drop_eq]
  exact hsplit ▸ happ

/-- Theorem `thm:3mod6` (`arXiv:2304.11021`, Section 2): for `n ≡ 3 [MOD 6]` with `9 ≤ n`,
`completeMinusTrianglesGraph n` is doubly Eulerian. -/
theorem completeMinusTrianglesGraph_isDoublyEulerian {n : ℕ} (hn9 : 9 ≤ n) (hn6 : n % 6 = 3)
    [NeZero n] [instDec : DecidableRel (completeMinusTrianglesGraph n).Adj] :
    (completeMinusTrianglesGraph n).IsDoublyEulerian := by
  classical
  let G' := completeMinusTrianglesGraph n
  obtain ⟨hq3, hq_ge, hodd, hq0, h2q0, hq_neg, hneg, h3qZ⟩ :=
    completeMinusTriangles_q_props hn9 hn6
  let q := n / 3
  let qZ : ZMod n := (q : ℕ)
  have hqZ_def : qZ = ((n / 3 : ℕ) : ZMod n) := rfl
  have hG'_adj : ∀ a b : ZMod n, G'.Adj a b ↔ a ≠ b ∧ a - b ≠ qZ ∧ a - b ≠ -qZ :=
    fun _ _ ↦ completeMinusTrianglesGraph_adj
  have hG'_reg : G'.IsRegularOfDegree (n - 3) :=
    completeMinusTrianglesGraph_isRegularOfDegree hn9 hn6
  have hq_lt : q < n := by dsimp [q]; omega
  have h2q_lt : 2 * q < n := by dsimp [q]; omega
  have h01 : G'.Adj 0 1 := by
    rw [hG'_adj]
    refine ⟨by simpa using zmod_ne_of_lt (by omega : 0 < n) (by omega : 1 < n) (by omega),
      ?_, ?_⟩
    · intro h
      have h1 : qZ + 1 = 0 := by linear_combination -h
      have : ((q + 1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
        simpa [qZ, Nat.cast_add] using h1
      exact zmod_ne_of_lt (by omega : q + 1 < n) (by omega : 0 < n) (by omega) this
    · intro h
      have h1 : qZ = 1 := by linear_combination h
      exact zmod_ne_of_lt hq_lt (by omega : 1 < n) (by omega) (by simpa [qZ] using h1)
  have h02 : G'.Adj 0 2 := by
    rw [hG'_adj]
    refine ⟨by simpa using zmod_ne_of_lt (by omega : 0 < n) (by omega : 2 < n) (by omega),
      ?_, ?_⟩
    · intro h
      have h1 : qZ + 2 = 0 := by linear_combination -h
      have : ((q + 2 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
        simpa [qZ, Nat.cast_add] using h1
      exact zmod_ne_of_lt (by omega : q + 2 < n) (by omega : 0 < n) (by omega) this
    · intro h
      have h1 : qZ = 2 := by linear_combination h
      exact zmod_ne_of_lt hq_lt (by omega : 2 < n) (by omega) (by simpa [qZ] using h1)
  have hq1 : G'.Adj qZ 1 := by
    rw [hG'_adj]
    refine ⟨by simpa [qZ] using zmod_ne_of_lt hq_lt (by omega : 1 < n) (by omega), ?_, ?_⟩
    · intro h
      have h1 : (1 : ZMod n) = 0 := by linear_combination -h
      exact zmod_ne_of_lt (by omega : 1 < n) (by omega : 0 < n) (by omega)
        (by simpa using h1)
    · intro h
      have h1 : 2 * qZ = 1 := by linear_combination h
      have : ((2 * q : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
        simpa [qZ, Nat.cast_mul] using h1
      exact zmod_ne_of_lt h2q_lt (by omega : 1 < n) (by omega) this
  have hq2 : G'.Adj qZ 2 := by
    rw [hG'_adj]
    refine ⟨by simpa [qZ] using zmod_ne_of_lt hq_lt (by omega : 2 < n) (by omega), ?_, ?_⟩
    · intro h
      have h2 : (2 : ZMod n) = 0 := by linear_combination -h
      exact zmod_ne_of_lt (by omega : 2 < n) (by omega : 0 < n) (by omega)
        (by simpa using h2)
    · intro h
      have h2 : 2 * qZ = 2 := by linear_combination h
      have : ((2 * q : ℕ) : ZMod n) = ((2 : ℕ) : ZMod n) := by
        simpa [qZ, Nat.cast_mul] using h2
      exact zmod_ne_of_lt h2q_lt (by omega : 2 < n) (by omega) this
  have hG'_conn : G'.Connected := by
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
    suffices hreach0 : ∀ w : ZMod n, G'.Reachable 0 w from
        (hreach0 u).symm.trans (hreach0 v)
    intro w
    let S : Finset (ZMod n) := ({0, qZ, -qZ} : Finset (ZMod n))ᶜ
    have hS_card : n - 3 ≤ S.card := by
      dsimp only [S]
      rw [Finset.card_compl, ZMod.card]
      have h3 : ({0, qZ, -qZ} : Finset (ZMod n)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      omega
    have hT_card : 1 ≤ (S \ {w, w + qZ, w - qZ}).card := by
      have hs : (S \ {w, w + qZ, w - qZ}).card + 3 ≥ S.card := by
        have hle := Finset.card_sdiff_add_card_inter S {w, w + qZ, w - qZ}
        have hi : (S ∩ {w, w + qZ, w - qZ}).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
        omega
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {w, w + qZ, w - qZ}).card)
    rw [Finset.mem_sdiff, Finset.mem_compl] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rcases hz with ⟨⟨hz0, hzq, hznq⟩, ⟨hzw, hzw1, hzw2⟩⟩
    have h0z : G'.Adj 0 z := by
      rw [hG'_adj]
      refine ⟨Ne.symm hz0, fun h ↦ hznq ?_, fun h ↦ hzq ?_⟩
      · linear_combination -h
      · linear_combination -h
    have hzw_adj : G'.Adj z w := by
      rw [hG'_adj]
      refine ⟨hzw, fun h ↦ hzw1 ?_, fun h ↦ hzw2 ?_⟩
      · linear_combination h
      · linear_combination h
    exact h0z.reachable.trans hzw_adj.reachable
  have hG'_eul : G'.IsEulerianGraph := by
    refine isEulerianGraph_iff.mpr ⟨hG'_conn, fun v ↦ ?_⟩
    rw [hG'_reg v]
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m - 1, by omega⟩
  let D : Set (Sym2 (ZMod n)) := {s(0, 1), s(0, 2), s(qZ, 1), s(qZ, 2)}
  let H := G'.deleteEdges D
  have hne01 : (0 : ZMod n) ≠ 1 := by
    simpa using zmod_ne_of_lt (by omega : 0 < n) (by omega : 1 < n) (by omega)
  have hne02 : (0 : ZMod n) ≠ 2 := by
    simpa using zmod_ne_of_lt (by omega : 0 < n) (by omega : 2 < n) (by omega)
  have hne0q : (0 : ZMod n) ≠ qZ := hq0.symm
  have hne12 : (1 : ZMod n) ≠ 2 := by
    simpa using zmod_ne_of_lt (by omega : 1 < n) (by omega : 2 < n) (by omega)
  have hne1q : (1 : ZMod n) ≠ qZ := by
    simpa [qZ] using zmod_ne_of_lt (by omega : 1 < n) hq_lt (by omega)
  have hne2q : (2 : ZMod n) ≠ qZ := by
    simpa [qZ] using zmod_ne_of_lt (by omega : 2 < n) hq_lt (by omega)
  have hH_conn : H.Connected := by
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
    suffices hreach0 : ∀ w : ZMod n, H.Reachable 0 w from
        (hreach0 u).symm.trans (hreach0 v)
    intro w
    let S : Finset (ZMod n) := ({0, 1, 2, qZ, -qZ} : Finset (ZMod n))ᶜ
    have hS_card : n - 5 ≤ S.card := by
      dsimp only [S]
      rw [Finset.card_compl, ZMod.card]
      have h5 : ({0, 1, 2, qZ, -qZ} : Finset (ZMod n)).card ≤ 5 := by
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact Finset.card_le_two
      omega
    have hT_card : 1 ≤ (S \ {w, w + qZ, w - qZ}).card := by
      have hs : (S \ {w, w + qZ, w - qZ}).card + 3 ≥ S.card := by
        have hle := Finset.card_sdiff_add_card_inter S {w, w + qZ, w - qZ}
        have hi : (S ∩ {w, w + qZ, w - qZ}).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
        omega
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {w, w + qZ, w - qZ}).card)
    rw [Finset.mem_sdiff, Finset.mem_compl] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rcases hz with ⟨⟨hz0, hz1, hz2, hzq, hznq⟩, ⟨hzw, hzw1, hzw2⟩⟩
    have hz_not_D : ∀ a : ZMod n, s(a, z) ∉ D := fun a hmem ↦ by
      simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with (⟨_, rfl⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩) |
        (⟨_, rfl⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩)
      exacts [hz1 rfl, hz0 rfl, hz2 rfl, hz0 rfl, hz1 rfl, hzq rfl, hz2 rfl, hzq rfl]
    have h0z : H.Adj 0 z := by
      refine (deleteEdges_adj.mpr ⟨?_, hz_not_D 0⟩)
      rw [hG'_adj]
      refine ⟨Ne.symm hz0, fun h ↦ hznq ?_, fun h ↦ hzq ?_⟩
      · linear_combination -h
      · linear_combination -h
    have hzw_adj : H.Adj z w := by
      refine (deleteEdges_adj.mpr ⟨?_, ?_⟩)
      · rw [hG'_adj]
        refine ⟨hzw, fun h ↦ hzw1 ?_, fun h ↦ hzw2 ?_⟩
        · linear_combination h
        · linear_combination h
      · rw [Sym2.eq_swap]; exact hz_not_D w
    exact h0z.reachable.trans hzw_adj.reachable
  have hH_deg : ∀ v : ZMod n, H.degree v =
      if v = 0 ∨ v = qZ ∨ v = 1 ∨ v = 2 then n - 5 else n - 3 := by
    intro v
    have hnb0 : H.neighborFinset 0 = (G'.neighborFinset 0 \ {1, 2}) := by
      ext x
      simp only [mem_neighborFinset, H, deleteEdges_adj, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, D, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hadj, hnot⟩
        refine ⟨hadj, fun hx ↦ hnot ?_⟩
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rintro ⟨hadj, hx⟩
        refine ⟨hadj, fun hmem ↦ ?_⟩
        rcases hmem with h | h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h0, _⟩
          · exact hx (.inl rfl)
          · exact hne01 h0
        · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h0, _⟩
          · exact hx (.inr rfl)
          · exact hne02 h0
        · rcases Sym2.eq_iff.mp h with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact hne0q h0
          · exact hne01 h0
        · rcases Sym2.eq_iff.mp h with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact hne0q h0
          · exact hne02 h0
    have hnbq : H.neighborFinset qZ = (G'.neighborFinset qZ \ {1, 2}) := by
      ext x
      simp only [mem_neighborFinset, H, deleteEdges_adj, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, D, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hadj, hnot⟩
        refine ⟨hadj, fun hx ↦ hnot ?_⟩
        rcases hx with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro ⟨hadj, hx⟩
        refine ⟨hadj, fun hmem ↦ ?_⟩
        rcases hmem with h | h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨hq, _⟩ | ⟨hq, _⟩
          · exact hne0q.symm hq
          · exact hne1q.symm hq
        · rcases Sym2.eq_iff.mp h with ⟨hq, _⟩ | ⟨hq, _⟩
          · exact hne0q.symm hq
          · exact hne2q.symm hq
        · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨hq, _⟩
          · exact hx (.inl rfl)
          · exact hne1q.symm hq
        · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨hq, _⟩
          · exact hx (.inr rfl)
          · exact hne2q.symm hq
    have hnb1 : H.neighborFinset 1 = (G'.neighborFinset 1 \ {0, qZ}) := by
      ext x
      simp only [mem_neighborFinset, H, deleteEdges_adj, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, D, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hadj, hnot⟩
        refine ⟨hadj, fun hx ↦ hnot ?_⟩
        rcases hx with rfl | rfl
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · rintro ⟨hadj, hx⟩
        refine ⟨hadj, fun hmem ↦ ?_⟩
        rcases hmem with h | h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact hne01.symm h1
          · exact hx (.inl rfl)
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne01.symm h1
          · exact hne12 h1
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact hne1q h1
          · exact hx (.inr rfl)
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne1q h1
          · exact hne12 h1
    have hnb2 : H.neighborFinset 2 = (G'.neighborFinset 2 \ {0, qZ}) := by
      ext x
      simp only [mem_neighborFinset, H, deleteEdges_adj, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, D, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hadj, hnot⟩
        refine ⟨hadj, fun hx ↦ hnot ?_⟩
        rcases hx with rfl | rfl
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · rintro ⟨hadj, hx⟩
        refine ⟨hadj, fun hmem ↦ ?_⟩
        rcases hmem with h | h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨h2, _⟩ | ⟨h2, _⟩
          · exact hne02.symm h2
          · exact hne12.symm h2
        · rcases Sym2.eq_iff.mp h with ⟨h2, _⟩ | ⟨_, rfl⟩
          · exact hne02.symm h2
          · exact hx (.inl rfl)
        · rcases Sym2.eq_iff.mp h with ⟨h2, _⟩ | ⟨h2, _⟩
          · exact hne2q h2
          · exact hne12.symm h2
        · rcases Sym2.eq_iff.mp h with ⟨h2, _⟩ | ⟨_, rfl⟩
          · exact hne2q h2
          · exact hx (.inr rfl)
    split_ifs with hv
    · rcases hv with rfl | rfl | rfl | rfl
      · have hsub : ({1, 2} : Finset (ZMod n)) ⊆ G'.neighborFinset 0 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_neighborFinset, h01, h02]
        rw [← card_neighborFinset_eq_degree, hnb0, Finset.card_sdiff_of_subset hsub,
          card_neighborFinset_eq_degree, hG'_reg 0, Finset.card_pair hne12]
        omega
      · have hsub : ({1, 2} : Finset (ZMod n)) ⊆ G'.neighborFinset qZ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_neighborFinset, hq1, hq2]
        rw [← card_neighborFinset_eq_degree, hnbq, Finset.card_sdiff_of_subset hsub,
          card_neighborFinset_eq_degree, hG'_reg qZ, Finset.card_pair hne12]
        omega
      · have hsub : ({0, qZ} : Finset (ZMod n)) ⊆ G'.neighborFinset 1 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_neighborFinset, h01.symm, hq1.symm]
        rw [← card_neighborFinset_eq_degree, hnb1, Finset.card_sdiff_of_subset hsub,
          card_neighborFinset_eq_degree, hG'_reg 1, Finset.card_pair hne0q]
        omega
      · have hsub : ({0, qZ} : Finset (ZMod n)) ⊆ G'.neighborFinset 2 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [mem_neighborFinset, h02.symm, hq2.symm]
        rw [← card_neighborFinset_eq_degree, hnb2, Finset.card_sdiff_of_subset hsub,
          card_neighborFinset_eq_degree, hG'_reg 2, Finset.card_pair hne0q]
        omega
    · push Not at hv
      have hnbv : H.neighborFinset v = G'.neighborFinset v := by
        ext x
        simp only [mem_neighborFinset, H, deleteEdges_adj, D, Set.mem_insert_iff,
          Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun hmem ↦ ?_⟩⟩
        rcases hmem with (⟨hv0, _⟩ | ⟨hv1, _⟩) | (⟨hv0, _⟩ | ⟨hv2, _⟩) |
          (⟨hvq, _⟩ | ⟨hv1, _⟩) | (⟨hvq, _⟩ | ⟨hv2, _⟩)
        exacts [hv.1 hv0, hv.2.2.1 hv1, hv.1 hv0, hv.2.2.2 hv2,
          hv.2.1 hvq, hv.2.2.1 hv1, hv.2.1 hvq, hv.2.2.2 hv2]
      rw [← card_neighborFinset_eq_degree, hnbv, card_neighborFinset_eq_degree, hG'_reg v]
  have hH_even : ∀ v : ZMod n, Even (H.degree v) := fun v ↦ by
    rw [hH_deg v]
    obtain ⟨m, hm⟩ := hodd
    split_ifs
    · exact ⟨m - 2, by omega⟩
    · exact ⟨m - 1, by omega⟩
  have h1_act : ¬ H.IsIsolated (1 : ZMod n) := fun hiso ↦ by
    have hdeg0 : H.degree 1 = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      exact fun y hy ↦ hiso y ((H.mem_neighborFinset 1 y).mp hy)
    have hd1 := hH_deg 1
    simp at hd1
    omega
  have h2_act : ¬ H.IsIsolated (2 : ZMod n) := fun hiso ↦ by
    have hdeg0 : H.degree 2 = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      exact fun y hy ↦ hiso y ((H.mem_neighborFinset 2 y).mp hy)
    have hd2 := hH_deg 2
    simp at hd2
    omega
  obtain ⟨E, hE⟩ := (exists_closed_isEulerian_iff (G := H) (u := 1)).mpr
    ⟨hH_conn.isActiveConnected, hH_even, .inr h1_act⟩
  have h2_supp : (2 : ZMod n) ∈ E.support := hE.mem_support_of_not_isIsolated h2_act
  obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp h2_supp
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp only [Walk.getVert_zero] at hk_eq
    exact hne12 hk_eq
  have hk_lt : k < E.length := by
    by_contra hk_ge
    have : k = E.length := by omega
    subst this
    simp only [Walk.getVert_length] at hk_eq
    exact hne12 hk_eq
  let hle : H ≤ G' := G'.deleteEdges_le D
  let T₁ : G'.Walk 1 2 := ((E.take k).copy rfl hk_eq).mapLe hle
  let T₂ : G'.Walk 1 2 := ((E.drop k).copy hk_eq rfl).reverse.mapLe hle
  let t₁ : ℕ := T₁.length
  let t₂ : ℕ := T₂.length
  have ht₁_eq : t₁ = k := by
    dsimp only [t₁, T₁]
    rw [Walk.length_mapLe, take_copy_length E k hk_le hk_eq]
  have ht₂_eq : t₂ = E.length - k := by
    dsimp only [t₂, T₂]
    rw [Walk.length_mapLe, drop_reverse_copy_length E k hk_eq]
  have hT_perm : (T₁.edges ++ T₂.edges).Perm E.edges := by
    dsimp only [T₁, T₂]
    rw [Walk.edges_mapLe_eq_edges, Walk.edges_mapLe_eq_edges]
    exact perm_take_append_drop_reverse E k hk_eq
  let C₁ : G'.Walk 0 0 :=
    Walk.cons h01 (T₁.append (Walk.cons hq2.symm (Walk.cons hq1
      (T₂.append (Walk.cons h02.symm .nil)))))
  have hC₁_edges_perm : C₁.edges.Perm ([s(0, 1), s(2, qZ), s(qZ, 1), s(2, 0)] ++ E.edges) := by
    have hsplit : C₁.edges = s(0, 1) :: (T₁.edges ++ (s(2, qZ) :: s(qZ, 1) ::
        (T₂.edges ++ [s(2, 0)]))) := by
      simp [C₁]
    rw [hsplit]
    exact (perm_append_three s(0, 1) s(2, qZ) s(qZ, 1) s(2, 0) T₁.edges T₂.edges).trans
      (List.Perm.append (List.Perm.refl _) hT_perm)
  have hC₁_nd : C₁.edges.Nodup := by
    rw [hC₁_edges_perm.nodup_iff]
    have hD_nd : ([s(0, 1), s(2, qZ), s(qZ, 1), s(2, 0)] : List (Sym2 (ZMod n))).Nodup := by
      have e12 : s((0 : ZMod n), 1) ≠ s(2, qZ) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> first | exact hne02 h1 | exact hne0q h1
      have e13 : s((0 : ZMod n), 1) ≠ s(qZ, 1) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> first | exact hne0q h1 | exact hne01 h1
      have e14 : s((0 : ZMod n), 1) ≠ s(2, 0) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> first | exact hne02 h1 | exact hne12 h2
      have e23 : s((2 : ZMod n), qZ) ≠ s(qZ, 1) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          first | exact hne2q h1 | exact hne12.symm h1
      have e24 : s((2 : ZMod n), qZ) ≠ s(2, 0) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
          first | exact hne0q.symm h2 | exact hne02.symm h1
      have e34 : s(qZ, (1 : ZMod n)) ≠ s(2, 0) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          first | exact hne2q.symm h1 | exact hne0q.symm h1
      simp [List.nodup_cons, e12, e13, e14, e23, e24, e34]
    have hdisj : List.Disjoint [s(0, 1), s(2, qZ), s(qZ, 1), s(2, 0)] E.edges := by
      intro e he1 he2
      have heH : e ∈ H.edgeSet := E.edges_subset_edgeSet he2
      have hnotD : e ∉ D := by
        induction e using Sym2.ind with | _ a b =>
          exact (deleteEdges_adj.mp (H.mem_edgeSet.mp heH)).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he1
      apply hnotD
      rcases he1 with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr (.inr Sym2.eq_swap))
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inl Sym2.eq_swap)
    exact List.nodup_append.mpr ⟨hD_nd, hE.isTrail.edges_nodup,
      fun e he1 _ he2 heq ↦ hdisj he1 (heq ▸ he2)⟩
  have hC₁_eul : C₁.IsEulerian := by
    refine (⟨hC₁_nd⟩ : C₁.IsTrail).isEulerian_of_forall_mem fun e heG ↦ ?_
    rw [hC₁_edges_perm.mem_iff, List.mem_append]
    by_cases heD : e ∈ D
    · left
      simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at heD
      rcases heD with rfl | rfl | rfl | rfl
      · simp
      · simp [Sym2.eq_swap]
      · simp
      · simp [Sym2.eq_swap]
    · right
      have heH : e ∈ H.edgeSet := by
        induction e using Sym2.ind with | _ a b =>
          exact H.mem_edgeSet.mpr (deleteEdges_adj.mpr ⟨G'.mem_edgeSet.mp heG, heD⟩)
      exact hE.mem_edges_iff.mpr heH
  let σ : G' ≃g G' :=
    { toFun := fun x ↦ x + 2 * qZ
      invFun := fun x ↦ x - 2 * qZ
      left_inv := fun x ↦ add_sub_cancel_right x (2 * qZ)
      right_inv := fun x ↦ sub_add_cancel x (2 * qZ)
      map_rel_iff' := by
        intro a b
        simp [G', completeMinusTrianglesGraph_adj] }
  have h0_1p : G'.Adj 0 (1 + 2 * qZ) := by
    rw [hG'_adj]
    have hlt1 : 1 + 2 * q < n := by dsimp [q]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have : ((0 : ℕ) : ZMod n) = ((1 + 2 * q : ℕ) : ZMod n) := by
        simpa [qZ, Nat.cast_add, Nat.cast_mul] using h
      exact zmod_ne_of_lt (by omega : 0 < n) hlt1 (by omega) this
    · intro h
      have hsum : qZ + 1 + 2 * qZ = 0 := by linear_combination -h
      have h1 : (1 : ZMod n) = 0 := by linear_combination hsum - h3qZ
      exact zmod_ne_of_lt (by omega : 1 < n) (by omega : 0 < n) (by omega)
        (by simpa using h1)
    · intro h
      have h1 : 1 + qZ = 0 := by linear_combination -h
      have : ((1 + q : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
        simpa [qZ, Nat.cast_add] using h1
      exact zmod_ne_of_lt (by omega : 1 + q < n) (by omega : 0 < n) (by omega) this
  have h0_2p : G'.Adj 0 (2 + 2 * qZ) := by
    rw [hG'_adj]
    have hlt2 : 2 + 2 * q < n := by dsimp [q]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have : ((0 : ℕ) : ZMod n) = ((2 + 2 * q : ℕ) : ZMod n) := by
        simpa [qZ, Nat.cast_add, Nat.cast_mul] using h
      exact zmod_ne_of_lt (by omega : 0 < n) hlt2 (by omega) this
    · intro h
      have hsum : qZ + 2 + 2 * qZ = 0 := by linear_combination -h
      have h2 : (2 : ZMod n) = 0 := by linear_combination hsum - h3qZ
      exact zmod_ne_of_lt (by omega : 2 < n) (by omega : 0 < n) (by omega)
        (by simpa using h2)
    · intro h
      have h2 : 2 + qZ = 0 := by linear_combination -h
      have : ((2 + q : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
        simpa [qZ, Nat.cast_add] using h2
      exact zmod_ne_of_lt (by omega : 2 + q < n) (by omega : 0 < n) (by omega) this
  have h2p_2q : G'.Adj (2 + 2 * qZ) (2 * qZ) := by
    simpa [σ] using σ.map_adj_iff.mpr h02.symm
  have h2q_1p : G'.Adj (2 * qZ) (1 + 2 * qZ) := by
    simpa [σ] using σ.map_adj_iff.mpr h01
  let U₁ : G'.Walk (1 + 2 * qZ) (2 + 2 * qZ) := T₁.map σ.toHom
  let U₂ : G'.Walk (1 + 2 * qZ) (2 + 2 * qZ) := T₂.map σ.toHom
  let C₂ : G'.Walk 0 0 :=
    Walk.cons h0_1p (U₁.append (Walk.cons h2p_2q (Walk.cons h2q_1p
      (U₂.append (Walk.cons h0_2p.symm .nil)))))
  have hσq : σ qZ = 0 := by
    dsimp [σ]
    linear_combination h3qZ
  have hσ0 : σ 0 = 2 * qZ := zero_add _
  have hσ1 : σ 1 = 1 + 2 * qZ := rfl
  have hσ2 : σ 2 = 2 + 2 * qZ := rfl
  have hC₂_perm : C₂.edges.Perm (C₁.map σ.toHom).edges := by
    have hL2 : C₂.edges = s(0, 1 + 2 * qZ) :: (U₁.edges ++ (s(2 + 2 * qZ, 2 * qZ) ::
        s(2 * qZ, 1 + 2 * qZ) :: (U₂.edges ++ [s(2 + 2 * qZ, 0)]))) := by
      simp [C₂]
    have hL1 : (C₁.map σ.toHom).edges = s(2 * qZ, 1 + 2 * qZ) :: (U₁.edges ++
        (s(2 + 2 * qZ, 0) :: s(0, 1 + 2 * qZ) :: (U₂.edges ++ [s(2 + 2 * qZ, 2 * qZ)]))) := by
      simp only [C₁, U₁, U₂, Walk.map_cons, Walk.map_append, Walk.map_nil, Walk.edges_cons,
        Walk.edges_append, Walk.edges_nil]
      change s(σ 0, σ 1) :: ((T₁.map σ.toHom).edges ++ (s(σ 2, σ qZ) :: s(σ qZ, σ 1) ::
        ((T₂.map σ.toHom).edges ++ [s(σ 2, σ 0)]))) = _
      rw [hσ0, hσ1, hσ2, hσq]
    rw [hL2, hL1]
    have ha := perm_append_three s(0, 1 + 2 * qZ) s(2 + 2 * qZ, 2 * qZ) s(2 * qZ, 1 + 2 * qZ)
      s(2 + 2 * qZ, 0) U₁.edges U₂.edges
    have hb := perm_append_three s(2 * qZ, 1 + 2 * qZ) s(2 + 2 * qZ, 0) s(0, 1 + 2 * qZ)
      s(2 + 2 * qZ, 2 * qZ) U₁.edges U₂.edges
    have h4 : ([s(0, 1 + 2 * qZ), s(2 + 2 * qZ, 2 * qZ), s(2 * qZ, 1 + 2 * qZ),
        s(2 + 2 * qZ, 0)] : List (Sym2 (ZMod n))).Perm
        [s(2 * qZ, 1 + 2 * qZ), s(2 + 2 * qZ, 0), s(0, 1 + 2 * qZ), s(2 + 2 * qZ, 2 * qZ)] :=
      List.perm_append_comm (l₁ := [s(0, 1 + 2 * qZ), s(2 + 2 * qZ, 2 * qZ)])
        (l₂ := [s(2 * qZ, 1 + 2 * qZ), s(2 + 2 * qZ, 0)])
    exact ha.trans ((h4.append (List.Perm.refl _)).trans hb.symm)
  have hC₂_eul : C₂.IsEulerian := isEulerian_of_perm_edges (hC₁_eul.map_iso σ) hC₂_perm
  have hlen12 : C₁.length = C₂.length := by
    simp only [C₁, C₂, U₁, U₂, Walk.length_cons, Walk.length_append, Walk.length_nil,
      Walk.length_map]
  have hav : G'.AreAvoidingWalks C₁ C₂ := by
    refine ⟨hlen12, fun i hi1 hilt ↦ ?_⟩
    have hC₁_len : C₁.length = t₁ + t₂ + 4 := by
      simp only [C₁, t₁, t₂, Walk.length_cons, Walk.length_append, Walk.length_nil]
      omega
    have hdiff_imp : C₁.getVert i - C₂.getVert i = qZ ∨ C₁.getVert i - C₂.getVert i = -qZ →
        C₁.getVert i ≠ C₂.getVert i ∧ ¬ G'.Adj (C₁.getVert i) (C₂.getVert i) := by
      rintro (hd | hd)
      · refine ⟨fun heq ↦ hq0 (by rw [heq, sub_self] at hd; exact hd.symm), fun hadj ↦ ?_⟩
        rw [hG'_adj] at hadj
        exact hadj.2.1 hd
      · refine ⟨fun heq ↦ hq0 (by
          rw [heq, sub_self] at hd
          exact neg_eq_zero.mp hd.symm), fun hadj ↦ ?_⟩
        rw [hG'_adj] at hadj
        exact hadj.2.2 hd
    apply hdiff_imp
    rcases i with _ | j
    · omega
    have hj_lt : j < t₁ + t₂ + 3 := by omega
    have hget1 : C₁.getVert (j + 1) =
        (T₁.append (Walk.cons hq2.symm (Walk.cons hq1
          (T₂.append (Walk.cons h02.symm .nil))))).getVert j :=
      rfl
    have hget2 : C₂.getVert (j + 1) =
        (U₁.append (Walk.cons h2p_2q (Walk.cons h2q_1p
          (U₂.append (Walk.cons h0_2p.symm .nil))))).getVert j :=
      rfl
    rw [hget1, hget2, Walk.getVert_append', Walk.getVert_append']
    have hT₁_len : T₁.length = t₁ := rfl
    have hU₁_len : U₁.length = t₁ := by simp [U₁, t₁]
    rw [hT₁_len, hU₁_len]
    by_cases hj1 : j ≤ t₁
    · simp only [hj1, ↓reduceIte, U₁, Walk.getVert_map]
      left
      change T₁.getVert j - σ (T₁.getVert j) = qZ
      dsimp [σ]
      linear_combination -h3qZ
    · simp only [hj1, ↓reduceIte]
      have hj_gt1 : t₁ < j := Nat.lt_of_not_ge hj1
      rcases eq_or_ne (j - t₁) 1 with hmid | hne1
      · have hj_eq : j = t₁ + 1 := by omega
        subst hj_eq
        simp only [add_tsub_cancel_left, Walk.getVert_cons_succ, Walk.getVert_zero]
        right
        ring
      · have hj_ge2 : 2 ≤ j - t₁ := by omega
        obtain ⟨m, hm⟩ : ∃ m, j - t₁ = m + 2 := ⟨j - t₁ - 2, by omega⟩
        rw [hm]
        simp only [Walk.getVert_cons_succ]
        rw [Walk.getVert_append', Walk.getVert_append']
        have hT₂_len : T₂.length = t₂ := rfl
        have hU₂_len : U₂.length = t₂ := by simp [U₂, t₂]
        rw [hT₂_len, hU₂_len]
        have hm_le : m ≤ t₂ := by omega
        simp only [hm_le, ↓reduceIte, U₂, Walk.getVert_map]
        left
        change T₂.getVert m - σ (T₂.getVert m) = qZ
        dsimp [σ]
        linear_combination -h3qZ
  exact @isDoublyEulerian_circulantGraph_of_zero (ZMod n) _ _ _ _ instDec
    hG'_eul ⟨C₁, C₂, hC₁_eul, hC₂_eul, hav⟩

/-- **Theorem `thm:3mod6`** (`arXiv:2304.11021`, Section 2): for every `n ≡ 3 [MOD 6]` with
`9 ≤ n`, there exists an `(n - 3)`-regular doubly Eulerian graph of order `n`, and it is
edge-maximal among all doubly Eulerian graphs of order `n`. -/
theorem thm_3mod6 (n : ℕ) (hn9 : 9 ≤ n) (hn6 : n % 6 = 3) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.IsRegularOfDegree (n - 3) ∧ G.IsDoublyEulerian ∧
        ∀ {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
          Fintype.card W = n → H.IsDoublyEulerian → H.edgeFinset.card ≤ G.edgeFinset.card := by
  have : NeZero n := ⟨by omega⟩
  let : DecidableRel (completeMinusTrianglesGraph n).Adj :=
    fun _ _ ↦ decidable_of_iff' _ completeMinusTrianglesGraph_adj
  refine ⟨ZMod n, inferInstance, inferInstance, completeMinusTrianglesGraph n, inferInstance,
    ZMod.card n, completeMinusTrianglesGraph_isRegularOfDegree hn9 hn6,
    completeMinusTrianglesGraph_isDoublyEulerian hn9 hn6, ?_⟩
  intro W _ _ H _ hcardW hH
  have hodd : Odd (Fintype.card W) := ⟨n / 2, by omega⟩
  have h3 : 3 ≤ Fintype.card W := by omega
  have hbound := two_mul_card_edgeFinset_le_of_isDoublyEulerian_of_odd hH hodd h3
  have heq := completeMinusTrianglesGraph_two_mul_card_edgeFinset hn9 hn6
  rw [hcardW] at hbound
  omega

end Thm3Mod6

end Papers.arxiv_2304_11021
