module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batmend Horoldagva, Chunlei Xu, "On Sombor
   Index of Graphs", arXiv:2305.04554, https://arxiv.org/abs/2305.04554. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04554.Defs
public import Papers.arxiv_2305_04554.PendantShift
public import Papers.arxiv_2305_04554.BridgeContraction
public import PaperLib.Combinatorics.Caterpillar.Basic

/-!
# Maximum Sombor Index for Fixed Pendent Vertices and Cut Edges (`arXiv:2305.04554`)

This module formalizes Section 3.3 of Batmend Horoldagva and Chunlei Xu,
*"On Sombor Index of Graphs"* (`arXiv:2305.04554`, `main.tex:360-403`), together with the sharp
boundary-case analysis for Theorem 3.6:

- `thm36Bound`: the upper bound from Theorem 3.6 (`main.tex:361`).
- `somborIndex_le_of_pendantVertexCount`: **Theorem 3.6** (`theorem57`) in its valid regime
  `(n = 1 ∧ k = 0) ∨ (3 ≤ n ∧ (k ≤ n - 3 ∨ k = n - 1))`.
- `somborIndex_le_of_pendantVertexCount_n_sub_2`: sharp boundary repair of Theorem 3.6 at
  `k = n - 2` (`n ≥ 4`), where the unique maximizer is `SimpleGraph.doubleStar (n - 3) 1` and the
  bound is strictly smaller than `thm36Bound n (n - 2)`.
- `thm36_counterexample_K2` and `thm36_counterexample_n_sub_2`: public counterexamples showing why
  literal Theorem 3.6 fails at `(n, k) = (2, 2)` and why its equality case is unattainable at
  `(n, k) = (4, 2)`.
- `max_somborIndex_cutEdgeCount_iso`: **Theorem 3.7** (`main.tex:402-403`), characterizing the
  unique maximizer among connected graphs of order `n` with `r` cut edges for all `n ≥ 1`.
-/

public section

namespace Papers.arxiv_2305_04554

open SimpleGraph Finset
open scoped Papers.arxiv_2305_04554

/-! ### 1. Bound definition, isomorphism invariance, and elementary helpers -/

/-- The Sombor index upper bound from Theorem 3.6 (`main.tex:361`), matching
`SO(cliqueWithPendants (n - k) k)` whenever `k < n`. -/
noncomputable def thm36Bound (n k : ℕ) : ℝ :=
  (((n - k : ℝ) - 2) * ((n - k : ℝ) - 1) ^ 2) / Real.sqrt 2 +
  (k : ℝ) * Real.sqrt (((n : ℝ) - 1) ^ 2 + 1) +
  ((n - k : ℝ) - 1) * Real.sqrt (((n : ℝ) - 1) ^ 2 + ((n - k : ℝ) - 1) ^ 2)

theorem thm36Bound_def (n k : ℕ) :
    thm36Bound n k =
      (((n - k : ℝ) - 2) * ((n - k : ℝ) - 1) ^ 2) / Real.sqrt 2 +
      (k : ℝ) * Real.sqrt (((n : ℝ) - 1) ^ 2 + 1) +
      ((n - k : ℝ) - 1) * Real.sqrt (((n : ℝ) - 1) ^ 2 + ((n - k : ℝ) - 1) ^ 2) := by rfl

section Helpers

variable {V W : Type*}

private lemma iso_connected_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.Connected ↔ H.Connected :=
  ⟨fun hG ↦ have : Nonempty W := ⟨e hG.nonempty.some⟩
    SimpleGraph.Connected.mk fun a b ↦ by simpa using (hG (e.symm a) (e.symm b)).map e.toHom,
   fun hH ↦ have : Nonempty V := ⟨e.symm hH.nonempty.some⟩
    SimpleGraph.Connected.mk fun a b ↦ by simpa using (hH (e a) (e b)).map e.symm.toHom⟩

private lemma iso_isBridge_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x y : V) : G.IsBridge s(x, y) ↔ H.IsBridge s(e x, e y) := by
  rw [SimpleGraph.isBridge_iff, SimpleGraph.isBridge_iff]
  have hmap : ∀ {a b : V}, (G.deleteEdges {s(x, y)}).Adj a b ↔
      (H.deleteEdges {s(e x, e y)}).Adj (e a) (e b) := fun {a b} ↦ by
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, e.map_rel_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    change s(a, b) = s(x, y) ↔ Sym2.map e s(a, b) = Sym2.map e s(x, y)
    exact (Sym2.map.injective e.injective).eq_iff.symm
  refine ⟨fun hG ⟨p⟩ ↦ ?_, fun hH ⟨p⟩ ↦ hH (p.map ⟨e, fun hab ↦ hmap.mp hab⟩).reachable⟩
  have hr : (G.deleteEdges {s(x, y)}).Reachable (e.symm (e x)) (e.symm (e y)) :=
    (p.map ⟨e.symm, fun hab ↦ hmap.mpr (by simpa using hab)⟩).reachable
  rw [e.symm_apply_apply, e.symm_apply_apply] at hr; exact hG hr

private lemma iso_cutEdgeCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    cutEdgeCount G = cutEdgeCount H := by
  classical
  rw [cutEdgeCount_eq G, cutEdgeCount_eq H]
  refine Finset.card_bij (fun ed _ ↦ Sym2.map e ed) ?_ (fun _ _ _ _ h ↦
    Sym2.map.injective e.injective h) ?_
  · intro ed hed; rw [Finset.mem_filter] at hed ⊢
    induction ed using Sym2.ind with
    | _ x y => exact ⟨H.mem_edgeFinset.mpr (e.map_rel_iff.mpr (G.mem_edgeFinset.mp hed.1)),
        (iso_isBridge_iff e x y).mp hed.2⟩
  · intro ed hed; rw [Finset.mem_filter] at hed
    induction ed using Sym2.ind with
    | _ x y =>
      exact ⟨s(e.symm x, e.symm y), Finset.mem_filter.mpr
        ⟨G.mem_edgeFinset.mpr (e.symm.map_rel_iff.mpr (H.mem_edgeFinset.mp hed.1)),
          (iso_isBridge_iff e (e.symm x) (e.symm y)).mpr (by simpa using hed.2)⟩, by simp⟩

private lemma unique_neighbor_of_isPendant [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x u v : V} (hx : G.IsPendant x) (hxu : G.Adj x u) (hxv : G.Adj x v) : u = v := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
    (show (G.neighborFinset x).card = 1 by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hx)
  have hu : u ∈ ({a} : Finset V) := ha ▸ (G.mem_neighborFinset x u).mpr hxu
  have hv : v ∈ ({a} : Finset V) := ha ▸ (G.mem_neighborFinset x v).mpr hxv
  rw [Finset.mem_singleton] at hu hv; exact hu.trans hv.symm

private lemma exists_adj_of_isPendant [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} (hx : G.IsPendant x) : ∃ u : V, G.Adj x u := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset x).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hx]; omega)
  exact ⟨u, (G.mem_neighborFinset x u).mp hu⟩

private lemma nonPendant_card [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    pendantVertexCount G + (Finset.univ.filter (fun v ↦ ¬ G.IsPendant v)).card =
      Fintype.card V := by
  rw [pendantVertexCount_eq G]
  exact Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := G.IsPendant)

private lemma exists_nonPendant_pair [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hk : pendantVertexCount G = Fintype.card V - 2) :
    ∃ u v : V, u ≠ v ∧ ¬ G.IsPendant u ∧ ¬ G.IsPendant v ∧
      ∀ w : V, w ≠ u → w ≠ v → G.IsPendant w := by
  classical
  let S := Finset.univ.filter (fun v ↦ ¬ G.IsPendant v)
  have hSc : S.card = 2 := by have := nonPendant_card G; change _ + S.card = _ at this; omega
  obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp hSc
  refine ⟨u, v, huv, (Finset.mem_filter.mp (by rw [hS]; simp : u ∈ S)).2,
    (Finset.mem_filter.mp (by rw [hS]; simp : v ∈ S)).2, fun w hwu hwv ↦ by_contra fun hnp ↦ ?_⟩
  exact (Finset.mem_insert.mp (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnp⟩)).elim hwu
    fun h ↦ hwv (Finset.mem_singleton.mp h)

private lemma adj_not_isPendant_of_isPendant [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) {x y : V}
    (hx : G.IsPendant x) (hxy : G.Adj x y) : ¬ G.IsPendant y := by
  classical
  intro hy
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({x, y} : Finset V))
    (t := Finset.univ) (lt_of_le_of_lt Finset.card_le_two (by simp; omega))
  have ⟨hzx, hzy⟩ : z ≠ x ∧ z ≠ y := by simpa [not_or] using hz
  have hstay : ∀ {a b : V} (p : G.Walk a b), (a = x ∨ a = y) → (b = x ∨ b = y) := by
    intro a b p; induction p with
    | nil => exact id
    | @cons a c b hac _ ih =>
      intro ha; apply ih; rcases ha with rfl | rfl
      · exact Or.inr (unique_neighbor_of_isPendant hx hac hxy)
      · exact Or.inl (unique_neighbor_of_isPendant hy hac hxy.symm)
  obtain ⟨p⟩ := hconn x z
  rcases hstay p (Or.inl rfl) with rfl | rfl <;> [exact hzx rfl; exact hzy rfl]

private lemma isBridge_of_isPendant [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) (hv : G.IsPendant v) : G.IsBridge s(u, v) := by
  rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩
  match p.reverse with
  | .nil => exact huv.ne rfl
  | .cons hvw _ =>
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hvw
    exact hvw.2 (by simp [unique_neighbor_of_isPendant hv hvw.1 huv.symm, Sym2.eq_swap])

private lemma two_le_degree_of_internal_isPath [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b w : V} {p : G.Walk a b} (hp : p.IsPath)
    (hw : w ∈ p.support) (hwa : w ≠ a) (hwb : w ≠ b) : 2 ≤ G.degree w := by
  classical
  induction p with
  | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact (hwa hw).elim
  | @cons x y z hxy q ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact (hwa rfl).elim
    · by_cases hwy : w = y
      · subst hwy; cases q with
        | nil => exact (hwb rfl).elim
        | @cons _ t _ hyt q' =>
          have hxt : x ≠ t := fun h ↦ by
            subst h; exact ((SimpleGraph.Walk.cons_isPath_iff hxy _).mp hp).2
              (List.mem_cons_of_mem w (SimpleGraph.Walk.start_mem_support q'))
          have hsub : ({x, t} : Finset V) ⊆ G.neighborFinset w := fun u hu ↦ by
            rw [Finset.mem_insert, Finset.mem_singleton] at hu; rw [mem_neighborFinset]
            rcases hu with rfl | rfl <;> [exact hxy.symm; exact hyt]
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hxt]
          exact Finset.card_le_card hsub
      · exact ih hp.of_cons hwq hwy hwb

/-- If `u ≠ v` are the only two non-pendent vertices of a connected graph `G`, then `u` and `v`
are adjacent and `s(u, v)` is a bridge of `G`. -/
private lemma adj_and_isBridge_of_nonPendant_pair [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {u v : V} (huv_ne : u ≠ v)
    (hpend : ∀ w : V, w ≠ u → w ≠ v → G.IsPendant w) :
    G.Adj u v ∧ G.IsBridge s(u, v) := by
  classical
  have hno_int : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G →
      ∀ (p : H.Walk u v), p.IsPath → p.length ≤ 1 := by
    intro H _ hHG p hp; cases p with
    | nil => exact (huv_ne rfl).elim
    | @cons _ w _ huw q => cases q with
      | nil => simp
      | @cons _ t _ hwt q' =>
        exfalso
        have hwv : w ≠ v := fun h ↦ by
          subst h; have hdup := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons,
            SimpleGraph.Walk.support_cons, List.nodup_cons] at hdup
          exact hdup.2.1 (SimpleGraph.Walk.end_mem_support q')
        have hw2 := two_le_degree_of_internal_isPath hp
          (List.mem_cons_of_mem u (List.mem_cons_self ..)) huw.ne.symm hwv
        have hwle : H.degree w ≤ G.degree w := SimpleGraph.degree_le_of_le hHG
        have hw1 : G.degree w = 1 := hpend w huw.ne.symm hwv; omega
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := (hconn u v).exists_isPath
    have hlen := hno_int G le_rfl p hp
    cases p with
    | nil => exact (huv_ne rfl).elim
    | @cons _ w _ huw q => cases q with | nil => exact huw | cons _ _ => simp at hlen
  · rw [SimpleGraph.isBridge_iff]; intro hr
    obtain ⟨q, hq⟩ := hr.exists_isPath
    have hlen := hno_int (G.deleteEdges {s(u, v)}) (SimpleGraph.deleteEdges_le _) q hq
    cases q with
    | nil => exact huv_ne rfl
    | @cons _ w _ huw q' => cases q' with
      | nil => rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at huw; exact huw.2 rfl
      | cons _ _ => simp at hlen

/-- Splitting `G.somborIndex` around an adjacent pair `u₁, u₂`. -/
private lemma somborIndex_split_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u₁ u₂ : V} (hu12 : G.Adj u₁ u₂) :
    G.somborIndex =
      somborTerm (G.degree u₁) (G.degree u₂) +
      ∑ w ∈ (G.neighborFinset u₁).erase u₂, somborTerm (G.degree u₁) (G.degree w) +
      ∑ w ∈ (G.neighborFinset u₂).erase u₁, somborTerm (G.degree u₂) (G.degree w) +
      ∑ e ∈ G.edgeFinset.filter (fun e ↦ u₁ ∉ e ∧ u₂ ∉ e),
        Sym2.lift ⟨fun a b ↦ somborTerm (G.degree a) (G.degree b),
          fun _ _ ↦ somborTerm_comm _ _⟩ e := by
  rw [somborIndex_eq_sum_edgeFinset]
  let mkEmb (u : V) : V ↪ Sym2 V := ⟨fun w ↦ s(u, w), fun a b hab ↦ by
    rw [Sym2.eq_iff] at hab; rcases hab with ⟨_, h⟩ | ⟨rfl, h⟩ <;> exact h⟩
  have hmem_E : ∀ {x y : V}, x ≠ y → ∀ e : Sym2 V,
      e ∈ ((G.neighborFinset x).erase y).map (mkEmb x) ↔ e ∈ G.edgeFinset ∧ x ∈ e ∧ y ∉ e := by
    intro x y hxy e; induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_map, Finset.mem_erase, mem_neighborFinset, mem_edgeFinset, mem_edgeSet,
        mkEmb]
      refine ⟨fun ⟨w, ⟨hwy, hwx⟩, heq⟩ ↦ ?_, fun ⟨hab, hx, hy⟩ ↦ ?_⟩
      · change s(x, w) = s(a, b) at heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hwx, by simp, fun h ↦
            (Sym2.mem_iff.mp h).elim (fun h1 ↦ hxy h1.symm) (fun h2 ↦ hwy h2.symm)⟩
        · exact ⟨hwx.symm, by simp, fun h ↦
            (Sym2.mem_iff.mp h).elim (fun h1 ↦ hwy h1.symm) (fun h2 ↦ hxy h2.symm)⟩
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ⟨b, ⟨fun h ↦ hy (by simp [h]), hab⟩, rfl⟩
        · exact ⟨a, ⟨fun h ↦ hy (by simp [h]), hab.symm⟩, Sym2.eq_swap⟩
  let E1 := ((G.neighborFinset u₁).erase u₂).map (mkEmb u₁)
  let E2 := ((G.neighborFinset u₂).erase u₁).map (mkEmb u₂)
  let Erem := G.edgeFinset.filter (fun e ↦ u₁ ∉ e ∧ u₂ ∉ e)
  have h1 := hmem_E hu12.ne; have h2 := hmem_E hu12.ne.symm
  have hdisj12 : Disjoint E1 E2 := Finset.disjoint_left.mpr fun e ha hb ↦
    ((h1 e).mp ha).2.2 ((h2 e).mp hb).2.1
  have hdisj_rem : Disjoint (E1 ∪ E2) Erem := Finset.disjoint_left.mpr fun e hab hr ↦
    (Finset.mem_union.mp hab).elim (fun ha ↦ (Finset.mem_filter.mp hr).2.1 ((h1 e).mp ha).2.1)
      (fun hb ↦ (Finset.mem_filter.mp hr).2.2 ((h2 e).mp hb).2.1)
  have hnmem : s(u₁, u₂) ∉ (E1 ∪ E2) ∪ Erem := by
    rw [Finset.mem_union, Finset.mem_union, h1, h2]
    rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | h)
    · exact h (by simp)
    · exact h (by simp)
    · exact (Finset.mem_filter.mp h).2.1 (by simp)
  have hunion : G.edgeFinset = insert s(u₁, u₂) ((E1 ∪ E2) ∪ Erem) := by
    ext e; rw [Finset.mem_insert, Finset.mem_union, Finset.mem_union, h1, h2]
    simp only [Erem, Finset.mem_filter]
    by_cases he1 : u₁ ∈ e <;> by_cases he2 : u₂ ∈ e
    · refine ⟨fun _ ↦ Or.inl ?_, fun h ↦ by
        rcases h with rfl | (⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩ <;>
          [exact G.mem_edgeFinset.mpr hu12; exact he; exact he; exact he]⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp he1 with rfl | rfl <;> rcases Sym2.mem_iff.mp he2 with h | h <;>
          first | exact (hu12.ne h.symm).elim | (subst h; rfl) | (subst h; exact Sym2.eq_swap)
    · have : e ≠ s(u₁, u₂) := fun h ↦ he2 (h ▸ by simp); simp [he1, he2, this]
    · have : e ≠ s(u₁, u₂) := fun h ↦ he1 (h ▸ by simp); simp [he1, he2, this]
    · have : e ≠ s(u₁, u₂) := fun h ↦ he1 (h ▸ by simp); simp [he1, he2, this]
  conv_lhs => rw [hunion]
  rw [Finset.sum_insert hnmem, Finset.sum_union hdisj_rem, Finset.sum_union hdisj12,
    Finset.sum_map, Finset.sum_map]
  change somborTerm (G.degree u₁) (G.degree u₂) +
    ((∑ w ∈ (G.neighborFinset u₁).erase u₂, somborTerm (G.degree u₁) (G.degree w) +
      ∑ w ∈ (G.neighborFinset u₂).erase u₁, somborTerm (G.degree u₂) (G.degree w)) + _) = _
  ring

/-- Strict convexity transfer inequality for `somborTerm`:
if `1 ≤ d₂ ≤ d₁` and `1 ≤ c`, then
`somborTerm d₁ c + somborTerm d₂ c < somborTerm (d₁ + 1) c + somborTerm (d₂ - 1) c`. -/
private lemma somborTerm_convex_shift_lt {d₁ d₂ c : ℕ} (hd₂ : 1 ≤ d₂) (hd : d₂ ≤ d₁)
    (hc : 1 ≤ c) :
    somborTerm d₁ c + somborTerm d₂ c <
      somborTerm (d₁ + 1) c + somborTerm (d₂ - 1) c := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
  have hcast : ∀ n : ℕ, somborTerm n c = (c : ℝ) * Real.sqrt (1 + ((n : ℝ) / c) ^ 2) := fun n ↦ by
    rw [somborTerm_def, show (n : ℝ) ^ 2 + (c : ℝ) ^ 2 = (c : ℝ) ^ 2 * (1 + ((n : ℝ) / c) ^ 2) by
      field_simp; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hc_pos.le]
  rw [hcast d₁, hcast d₂, hcast (d₁ + 1), hcast (d₂ - 1), ← mul_add, ← mul_add]
  apply mul_lt_mul_of_pos_left _ hc_pos
  set a : ℝ := (d₁ : ℝ); set b : ℝ := (d₂ : ℝ)
  have hba : b ≤ a := Nat.cast_le.mpr hd
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hd₂
  rw [show ((d₁ + 1 : ℕ) : ℝ) = a + 1 by push_cast; rfl,
    show ((d₂ - 1 : ℕ) : ℝ) = b - 1 by rw [Nat.cast_sub hd₂]; simp [b]]
  set denom : ℝ := a - b + 2
  have hden_pos : 0 < denom := by linarith
  set t : ℝ := 1 / denom; set s : ℝ := (a - b + 1) / denom
  have ht_pos : 0 < t := by positivity
  have hs_pos : 0 < s := div_pos (by linarith) hden_pos
  have hst : s + t = 1 := by
    simp only [s, t]; rw [← add_div, show a - b + 1 + 1 = denom by simp [denom]; ring,
      div_self (ne_of_gt hden_pos)]
  have hx1 : (b - 1) / c ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (div_nonneg (by linarith) hc_pos.le)
  have hx2 : (a + 1) / c ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (div_nonneg (by linarith) hc_pos.le)
  have hne : (b - 1) / c ≠ (a + 1) / c := fun h ↦ by linarith [(div_left_inj₀ hc_ne).mp h]
  have h1 := strictConvexOn_sqrt_one_add_sq.2 hx1 hx2 hne hs_pos ht_pos hst
  have h2 := strictConvexOn_sqrt_one_add_sq.2 hx1 hx2 hne ht_pos hs_pos (by linarith)
  simp only [smul_eq_mul] at h1 h2
  rw [show s * ((b - 1) / c) + t * ((a + 1) / c) = b / c by
    simp only [s, t]; field_simp; simp only [denom]; ring] at h1
  rw [show t * ((b - 1) / c) + s * ((a + 1) / c) = a / c by
    simp only [s, t]; field_simp; simp only [denom]; ring] at h2
  have hadd : Real.sqrt (1 + (a / c) ^ 2) + Real.sqrt (1 + (b / c) ^ 2) <
      (s + t) * Real.sqrt (1 + ((b - 1) / c) ^ 2) +
      (s + t) * Real.sqrt (1 + ((a + 1) / c) ^ 2) := by linarith
  rw [hst, one_mul, one_mul] at hadd; linarith

private lemma sigmaAtZero_fst_eq {m k : ℕ} {hm : 0 < m}
    (p : Σ w : Fin m, Fin (if w = ⟨0, hm⟩ then k else 0)) : p.1 = ⟨0, hm⟩ := by
  by_contra hne
  exact Fin.elim0 ((ite_eq_right_iff.mpr fun h ↦ (hne h).elim :
    (if p.1 = ⟨0, hm⟩ then k else 0) = 0) ▸ p.2)

/-- Equivalence between the attached pendant sigma type at `⟨0, hm⟩` and `Fin k`. -/
private def sigmaAtZeroEquiv (m k : ℕ) (hm : 0 < m) :
    (Σ w : Fin m, Fin (if w = ⟨0, hm⟩ then k else 0)) ≃ Fin k where
  toFun p := ⟨p.2.val, by
    have h := p.2.isLt; simp only [sigmaAtZero_fst_eq p, ↓reduceIte] at h; exact h⟩
  invFun i := ⟨⟨0, hm⟩, Fin.cast (by simp) i⟩
  left_inv p := by
    have hw := sigmaAtZero_fst_eq p
    rcases p with ⟨w, iw⟩; dsimp only at hw; subst hw
    exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
  right_inv _ := Fin.ext rfl

/-- Unified graph isomorphism to `cliqueWithPendants m k` whenever `S` (card `m ≥ 1`) is a clique
and every vertex outside `S` is adjacent exclusively to a designated vertex `v₀ ∈ S`. -/
private lemma exists_iso_cliqueWithPendants_of_star_clique {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (m k : ℕ) (hSm : S.card = m) (hm : 0 < m)
    (hk : Fintype.card V - m = k) {v₀ : V} (hv₀ : v₀ ∈ S)
    (hclique : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ u ≠ v)
    (hpend : ∀ p ∉ S, ∀ w : V, G.Adj p w ↔ w = v₀) :
    Nonempty (G ≃g cliqueWithPendants m k hm) := by
  classical
  let P : Finset V := Finset.univ.filter (fun v ↦ v ∉ S)
  have hP_card : P.card = k := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v ↦ v ∈ S)
    have : (Finset.univ.filter (fun v ↦ v ∈ S)).card = m := by simpa using hSm
    change (Finset.univ.filter (fun v ↦ v ∈ S)).card + P.card = Fintype.card V at hadd; omega
  let eS0 : {w : V // w ∈ S} ≃ Fin m := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hSm)
  let eS : {w : V // w ∈ S} ≃ Fin m := eS0.trans (Equiv.swap (eS0 ⟨v₀, hv₀⟩) ⟨0, hm⟩)
  have heS_v0 : eS ⟨v₀, hv₀⟩ = ⟨0, hm⟩ := by simp [eS]
  have heS_symm_v0 : (eS.symm ⟨0, hm⟩).1 = v₀ :=
    congrArg Subtype.val (eS.injective (by simp [heS_v0]) : eS.symm ⟨0, hm⟩ = ⟨v₀, hv₀⟩)
  let eP : {p : V // p ∈ P} ≃ Σ w : Fin m, Fin (if w = ⟨0, hm⟩ then k else 0) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans hP_card)).trans
      (sigmaAtZeroEquiv m k hm).symm
  let toF : V → Fin m ⊕ Σ w : Fin m, Fin (if w = ⟨0, hm⟩ then k else 0) := fun x ↦
    if hx : x ∈ S then Sum.inl (eS ⟨x, hx⟩)
    else Sum.inr (eP ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)
  let invF : (Fin m ⊕ Σ w : Fin m, Fin (if w = ⟨0, hm⟩ then k else 0)) → V
    | Sum.inl i => (eS.symm i).1
    | Sum.inr p => (eP.symm p).1
  have hleft : Function.LeftInverse invF toF := fun x ↦ by
    dsimp only [toF]; split_ifs <;> simp [invF]
  have hright : Function.RightInverse invF toF := by
    rintro (i | p)
    · simp [invF, toF, (eS.symm i).2]
    · simp [invF, toF, (Finset.mem_filter.mp (eP.symm p).2).2]
  have hv0_iff : ∀ i : Fin m, (eS.symm i).1 = v₀ ↔ i = ⟨0, hm⟩ := fun i ↦
    ⟨fun h ↦ by rw [← eS.apply_symm_apply i, show eS.symm i = ⟨v₀, hv₀⟩ from Subtype.ext h, heS_v0],
     fun h ↦ h ▸ heS_symm_v0⟩
  have hmap : ∀ a b : Fin m ⊕ Σ w : Fin m, Fin (if w = ⟨0, hm⟩ then k else 0),
      G.Adj (invF a) (invF b) ↔ (cliqueWithPendants m k hm).Adj a b := by
    rintro (i | p) (j | q)
    · simp only [invF, cliqueWithPendants_def, attachPendantsAt_def,
        SimpleGraph.attachPendants_adj_inl_inl, SimpleGraph.top_adj]
      rw [hclique _ (eS.symm i).2 _ (eS.symm j).2]
      exact ⟨fun h hij ↦ h (by rw [hij]), fun h heq ↦ h (eS.symm.injective (Subtype.ext heq))⟩
    · simp only [invF, cliqueWithPendants_def, attachPendantsAt_def,
        SimpleGraph.attachPendants_adj_inl_inr, sigmaAtZero_fst_eq q]
      rw [G.adj_comm, hpend _ (Finset.mem_filter.mp (eP.symm q).2).2 _]; exact hv0_iff i
    · simp only [invF, cliqueWithPendants_def, attachPendantsAt_def,
        SimpleGraph.attachPendants_adj_inr_inl, sigmaAtZero_fst_eq p]
      rw [hpend _ (Finset.mem_filter.mp (eP.symm p).2).2 _]; exact hv0_iff j
    · simp only [invF, cliqueWithPendants_def, attachPendantsAt_def,
        SimpleGraph.attachPendants_adj_inr_inr, iff_false]
      rw [hpend _ (Finset.mem_filter.mp (eP.symm p).2).2 _]
      intro h; exact (Finset.mem_filter.mp (eP.symm q).2).2 (h ▸ hv₀)
  exact ⟨RelIso.mk ⟨toF, invF, hleft, hright⟩ fun {x y} ↦ by
    have h := hmap (toF x) (toF y); rw [hleft x, hleft y] at h; exact h.symm⟩

end Helpers

/-! ### 2. Double stars and sharp boundary regime of Theorem 3.6 (`k = n - 2`, `n ≥ 4`) -/

section DoubleStar

private lemma doubleStar_nb_inl_none (a b : ℕ) :
    (SimpleGraph.doubleStar a b).neighborFinset (Sum.inl none) =
      insert (Sum.inr none) (Finset.univ.map
        ⟨fun i : Fin a ↦ Sum.inl (some i), fun _ _ h ↦ Option.some.inj (Sum.inl.inj h)⟩) := by
  ext ((_ | i) | (_ | j))
  · simp only [mem_neighborFinset, SimpleGraph.irrefl, mem_insert, reduceCtorEq, mem_map,
      mem_univ, true_and, false_or, false_iff, not_exists]
    intro x hx; cases hx
  · simp only [mem_neighborFinset, doubleStar_adj_inl_inl, ne_eq, reduceCtorEq,
      not_false_eq_true, and_self, not_true_eq_false, or_false, mem_insert, mem_map, mem_univ,
      true_and, false_or, true_iff]
    exact ⟨i, rfl⟩
  · simp [mem_neighborFinset]
  · simp [mem_neighborFinset]

private lemma doubleStar_nb_inr_none (a b : ℕ) :
    (SimpleGraph.doubleStar a b).neighborFinset (Sum.inr none) =
      insert (Sum.inl none) (Finset.univ.map
        ⟨fun j : Fin b ↦ Sum.inr (some j), fun _ _ h ↦ Option.some.inj (Sum.inr.inj h)⟩) := by
  ext ((_ | i) | (_ | j))
  · simp [mem_neighborFinset]
  · simp [mem_neighborFinset]
  · simp only [mem_neighborFinset, SimpleGraph.irrefl, mem_insert, reduceCtorEq, mem_map,
      mem_univ, true_and, false_or, false_iff, not_exists]
    intro x hx; cases hx
  · simp only [mem_neighborFinset, doubleStar_adj_inr_inr, ne_eq, reduceCtorEq,
      not_false_eq_true, and_self, not_true_eq_false, or_false, mem_insert, mem_map, mem_univ,
      true_and, false_or, true_iff]
    exact ⟨j, rfl⟩

private lemma pendantVertexCount_doubleStar {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    pendantVertexCount (SimpleGraph.doubleStar a b) = a + b := by
  rw [pendantVertexCount_eq]
  let f : Fin a ⊕ Fin b ↪ Option (Fin a) ⊕ Option (Fin b) :=
    ⟨Sum.map some some, Sum.map_injective.mpr ⟨Option.some_injective _, Option.some_injective _⟩⟩
  have hfilt : Finset.univ.filter (SimpleGraph.doubleStar a b).IsPendant = Finset.univ.map f := by
    ext ((_ | i) | (_ | j))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isPendant_iff,
        Finset.mem_map, f, Function.Embedding.coeFn_mk]
      have hdeg := SimpleGraph.degree_doubleStar_inl_none a b
      constructor
      · intro h; omega
      · rintro ⟨x | y, hx⟩ <;> simp at hx
    · simp [SimpleGraph.isPendant_iff, SimpleGraph.degree_doubleStar_inl_some, f]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isPendant_iff,
        Finset.mem_map, f, Function.Embedding.coeFn_mk]
      have hdeg := SimpleGraph.degree_doubleStar_inr_none a b
      constructor
      · intro h; omega
      · rintro ⟨x | y, hx⟩ <;> simp at hx
    · simp [SimpleGraph.isPendant_iff, SimpleGraph.degree_doubleStar_inr_some, f]
  rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]

private lemma somborIndex_doubleStar (a b : ℕ) :
    (SimpleGraph.doubleStar a b).somborIndex =
      (a : ℝ) * somborTerm (a + 1) 1 + (b : ℝ) * somborTerm (b + 1) 1 +
      somborTerm (a + 1) (b + 1) := by
  have h01 : (SimpleGraph.doubleStar a b).Adj (Sum.inl none) (Sum.inr none) := by simp
  rw [somborIndex_split_pair (SimpleGraph.doubleStar a b) h01,
    SimpleGraph.degree_doubleStar_inl_none, SimpleGraph.degree_doubleStar_inr_none,
    doubleStar_nb_inl_none, doubleStar_nb_inr_none,
    Finset.erase_insert (by simp), Finset.erase_insert (by simp)]
  have hrem : (SimpleGraph.doubleStar a b).edgeFinset.filter
      (fun e ↦ Sum.inl none ∉ e ∧ Sum.inr none ∉ e) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    rcases Finset.mem_filter.mp he with ⟨heE, h0, h1⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy := (SimpleGraph.doubleStar a b).mem_edgeFinset.mp heE
      rcases x with (_ | i) | (_ | i) <;> rcases y with (_ | j) | (_ | j) <;>
        simp_all
  rw [hrem, Finset.sum_empty, add_zero, Finset.sum_map, Finset.sum_map]
  change somborTerm (a + 1) (b + 1) +
      ∑ x : Fin a, somborTerm (a + 1) ((SimpleGraph.doubleStar a b).degree (Sum.inl (some x))) +
      ∑ x : Fin b, somborTerm (b + 1) ((SimpleGraph.doubleStar a b).degree (Sum.inr (some x))) = _
  simp only [SimpleGraph.degree_doubleStar_inl_some, SimpleGraph.degree_doubleStar_inr_some,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma somborIndex_doubleStar_shift_lt {a b : ℕ} (hb : 2 ≤ b) (hba : b ≤ a) :
    (SimpleGraph.doubleStar a b).somborIndex <
      (SimpleGraph.doubleStar (a + 1) (b - 1)).somborIndex := by
  rw [somborIndex_doubleStar, somborIndex_doubleStar]
  have hshift := sombor_pendant_shift_ineq (x := (a : ℝ)) (y := (b : ℝ) - 1) (a := (2 : ℝ))
    (by have : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hba; linarith)
    (by have : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr hb; linarith) (by norm_num)
  have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hp1 : (a : ℝ) * somborTerm (a + 1) 1 + (b : ℝ) * somborTerm (b + 1) 1 ≤
      ((a + 1 : ℕ) : ℝ) * somborTerm (a + 1 + 1) 1 +
      ((b - 1 : ℕ) : ℝ) * somborTerm (b - 1 + 1) 1 := by
    simp only [somborTerm_def, Nat.cast_add, Nat.cast_one, one_pow, hbm1]
    rw [show (a : ℝ) + 2 - 1 = (a : ℝ) + 1 by ring, show (b : ℝ) - 1 + 1 = (b : ℝ) by ring,
      show (b : ℝ) - 1 + 2 = (b : ℝ) + 1 by ring,
      show (b : ℝ) + 1 - 1 = (b : ℝ) by ring] at hshift
    rw [show (a : ℝ) + 1 + 1 = (a : ℝ) + 2 by ring, show (b : ℝ) - 1 + 1 = (b : ℝ) by ring]
    exact hshift
  have hmid : somborTerm (a + 1) (b + 1) < somborTerm (a + 1 + 1) (b - 1 + 1) := by
    rw [somborTerm_def, somborTerm_def]; apply Real.sqrt_lt_sqrt (by positivity)
    rw [show ((b - 1 + 1 : ℕ) : ℝ) = (b : ℝ) by rw [show b - 1 + 1 = b by omega]]; push_cast
    have : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hba; nlinarith
  linarith

private lemma somborIndex_doubleStar_le_max {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (SimpleGraph.doubleStar a b).somborIndex ≤
      (SimpleGraph.doubleStar (a + b - 1) 1).somborIndex ∧
    ((SimpleGraph.doubleStar a b).somborIndex =
      (SimpleGraph.doubleStar (a + b - 1) 1).somborIndex ↔ a = 1 ∨ b = 1) := by
  have hordered : ∀ k x y : ℕ, 1 ≤ y → y ≤ x → y - 1 = k →
      (SimpleGraph.doubleStar x y).somborIndex ≤
        (SimpleGraph.doubleStar (x + y - 1) 1).somborIndex ∧
      ((SimpleGraph.doubleStar x y).somborIndex =
        (SimpleGraph.doubleStar (x + y - 1) 1).somborIndex ↔ y = 1) := fun k ↦ by
    induction k with
    | zero =>
      intro x y hy _ hk; have hy1 : y = 1 := by omega
      subst hy1; exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    | succ k ih =>
      intro x y hy hyx hk
      have hstep := somborIndex_doubleStar_shift_lt (by omega) hyx
      have hrec := (ih (x + 1) (y - 1) (by omega) (by omega) (by omega)).1
      rw [show x + 1 + (y - 1) - 1 = x + y - 1 by omega] at hrec
      exact ⟨le_of_lt (lt_of_lt_of_le hstep hrec), ⟨fun heq ↦ by linarith, fun h ↦ by omega⟩⟩
  by_cases hba : b ≤ a
  · obtain ⟨hle, hiff⟩ := hordered (b - 1) a b hb hba rfl
    exact ⟨hle, hiff.trans ⟨Or.inr, fun h ↦ h.elim (fun ha1 ↦ by omega) id⟩⟩
  · rw [(SimpleGraph.doubleStarCommIso a b).somborIndex_eq]
    obtain ⟨hle, hiff⟩ := hordered (a - 1) b a ha (by omega) rfl
    rw [show b + a - 1 = a + b - 1 by omega] at hle hiff
    exact ⟨hle, hiff.trans ⟨Or.inl, fun h ↦ h.elim id (fun hb1 ↦ by omega)⟩⟩

private lemma exists_iso_doubleStar_of_pendantVertexCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hn : 4 ≤ Fintype.card V) (hk : pendantVertexCount G = Fintype.card V - 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = Fintype.card V - 2 ∧
      Nonempty (G ≃g SimpleGraph.doubleStar a b) := by
  classical
  obtain ⟨u, v, huv_ne, hu_np, hv_np, hpend_of_ne⟩ := exists_nonPendant_pair G (by omega) hk
  have huv : G.Adj u v := (adj_and_isBridge_of_nonPendant_pair hconn huv_ne hpend_of_ne).1
  let A : Finset V := (G.neighborFinset u).erase v
  let B : Finset V := (G.neighborFinset v).erase u
  have hA_pend : ∀ x ∈ A, G.IsPendant x := fun x hx ↦
    hpend_of_ne x ((G.mem_neighborFinset u x).mp (Finset.mem_erase.mp hx).2).ne.symm
      (Finset.mem_erase.mp hx).1
  have hB_pend : ∀ y ∈ B, G.IsPendant y := fun y hy ↦
    hpend_of_ne y (Finset.mem_erase.mp hy).1
      ((G.mem_neighborFinset v y).mp (Finset.mem_erase.mp hy).2).ne.symm
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
    huv_ne (unique_neighbor_of_isPendant (hA_pend x hxA)
      ((G.mem_neighborFinset u x).mp (Finset.mem_erase.mp hxA).2).symm
      ((G.mem_neighborFinset v x).mp (Finset.mem_erase.mp hxB).2).symm)
  have hpart : ∀ w : V, w ≠ u → w ≠ v → w ∈ A ∨ w ∈ B := fun w hwu hwv ↦ by
    have hwp := hpend_of_ne w hwu hwv; obtain ⟨z, hwz⟩ := exists_adj_of_isPendant hwp
    have hz_np := adj_not_isPendant_of_isPendant hconn (by omega) hwp hwz
    by_cases hzu : z = u
    · exact Or.inl (Finset.mem_erase.mpr ⟨hwv, (G.mem_neighborFinset u w).mpr (hzu ▸ hwz).symm⟩)
    · have hzv : z = v := by_contra fun h ↦ hz_np (hpend_of_ne z hzu h)
      exact Or.inr (Finset.mem_erase.mpr ⟨hwu, (G.mem_neighborFinset v w).mpr (hzv ▸ hwz).symm⟩)
  have hAB_union : A ∪ B = (Finset.univ.erase u).erase v := by
    ext w; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.elim (fun hwA ↦ ⟨(Finset.mem_erase.mp hwA).1,
        ((G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hwA).2).ne.symm⟩)
      (fun hwB ↦ ⟨((G.mem_neighborFinset v w).mp (Finset.mem_erase.mp hwB).2).ne.symm,
        (Finset.mem_erase.mp hwB).1⟩), fun ⟨hwv, hwu⟩ ↦ hpart w hwu hwv⟩
  have hAB_card : A.card + B.card = Fintype.card V - 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hAB_union,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
  have hpos_side : ∀ {x y : V}, G.Adj x y → ¬ G.IsPendant x →
      1 ≤ ((G.neighborFinset x).erase y).card := fun {x y} hxy hxnp ↦ by
    have : 1 ≤ G.degree x := Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩
    have : G.degree x ≠ 1 := hxnp
    have : ((G.neighborFinset x).erase y).card = G.degree x - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy)]
    omega
  let eA : {x : V // x ∈ A} ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eB : {y : V // y ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let toF : V → Option (Fin A.card) ⊕ Option (Fin B.card) := fun w ↦
    if hwu : w = u then Sum.inl none
    else if hwv : w = v then Sum.inr none
    else if hwA : w ∈ A then Sum.inl (some (eA ⟨w, hwA⟩))
    else Sum.inr (some (eB ⟨w, (hpart w hwu hwv).resolve_left hwA⟩))
  let invF : (Option (Fin A.card) ⊕ Option (Fin B.card)) → V
    | Sum.inl none => u
    | Sum.inl (some i) => (eA.symm i).1
    | Sum.inr none => v
    | Sum.inr (some j) => (eB.symm j).1
  have hleft : Function.LeftInverse invF toF := fun w ↦ by
    dsimp only [toF]; split_ifs <;> simp [invF, *]
  have hright : Function.RightInverse invF toF := by
    rintro ((_ | i) | (_ | j))
    · simp [invF, toF]
    · have hm := (eA.symm i).2
      simp [invF, toF, show (eA.symm i).1 ≠ u from fun h ↦
          ((G.mem_neighborFinset u u).mp (Finset.mem_erase.mp (h ▸ hm)).2).ne rfl,
        show (eA.symm i).1 ≠ v from fun h ↦ (Finset.mem_erase.mp (h ▸ hm)).1 rfl, hm]
    · simp [invF, toF, huv_ne.symm]
    · have hm := (eB.symm j).2
      simp [invF, toF, show (eB.symm j).1 ≠ u from fun h ↦ (Finset.mem_erase.mp (h ▸ hm)).1 rfl,
        show (eB.symm j).1 ≠ v from fun h ↦
          ((G.mem_neighborFinset v v).mp (Finset.mem_erase.mp (h ▸ hm)).2).ne rfl,
        show (eB.symm j).1 ∉ A from fun h ↦ Finset.disjoint_left.mp hdisj h hm]
  have hmap : ∀ x y : Option (Fin A.card) ⊕ Option (Fin B.card),
      G.Adj (invF x) (invF y) ↔ (SimpleGraph.doubleStar A.card B.card).Adj x y := by
    have hpp : ∀ {p q : V}, G.IsPendant p → G.IsPendant q → (G.Adj p q ↔ False) :=
      fun hp hq ↦ ⟨fun h ↦ adj_not_isPendant_of_isPendant hconn (by omega) hp h hq, False.elim⟩
    have huA : ∀ i : Fin A.card, G.Adj u (eA.symm i).1 := fun i ↦
      (G.mem_neighborFinset u _).mp (Finset.mem_erase.mp (eA.symm i).2).2
    have hvB : ∀ j : Fin B.card, G.Adj v (eB.symm j).1 := fun j ↦
      (G.mem_neighborFinset v _).mp (Finset.mem_erase.mp (eB.symm j).2).2
    have hvA : ∀ i : Fin A.card, ¬ G.Adj v (eA.symm i).1 := fun i h ↦
      huv_ne (unique_neighbor_of_isPendant (hA_pend _ (eA.symm i).2) (huA i).symm h.symm)
    have huB : ∀ j : Fin B.card, ¬ G.Adj u (eB.symm j).1 := fun j h ↦
      huv_ne (unique_neighbor_of_isPendant (hB_pend _ (eB.symm j).2) h.symm (hvB j).symm)
    rintro ((_ | i) | (_ | i)) ((_ | j) | (_ | j))
    · simp [invF]
    · simp [invF, huA j]
    · simp [invF, huv]
    · simp [invF, huB j]
    · simp [invF, (huA i).symm]
    · simpa [invF] using hpp (hA_pend _ (eA.symm i).2) (hA_pend _ (eA.symm j).2)
    · simp [invF, show ¬ G.Adj (eA.symm i).1 v from fun h ↦ hvA i h.symm]
    · simpa [invF] using hpp (hA_pend _ (eA.symm i).2) (hB_pend _ (eB.symm j).2)
    · simp [invF, huv.symm]
    · simp [invF, hvA j]
    · simp [invF]
    · simp [invF, hvB j]
    · simp [invF, show ¬ G.Adj (eB.symm i).1 u from fun h ↦ huB i h.symm]
    · simpa [invF] using hpp (hB_pend _ (eB.symm i).2) (hA_pend _ (eA.symm j).2)
    · simp [invF, (hvB i).symm]
    · simpa [invF] using hpp (hB_pend _ (eB.symm i).2) (hB_pend _ (eB.symm j).2)
  exact ⟨A.card, B.card, hpos_side huv hu_np, hpos_side huv.symm hv_np, hAB_card,
    ⟨RelIso.mk ⟨toF, invF, hleft, hright⟩ fun {x y} ↦ by
      have h := hmap (toF x) (toF y); rw [hleft x, hleft y] at h; exact h.symm⟩⟩

/-- **Sharp Theorem 3.6 at the boundary `k = n - 2` (`n ≥ 4`)**:
Every connected graph `G` of order `n ≥ 4` with `n - 2` pendent vertices is a double star, and
its Sombor index is bounded above by `(n - 3) √((n - 2)^2 + 1) + √((n - 2)^2 + 4) + √5`,
with equality if and only if `G ≃g SimpleGraph.doubleStar (n - 3) 1`. In particular, `SO(G)` is
strictly smaller than the literal Theorem 3.6 formula `thm36Bound n (n - 2)`. -/
theorem somborIndex_le_of_pendantVertexCount_n_sub_2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 4 ≤ Fintype.card V) (hk : pendantVertexCount G = Fintype.card V - 2) :
    G.somborIndex ≤
      ((Fintype.card V : ℝ) - 3) * Real.sqrt (((Fintype.card V : ℝ) - 2) ^ 2 + 1) +
      Real.sqrt (((Fintype.card V : ℝ) - 2) ^ 2 + 4) + Real.sqrt 5 ∧
    (G.somborIndex =
      ((Fintype.card V : ℝ) - 3) * Real.sqrt (((Fintype.card V : ℝ) - 2) ^ 2 + 1) +
      Real.sqrt (((Fintype.card V : ℝ) - 2) ^ 2 + 4) + Real.sqrt 5 ↔
      Nonempty (G ≃g SimpleGraph.doubleStar (Fintype.card V - 3) 1)) ∧
    G.somborIndex < thm36Bound (Fintype.card V) (Fintype.card V - 2) := by
  set n : ℕ := Fintype.card V
  have hds_val : (SimpleGraph.doubleStar (n - 3) 1).somborIndex =
      ((n : ℝ) - 3) * Real.sqrt (((n : ℝ) - 2) ^ 2 + 1) +
      Real.sqrt (((n : ℝ) - 2) ^ 2 + 4) + Real.sqrt 5 := by
    rw [somborIndex_doubleStar, somborTerm_def, somborTerm_def, somborTerm_def,
      show ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 by rw [Nat.cast_sub (by omega)]; norm_num,
      show ((n - 3 + 1 : ℕ) : ℝ) = (n : ℝ) - 2 by
        rw [show n - 3 + 1 = n - 2 by omega, Nat.cast_sub (by omega)]; norm_num]
    norm_num; ring
  obtain ⟨a, b, ha, hb, hab, ⟨e⟩⟩ := exists_iso_doubleStar_of_pendantVertexCount G hconn hn hk
  obtain ⟨hle, hiff⟩ := somborIndex_doubleStar_le_max ha hb
  rw [show a + b - 1 = n - 3 by omega] at hle hiff
  have hG_eq : G.somborIndex = (SimpleGraph.doubleStar a b).somborIndex := e.somborIndex_eq
  have hbound : G.somborIndex ≤ ((n : ℝ) - 3) * Real.sqrt (((n : ℝ) - 2) ^ 2 + 1) +
      Real.sqrt (((n : ℝ) - 2) ^ 2 + 4) + Real.sqrt 5 := by rw [hG_eq, ← hds_val]; exact hle
  refine ⟨hbound, ?_, ?_⟩
  · rw [hG_eq, ← hds_val, hiff]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ ?_) (fun h1 ↦ ?_),
      fun ⟨e'⟩ ↦ hiff.mp (by rw [← hG_eq, e'.somborIndex_eq])⟩
    · subst h1; rw [show n - 3 = b by omega]
      exact ⟨e.trans (SimpleGraph.doubleStarCommIso 1 b)⟩
    · subst h1; rw [show n - 3 = a by omega]; exact ⟨e⟩
  · have hthm : thm36Bound n (n - 2) = ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - 1) ^ 2 + 1) := by
      rw [thm36Bound_def,
        show ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 by rw [Nat.cast_sub (by omega)]; norm_num,
        show (n : ℝ) - ((n : ℝ) - 2) - 2 = 0 by ring,
        show (n : ℝ) - ((n : ℝ) - 2) - 1 = 1 by ring, one_pow]; ring
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hs1 := Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith : ((n : ℝ) - 2) ^ 2 + 1 < ((n : ℝ) - 1) ^ 2 + 1)
    have hs2 := Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith : ((n : ℝ) - 2) ^ 2 + 4 < ((n : ℝ) - 1) ^ 2 + 1)
    have hs3 := Real.sqrt_lt_sqrt (by norm_num)
      (by nlinarith : (5 : ℝ) < ((n : ℝ) - 1) ^ 2 + 1)
    have hm1 := mul_lt_mul_of_pos_left hs1 (by linarith : (0 : ℝ) < (n : ℝ) - 3)
    rw [hthm]; linarith

end DoubleStar

/-! ### 3. Structural properties of `cliqueWithPendants` -/

section CliqueWithPendants

private lemma card_cliqueWithPendants (m k : ℕ) (hm : 0 < m) :
    Fintype.card (Fin m ⊕ Σ w : Fin m, Fin (if w = ⟨0, hm⟩ then k else 0)) = m + k := by
  classical
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [show ∑ w : Fin m, (if w = (⟨0, hm⟩ : Fin m) then k else 0) = k by simp]

private lemma connected_cliqueWithPendants (m k : ℕ) (hm : 0 < m) :
    (cliqueWithPendants m k hm).Connected := by
  rw [cliqueWithPendants_def, attachPendantsAt_def, SimpleGraph.connected_attachPendants_iff]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; exact SimpleGraph.connected_top

private lemma somborIndex_cliqueWithPendants_eq_thm36Bound {n k : ℕ} (hk : k < n) :
    (cliqueWithPendants (n - k) k (by omega)).somborIndex = thm36Bound n k := by
  rw [somborIndex_cliqueWithPendants (n - k) k (by omega), thm36Bound_def,
    Nat.cast_sub (by omega), show (n : ℝ) - (k : ℝ) + (k : ℝ) = (n : ℝ) by ring]

private lemma cutEdgeCount_cliqueWithPendants {m k : ℕ} (hm : m = 1 ∨ 3 ≤ m) :
    cutEdgeCount (cliqueWithPendants m k (by omega)) = k := by
  classical
  have hm0 : 0 < m := by omega
  let G := cliqueWithPendants m k hm0
  let eSig := sigmaAtZeroEquiv m k hm0
  rw [cutEdgeCount_eq G]
  let fP : Fin k ↪ Sym2 (Fin m ⊕ Σ w : Fin m, Fin (if w = ⟨0, hm0⟩ then k else 0)) :=
    ⟨fun i ↦ s(Sum.inl ⟨0, hm0⟩, Sum.inr (eSig.symm i)), fun i j hij ↦ by
      rw [Sym2.eq_iff] at hij
      exact hij.elim (fun ⟨_, h⟩ ↦ eSig.symm.injective (Sum.inr.inj h))
        (fun ⟨h, _⟩ ↦ (Sum.inl_ne_inr h).elim)⟩
  have hmem_p : ∀ (u : Fin m) (p : Σ w : Fin m, Fin (if w = ⟨0, hm0⟩ then k else 0)),
      (G.Adj (Sum.inl u) (Sum.inr p) ∧ G.IsBridge s(Sum.inl u, Sum.inr p)) ↔
      ∃ i : Fin k, fP i = s(Sum.inl u, Sum.inr p) := fun u p ↦ by
    have hp1 : p.1 = ⟨0, hm0⟩ := sigmaAtZero_fst_eq p
    refine ⟨fun ⟨hadj, _⟩ ↦ ⟨eSig p, by
      change s(Sum.inl ⟨0, hm0⟩, Sum.inr (eSig.symm (eSig p))) = s(Sum.inl u, Sum.inr p)
      rw [eSig.symm_apply_apply, hadj.trans hp1]⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    change s(Sum.inl ⟨0, hm0⟩, Sum.inr (eSig.symm i)) = s(Sum.inl u, Sum.inr p) at hi
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hadj : G.Adj (Sum.inl u) (Sum.inr p) := (Sum.inl.inj h1).symm.trans hp1.symm
      exact ⟨hadj, isBridge_of_isPendant hadj
        (SimpleGraph.isPendant_attachPendants_inr (⊤ : SimpleGraph (Fin m)) _ p)⟩
    · exact (Sum.inl_ne_inr h1).elim
  have hfilt : G.edgeFinset.filter G.IsBridge = Finset.univ.map fP := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Finset.mem_map, Finset.mem_univ,
        true_and]
      rcases x with u | p <;> rcases y with w | q
      · refine ⟨fun ⟨hadj, hbr⟩ ↦ False.elim ?_, fun ⟨i, hi⟩ ↦ ?_⟩
        · have huw : u ≠ w := hadj
          rcases hm with rfl | hm3
          · exact huw (Subsingleton.elim u w)
          · obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (s := ({u, w} : Finset (Fin m))) (t := Finset.univ)
              (lt_of_le_of_lt Finset.card_le_two (by simp; omega))
            have ⟨hzu, hzw⟩ : z ≠ u ∧ z ≠ w := by simpa [not_or] using hz
            have hstep : ∀ {a b : Fin m}, a ≠ b → (a ≠ u ∧ a ≠ w ∨ b ≠ u ∧ b ≠ w) →
                (G.deleteEdges {s(Sum.inl u, Sum.inl w)}).Adj (Sum.inl a) (Sum.inl b) :=
              fun {a b} hab hne ↦ by
                rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
                refine ⟨hab, fun heq ↦ ?_⟩; rw [Sym2.eq_iff] at heq
                rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  first | exact h1 (Sum.inl.inj ha) | exact h2 (Sum.inl.inj ha)
                        | exact h1 (Sum.inl.inj hb) | exact h2 (Sum.inl.inj hb)
            exact SimpleGraph.isBridge_iff.mp hbr
              ((hstep hzu.symm (Or.inr ⟨hzu, hzw⟩)).reachable.trans
               (hstep hzw (Or.inl ⟨hzu, hzw⟩)).reachable)
        · change s(Sum.inl _, Sum.inr _) = s(Sum.inl _, Sum.inl _) at hi
          rw [Sym2.eq_iff] at hi; rcases hi with ⟨_, h⟩ | ⟨_, h⟩ <;> exact (Sum.inr_ne_inl h).elim
      · exact hmem_p u q
      · rw [Sym2.eq_swap, G.adj_comm]; exact hmem_p w p
      · refine ⟨fun ⟨hadj, _⟩ ↦ hadj.elim, fun ⟨i, hi⟩ ↦ ?_⟩
        change s(Sum.inl _, Sum.inr _) = s(Sum.inr _, Sum.inr _) at hi
        rw [Sym2.eq_iff] at hi; rcases hi with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (Sum.inl_ne_inr h).elim
  rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end CliqueWithPendants

/-! ### 4. Main regime of Theorem 3.6 (`somborIndex_le_of_pendantVertexCount`) -/

section Theorem36Main

private lemma moveEdge_pendant_shift_lt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hS_card : 3 ≤ (Finset.univ.filter (fun v ↦ ¬ H.IsPendant v)).card)
    (hS_clique : ∀ u, ¬ H.IsPendant u → ∀ v, ¬ H.IsPendant v → u ≠ v → H.Adj u v)
    (hp_adj_S : ∀ p : V, H.IsPendant p → ∀ w : V, H.Adj p w → ¬ H.IsPendant w)
    {u₁ u₂ x : V} (hu₁ : ¬ H.IsPendant u₁) (hu₂ : ¬ H.IsPendant u₂) (hu12 : u₁ ≠ u₂)
    (hdeg_le : H.degree u₂ ≤ H.degree u₁) (hx : H.IsPendant x) (hu2x : H.Adj u₂ x) :
    let H' := moveEdge H u₂ x u₁
    H'.Connected ∧ pendantVertexCount H' = pendantVertexCount H ∧
      H.somborIndex < H'.somborIndex := by
  intro H'
  let S : Finset V := Finset.univ.filter (fun v ↦ ¬ H.IsPendant v)
  change 3 ≤ S.card at hS_card
  have hx_ne1 : x ≠ u₁ := fun h ↦ hu₁ (h ▸ hx)
  have hx_ne2 : x ≠ u₂ := fun h ↦ hu₂ (h ▸ hx)
  have hxu1_nadj : ¬ H.Adj x u₁ := fun h ↦ hu12 (unique_neighbor_of_isPendant hx h hu2x.symm)
  have hu12_adj : H.Adj u₁ u₂ := hS_clique u₁ hu₁ u₂ hu₂ hu12
  have hnb_u1 : H'.neighborFinset u₁ = insert x (H.neighborFinset u₁) := by
    ext w; rw [mem_neighborFinset, Finset.mem_insert, mem_neighborFinset, moveEdge_adj]
    refine ⟨fun h ↦ h.elim (fun ⟨hw, _⟩ ↦ Or.inr hw) (fun ⟨heq, _⟩ ↦ ?_), fun h ↦ h.elim
      (fun hw ↦ by subst hw; exact Or.inr ⟨Sym2.eq_swap, hx_ne1.symm⟩)
      (fun hw ↦ Or.inl ⟨hw, fun heq ↦ ?_⟩)⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, rfl⟩ | ⟨_, rfl⟩ <;> [exact (hx_ne1 h1.symm).elim; exact Or.inl rfl]
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hu12 h1; exact hx_ne1 h1.symm]
  have hnb_u2 : H'.neighborFinset u₂ = (H.neighborFinset u₂).erase x := by
    ext w; rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset, moveEdge_adj]
    refine ⟨fun h ↦ h.elim (fun ⟨hw, hne⟩ ↦ ⟨fun hwx ↦ hne (by simp [hwx]), hw⟩)
      (fun ⟨heq, _⟩ ↦ ?_), fun ⟨hwx, hw⟩ ↦ Or.inl ⟨hw, fun heq ↦ ?_⟩⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact (hx_ne2 h1.symm).elim; exact (hu12 h1.symm).elim]
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩ <;> [exact hwx rfl; exact hx_ne2 h1.symm]
  have hnb_x : H'.neighborFinset x = {u₁} := by
    ext w; rw [mem_neighborFinset, Finset.mem_singleton, moveEdge_adj]
    refine ⟨fun h ↦ h.elim (fun ⟨hw, hne⟩ ↦ (hne (by
        simp [unique_neighbor_of_isPendant hx hw hu2x.symm, Sym2.eq_swap])).elim)
      (fun ⟨heq, _⟩ ↦ ?_), fun hw ↦ by subst hw; exact Or.inr ⟨rfl, hx_ne1⟩⟩
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩ <;> [rfl; exact (hx_ne1 h1).elim]
  have hnb_other : ∀ w : V, w ≠ u₁ → w ≠ u₂ → w ≠ x →
      H'.neighborFinset w = H.neighborFinset w := fun w hw1 hw2 hwx ↦ by
    ext t; rw [mem_neighborFinset, mem_neighborFinset, moveEdge_adj]
    refine ⟨fun h ↦ h.elim (fun ⟨ht, _⟩ ↦ ht) (fun ⟨heq, _⟩ ↦ ?_),
      fun ht ↦ Or.inl ⟨ht, fun heq ↦ ?_⟩⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact (hwx rfl).elim; exact (hw1 rfl).elim]
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hw2 rfl; exact hwx rfl]
  have hd_u1 : H'.degree u₁ = H.degree u₁ + 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_u1,
      Finset.card_insert_of_notMem (by rw [mem_neighborFinset]; exact fun h ↦ hxu1_nadj h.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hd_u2 : H'.degree u₂ = H.degree u₂ - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_u2,
      Finset.card_erase_of_mem ((H.mem_neighborFinset u₂ x).mpr hu2x),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hd_x : H'.degree x = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_x, Finset.card_singleton]
  have hd_other : ∀ w : V, w ≠ u₁ → w ≠ u₂ → H'.degree w = H.degree w := fun w hw1 hw2 ↦ by
    by_cases hwx : w = x
    · subst w; rw [hd_x, hx]
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_other w hw1 hw2 hwx,
        SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_split : ∀ u : V, ¬ H.IsPendant u →
      H.degree u = (S.card - 1) + ((H.neighborFinset u).filter H.IsPendant).card := fun u hu ↦ by
    have hadd := Finset.card_filter_add_card_filter_not (s := H.neighborFinset u) (p := H.IsPendant)
    have hnp : (H.neighborFinset u).filter (fun w ↦ ¬ H.IsPendant w) = S.erase u := by
      ext w; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_erase, S,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨huw, hwnp⟩ ↦ ⟨huw.ne.symm, hwnp⟩,
        fun ⟨hwu, hwnp⟩ ↦ ⟨hS_clique u hu w hwnp hwu.symm, hwnp⟩⟩
    rw [hnp, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩),
      SimpleGraph.card_neighborFinset_eq_degree] at hadd
    change ((H.neighborFinset u).filter H.IsPendant).card + (S.card - 1) = H.degree u at hadd
    omega
  let P₁ : Finset V := (H.neighborFinset u₁).filter H.IsPendant
  let P₂ : Finset V := (H.neighborFinset u₂).filter H.IsPendant
  have hxP2 : x ∈ P₂ := Finset.mem_filter.mpr ⟨(H.mem_neighborFinset u₂ x).mpr hu2x, hx⟩
  have hx_nP1 : x ∉ P₁ := fun h ↦
    hxu1_nadj ((H.mem_neighborFinset u₁ x).mp (Finset.mem_filter.mp h).1).symm
  have hP2_pos : 1 ≤ P₂.card := Finset.card_pos.mpr ⟨x, hxP2⟩
  have hd1_eq : H.degree u₁ = (S.card - 1) + P₁.card := hdeg_split u₁ hu₁
  have hd2_eq : H.degree u₂ = (S.card - 1) + P₂.card := hdeg_split u₂ hu₂
  have hconn' : H'.Connected := by
    have : Nonempty V := ⟨u₁⟩
    have hS_reach : ∀ w : V, ¬ H.IsPendant w → H'.Reachable w u₁ := fun w hw ↦ by
      by_cases hw1 : w = u₁
      · exact hw1 ▸ SimpleGraph.Reachable.refl _
      · refine (show H'.Adj w u₁ from (moveEdge_adj ..).mpr (Or.inl
          ⟨hS_clique w hw u₁ hu₁ hw1, fun heq ↦ ?_⟩)).reachable
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hx_ne1 h.symm; exact hw (h ▸ hx)]
    have hall : ∀ v : V, H'.Reachable v u₁ := fun v ↦ by
      by_cases hvp : H.IsPendant v
      · by_cases hvx : v = x
        · exact (show H'.Adj v u₁ from hvx ▸ (moveEdge_adj ..).mpr (Or.inr ⟨rfl, hx_ne1⟩)).reachable
        · obtain ⟨w, hvw⟩ := exists_adj_of_isPendant hvp
          have hwnp := hp_adj_S v hvp w hvw
          refine (show H'.Adj v w from (moveEdge_adj ..).mpr (Or.inl ⟨hvw, fun heq ↦ ?_⟩)).reachable
            |>.trans (hS_reach w hwnp)
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hwnp (h ▸ hx); exact hvx h]
      · exact hS_reach v hvp
    exact SimpleGraph.Connected.mk fun a b ↦ (hall a).trans (hall b).symm
  have hpend_eq : pendantVertexCount H' = pendantVertexCount H := by
    rw [pendantVertexCount_eq H', pendantVertexCount_eq H]; congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isPendant_iff]
    by_cases hw1 : w = u₁
    · subst w; rw [hd_u1]; omega
    · by_cases hw2 : w = u₂
      · subst w; rw [hd_u2]; omega
      · rw [hd_other w hw1 hw2]
  have hso_lt : H.somborIndex < H'.somborIndex := by
    have hu12' : H'.Adj u₁ u₂ := (moveEdge_adj ..).mpr (Or.inl ⟨hu12_adj, fun heq ↦ by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hu12 h; exact hx_ne1 h.symm]⟩)
    rw [somborIndex_split_pair H hu12_adj, somborIndex_split_pair H' hu12']
    have hrem_set : H'.edgeFinset.filter (fun e ↦ u₁ ∉ e ∧ u₂ ∉ e) =
        H.edgeFinset.filter (fun e ↦ u₁ ∉ e ∧ u₂ ∉ e) := by
      ext e; induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
        dsimp only [H']; rw [moveEdge_adj]
        exact ⟨fun ⟨h, ha, hb⟩ ↦ h.elim (fun ⟨hab, _⟩ ↦ ⟨hab, ha, hb⟩)
            (fun ⟨heq, _⟩ ↦ (ha (heq ▸ by simp)).elim),
          fun ⟨hab, ha, hb⟩ ↦ ⟨Or.inl ⟨hab, fun heq ↦ hb (heq ▸ by simp)⟩, ha, hb⟩⟩
    have hrem_eq : ∑ e ∈ H'.edgeFinset.filter (fun e ↦ u₁ ∉ e ∧ u₂ ∉ e),
          Sym2.lift ⟨fun a b ↦ somborTerm (H'.degree a) (H'.degree b),
            fun _ _ ↦ somborTerm_comm _ _⟩ e =
        ∑ e ∈ H.edgeFinset.filter (fun e ↦ u₁ ∉ e ∧ u₂ ∉ e),
          Sym2.lift ⟨fun a b ↦ somborTerm (H.degree a) (H.degree b),
            fun _ _ ↦ somborTerm_comm _ _⟩ e := by
      rw [hrem_set]; refine Finset.sum_congr rfl fun e he ↦ ?_
      rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
      induction e using Sym2.ind with
      | _ a b => simp only [Sym2.lift_mk,
          hd_other a (fun h ↦ h1 (by simp [h])) (fun h ↦ h2 (by simp [h])),
          hd_other b (fun h ↦ h1 (by simp [h])) (fun h ↦ h2 (by simp [h]))]
    let S' : Finset V := (S.erase u₁).erase u₂
    have hx_nS' : x ∉ S' := fun h ↦
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).2 hx
    have hdisj_S'P : ∀ Q : Finset V, (∀ w ∈ Q, H.IsPendant w) → Disjoint S' Q := fun Q hQ ↦
      Finset.disjoint_left.mpr fun w hwS' hwQ ↦
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwS'))).2 (hQ w hwQ)
    have hsplit_nb : ∀ {a b : V}, ¬ H.IsPendant a → ¬ H.IsPendant b →
        (H.neighborFinset a).erase b =
          ((S.erase a).erase b) ∪ (H.neighborFinset a).filter H.IsPendant := fun {a b} ha hb ↦ by
      ext w; simp only [Finset.mem_erase, mem_neighborFinset, Finset.mem_union, S,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hwb, hwa⟩ ↦ if hwp : H.IsPendant w then Or.inr ⟨hwa, hwp⟩
          else Or.inl ⟨hwb, hwa.ne.symm, hwp⟩,
        fun h ↦ h.elim (fun ⟨hwb, hwa, hwnp⟩ ↦ ⟨hwb, hS_clique a ha w hwnp hwa.symm⟩)
          (fun ⟨hwa, hwp⟩ ↦ ⟨fun h ↦ hb (h ▸ hwp), hwa⟩)⟩
    have hsplit_u1 : (H.neighborFinset u₁).erase u₂ = S' ∪ P₁ := hsplit_nb hu₁ hu₂
    have hsplit_u2 : (H.neighborFinset u₂).erase u₁ = S' ∪ P₂ := by
      rw [hsplit_nb hu₂ hu₁, Finset.erase_right_comm]
    have hsplit_u1' : (H'.neighborFinset u₁).erase u₂ = S' ∪ insert x P₁ := by
      rw [hnb_u1, Finset.erase_insert_of_ne hx_ne2, hsplit_u1, Finset.union_insert]
    have hsplit_u2' : (H'.neighborFinset u₂).erase u₁ = S' ∪ P₂.erase x := by
      rw [hnb_u2, Finset.erase_right_comm, hsplit_u2, Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem hx_nS']
    have hsum_Q : ∀ (Q : Finset V) (d : ℕ) (f : V → ℕ),
        (∀ w ∈ Q, f w = 1) → ∑ w ∈ Q, somborTerm d (f w) = (Q.card : ℝ) * somborTerm d 1 :=
      fun Q d f hf ↦ by
        rw [Finset.sum_congr rfl fun w hw ↦ by rw [hf w hw], Finset.sum_const, nsmul_eq_mul]
    have hdeg_H'_pend : ∀ w : V, H.IsPendant w → H'.degree w = 1 := fun w hwp ↦ by
      rw [hd_other w (fun h ↦ hu₁ (h ▸ hwp)) (fun h ↦ hu₂ (h ▸ hwp)), hwp]
    have hsum_P1 :=
      hsum_Q P₁ (H.degree u₁) (fun w ↦ H.degree w) fun _ hw ↦ (Finset.mem_filter.mp hw).2
    have hsum_P2 :=
      hsum_Q P₂ (H.degree u₂) (fun w ↦ H.degree w) fun _ hw ↦ (Finset.mem_filter.mp hw).2
    have hsum_P1' : ∑ w ∈ insert x P₁, somborTerm (H'.degree u₁) (H'.degree w) =
        ((P₁.card + 1 : ℕ) : ℝ) * somborTerm (H.degree u₁ + 1) 1 := by
      rw [hd_u1, hsum_Q _ _ (fun w ↦ H'.degree w) fun w hw ↦ (Finset.mem_insert.mp hw).elim
        (fun h ↦ h ▸ hd_x) fun hwP1 ↦ hdeg_H'_pend w (Finset.mem_filter.mp hwP1).2,
        Finset.card_insert_of_notMem hx_nP1]
    have hsum_P2' : ∑ w ∈ P₂.erase x, somborTerm (H'.degree u₂) (H'.degree w) =
        ((P₂.card - 1 : ℕ) : ℝ) * somborTerm (H.degree u₂ - 1) 1 := by
      rw [hd_u2, hsum_Q _ _ (fun w ↦ H'.degree w) fun w hw ↦
        hdeg_H'_pend w (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2,
        Finset.card_erase_of_mem hxP2]
    have hpend_ineq : (P₁.card : ℝ) * somborTerm (H.degree u₁) 1 +
          (P₂.card : ℝ) * somborTerm (H.degree u₂) 1 ≤
        ((P₁.card + 1 : ℕ) : ℝ) * somborTerm (H.degree u₁ + 1) 1 +
          ((P₂.card - 1 : ℕ) : ℝ) * somborTerm (H.degree u₂ - 1) 1 := by
      have hshift := sombor_pendant_shift_ineq (x := (P₁.card : ℝ))
        (y := ((P₂.card - 1 : ℕ) : ℝ)) (a := (S.card : ℝ))
        (by exact_mod_cast (show P₂.card - 1 ≤ P₁.card by omega))
        (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ S.card by omega))
      have h1 : (H.degree u₁ : ℝ) = (P₁.card : ℝ) + (S.card : ℝ) - 1 := by
        rw [hd1_eq, Nat.cast_add, Nat.cast_sub (by omega)]; norm_num; ring
      have h2 : (H.degree u₂ : ℝ) = ((P₂.card - 1 : ℕ) : ℝ) + (S.card : ℝ) := by
        rw [hd2_eq, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub hP2_pos]; norm_num; ring
      have h3 : ((H.degree u₁ + 1 : ℕ) : ℝ) = (P₁.card : ℝ) + (S.card : ℝ) := by push_cast; linarith
      have h4 : ((H.degree u₂ - 1 : ℕ) : ℝ) = ((P₂.card - 1 : ℕ) : ℝ) + (S.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num; linarith
      have h5 : (P₂.card : ℝ) = ((P₂.card - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hP2_pos]; norm_num
      simp only [somborTerm_def, Nat.cast_add, Nat.cast_one, one_pow, h1, h2, h3, h4, h5]
      exact hshift
    have hmid_lt : somborTerm (H.degree u₁) (H.degree u₂) <
        somborTerm (H'.degree u₁) (H'.degree u₂) := by
      rw [hd_u1, hd_u2, somborTerm_def, somborTerm_def]; apply Real.sqrt_lt_sqrt (by positivity)
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one]
      have : (H.degree u₂ : ℝ) ≤ (H.degree u₁ : ℝ) := Nat.cast_le.mpr hdeg_le; nlinarith
    have hS'_le : ∑ w ∈ S', somborTerm (H.degree u₁) (H.degree w) +
          ∑ w ∈ S', somborTerm (H.degree u₂) (H.degree w) ≤
        ∑ w ∈ S', somborTerm (H'.degree u₁) (H'.degree w) +
          ∑ w ∈ S', somborTerm (H'.degree u₂) (H'.degree w) := by
      simp only [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun w hw ↦ ?_
      rw [hd_u1, hd_u2, hd_other w (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
        (Finset.mem_erase.mp hw).1]
      exact le_of_lt (somborTerm_convex_shift_lt (by omega) hdeg_le (by
        have := hdeg_split w
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))).2; omega))
    rw [hsplit_u1, hsplit_u2, hsplit_u1', hsplit_u2',
      Finset.sum_union (hdisj_S'P P₁ fun _ hw ↦ (Finset.mem_filter.mp hw).2),
      Finset.sum_union (hdisj_S'P P₂ fun _ hw ↦ (Finset.mem_filter.mp hw).2),
      Finset.sum_union (hdisj_S'P (insert x P₁) fun w hw ↦
        (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hx) (fun h ↦ (Finset.mem_filter.mp h).2)),
      Finset.sum_union (hdisj_S'P (P₂.erase x) fun _ hw ↦
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2),
      hsum_P1, hsum_P2, hsum_P1', hsum_P2', hrem_eq]
    linarith
  exact ⟨hconn', hpend_eq, hso_lt⟩

private lemma iso_cliqueWithPendants_of_max_pendantVertexCount {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ}
    (hn : 3 ≤ Fintype.card V) (hk : k ≤ Fintype.card V - 3)
    (hmax : IsMaxSomborIn (fun G ↦ G.Connected ∧ pendantVertexCount G = k) H) :
    Nonempty (H ≃g cliqueWithPendants (Fintype.card V - k) k (by omega)) := by
  classical
  rw [isMaxSomborIn_def] at hmax
  have ⟨hconn, hpk⟩ := hmax.1
  let S : Finset V := Finset.univ.filter (fun v ↦ ¬ H.IsPendant v)
  have hS_card : S.card = Fintype.card V - k := by
    have := nonPendant_card H; change pendantVertexCount H + S.card = Fintype.card V at this; omega
  have hS_ge3 : 3 ≤ (Finset.univ.filter (fun v ↦ ¬ H.IsPendant v)).card := by
    change 3 ≤ S.card; omega
  have hp_adj_S : ∀ p : V, H.IsPendant p → ∀ w : V, H.Adj p w → ¬ H.IsPendant w :=
    fun p hp w hpw ↦ adj_not_isPendant_of_isPendant hconn hn hp hpw
  have hS_clique : ∀ u, ¬ H.IsPendant u → ∀ v, ¬ H.IsPendant v → u ≠ v → H.Adj u v := by
    intro u hu v hv huv
    by_contra hnadj
    let H' : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hdeg_ge2 : ∀ w, ¬ H.IsPendant w → 2 ≤ H.degree w := fun w hw ↦ by
      obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card (by omega) w
      obtain ⟨p⟩ := hconn w z
      cases p with
      | nil => exact (hz rfl).elim
      | @cons _ t _ hwt _ =>
        have : 1 ≤ H.degree w := Finset.card_pos.mpr ⟨t, (H.mem_neighborFinset w t).mpr hwt⟩
        have : H.degree w ≠ 1 := hw; omega
    have hnb_add : ∀ {a b : V}, a ≠ b → s(a, b) = s(u, v) → ¬ H.Adj a b →
        H'.degree a = H.degree a + 1 := fun {a b} hab hse hn ↦ by
      have hnb : H'.neighborFinset a = insert b (H.neighborFinset a) := by
        ext t; rw [mem_neighborFinset, Finset.mem_insert, mem_neighborFinset]
        simp only [H', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
          ← hse]
        refine ⟨fun h ↦ h.elim Or.inr fun ⟨heq, _⟩ ↦ ?_,
          fun h ↦ h.elim (fun ht ↦ by subst ht; exact Or.inr ⟨rfl, hab⟩) Or.inl⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩ <;> [exact Or.inl rfl; exact (hab h1).elim]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        Finset.card_insert_of_notMem (by rw [mem_neighborFinset]; exact hn),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hH'_pend : pendantVertexCount H' = k := by
      rw [← hpk, pendantVertexCount_eq H', pendantVertexCount_eq H]; congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isPendant_iff]
      by_cases hwu : w = u
      · subst w; rw [hnb_add huv rfl hnadj]; have := hdeg_ge2 u hu; omega
      · by_cases hwv : w = v
        · subst w; rw [hnb_add huv.symm Sym2.eq_swap (fun h ↦ hnadj h.symm)]
          have := hdeg_ge2 v hv; omega
        · have hnb : H'.neighborFinset w = H.neighborFinset w := by
            ext t; rw [mem_neighborFinset, mem_neighborFinset]
            simp only [H', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
              Sym2.eq_iff, hwu, hwv, false_and, or_false]
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
            SimpleGraph.card_neighborFinset_eq_degree]
    linarith [somborIndex_lt_addEdge H huv hnadj, hmax.2 H' ⟨hconn.mono le_sup_left, hH'_pend⟩]
  have hsingle : ∀ u₁, ¬ H.IsPendant u₁ → ∀ u₂, ¬ H.IsPendant u₂ → u₁ ≠ u₂ →
      ¬ ((∃ x, H.IsPendant x ∧ H.Adj u₁ x) ∧ (∃ y, H.IsPendant y ∧ H.Adj u₂ y)) := by
    rintro u₁ hu₁ u₂ hu₂ hu12 ⟨⟨x₁, hx₁, hu1x⟩, ⟨x₂, hx₂, hu2x⟩⟩
    by_cases hle : H.degree u₂ ≤ H.degree u₁
    · obtain ⟨hc', hp', hlt⟩ :=
        moveEdge_pendant_shift_lt H hS_ge3 hS_clique hp_adj_S hu₁ hu₂ hu12 hle hx₂ hu2x
      linarith [hmax.2 (moveEdge H u₂ x₂ u₁) ⟨hc', hp'.trans hpk⟩]
    · obtain ⟨hc', hp', hlt⟩ :=
        moveEdge_pendant_shift_lt H hS_ge3 hS_clique hp_adj_S hu₂ hu₁ hu12.symm (by omega) hx₁ hu1x
      linarith [hmax.2 (moveEdge H u₁ x₁ u₂) ⟨hc', hp'.trans hpk⟩]
  obtain ⟨v₀, hv₀, hall_v0⟩ : ∃ v₀ ∈ S, ∀ p ∉ S, ∀ w : V, H.Adj p w ↔ w = v₀ := by
    by_cases hex : ∃ p, p ∉ S
    · obtain ⟨p₀, hp₀_nS⟩ := hex
      have hp₀ : H.IsPendant p₀ := by
        by_contra hnp; exact hp₀_nS (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hnp⟩)
      obtain ⟨v₀, hp0v0⟩ := exists_adj_of_isPendant hp₀
      have hv₀_np := hp_adj_S p₀ hp₀ v₀ hp0v0
      refine ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_np⟩, fun p hp_nS w ↦ ?_⟩
      have hp : H.IsPendant p := by
        by_contra hnp; exact hp_nS (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnp⟩)
      obtain ⟨u, hpu⟩ := exists_adj_of_isPendant hp
      have huv0 : u = v₀ := by
        by_contra hne
        exact hsingle u (hp_adj_S p hp u hpu) v₀ hv₀_np hne
          ⟨⟨p, hp, hpu.symm⟩, ⟨p₀, hp₀, hp0v0.symm⟩⟩
      subst huv0; exact ⟨fun hpw ↦ unique_neighbor_of_isPendant hp hpw hpu, fun hw ↦ hw ▸ hpu⟩
    · push Not at hex
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨v₀, hv₀, fun p hp ↦ (hp (hex p)).elim⟩
  exact exists_iso_cliqueWithPendants_of_star_clique H S (Fintype.card V - k) k hS_card (by omega)
    (by omega) hv₀ (fun u hu v hv ↦ ⟨SimpleGraph.Adj.ne,
      hS_clique u (Finset.mem_filter.mp hu).2 v (Finset.mem_filter.mp hv).2⟩) hall_v0

/-- **Theorem 3.6 (`theorem57`, `main.tex:360-364`)** in its valid regime:
Let `G` be a connected graph of order `n` with `k` pendent vertices, where either
`n = 1 ∧ k = 0`, or `n ≥ 3` and `k ≤ n - 3 ∨ k = n - 1`. Then `SO(G) ≤ thm36Bound n k`, with
equality if and only if `G` is isomorphic to `cliqueWithPendants (n - k) k`. -/
theorem somborIndex_le_of_pendantVertexCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : (Fintype.card V = 1 ∧ pendantVertexCount G = 0) ∨
      (3 ≤ Fintype.card V ∧
        (pendantVertexCount G ≤ Fintype.card V - 3 ∨
         pendantVertexCount G = Fintype.card V - 1))) :
    G.somborIndex ≤ thm36Bound (Fintype.card V) (pendantVertexCount G) ∧
    (G.somborIndex = thm36Bound (Fintype.card V) (pendantVertexCount G) ↔
      Nonempty (G ≃g cliqueWithPendants (Fintype.card V - pendantVertexCount G)
        (pendantVertexCount G) (by omega))) := by
  classical
  set n : ℕ := Fintype.card V
  set k : ℕ := pendantVertexCount G
  rcases hreg with ⟨hn1, hk0⟩ | ⟨hn3, hk3 | hkn1⟩
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨e⟩ := exists_iso_cliqueWithPendants_of_star_clique G Finset.univ (n - k) k
      (show (Finset.univ : Finset V).card = n - k by change n = n - k; omega) (by omega)
      (by omega) (Finset.mem_univ v₀)
      (fun u _ v _ ↦ ⟨SimpleGraph.Adj.ne, fun hne ↦ (hne (Subsingleton.elim u v)).elim⟩)
      (fun p hp ↦ (hp (Finset.mem_univ p)).elim)
    have hEq : G.somborIndex = thm36Bound n k := by
      rw [e.somborIndex_eq, somborIndex_cliqueWithPendants_eq_thm36Bound (by omega)]
    exact ⟨le_of_eq hEq, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ hEq⟩⟩
  · have : Finite (SimpleGraph V) :=
      Finite.of_injective SimpleGraph.Adj fun _ _ h ↦ SimpleGraph.ext h
    let _ : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
    let fam := Finset.univ.filter fun H : SimpleGraph V ↦ H.Connected ∧ pendantVertexCount H = k
    obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image fam (fun H ↦ H.somborIndex)
      ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hconn, rfl⟩⟩
    have hM_isMax : IsMaxSomborIn (fun H ↦ H.Connected ∧ pendantVertexCount H = k) M := by
      rw [isMaxSomborIn_def]
      refine ⟨(Finset.mem_filter.mp hM).2, fun H hdec hH ↦ ?_⟩
      exact (congrArg (fun d ↦ @SimpleGraph.somborIndex V _ H d)
        (Subsingleton.elim hdec _)).trans_le
        (hMmax H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩))
    obtain ⟨eM⟩ := iso_cliqueWithPendants_of_max_pendantVertexCount M hn3 hk3 hM_isMax
    have hM_val : M.somborIndex = thm36Bound n k := by
      rw [eM.somborIndex_eq, somborIndex_cliqueWithPendants_eq_thm36Bound (by omega)]
    have hM_ge := (isMaxSomborIn_def ..).mp hM_isMax
    refine ⟨by rw [← hM_val]; exact hM_ge.2 G ⟨hconn, rfl⟩, ⟨fun hEq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
    · exact iso_cliqueWithPendants_of_max_pendantVertexCount G hn3 hk3 ((isMaxSomborIn_def ..).mpr
        ⟨⟨hconn, rfl⟩, fun H _ hH ↦ by rw [hEq, ← hM_val]; exact hM_ge.2 H hH⟩)
    · rw [e.somborIndex_eq, somborIndex_cliqueWithPendants_eq_thm36Bound (by omega)]
  · let S : Finset V := Finset.univ.filter (fun v ↦ ¬ G.IsPendant v)
    have hS_card : S.card = 1 := by have := nonPendant_card G; change k + S.card = n at this; omega
    obtain ⟨v₀, hS_eq⟩ := Finset.card_eq_one.mp hS_card
    have hpend : ∀ p ∉ S, ∀ w : V, G.Adj p w ↔ w = v₀ := fun p hp_nS w ↦ by
      have hp : G.IsPendant p := by
        by_contra hnp; exact hp_nS (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnp⟩)
      obtain ⟨u, hpu⟩ := exists_adj_of_isPendant hp
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        adj_not_isPendant_of_isPendant hconn hn3 hp hpu⟩
      have huv0 : u = v₀ := by rw [hS_eq, Finset.mem_singleton] at huS; exact huS
      subst huv0; exact ⟨fun hpw ↦ unique_neighbor_of_isPendant hp hpw hpu, fun hw ↦ hw ▸ hpu⟩
    obtain ⟨e⟩ := exists_iso_cliqueWithPendants_of_star_clique G S (n - k) k (by omega)
      (by omega) (by omega) (by rw [hS_eq]; simp)
      (fun u hu v hv ↦ by rw [hS_eq, Finset.mem_singleton] at hu hv; subst hu; subst hv; simp) hpend
    have hEq : G.somborIndex = thm36Bound n k := by
      rw [e.somborIndex_eq, somborIndex_cliqueWithPendants_eq_thm36Bound (by omega)]
    exact ⟨le_of_eq hEq, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ hEq⟩⟩

end Theorem36Main

/-! ### 5. Boundary-case Counterexamples to literal Theorem 3.6 -/

section Counterexamples

/-- **Counterexample 1 to literal Theorem 3.6 (`main.tex:360-364`)**:
For `G = K_2`, `G` is connected on `n = 2` vertices with `k = 2` pendent vertices, yet
`thm36Bound 2 2 = 0 < √2 = SO(K_2)`. -/
theorem thm36_counterexample_K2 :
    let G : SimpleGraph (Fin 2) := ⊤
    G.Connected ∧ Fintype.card (Fin 2) = 2 ∧ pendantVertexCount G = 2 ∧
    thm36Bound 2 2 < G.somborIndex := by
  intro G
  have hpend : pendantVertexCount G = 2 := by
    rw [pendantVertexCount_eq, show Finset.univ.filter G.IsPendant = Finset.univ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        SimpleGraph.isPendant_iff]; fin_cases i <;> decide,
      Finset.card_univ, Fintype.card_fin]
  have hlt : thm36Bound 2 2 < G.somborIndex := by
    rw [SimpleGraph.somborIndex_top, show thm36Bound 2 2 = 0 by
      rw [thm36Bound_def]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; norm_num; linarith]
    norm_num
  exact ⟨SimpleGraph.connected_top, Fintype.card_fin 2, hpend, hlt⟩

/-- **Counterexample 2 to literal Theorem 3.6 (`main.tex:360-364`)**:
At `n = 4, k = 2`, the graph `cliqueWithPendants 2 2` actually has `3 ≠ 2` pendent vertices,
whereas `SimpleGraph.doubleStar 1 1` (isomorphic to $P_4$) is connected on `4` vertices with `2`
pendent vertices, maximizes `SO` in that class, and still satisfies `SO(P_4) < thm36Bound 4 2`. -/
theorem thm36_counterexample_n_sub_2 :
    pendantVertexCount (cliqueWithPendants 2 2 (by omega)) ≠ 2 ∧
    (SimpleGraph.doubleStar 1 1).Connected ∧
    Fintype.card (Option (Fin 1) ⊕ Option (Fin 1)) = 4 ∧
    pendantVertexCount (SimpleGraph.doubleStar 1 1) = 2 ∧
    IsMaxSomborIn (fun H ↦ H.Connected ∧ pendantVertexCount H = 2)
      (SimpleGraph.doubleStar 1 1) ∧
    (SimpleGraph.doubleStar 1 1).somborIndex < thm36Bound 4 2 := by
  have hne : pendantVertexCount (cliqueWithPendants 2 2 (by omega)) ≠ 2 := by
    let K := cliqueWithPendants 2 2 (by omega)
    let c : Fin 2 → ℕ := fun w ↦ if w = ⟨0, by omega⟩ then 2 else 0
    have hdeg_inl : ∀ w : Fin 2, K.degree (Sum.inl w) = (⊤ : SimpleGraph (Fin 2)).degree w + c w :=
      fun w ↦ SimpleGraph.degree_attachPendants_inl (⊤ : SimpleGraph (Fin 2)) c w
    have hdeg_inr : ∀ p : Σ w : Fin 2, Fin (c w), K.degree (Sum.inr p) = 1 :=
      fun p ↦ SimpleGraph.degree_attachPendants_inr (⊤ : SimpleGraph (Fin 2)) c p
    have hnp : Finset.univ.filter (fun v ↦ ¬ K.IsPendant v) = {Sum.inl 0} := by
      ext (w | p)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          SimpleGraph.isPendant_iff, hdeg_inl]
        fin_cases w <;> decide
      · simp [SimpleGraph.isPendant_iff, hdeg_inr]
    have hadd := nonPendant_card K
    rw [hnp, Finset.card_singleton, card_cliqueWithPendants 2 2 (by omega)] at hadd
    change pendantVertexCount K ≠ 2; omega
  have hcard4 : Fintype.card (Option (Fin 1) ⊕ Option (Fin 1)) = 4 := by simp
  have hconn : (SimpleGraph.doubleStar 1 1).Connected := (SimpleGraph.isTree_doubleStar 1 1).1
  have hpend2 : pendantVertexCount (SimpleGraph.doubleStar 1 1) = 2 :=
    pendantVertexCount_doubleStar (by omega) (by omega)
  have hthm := somborIndex_le_of_pendantVertexCount_n_sub_2 (SimpleGraph.doubleStar 1 1) hconn
    (by omega) (by omega)
  have hval : (SimpleGraph.doubleStar 1 1).somborIndex =
      ((4 : ℝ) - 3) * Real.sqrt (((4 : ℝ) - 2) ^ 2 + 1) +
      Real.sqrt (((4 : ℝ) - 2) ^ 2 + 4) + Real.sqrt 5 := by
    simpa [hcard4] using hthm.2.1.mpr ⟨SimpleGraph.Iso.refl⟩
  have hmax : IsMaxSomborIn (fun H ↦ H.Connected ∧ pendantVertexCount H = 2)
      (SimpleGraph.doubleStar 1 1) := by
    rw [isMaxSomborIn_def]
    refine ⟨⟨hconn, hpend2⟩, fun H _ hH ↦ ?_⟩
    simpa [hcard4, hval] using
      (somborIndex_le_of_pendantVertexCount_n_sub_2 H hH.1 (by omega) (by omega)).1
  exact ⟨hne, hconn, hcard4, hpend2, hmax, by simpa [hcard4] using hthm.2.2⟩

end Counterexamples

/-! ### 6. Theorem 3.7 (`main.tex:402-403`): Maximum Sombor index for fixed cut edges -/

section Theorem37

/-- **Theorem 3.7 (`main.tex:402-403`)**: If `G` maximizes the Sombor index in the class of
connected graphs of order `n` with `r` cut edges (bridges), then `r < n`, `G` is isomorphic to
`cliqueWithPendants (n - r) r`, and `G.somborIndex = thm36Bound n r`. -/
theorem max_somborIndex_cutEdgeCount_iso {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (hmax : IsMaxSomborIn (fun H ↦ H.Connected ∧ cutEdgeCount H = r) G) :
    ∃ hr : r < Fintype.card V,
      Nonempty (G ≃g cliqueWithPendants (Fintype.card V - r) r (Nat.sub_pos_of_lt hr)) ∧
      G.somborIndex = thm36Bound (Fintype.card V) r := by
  classical
  set n : ℕ := Fintype.card V
  have hmax' := (isMaxSomborIn_def ..).mp hmax
  have ⟨hconn, hcut⟩ := hmax'.1
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr hconn.nonempty
  by_cases hn1 : n = 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hr0 : r = 0 := by
      rw [← hcut, cutEdgeCount_eq G, show G.edgeFinset = ∅ from
        Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
          Sym2.ind (fun a b h ↦ (G.mem_edgeFinset.mp h).ne (Subsingleton.elim a b)) e he]
      simp
    subst hr0; obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨e⟩ := exists_iso_cliqueWithPendants_of_star_clique G Finset.univ (n - 0) 0
      (show (Finset.univ : Finset V).card = n - 0 by change n = n - 0; omega) (by omega)
      (by omega) (Finset.mem_univ v₀)
      (fun u _ v _ ↦ ⟨SimpleGraph.Adj.ne, fun hne ↦ (hne (Subsingleton.elim u v)).elim⟩)
      (fun p hp ↦ (hp (Finset.mem_univ p)).elim)
    exact ⟨by omega, ⟨e⟩, by
      rw [e.somborIndex_eq, somborIndex_cliqueWithPendants_eq_thm36Bound (by omega)]⟩
  · by_cases hn2 : n = 2
    · obtain ⟨u, v, huv_ne, huniv⟩ :=
        Finset.card_eq_two.mp (show (Finset.univ : Finset V).card = 2 from hn2)
      have hmem2 : ∀ w : V, w = u ∨ w = v := fun w ↦ by
        simpa using (huniv ▸ Finset.mem_univ w : w ∈ ({u, v} : Finset V))
      have huv : G.Adj u v := by
        obtain ⟨p⟩ := hconn u v; cases p with
        | nil => exact (huv_ne rfl).elim
        | @cons _ w _ huw _ =>
          rcases hmem2 w with rfl | rfl <;> [exact (huw.ne rfl).elim; exact huw]
      have hbr : G.IsBridge s(u, v) := by
        rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩; cases p with
        | nil => exact huv_ne rfl
        | @cons _ w _ huw _ =>
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at huw
          rcases hmem2 w with rfl | rfl <;> [exact huw.1.ne rfl; exact huw.2 rfl]
      have hr1 : r = 1 := by
        rw [← hcut, cutEdgeCount_eq G, show G.edgeFinset.filter G.IsBridge = {s(u, v)} by
          ext e; simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_singleton]
          refine ⟨fun ⟨he, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨G.mem_edgeSet.mpr huv, hbr⟩⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := G.mem_edgeSet.mp he
            rcases hmem2 a with rfl | rfl <;> rcases hmem2 b with rfl | rfl <;>
              first | exact (hab.ne rfl).elim | rfl | exact Sym2.eq_swap,
          Finset.card_singleton]
      subst hr1
      obtain ⟨e⟩ := exists_iso_cliqueWithPendants_of_star_clique G {u} (n - 1) 1
        (by rw [Finset.card_singleton]; omega) (by omega) (by omega) (Finset.mem_singleton_self u)
        (fun a ha b hb ↦ by rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; simp)
        (fun p hp w ↦ by
          have hpv : p = v := (hmem2 p).resolve_left (by simpa using hp)
          subst p; rcases hmem2 w with rfl | rfl <;> simp [huv.symm, huv_ne.symm])
      exact ⟨by omega, ⟨e⟩, by
        rw [e.somborIndex_eq, somborIndex_cliqueWithPendants_eq_thm36Bound (by omega)]⟩
    · have hn3 : 3 ≤ n := by omega
      have hbr_iff : ∀ e ∈ G.edgeSet, G.IsBridge e ↔ IsPendantEdge G e := fun e he ↦ by
        refine ⟨all_cutEdges_pendant_of_max_somborIndex G r hmax e he, fun hpe ↦ ?_⟩
        rcases (isPendantEdge_def G e).mp hpe with ⟨_, v, hve, hv⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := G.mem_edgeSet.mp he
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · rw [Sym2.eq_swap]; exact isBridge_of_isPendant hab.symm hv
          · exact isBridge_of_isPendant hab hv
      have hpend_eq_r : pendantVertexCount G = r := by
        rw [← hcut, pendantVertexCount_eq G, cutEdgeCount_eq G]
        let f : V → Sym2 V := fun v ↦
          if hv : ∃ w, G.Adj v w then s(v, hv.choose) else s(v, v)
        refine Finset.card_bij (fun v _ ↦ f v) ?_ ?_ ?_
        · intro v hv
          have hvp := (Finset.mem_filter.mp hv).2; have hex := exists_adj_of_isPendant hvp
          rw [show f v = s(v, hex.choose) by simp [f, hex], Finset.mem_filter, mem_edgeFinset]
          exact ⟨hex.choose_spec, (hbr_iff _ hex.choose_spec).mpr
            ((isPendantEdge_def ..).mpr ⟨hex.choose_spec, v, by simp, hvp⟩)⟩
        · intro v₁ hv₁ v₂ hv₂ heq
          have hp1 := (Finset.mem_filter.mp hv₁).2; have hp2 := (Finset.mem_filter.mp hv₂).2
          have hex1 := exists_adj_of_isPendant hp1; have hex2 := exists_adj_of_isPendant hp2
          rw [show f v₁ = s(v₁, hex1.choose) by simp [f, hex1],
            show f v₂ = s(v₂, hex2.choose) by simp [f, hex2], Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h2'⟩
          · exact h
          · exact (adj_not_isPendant_of_isPendant hconn hn3 hp1 (h2' ▸ hex1.choose_spec) hp2).elim
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heE, hbr⟩
          rcases (isPendantEdge_def G e).mp ((hbr_iff e (G.mem_edgeFinset.mp heE)).mp hbr) with
            ⟨_, v, hve, hvp⟩
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvp⟩, ?_⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := G.mem_edgeFinset.mp heE
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · have hex : ∃ w, G.Adj v w := ⟨b, hab⟩
              rw [show f v = s(v, hex.choose) by simp [f, hex],
                unique_neighbor_of_isPendant hvp hex.choose_spec hab]
            · have hex : ∃ w, G.Adj v w := ⟨a, hab.symm⟩
              rw [show f v = s(v, hex.choose) by simp [f, hex],
                unique_neighbor_of_isPendant hvp hex.choose_spec hab.symm, Sym2.eq_swap]
      have hr_lt : r < n := by
        have hle : r ≤ n := by
          rw [← hpend_eq_r, pendantVertexCount_eq G]; exact Finset.card_le_univ _
        by_contra hge; have hrn : r = n := by omega
        have hall : ∀ v : V, G.IsPendant v := by
          have hc : (Finset.univ.filter G.IsPendant).card = (Finset.univ : Finset V).card := by
            rw [← pendantVertexCount_eq G, hpend_eq_r, hrn]; rfl
          have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hc.symm)
          exact fun v ↦ (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_univ v)).2
        obtain ⟨u⟩ := hconn.nonempty; obtain ⟨v, huv⟩ := exists_adj_of_isPendant (hall u)
        exact adj_not_isPendant_of_isPendant hconn hn3 (hall u) huv (hall v)
      have hr_ne : r ≠ n - 2 := fun hr2 ↦ by
        obtain ⟨u, v, huv_ne, hu_np, hv_np, hpend_of_ne⟩ :=
          exists_nonPendant_pair G (by omega) (hpend_eq_r.trans hr2)
        obtain ⟨huv, hbr⟩ := adj_and_isBridge_of_nonPendant_pair hconn huv_ne hpend_of_ne
        rcases (isPendantEdge_def ..).mp ((hbr_iff s(u, v) huv).mp hbr) with ⟨_, w, hw, hwp⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hu_np hwp; exact hv_np hwp]
      subst hpend_eq_r
      have hthm := somborIndex_le_of_pendantVertexCount G hconn (Or.inr ⟨hn3, by omega⟩)
      let K := cliqueWithPendants (n - pendantVertexCount G) (pendantVertexCount G)
        (Nat.sub_pos_of_lt hr_lt)
      have hK_card := card_cliqueWithPendants (n - pendantVertexCount G) (pendantVertexCount G)
        (Nat.sub_pos_of_lt hr_lt)
      rw [show n - pendantVertexCount G + pendantVertexCount G = n by omega] at hK_card
      let eqV := Fintype.equivOfCardEq hK_card.symm
      let H : SimpleGraph V := K.comap eqV
      let isoHK : H ≃g K := { toEquiv := eqV, map_rel_iff' := Iff.rfl }
      have hge : thm36Bound n (pendantVertexCount G) ≤ G.somborIndex := by
        rw [← somborIndex_cliqueWithPendants_eq_thm36Bound hr_lt, ← isoHK.somborIndex_eq]
        exact hmax'.2 H ⟨(iso_connected_iff isoHK).mpr (connected_cliqueWithPendants ..),
          (iso_cutEdgeCount_eq isoHK).trans (cutEdgeCount_cliqueWithPendants (by omega))⟩
      have hEq : G.somborIndex = thm36Bound n (pendantVertexCount G) := le_antisymm hthm.1 hge
      exact ⟨hr_lt, hthm.2.mp hEq, hEq⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 3.7**
(`max_somborIndex_cutEdgeCount_iso`) and **Theorem 3.6** (`3 ≤ n`, `k ≤ n - 3`): the paw graph
`K = cliqueWithPendants 3 1 _` (`n = 4`, `k = r = 1`) is connected, has `1` cut edge and `1`
pendent vertex, maximizes `somborIndex` among connected graphs of order `4` with `1` cut edge,
and attains `thm36Bound 4 1`. -/
theorem max_somborIndex_cutEdgeCount_iso_nonvacuous :
    let V4 := Fin 3 ⊕ Σ w : Fin 3, Fin (if w = ⟨0, by decide⟩ then 1 else 0)
    let K := cliqueWithPendants 3 1 (by decide)
    Fintype.card V4 = 4 ∧
    K.Connected ∧
    cutEdgeCount K = 1 ∧
    pendantVertexCount K = 1 ∧
    IsMaxSomborIn (fun H ↦ H.Connected ∧ cutEdgeCount H = 1) K ∧
    K.somborIndex = thm36Bound 4 1 := by
  intro V4 K
  have hcard4 : Fintype.card V4 = 4 := by simp [V4]
  have hK_conn : K.Connected := connected_cliqueWithPendants 3 1 (by decide)
  have hK_cut : cutEdgeCount K = 1 :=
    cutEdgeCount_cliqueWithPendants (m := 3) (k := 1) (Or.inr le_rfl)
  have hK_so : K.somborIndex = thm36Bound 4 1 := by
    simpa using somborIndex_cliqueWithPendants_eq_thm36Bound (n := 4) (k := 1) (by omega)
  have hK_pend : pendantVertexCount K = 1 := by
    let c : Fin 3 → ℕ := fun w ↦ if w = ⟨0, by decide⟩ then 1 else 0
    have hdeg_inl : ∀ w : Fin 3,
        K.degree (Sum.inl w) = (⊤ : SimpleGraph (Fin 3)).degree w + c w :=
      fun w ↦ SimpleGraph.degree_attachPendants_inl (⊤ : SimpleGraph (Fin 3)) c w
    have hdeg_inr : ∀ p : Σ w : Fin 3, Fin (c w), K.degree (Sum.inr p) = 1 :=
      fun p ↦ SimpleGraph.degree_attachPendants_inr (⊤ : SimpleGraph (Fin 3)) c p
    have hnp : Finset.univ.filter (fun v ↦ ¬ K.IsPendant v) = Finset.univ.image Sum.inl := by
      ext (w | p)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          SimpleGraph.isPendant_iff, hdeg_inl]
        refine ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ ?_⟩
        fin_cases w <;> decide
      · simp [SimpleGraph.isPendant_iff, hdeg_inr]
    have hadd := nonPendant_card K
    rw [hnp, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin, hcard4] at hadd
    change pendantVertexCount K + 3 = 4 at hadd
    omega
  have hK_max : IsMaxSomborIn (fun H ↦ H.Connected ∧ cutEdgeCount H = 1) K := by
    classical
    have : Finite (SimpleGraph V4) :=
      Finite.of_injective SimpleGraph.Adj fun _ _ h ↦ SimpleGraph.ext h
    let _ : Fintype (SimpleGraph V4) := Fintype.ofFinite (SimpleGraph V4)
    let S : Finset (SimpleGraph V4) :=
      Finset.univ.filter fun H ↦ H.Connected ∧ cutEdgeCount H = 1
    have hK_mem : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK_conn, hK_cut⟩
    obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image S (fun H ↦ H.somborIndex) ⟨K, hK_mem⟩
    have hM_isMax : IsMaxSomborIn (fun H ↦ H.Connected ∧ cutEdgeCount H = 1) M := by
      rw [isMaxSomborIn_def]
      refine ⟨(Finset.mem_filter.mp hM_mem).2, fun H dH hH ↦ ?_⟩
      exact (congrArg (fun d ↦ @SimpleGraph.somborIndex V4 _ H d)
        (Subsingleton.elim dH _)).trans_le
        (hM_max H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩))
    obtain ⟨_, _, hM_so⟩ := max_somborIndex_cutEdgeCount_iso M 1 hM_isMax
    rw [isMaxSomborIn_def]
    refine ⟨⟨hK_conn, hK_cut⟩, fun H dH hH ↦ ?_⟩
    have hle : @SimpleGraph.somborIndex V4 _ H dH ≤ M.somborIndex :=
      ((isMaxSomborIn_def ..).mp hM_isMax).2 H hH
    have hK_congr : M.somborIndex = K.somborIndex := by
      rw [hM_so, hcard4, ← hK_so]
    exact hle.trans_eq hK_congr
  exact ⟨hcard4, hK_conn, hK_cut, hK_pend, hK_max, hK_so⟩

end Theorem37

end Papers.arxiv_2305_04554

end
