module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farrokhi Derakhshandeh Ghouchan,
   Ali Akbar Yazdan Pour, "Gr\"obner basis and Krull dimension of Lov\'asz-Saks-Sherijver ideal
   associated to a tree", arXiv:2305.18587, https://arxiv.org/abs/2305.18587. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18587.PendantDecomp
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Peeling Decomposition Examples for Paths, Stars, and Figure 1 Trees

Computes the repaired iterative pendant-path decomposition (`pendantDecompPaths`,
`pendantDecompVerts`, `pendantAttachAt`) and `Finset.univ.sup (dFunc T)` for Section 3:
paths `P_n` (`1 ≤ n`), stars `S_n` (`3 ≤ n`), and the parametric Figure 1 tree (`30 + m₁ + m₂`
vertices). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_18587

/-! ### 1. Generic Peeling and Tail-Chain Helpers -/

private lemma induce_degree_eq_card_filter {V : Type*} {T : SimpleGraph V} [DecidableRel T.Adj]
    {H : Finset V} {v : V} (hv : v ∈ H) :
    (T.induce (H : Set V)).degree ⟨v, hv⟩ = (H.filter (T.Adj v)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ Finset.mem_filter.mpr ⟨w.2,
    SimpleGraph.induce_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).1⟩,
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2, rfl⟩)
private lemma induce_univ_degree_eq_degree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (v : V) :
    (T.induce ((Finset.univ : Finset V) : Set V)).degree ⟨v, Finset.mem_univ v⟩ = T.degree v := by
  rw [induce_degree_eq_card_filter (Finset.mem_univ v), ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
private lemma induce_univ_connected_of_connected {V : Type*} [Fintype V] {T : SimpleGraph V}
    (h : T.Connected) : (T.induce ((Finset.univ : Finset V) : Set V)).Connected :=
  let _ : Nonempty ((Finset.univ : Finset V) : Set V) := ⟨⟨h.nonempty.some, Finset.mem_univ _⟩⟩
  let e : T →g T.induce ((Finset.univ : Finset V) : Set V) := ⟨fun v ↦ ⟨v, Finset.mem_univ v⟩, id⟩
  ⟨fun a b ↦ (h a.1 b.1).elim fun w ↦ ⟨w.map e⟩⟩
private lemma connected_singleton_induce {V : Type*} (T : SimpleGraph V) (v : V) :
    (T.induce (({v} : Finset V) : Set V)).Connected :=
  let _ : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  ⟨fun a b ↦ by rw [show a = b from Subtype.ext ((Finset.mem_singleton.mp a.2).trans
    (Finset.mem_singleton.mp b.2).symm)]⟩
private lemma isPendantPath_singleton {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H : Finset V} {v : V} (hv : v ∈ H)
    (hdeg : (T.induce (H : Set V)).degree ⟨v, hv⟩ ≤ 1) (hexit : ∀ w ∈ H \ {v}, T.Adj v w →
      ∀ hw : w ∈ H, 3 ≤ (T.induce (H : Set V)).degree ⟨w, hw⟩) : IsPendantPath T H {v} := by
  rw [isPendantPath_def]; refine ⟨⟨v, Finset.mem_singleton_self v⟩,
    Finset.singleton_subset_iff.mpr hv, connected_singleton_induce T v, fun u ↦ ?_,
    ⟨⟨v, Finset.mem_singleton_self v⟩, hdeg⟩,
    fun _ hc w hw hadj ↦ hexit w hw (Finset.mem_singleton.mp hc ▸ hadj) (Finset.mem_sdiff.mp hw).1⟩
  rw [show (⟨u.1, Finset.singleton_subset_iff.mpr hv u.2⟩ : (H : Set V)) = ⟨v, hv⟩ from
    Subtype.ext (Finset.mem_singleton.mp u.2)]; omega
private lemma pendantDecomp_level_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hH : pendantDecompLevelH T k = ∅) (i : ℕ) (hi : k ≤ i) :
    pendantDecompLevelH T i = ∅ ∧ pendantDecompPathsAt T i = ∅ ∧ pendantAttachAt T i = ∅ := by
  have hHi : pendantDecompLevelH T i = ∅ := Nat.le_induction hH (fun j hj ih ↦ by
    rw [pendantDecompLevelH_succ_eq_repairedRemainStep T (hk.trans hj), ih,
      repairedRemainStep_def]; simp) _ hi
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨_, rfl⟩
  refine ⟨hHi, Finset.eq_empty_iff_forall_notMem.mpr fun _ hC ↦ ?_,
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hq ↦ ?_⟩
  · rw [pendantDecompPathsAt_succ, hHi, mem_repairedPendantPathsStep] at hC
    exact Finset.notMem_empty _ (hC.1.subset hC.1.nonempty.choose_spec)
  · rw [pendantAttachAt_succ, hHi, mem_repairedAttachStep] at hq; exact Finset.notMem_empty _ hq.1
private lemma pendantDecompPaths_eq_at_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (hH2 : pendantDecompLevelH T 2 = ∅) : pendantDecompPaths T = pendantDecompPathsAt T 1 := by
  ext C; rw [mem_pendantDecompPaths_iff hT]; refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ⟨1, h⟩⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
  exacts [by simp at hi, hi, absurd
    ((pendantDecomp_level_eq_empty T (by decide) hH2 i hi2).2.1 ▸ hi) (Finset.notMem_empty _)]
private lemma pendantDecomp_of_isPendantPath_univ {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (hU : IsPendantPath T Finset.univ Finset.univ) :
    pendantDecompPaths T = {Finset.univ} ∧ pendantDecompVerts T = Finset.univ := by
  have hpf : pendantPathsFinset T Finset.univ = {Finset.univ} := Finset.ext fun C ↦ by
    rw [mem_pendantPathsFinset, Finset.mem_singleton]
    exact ⟨fun hC ↦ by_contra fun hne ↦ Finset.disjoint_left.mp (hC.disjoint_of_ne hU hne)
      hC.nonempty.choose_spec (hC.subset hC.nonempty.choose_spec), fun h ↦ h ▸ hU⟩
  have hatt : repairedAttachStep T Finset.univ = ∅ := by ext q; simp [mem_repairedAttachStep, hpf]
  have hpps : repairedPendantPathsStep T Finset.univ = {Finset.univ} := Finset.ext fun C ↦ by
    rw [mem_repairedPendantPathsStep, ← mem_pendantPathsFinset, hpf, Finset.mem_singleton]
    exact ⟨And.left, fun h ↦ ⟨h, fun _ _ _ hq ↦ by subst h; simp at hq⟩⟩
  have hp : pendantDecompPaths T = {Finset.univ} := by
    rw [pendantDecompPaths_eq_at_one hT (by
        rw [pendantDecompLevelH_succ_eq_repairedRemainStep T le_rfl, pendantDecompLevelH_one,
          repairedRemainStep_def, repairedPendantVertsStep_def, hpps, hatt]; simp),
      pendantDecompPathsAt_succ, pendantDecompLevelH_one, hpps]
  exact ⟨hp, by rw [pendantDecompVerts_eq_biUnion_pendantDecompPaths, hp]; simp⟩
private lemma tailChain_exit {V : Type*} [DecidableEq V] {T : SimpleGraph V} {q : V} {m : ℕ}
    {f : Fin (m + 1) → V} (hnbrs : ∀ i : Fin (m + 1), ∀ w : V, T.Adj (f i) w → (i.val = 0 ∧
      w = q) ∨ ∃ j : Fin (m + 1), (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ w = f j)
    {c w : V} (hc : c ∈ Finset.univ.image f) (hw : w ∉ Finset.univ.image f)
    (hadj : T.Adj c w) : w = q := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc; rcases hnbrs i w hadj with ⟨_, rfl⟩ | ⟨j, _, rfl⟩
  exacts [rfl, absurd (Finset.mem_image_of_mem f (Finset.mem_univ j)) hw]
private lemma tailChain_isPendantPath {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (q : V) (hq_deg : 3 ≤ T.degree q) (m : ℕ)
    (f : Fin (m + 1) → V) (hadj_step : ∀ k : ℕ, (hk : k + 1 < m + 1) →
      T.Adj (f ⟨k + 1, hk⟩) (f ⟨k, by omega⟩))
    (hnbrs : ∀ i : Fin (m + 1), ∀ w : V, T.Adj (f i) w → (i.val = 0 ∧ w = q) ∨
      ∃ j : Fin (m + 1), (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ w = f j) :
    IsPendantPath T Finset.univ (Finset.univ.image f) := by
  let S := Finset.univ.image f
  have hmem (i : Fin (m + 1)) : f i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hconn : (T.induce (S : Set V)).Connected := by
    have : Nonempty (S : Set V) := ⟨⟨f 0, hmem 0⟩⟩
    have hreach (k : ℕ) (hk : k < m + 1) :
        (T.induce (S : Set V)).Reachable ⟨f ⟨k, hk⟩, hmem _⟩ ⟨f 0, hmem 0⟩ := by
      induction k with | zero => exact .refl _ | succ k ih =>
        have hs : (T.induce (S : Set V)).Adj ⟨f ⟨k + 1, hk⟩, hmem _⟩
            ⟨f ⟨k, by omega⟩, hmem _⟩ := hadj_step k hk
        exact hs.reachable.trans (ih (by omega))
    exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by
      obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hb
      exact (hreach ia.val ia.2).trans (hreach ib.val ib.2).symm⟩
  have hdeg (i : Fin (m + 1)) (s : Finset V) (hs : ∀ w, T.Adj (f i) w → w ∈ s) :
      (T.induce ((Finset.univ : Finset V) : Set V)).degree ⟨f i, Finset.mem_univ _⟩ ≤ s.card := by
    rw [induce_univ_degree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun w hw ↦ hs w ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
  have hsub (i : Fin (m + 1)) (w : V) (hw : T.Adj (f i) w) :
      w = (if _ : i.val = 0 then q else f ⟨i.val - 1, by omega⟩) ∨
        ∃ h : i.val + 1 < m + 1, w = f ⟨i.val + 1, h⟩ := by
    rcases hnbrs i w hw with ⟨h0, rfl⟩ | ⟨j, h1 | h1, rfl⟩
    exacts [.inl (by simp [h0]), .inr ⟨by omega, congrArg f (Fin.ext (by dsimp; omega))⟩,
      .inl (by have h0 : i.val ≠ 0 := by omega
               simp [h0, (Fin.ext (by dsimp; omega) : j = ⟨i.val - 1, by omega⟩)])]
  rw [isPendantPath_def]; refine ⟨⟨f 0, hmem 0⟩, Finset.subset_univ _, hconn, fun v ↦ ?_,
    ⟨⟨f ⟨m, Nat.lt_succ_self m⟩, hmem _⟩, ?_⟩, fun c hc w hw hadj ↦ ?_⟩
  · rcases v with ⟨x, hx⟩; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    let p := if _ : i.val = 0 then q else f ⟨i.val - 1, by omega⟩
    let c := if h : i.val + 1 < m + 1 then f ⟨i.val + 1, h⟩ else p
    exact (hdeg i {p, c} fun w hw ↦ (hsub i w hw).elim (fun h ↦ by simp [p, h])
      fun ⟨hlt, h⟩ ↦ by simp [c, hlt, h]).trans Finset.card_le_two
  · exact (hdeg ⟨m, Nat.lt_succ_self m⟩ {if m = 0 then q else f ⟨m - 1, by omega⟩} fun w hw ↦
      (hsub ⟨m, Nat.lt_succ_self m⟩ w hw).elim (fun h ↦ by simpa using h)
        fun ⟨h, _⟩ ↦ absurd h (by dsimp; omega)).trans (by simp)
  · rw [induce_univ_degree_eq_degree, tailChain_exit hnbrs hc (Finset.mem_sdiff.mp hw).2 hadj]
    exact hq_deg
private lemma biUnion_singleton_image_eq {α : Type*} [DecidableEq α] (s : Finset α) :
    (s.image (fun i ↦ ({i} : Finset α))).biUnion id = s := by ext x; simp

/-! ### 2. Path Graphs `P_n` (`1 ≤ n`) -/

/-- For `n ≥ 1`, `P*(P_n) = {V(P_n)}`, `P(P_n) = V(P_n)`, and `|P| + |P*| = n + 1`. -/
theorem pendantDecomp_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    pendantDecompPaths (SimpleGraph.pathGraph n) = {Finset.univ} ∧
      pendantDecompVerts (SimpleGraph.pathGraph n) = Finset.univ ∧
      (pendantDecompVerts (SimpleGraph.pathGraph n)).card +
        (pendantDecompPaths (SimpleGraph.pathGraph n)).card = n + 1 := by
  have hTree := SimpleGraph.isTree_pathGraph.mpr (by omega : n ≠ 0)
  have hU : IsPendantPath (SimpleGraph.pathGraph n) Finset.univ Finset.univ := by
    rw [isPendantPath_def]; refine ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩, Finset.Subset.rfl,
      induce_univ_connected_of_connected hTree.connected, fun v ↦ ?_,
      ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩, ?_⟩, fun _ _ _ hw ↦ by simp at hw⟩
    · rw [induce_univ_degree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      let b : Fin n := if h : v.1.val + 1 < n then ⟨v.1.val + 1, h⟩ else v.1
      refine (Finset.card_le_card (t := {⟨v.1.val - 1, by omega⟩, b}) fun w hw ↦ ?_).trans
        Finset.card_le_two
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw
      rw [Finset.mem_insert, Finset.mem_singleton]; rcases hw with h | h
      exacts [.inr (by dsimp only [b]; split_ifs <;> [exact Fin.ext (by dsimp; omega); omega]),
        .inl (Fin.ext (by dsimp; omega))]
    · rw [induce_univ_degree_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ Fin.ext ?_
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hw₁ hw₂; dsimp at *; omega
  obtain ⟨hp, hv⟩ := pendantDecomp_of_isPendantPath_univ hTree.isAcyclic hU
  exact ⟨hp, hv, by rw [hp, hv, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]⟩

/-- For every `n ≥ 1`, `Finset.univ.sup (dFunc (SimpleGraph.pathGraph n)) = n + 1`. -/
theorem sup_dFunc_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    Finset.univ.sup (dFunc (SimpleGraph.pathGraph n)) = n + 1 := by
  rw [sup_dFunc_eq_card_pendantDecomp (SimpleGraph.isTree_pathGraph.mpr (by omega)).isAcyclic,
    (pendantDecomp_pathGraph n hn).2.2]

/-! ### 3. Star Graphs `S_n` (`3 ≤ n`) -/

/-- At `n = 3`, `S_3 ≅ P_3` has `P*(S_3) = {V(S_3)}`, `P(S_3) = V(S_3)`, and `|P| + |P*| = 4`. -/
theorem pendantDecomp_starGraph_three :
    pendantDecompPaths (SimpleGraph.starGraph (0 : Fin 3)) = {Finset.univ} ∧
      pendantDecompVerts (SimpleGraph.starGraph (0 : Fin 3)) = Finset.univ ∧
      (pendantDecompVerts (SimpleGraph.starGraph (0 : Fin 3))).card +
        (pendantDecompPaths (SimpleGraph.starGraph (0 : Fin 3))).card = 4 := by
  have hTree := SimpleGraph.isTree_starGraph (0 : Fin 3)
  have hU : IsPendantPath (SimpleGraph.starGraph (0 : Fin 3)) Finset.univ Finset.univ := by
    rw [isPendantPath_def]; refine ⟨⟨0, Finset.mem_univ _⟩, Finset.Subset.rfl,
      induce_univ_connected_of_connected hTree.connected, fun v ↦ ?_, ⟨⟨1, Finset.mem_univ _⟩,
      by rw [induce_univ_degree_eq_degree, SimpleGraph.degree_starGraph_of_ne_center (by decide)]⟩,
      fun _ _ _ hw ↦ by simp at hw⟩
    rw [induce_univ_degree_eq_degree]; rcases eq_or_ne v.1 0 with hv | hv
    exacts [by rw [hv, SimpleGraph.degree_starGraph_center]; decide,
      by rw [SimpleGraph.degree_starGraph_of_ne_center hv]; decide]
  obtain ⟨hp, hv⟩ := pendantDecomp_of_isPendantPath_univ hTree.isAcyclic hU
  exact ⟨hp, hv, by rw [hp, hv]; decide⟩

private lemma starGraph_pendantPathsFinset_ge_four (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    pendantPathsFinset (SimpleGraph.starGraph (0 : Fin n)) Finset.univ =
      (Finset.univ.erase 0).image (fun i ↦ ({i} : Finset (Fin n))) := by
  let T := SimpleGraph.starGraph (0 : Fin n); ext C; rw [mem_pendantPathsFinset, Finset.mem_image]
  refine ⟨fun hC ↦ ?_, fun ⟨i, hi, e⟩ ↦ e ▸ isPendantPath_singleton (Finset.mem_univ i) ?_ ?_⟩
  · have h0 : (0 : Fin n) ∉ C := fun h ↦ by
      have h2 := hC.degree_le_two h; rw [induce_univ_degree_eq_degree,
        SimpleGraph.degree_starGraph_center, Fintype.card_fin] at h2; omega
    obtain ⟨i, hi⟩ := hC.nonempty; have hi0 : i ≠ 0 := fun h ↦ h0 (h ▸ hi)
    refine ⟨i, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩, Finset.ext fun x ↦
      ⟨fun hx ↦ Finset.mem_singleton.mp hx ▸ hi, fun hx ↦ Finset.mem_singleton.mpr ?_⟩⟩
    obtain ⟨w⟩ := hC.connected ⟨i, hi⟩ ⟨x, hx⟩; cases w with | nil => rfl | @cons _ b _ h _ =>
      exact absurd ((SimpleGraph.starGraph_adj.mp (h : T.Adj i b.1)).2.resolve_left hi0 ▸ b.2) h0
  · rw [induce_univ_degree_eq_degree,
      SimpleGraph.degree_starGraph_of_ne_center (Finset.mem_erase.mp hi).1]
  · intro w _ hadj _; rw [induce_univ_degree_eq_degree,
      (SimpleGraph.starGraph_adj.mp hadj).2.resolve_left (Finset.mem_erase.mp hi).1,
      SimpleGraph.degree_starGraph_center, Fintype.card_fin]; omega

/-- For `n ≥ 4`, `S_n` with center `0` has `P*(S_n) = {{i} : i ≠ 0}`, `P(S_n) = univ.erase 0`,
and `|P(S_n)| + |P*(S_n)| = 2 * n - 2`. -/
theorem pendantDecomp_starGraph_ge_four (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    pendantDecompPaths (SimpleGraph.starGraph (0 : Fin n)) =
        (Finset.univ.erase 0).image (fun i ↦ ({i} : Finset (Fin n))) ∧
      pendantDecompVerts (SimpleGraph.starGraph (0 : Fin n)) = Finset.univ.erase 0 ∧
      (pendantDecompVerts (SimpleGraph.starGraph (0 : Fin n))).card +
        (pendantDecompPaths (SimpleGraph.starGraph (0 : Fin n))).card = 2 * n - 2 := by
  let T := SimpleGraph.starGraph (0 : Fin n); have hpf := starGraph_pendantPathsFinset_ge_four n hn
  have hatt : repairedAttachStep T Finset.univ = {0} := Finset.ext fun q ↦ by
    rw [mem_repairedAttachStep, hpf, biUnion_singleton_image_eq, Finset.mem_singleton]
    refine ⟨fun ⟨_, hq, _⟩ ↦ by simpa using hq, by
      rintro rfl; refine ⟨Finset.mem_univ _, by simp, ?_⟩
      rw [Finset.filter_eq_self.mpr fun w hw ↦ SimpleGraph.starGraph_center_adj
        (Finset.mem_erase.mp hw).1.symm, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]; omega⟩
  have hpps : repairedPendantPathsStep T Finset.univ =
      (Finset.univ.erase 0).image (fun i ↦ ({i} : Finset (Fin n))) := by
    ext C; rw [mem_repairedPendantPathsStep, ← mem_pendantPathsFinset, hpf, hatt]
    refine ⟨And.left, fun hC ↦ ⟨hC, fun c hc q _ hadj ↦ ?_⟩⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC; rw [Finset.mem_singleton.mp hc] at hadj
    simp [(SimpleGraph.starGraph_adj.mp hadj).2.resolve_left (Finset.mem_erase.mp hi).1]
  have hpaths : pendantDecompPaths T =
      (Finset.univ.erase 0).image (fun i ↦ ({i} : Finset (Fin n))) := by
    rw [pendantDecompPaths_eq_at_one (SimpleGraph.isAcyclic_starGraph 0) (by
        rw [pendantDecompLevelH_succ_eq_repairedRemainStep T le_rfl, pendantDecompLevelH_one,
          repairedRemainStep_def, repairedPendantVertsStep_def, hpps, biUnion_singleton_image_eq,
          hatt, Finset.sdiff_eq_empty_iff_subset]
        exact fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx]),
      pendantDecompPathsAt_succ, pendantDecompLevelH_one, hpps]
  have hverts : pendantDecompVerts T = Finset.univ.erase 0 := by
    rw [pendantDecompVerts_eq_biUnion_pendantDecompPaths, hpaths, biUnion_singleton_image_eq]
  exact ⟨hpaths, hverts, by rw [hpaths, hverts, Finset.card_image_of_injective _
    (fun _ _ h ↦ Finset.singleton_injective h), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]; omega⟩

/-- Unified dimension count for `S_n` (`3 ≤ n`): `|P(S_n)| + |P*(S_n)| = 2 * n - 2`. -/
theorem card_pendantDecomp_starGraph (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (pendantDecompVerts (SimpleGraph.starGraph (0 : Fin n))).card +
      (pendantDecompPaths (SimpleGraph.starGraph (0 : Fin n))).card = 2 * n - 2 := by
  rcases (by omega : n = 3 ∨ 4 ≤ n) with rfl | hn4
  exacts [pendantDecomp_starGraph_three.2.2, (pendantDecomp_starGraph_ge_four n hn4).2.2]

/-- For `n ≥ 3`, `Finset.univ.sup (dFunc (SimpleGraph.starGraph (0 : Fin n))) = 2 * n - 2`. -/
theorem sup_dFunc_starGraph (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Finset.univ.sup (dFunc (SimpleGraph.starGraph (0 : Fin n))) = 2 * n - 2 := by
  rw [sup_dFunc_eq_card_pendantDecomp (SimpleGraph.isAcyclic_starGraph 0),
    card_pendantDecomp_starGraph n hn]

/-! ### 4. Figure 1 Parametric Tree -/

/-- Vertex type of the Figure 1 tree: `30` core vertices plus chains of lengths `m₁`, `m₂`. -/
abbrev Fig1Vert (m₁ m₂ : ℕ) := Fin 30 ⊕ Fin m₁ ⊕ Fin m₂
/-- Parent map defining the rooted tree of Figure 1. -/
def fig1Parent {m₁ m₂ : ℕ} : Fig1Vert m₁ m₂ → Option (Fig1Vert m₁ m₂)
  | Sum.inl k => if _ : k.val = 0 then none else if _ : k.val = 1 then some (Sum.inl 0)
    else some (Sum.inl ⟨(k.val - 2) / 2, by omega⟩)
  | Sum.inr (Sum.inl k) => if _ : k.val = 0 then some (Sum.inl 27)
    else some (Sum.inr (Sum.inl ⟨k.val - 1, by omega⟩))
  | Sum.inr (Sum.inr k) => if _ : k.val = 0 then some (Sum.inl 16)
    else some (Sum.inr (Sum.inr ⟨k.val - 1, by omega⟩))
/-- Definitional equation for `fig1Parent`. -/
theorem fig1Parent_def {m₁ m₂ : ℕ} (v : Fig1Vert m₁ m₂) :
    fig1Parent v = match v with
      | Sum.inl k => if _ : k.val = 0 then none else if _ : k.val = 1 then some (Sum.inl 0)
        else some (Sum.inl ⟨(k.val - 2) / 2, by omega⟩)
      | Sum.inr (Sum.inl k) => if _ : k.val = 0 then some (Sum.inl 27)
        else some (Sum.inr (Sum.inl ⟨k.val - 1, by omega⟩))
      | Sum.inr (Sum.inr k) => if _ : k.val = 0 then some (Sum.inl 16)
        else some (Sum.inr (Sum.inr ⟨k.val - 1, by omega⟩)) := by
  cases v with | inl _ => rfl | inr v => cases v <;> rfl
private def fig1CoreParent (k : Fin 30) : Option (Fin 30) :=
  if k.val = 0 then none else if k.val = 1 then some 0 else some ⟨(k.val - 2) / 2, by omega⟩
private def fig1CoreAdj (a b : Fin 30) : Bool :=
  decide (a ≠ b ∧ (fig1CoreParent a = some b ∨ fig1CoreParent b = some a))
private lemma fig1Parent_inl {m₁ m₂ : ℕ} (k : Fin 30) :
    fig1Parent (m₁ := m₁) (m₂ := m₂) (Sum.inl k) = (fig1CoreParent k).map Sum.inl := by
  rw [fig1Parent_def, fig1CoreParent]; dsimp only; split_ifs <;> rfl
/-- The parametric Figure 1 tree graph on `Fig1Vert m₁ m₂` (`30 + m₁ + m₂` vertices). -/
def fig1Tree (m₁ m₂ : ℕ) : SimpleGraph (Fig1Vert m₁ m₂) where
  Adj u v := u ≠ v ∧ (fig1Parent u = some v ∨ fig1Parent v = some u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Definitional equation for `fig1Tree`. -/
theorem fig1Tree_def (m₁ m₂ : ℕ) : (fig1Tree m₁ m₂).Adj =
    fun u v ↦ u ≠ v ∧ (fig1Parent u = some v ∨ fig1Parent v = some u) := by rfl
/-- Adjacency characterization for `fig1Tree`. -/
@[simp] theorem fig1Tree_adj {m₁ m₂ : ℕ} {u v : Fig1Vert m₁ m₂} :
    (fig1Tree m₁ m₂).Adj u v ↔ u ≠ v ∧ (fig1Parent u = some v ∨ fig1Parent v = some u) := by rfl
instance instDecidableRelFig1TreeAdj (m₁ m₂ : ℕ) : DecidableRel (fig1Tree m₁ m₂).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (fig1Parent u = some v ∨ fig1Parent v = some u)))

private def fig1BaseDepth : ℕ → ℕ
  | 0 => 0 | 1 => 1 | k + 2 => fig1BaseDepth (k / 2) + 1
termination_by k => k
private def fig1Depth {m₁ m₂ : ℕ} : Fig1Vert m₁ m₂ → ℕ
  | Sum.inl k => fig1BaseDepth k.val
  | Sum.inr (Sum.inl k) => fig1BaseDepth 27 + 1 + k.val
  | Sum.inr (Sum.inr k) => fig1BaseDepth 16 + 1 + k.val
private lemma fig1Depth_of_parent {m₁ m₂ : ℕ} {u v : Fig1Vert m₁ m₂}
    (h : fig1Parent u = some v) : fig1Depth v + 1 = fig1Depth u := by
  rcases u with k | (k | k)
  · rw [fig1Parent_inl, fig1CoreParent] at h; split_ifs at h with h0 h1
    · simp at h
    · obtain rfl := (Option.some.inj h).symm; simp [fig1Depth, h1, fig1BaseDepth]
    · obtain ⟨m, hm⟩ : ∃ m, k.val = m + 2 := ⟨k.val - 2, by omega⟩
      obtain rfl := (Option.some.inj h).symm; simp [fig1Depth, hm, fig1BaseDepth]
  all_goals rw [fig1Parent_def] at h; dsimp only at h; split_ifs at h with h0 <;>
    obtain rfl := (Option.some.inj h).symm <;> simp only [fig1Depth] <;> [simp [h0]; omega]
private lemma fig1Tree_reachable_root {m₁ m₂ : ℕ} :
    ∀ n (u : Fig1Vert m₁ m₂), fig1Depth u = n → (fig1Tree m₁ m₂).Reachable u (Sum.inl 0) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro u hu; by_cases h0 : u = Sum.inl 0; · exact h0 ▸ .refl _
    cases hp : fig1Parent u with
    | some v => have hd := fig1Depth_of_parent hp; exact (fig1Tree_adj.mpr
        ⟨fun e ↦ by rw [e] at hd; omega, Or.inl hp⟩).reachable.trans (ih _ (by omega) v rfl)
    | none =>
      exfalso; rcases u with k | (k | k)
      · rw [fig1Parent_inl, fig1CoreParent] at hp; split_ifs at hp with hk0
        exacts [h0 (congrArg Sum.inl (Fin.ext hk0)), by simp at hp, by simp at hp]
      all_goals rw [fig1Parent_def] at hp; dsimp only at hp; split_ifs at hp

/-- For all `m₁, m₂ : ℕ`, `fig1Tree m₁ m₂` is a tree. -/
theorem fig1Tree_isTree (m₁ m₂ : ℕ) : (fig1Tree m₁ m₂).IsTree := by
  refine ⟨⟨fun u v ↦ (fig1Tree_reachable_root (fig1Depth u) u rfl).trans
    (fig1Tree_reachable_root (fig1Depth v) v rfl).symm⟩,
    SimpleGraph.isAcyclic_of_forall_adj_le_eq fig1Depth fun v u w hvu hvw _ _ ↦ ?_⟩
  rw [fig1Tree_adj] at hvu hvw
  exact Option.some.inj ((hvu.2.resolve_right fun h ↦ by have := fig1Depth_of_parent h; omega).symm
    |>.trans (hvw.2.resolve_right fun h ↦ by have := fig1Depth_of_parent h; omega))

private lemma fig1Tree_adj_inl_inl {m₁ m₂ : ℕ} {a b : Fin 30} :
    (fig1Tree m₁ m₂).Adj (Sum.inl a) (Sum.inl b) ↔ fig1CoreAdj a b = true := by
  rw [fig1Tree_adj, fig1CoreAdj, decide_eq_true_eq, fig1Parent_inl, fig1Parent_inl]
  simp [Option.map_eq_some_iff]
private lemma fig1Tree_adj_inl_inr_inl {m₁ m₂ : ℕ} {a : Fin 30} {k : Fin m₁} :
    (fig1Tree m₁ m₂).Adj (Sum.inl a) (Sum.inr (Sum.inl k)) ↔ a = 27 ∧ k.val = 0 := by
  rw [fig1Tree_adj, fig1Parent_inl, fig1Parent_def]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ by simp [Option.map_eq_some_iff] at h) fun h ↦ by
    dsimp only at h; split_ifs at h with h0; exacts [⟨(Sum.inl.inj (Option.some.inj h)).symm, h0⟩,
    by simp at h], fun ⟨h1, h2⟩ ↦ ⟨by simp, Or.inr (by simp [h1, h2])⟩⟩
private lemma fig1Tree_adj_inl_inr_inr {m₁ m₂ : ℕ} {a : Fin 30} {k : Fin m₂} :
    (fig1Tree m₁ m₂).Adj (Sum.inl a) (Sum.inr (Sum.inr k)) ↔ a = 16 ∧ k.val = 0 := by
  rw [fig1Tree_adj, fig1Parent_inl, fig1Parent_def]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ by simp [Option.map_eq_some_iff] at h) fun h ↦ by
    dsimp only at h; split_ifs at h with h0; exacts [⟨(Sum.inl.inj (Option.some.inj h)).symm, h0⟩,
    by simp at h], fun ⟨h1, h2⟩ ↦ ⟨by simp, Or.inr (by simp [h1, h2])⟩⟩
private lemma fig1Tree_adj_inr_inl_inr_inl {m₁ m₂ : ℕ} {i j : Fin m₁} :
    (fig1Tree m₁ m₂).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [fig1Tree_adj, fig1Parent_def, fig1Parent_def]; dsimp only; constructor
  · rintro ⟨_, h | h⟩ <;> split_ifs at h with h0 <;>
      simp only [Option.some.injEq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h
    exacts [.inr (by have := congrArg Fin.val h; dsimp at this; omega),
      .inl (by have := congrArg Fin.val h; dsimp at this; omega)]
  · rintro (h | h) <;> [refine ⟨fun e ↦ by cases e; omega, .inr ?_⟩;
      refine ⟨fun e ↦ by cases e; omega, .inl ?_⟩]
    all_goals split_ifs with h0; exacts [by omega,
      congrArg (Option.some ∘ Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))]
private lemma fig1Tree_adj_inr_inl_inr_inr {m₁ m₂ : ℕ} {i : Fin m₁} {j : Fin m₂} :
    ¬(fig1Tree m₁ m₂).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) := by
  rw [fig1Tree_adj, fig1Parent_def, fig1Parent_def]; dsimp only
  rintro ⟨_, h | h⟩ <;> split_ifs at h <;> simp at h
private lemma fig1Tree_adj_inr_inr_inr_inr {m₁ m₂ : ℕ} {i j : Fin m₂} :
    (fig1Tree m₁ m₂).Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [fig1Tree_adj, fig1Parent_def, fig1Parent_def]; dsimp only; constructor
  · rintro ⟨_, h | h⟩ <;> split_ifs at h with h0 <;>
      simp only [Option.some.injEq, Sum.inr.injEq, reduceCtorEq] at h
    exacts [.inr (by have := congrArg Fin.val h; dsimp at this; omega),
      .inl (by have := congrArg Fin.val h; dsimp at this; omega)]
  · rintro (h | h) <;> [refine ⟨fun e ↦ by cases e; omega, .inr ?_⟩;
      refine ⟨fun e ↦ by cases e; omega, .inl ?_⟩]
    all_goals split_ifs with h0; exacts [by omega,
      congrArg (Option.some ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega))]
private def fig1CoreH2 : Finset (Fin 30) := {0, 1, 2, 3, 4, 5}
private lemma fig1Core_deg_lt14 :
    ∀ a : Fin 30, a.val < 14 → (Finset.univ.filter (fig1CoreAdj a · = true)).card = 3 := by decide
private lemma fig1Core_deg_ge14 :
    ∀ a : Fin 30, 14 ≤ a.val → (Finset.univ.filter (fig1CoreAdj a · = true)).card = 1 := by decide
private lemma fig1Core_adj_ge14_parent :
    ∀ a b : Fin 30, 14 ≤ a.val → fig1CoreAdj a b = true → 6 ≤ b.val ∧ b.val < 14 := by decide
private lemma fig1Core_adj_6_13 :
    ∀ a : Fin 30, 6 ≤ a.val → a.val < 14 → ∃ b₁ b₂ : Fin 30, b₁ ≠ b₂ ∧ 14 ≤ b₁.val ∧
      14 ≤ b₂.val ∧ fig1CoreAdj a b₁ = true ∧ fig1CoreAdj a b₂ = true := by decide
private lemma fig1Core_H2_deg_lt2 :
    ∀ a : Fin 30, a.val < 2 → (fig1CoreH2.filter (fig1CoreAdj a · = true)).card = 3 := by decide
private lemma fig1Core_H2_deg_2_5 : ∀ a : Fin 30, 2 ≤ a.val → a.val < 6 →
    (fig1CoreH2.filter (fig1CoreAdj a · = true)).card = 1 := by decide
private lemma fig1Core_H2_adj_2_5 : ∀ a b : Fin 30, 2 ≤ a.val → a.val < 6 → b.val < 6 →
    fig1CoreAdj a b = true → b.val < 2 := by decide
private lemma fin30_mem_lt6 {a : Fin 30} : a ∈ fig1CoreH2 ↔ a.val < 6 := by revert a; decide
private lemma fin30_mem_2_5 {a : Fin 30} :
    a ∈ ({2, 3, 4, 5} : Finset (Fin 30)) ↔ 2 ≤ a.val ∧ a.val < 6 := by revert a; decide
private lemma fin30_lt2_cases {a : Fin 30} (h : a.val < 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma fig1Tree_degree_inl_of_ne {m₁ m₂ : ℕ} {a : Fin 30} (ha16 : a ≠ 16) (ha27 : a ≠ 27) :
    (fig1Tree m₁ m₂).degree (Sum.inl a) =
      (Finset.univ.filter (fun b : Fin 30 ↦ fig1CoreAdj a b = true)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ (Sum.inl_injective (α := Fin 30) (β := Fin m₁ ⊕ Fin m₂))]
  congr 1; ext (b | k | k) <;> rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
  · simpa [Finset.mem_filter] using fig1Tree_adj_inl_inl
  · simpa using fun h ↦ ha27 (fig1Tree_adj_inl_inr_inl.mp h).1
  · simpa using fun h ↦ ha16 (fig1Tree_adj_inl_inr_inr.mp h).1

/-- The 8-vertex attachment set `Q₁` at level 1 of `fig1Tree m₁ m₂` (`Sum.inl 6..13`). -/
def fig1Q1 (m₁ m₂ : ℕ) : Finset (Fig1Vert m₁ m₂) :=
  ({6, 7, 8, 9, 10, 11, 12, 13} : Finset (Fin 30)).image Sum.inl
/-- Definitional equation for `fig1Q1`. -/
theorem fig1Q1_def (m₁ m₂ : ℕ) :
    fig1Q1 m₁ m₂ = ({6, 7, 8, 9, 10, 11, 12, 13} : Finset (Fin 30)).image Sum.inl := by rfl
/-- Membership characterization for `fig1Q1`. -/
@[simp] theorem mem_fig1Q1 {m₁ m₂ : ℕ} {v : Fig1Vert m₁ m₂} :
    v ∈ fig1Q1 m₁ m₂ ↔ ∃ a : Fin 30, 6 ≤ a.val ∧ a.val < 14 ∧ v = Sum.inl a := by
  rw [fig1Q1_def, Finset.mem_image]
  simp only [(by decide : ∀ a : Fin 30, a ∈ ({6, 7, 8, 9, 10, 11, 12, 13} : Finset _) ↔
    6 ≤ a.val ∧ a.val < 14), eq_comm, and_assoc]
/-- Cardinality of `fig1Q1` is `8`. -/
theorem fig1Q1_card (m₁ m₂ : ℕ) : (fig1Q1 m₁ m₂).card = 8 := by
  rw [fig1Q1_def, Finset.card_image_of_injective _
    (Sum.inl_injective (α := Fin 30) (β := Fin m₁ ⊕ Fin m₂))]; decide

private def fig1LeafIndices : Finset (Fin 30) :=
  {14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29}
private lemma mem_fig1LeafIndices {a : Fin 30} :
    a ∈ fig1LeafIndices ↔ 14 ≤ a.val ∧ a ≠ 16 ∧ a ≠ 27 := by revert a; decide
private def fig1ChainFun {m₁ m₂ m : ℕ} (r : Fin 30) (inj : Fin m → Fin m₁ ⊕ Fin m₂) :
    Fin (m + 1) → Fig1Vert m₁ m₂
  | ⟨0, _⟩ => Sum.inl r | ⟨k + 1, hk⟩ => Sum.inr (inj ⟨k, by omega⟩)
private def fig1Chain1 (m₁ m₂ : ℕ) : Finset (Fig1Vert m₁ m₂) :=
  Finset.univ.image (fig1ChainFun 27 Sum.inl)
private def fig1Chain2 (m₁ m₂ : ℕ) : Finset (Fig1Vert m₁ m₂) :=
  Finset.univ.image (fig1ChainFun 16 Sum.inr)
private lemma mem_fig1Chain {m₁ m₂ m : ℕ} (r : Fin 30) (inj : Fin m → Fin m₁ ⊕ Fin m₂)
    {v : Fig1Vert m₁ m₂} : v ∈ Finset.univ.image (fig1ChainFun r inj) ↔
      v = Sum.inl r ∨ ∃ k : Fin m, v = Sum.inr (inj k) := by
  rw [Finset.mem_image]; constructor
  · rintro ⟨⟨_ | k, hi⟩, _, rfl⟩; exacts [.inl rfl, .inr ⟨⟨k, by omega⟩, rfl⟩]
  · rintro (rfl | ⟨k, rfl⟩)
    exacts [⟨0, Finset.mem_univ _, rfl⟩, ⟨⟨k.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩]
private lemma fig1Chain1_nbrs {m₁ m₂ : ℕ} (i : Fin (m₁ + 1)) (w : Fig1Vert m₁ m₂)
    (hw : (fig1Tree m₁ m₂).Adj (fig1ChainFun 27 Sum.inl i) w) :
    (i.val = 0 ∧ w = Sum.inl 12) ∨ ∃ j : Fin (m₁ + 1),
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ w = fig1ChainFun 27 Sum.inl j := by
  rcases i with ⟨_ | k, hi⟩ <;> rcases w with b | (j | j)
  · exact .inl ⟨rfl, congrArg Sum.inl ((by decide : ∀ x, fig1CoreAdj 27 x = true → x = 12)
      b (fig1Tree_adj_inl_inl.mp hw))⟩
  · exact .inr ⟨⟨1, by have := j.isLt; omega⟩, .inl rfl,
      congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (fig1Tree_adj_inl_inr_inl.mp hw).2)⟩
  · exact absurd (fig1Tree_adj_inl_inr_inr.mp hw).1 (by decide)
  · have h := fig1Tree_adj_inl_inr_inl.mp hw.symm
    have hk0 : k = 0 := h.2; exact .inr ⟨0, .inr (by dsimp; omega), h.1 ▸ rfl⟩
  · exact .inr ⟨⟨j.val + 1, by omega⟩, by rcases fig1Tree_adj_inr_inl_inr_inl.mp hw with h | h <;>
      [left; right] <;> dsimp at h ⊢ <;> omega, rfl⟩
  · exact absurd hw fig1Tree_adj_inr_inl_inr_inr
private lemma fig1Chain2_nbrs {m₁ m₂ : ℕ} (i : Fin (m₂ + 1)) (w : Fig1Vert m₁ m₂)
    (hw : (fig1Tree m₁ m₂).Adj (fig1ChainFun 16 Sum.inr i) w) :
    (i.val = 0 ∧ w = Sum.inl 7) ∨ ∃ j : Fin (m₂ + 1),
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ w = fig1ChainFun 16 Sum.inr j := by
  rcases i with ⟨_ | k, hi⟩ <;> rcases w with b | (j | j)
  · exact .inl ⟨rfl, congrArg Sum.inl ((by decide : ∀ x, fig1CoreAdj 16 x = true → x = 7)
      b (fig1Tree_adj_inl_inl.mp hw))⟩
  · exact absurd (fig1Tree_adj_inl_inr_inl.mp hw).1 (by decide)
  · exact .inr ⟨⟨1, by have := j.isLt; omega⟩, .inl rfl,
      congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (fig1Tree_adj_inl_inr_inr.mp hw).2)⟩
  · have h := fig1Tree_adj_inl_inr_inr.mp hw.symm
    have hk0 : k = 0 := h.2; exact .inr ⟨0, .inr (by dsimp; omega), h.1 ▸ rfl⟩
  · exact absurd hw.symm fig1Tree_adj_inr_inl_inr_inr
  · exact .inr ⟨⟨j.val + 1, by omega⟩, by rcases fig1Tree_adj_inr_inr_inr_inr.mp hw with h | h <;>
      [left; right] <;> dsimp at h ⊢ <;> omega, rfl⟩
private def fig1Paths1 (m₁ m₂ : ℕ) : Finset (Finset (Fig1Vert m₁ m₂)) :=
  insert (fig1Chain1 m₁ m₂) (insert (fig1Chain2 m₁ m₂)
    (fig1LeafIndices.image fun a ↦ ({Sum.inl a} : Finset (Fig1Vert m₁ m₂))))
private lemma fig1Leaf_isPendant {m₁ m₂ : ℕ} {a : Fin 30} (ha : a ∈ fig1LeafIndices) :
    IsPendantPath (fig1Tree m₁ m₂) Finset.univ ({Sum.inl a} : Finset (Fig1Vert m₁ m₂)) := by
  obtain ⟨ha_ge, ha16, ha27⟩ := mem_fig1LeafIndices.mp ha
  refine isPendantPath_singleton (Finset.mem_univ _) (by rw [induce_univ_degree_eq_degree,
    fig1Tree_degree_inl_of_ne ha16 ha27, fig1Core_deg_ge14 a ha_ge]) fun w _ hadj _ ↦ by
    rcases w with b | (j | j)
    · have hb := fig1Core_adj_ge14_parent a b ha_ge (fig1Tree_adj_inl_inl.mp hadj)
      rw [induce_univ_degree_eq_degree, fig1Tree_degree_inl_of_ne (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega)), fig1Core_deg_lt14 b hb.2]
    exacts [absurd (fig1Tree_adj_inl_inr_inl.mp hadj).1 ha27,
      absurd (fig1Tree_adj_inl_inr_inr.mp hadj).1 ha16]
private lemma fig1Paths1_cover {m₁ m₂ : ℕ} {v : Fig1Vert m₁ m₂}
    (hnot : ¬∃ a : Fin 30, a.val < 14 ∧ v = Sum.inl a) : ∃ P ∈ fig1Paths1 m₁ m₂, v ∈ P := by
  rcases v with a | (k | k)
  · have ha14 : 14 ≤ a.val := by_contra fun hlt ↦ hnot ⟨a, by omega, rfl⟩
    by_cases ha27 : a = 27
    · exact ⟨_, Finset.mem_insert_self _ _, ha27 ▸ (mem_fig1Chain 27 Sum.inl).mpr (.inl rfl)⟩
    by_cases ha16 : a = 16
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        ha16 ▸ (mem_fig1Chain 16 Sum.inr).mpr (.inl rfl)⟩
    exact ⟨{Sum.inl a}, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (mem_fig1LeafIndices.mpr ⟨ha14, ha16, ha27⟩))), by simp⟩
  exacts [⟨_, Finset.mem_insert_self _ _, (mem_fig1Chain 27 Sum.inl).mpr (.inr ⟨k, rfl⟩)⟩,
    ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      (mem_fig1Chain 16 Sum.inr).mpr (.inr ⟨k, rfl⟩)⟩]
private lemma fig1_pendantPathsFinset_univ (m₁ m₂ : ℕ) :
    pendantPathsFinset (fig1Tree m₁ m₂) Finset.univ = fig1Paths1 m₁ m₂ := by
  have hmemP : ∀ P ∈ fig1Paths1 m₁ m₂, IsPendantPath (fig1Tree m₁ m₂) Finset.univ P := by
    intro P hP; simp only [fig1Paths1, Finset.mem_insert, Finset.mem_image] at hP
    rcases hP with rfl | rfl | ⟨a, ha, rfl⟩
    · refine tailChain_isPendantPath (fig1Tree m₁ m₂) (Sum.inl 12) (by
        rw [fig1Tree_degree_inl_of_ne (by decide) (by decide), fig1Core_deg_lt14 12 (by decide)])
        m₁ (fig1ChainFun 27 Sum.inl) (fun k _ ↦ by
          rcases k with _ | k <;> dsimp only [fig1ChainFun]
          exacts [(fig1Tree_adj_inl_inr_inl.mpr ⟨rfl, rfl⟩).symm,
            fig1Tree_adj_inr_inl_inr_inl.mpr (.inr rfl)]) fig1Chain1_nbrs
    · refine tailChain_isPendantPath (fig1Tree m₁ m₂) (Sum.inl 7) (by
        rw [fig1Tree_degree_inl_of_ne (by decide) (by decide), fig1Core_deg_lt14 7 (by decide)])
        m₂ (fig1ChainFun 16 Sum.inr) (fun k _ ↦ by
          rcases k with _ | k <;> dsimp only [fig1ChainFun]
          exacts [(fig1Tree_adj_inl_inr_inr.mpr ⟨rfl, rfl⟩).symm,
            fig1Tree_adj_inr_inr_inr_inr.mpr (.inr rfl)]) fig1Chain2_nbrs
    · exact fig1Leaf_isPendant ha
  ext C; rw [mem_pendantPathsFinset]; refine ⟨fun hC ↦ ?_, hmemP C⟩
  obtain ⟨x, hx⟩ := hC.nonempty; have hx_deg := hC.degree_le_two hx
  rw [induce_univ_degree_eq_degree] at hx_deg
  obtain ⟨P, hPmem, hxP⟩ := fig1Paths1_cover (v := x) fun ⟨a, ha14, hx_eq⟩ ↦ by
    rw [hx_eq, fig1Tree_degree_inl_of_ne (Fin.ne_of_val_ne (by omega))
      (Fin.ne_of_val_ne (by omega)), fig1Core_deg_lt14 a ha14] at hx_deg; omega
  exact by_contra fun hne ↦ Finset.disjoint_left.mp
    (hC.disjoint_of_ne (hmemP P hPmem) (fun h ↦ hne (h ▸ hPmem))) hx hxP
private lemma mem_fig1Paths1_biUnion {m₁ m₂ : ℕ} {v : Fig1Vert m₁ m₂} :
    v ∈ (fig1Paths1 m₁ m₂).biUnion id ↔ ¬∃ a : Fin 30, a.val < 14 ∧ v = Sum.inl a := by
  rw [Finset.mem_biUnion]; refine ⟨?_, fig1Paths1_cover⟩
  rintro ⟨P, hP, hvP⟩ ⟨a, ha14, rfl⟩
  simp only [fig1Paths1, Finset.mem_insert, Finset.mem_image] at hP
  rcases hP with rfl | rfl | ⟨b, hb, rfl⟩
  · rcases (mem_fig1Chain 27 Sum.inl).mp hvP with h | ⟨_, h⟩ <;> simp at h; omega
  · rcases (mem_fig1Chain 16 Sum.inr).mp hvP with h | ⟨_, h⟩ <;> simp at h; omega
  · simp only [id_eq, Finset.mem_singleton, Sum.inl.injEq] at hvP
    exact absurd (hvP ▸ (mem_fig1LeafIndices.mp hb).1) (by omega)
private lemma fig1Paths1_card (m₁ m₂ : ℕ) : (fig1Paths1 m₁ m₂).card = 16 := by
  have hnot {r : Fin 30} (hr : r ∉ fig1LeafIndices) (S : Finset (Fig1Vert m₁ m₂))
      (hS : Sum.inl r ∈ S) (h : S ∈ fig1LeafIndices.image fun a ↦ ({Sum.inl a} : Finset _)) :
      False := let ⟨_, ha, hE⟩ := Finset.mem_image.mp h
        hr (Sum.inl.inj (Finset.mem_singleton.mp (hE ▸ hS)) ▸ ha)
  have h27 : (Sum.inl 27 : Fig1Vert m₁ m₂) ∈ fig1Chain1 m₁ m₂ :=
    (mem_fig1Chain 27 Sum.inl).mpr (.inl rfl)
  rw [fig1Paths1, Finset.card_insert_of_notMem fun h ↦ ?_, Finset.card_insert_of_notMem
    (hnot (by decide) (fig1Chain2 m₁ m₂) ((mem_fig1Chain 16 Sum.inr).mpr (.inl rfl))),
    Finset.card_image_of_injective _ fun _ _ e ↦ Sum.inl.inj (Finset.singleton_injective e)]
  · decide
  · rcases Finset.mem_insert.mp h with e | h
    · rcases (mem_fig1Chain 16 Sum.inr).mp (e ▸ h27) with h' | ⟨_, h'⟩ <;> simp at h'
    · exact hnot (by decide) (fig1Chain1 m₁ m₂) h27 h
private lemma fig1_biUnion_filter_adj_lt6 {m₁ m₂ : ℕ} {a : Fin 30} (ha : a.val < 6) :
    (((fig1Paths1 m₁ m₂).biUnion id).filter ((fig1Tree m₁ m₂).Adj (Sum.inl a))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_filter, mem_fig1Paths1_biUnion, not_and]
  rintro (b | j | j) hw hadj
  · exact hw ⟨b, (by decide : ∀ x y : Fin 30, x.val < 6 → fig1CoreAdj x y = true → y.val < 14)
      a b ha (fig1Tree_adj_inl_inl.mp hadj), rfl⟩
  exacts [absurd (fig1Tree_adj_inl_inr_inl.mp hadj).1 (Fin.ne_of_val_ne (by omega)),
    absurd (fig1Tree_adj_inl_inr_inr.mp hadj).1 (Fin.ne_of_val_ne (by omega))]
private lemma fig1_repairedAttachStep_univ (m₁ m₂ : ℕ) :
    repairedAttachStep (fig1Tree m₁ m₂) Finset.univ = fig1Q1 m₁ m₂ := by
  ext q; rw [mem_repairedAttachStep, fig1_pendantPathsFinset_univ,
    mem_fig1Paths1_biUnion, mem_fig1Q1]; constructor
  · rintro ⟨_, hqn, h2⟩; push Not at hqn; obtain ⟨a, ha14, rfl⟩ := hqn
    exact if ha6 : 6 ≤ a.val then ⟨a, ha6, ha14, rfl⟩
      else absurd h2 (by rw [fig1_biUnion_filter_adj_lt6 (by omega)]; decide)
  · rintro ⟨a, ha6, ha14, rfl⟩; refine ⟨Finset.mem_univ _, fun h ↦ h ⟨a, ha14, rfl⟩, ?_⟩
    obtain ⟨b₁, b₂, hbne, _, _, hadj₁, hadj₂⟩ := fig1Core_adj_6_13 a ha6 ha14
    refine Finset.one_lt_card.mpr ⟨Sum.inl b₁, ?_, Sum.inl b₂, ?_, fun h ↦ hbne (Sum.inl.inj h)⟩
    all_goals rw [Finset.mem_filter, mem_fig1Paths1_biUnion]
    all_goals exact ⟨fun ⟨_, _, h⟩ ↦ by obtain rfl := Sum.inl.inj h; omega,
      fig1Tree_adj_inl_inl.mpr ‹_›⟩
private lemma fig1_repairedPendantPathsStep_univ (m₁ m₂ : ℕ) :
    repairedPendantPathsStep (fig1Tree m₁ m₂) Finset.univ = fig1Paths1 m₁ m₂ := by
  ext C; rw [mem_repairedPendantPathsStep, ← mem_pendantPathsFinset,
    fig1_pendantPathsFinset_univ, fig1_repairedAttachStep_univ]
  refine ⟨And.left, fun hC ↦ ⟨hC, fun c hc q hq hadj ↦ ?_⟩⟩
  simp only [fig1Paths1, Finset.mem_insert, Finset.mem_image] at hC
  rcases hC with rfl | rfl | ⟨a, ha, rfl⟩
  · exact tailChain_exit fig1Chain1_nbrs hc (Finset.mem_sdiff.mp hq).2 hadj ▸
      mem_fig1Q1.mpr ⟨12, by decide, by decide, rfl⟩
  · exact tailChain_exit fig1Chain2_nbrs hc (Finset.mem_sdiff.mp hq).2 hadj ▸
      mem_fig1Q1.mpr ⟨7, by decide, by decide, rfl⟩
  · rw [Finset.mem_singleton.mp hc] at hadj; rcases q with b | (j | j)
    · have hb := fig1Core_adj_ge14_parent a b (mem_fig1LeafIndices.mp ha).1
        (fig1Tree_adj_inl_inl.mp hadj); exact mem_fig1Q1.mpr ⟨b, hb.1, hb.2, rfl⟩
    exacts [absurd (fig1Tree_adj_inl_inr_inl.mp hadj).1 (mem_fig1LeafIndices.mp ha).2.2,
      absurd (fig1Tree_adj_inl_inr_inr.mp hadj).1 (mem_fig1LeafIndices.mp ha).2.1]
private def fig1H2 (m₁ m₂ : ℕ) : Finset (Fig1Vert m₁ m₂) := fig1CoreH2.image Sum.inl
private lemma mem_fig1H2 {m₁ m₂ : ℕ} {v : Fig1Vert m₁ m₂} :
    v ∈ fig1H2 m₁ m₂ ↔ ∃ a : Fin 30, a.val < 6 ∧ v = Sum.inl a := by
  rw [fig1H2, Finset.mem_image]; simp only [fin30_mem_lt6, eq_comm]
private lemma fig1_levelH_two (m₁ m₂ : ℕ) :
    pendantDecompLevelH (fig1Tree m₁ m₂) 2 = fig1H2 m₁ m₂ := by
  ext v; rw [pendantDecompLevelH_succ_eq_repairedRemainStep (fig1Tree m₁ m₂) le_rfl,
    pendantDecompLevelH_one, repairedRemainStep_def, repairedPendantVertsStep_def,
    fig1_repairedPendantPathsStep_univ, fig1_repairedAttachStep_univ, Finset.mem_sdiff,
    Finset.mem_union, not_or, mem_fig1Paths1_biUnion, mem_fig1Q1, mem_fig1H2]
  simp only [Finset.mem_univ, true_and]; constructor
  · rintro ⟨h1, h2⟩; push Not at h1; obtain ⟨a, ha14, rfl⟩ := h1
    exact ⟨a, by_contra fun ha6 ↦ h2 ⟨a, by omega, ha14, rfl⟩, rfl⟩
  · rintro ⟨a, ha6, rfl⟩
    exact ⟨fun h ↦ h ⟨a, by omega, rfl⟩, fun ⟨_, _, _, h⟩ ↦ by obtain rfl := Sum.inl.inj h; omega⟩
private lemma fig1H2_degree {m₁ m₂ : ℕ} {a : Fin 30} (ha : a.val < 6) :
    ((fig1Tree m₁ m₂).induce (fig1H2 m₁ m₂ : Set (Fig1Vert m₁ m₂))).degree
        ⟨Sum.inl a, mem_fig1H2.mpr ⟨a, ha, rfl⟩⟩ =
      (fig1CoreH2.filter (fun b ↦ fig1CoreAdj a b = true)).card := by
  rw [induce_degree_eq_card_filter (mem_fig1H2.mpr ⟨a, ha, rfl⟩),
    ← Finset.card_image_of_injective _ (Sum.inl_injective (α := Fin 30) (β := Fin m₁ ⊕ Fin m₂))]
  congr 1; ext (b | k | k)
  · simp only [Finset.mem_filter, Finset.mem_image, mem_fig1H2, fin30_mem_lt6,
      fig1Tree_adj_inl_inl, Sum.inl.injEq]
    exact ⟨fun ⟨⟨_, hb, h⟩, hadj⟩ ↦ ⟨b, ⟨h ▸ hb, h ▸ hadj⟩, rfl⟩,
      fun ⟨c, ⟨hc, hadj⟩, h⟩ ↦ ⟨⟨c, hc, h.symm⟩, h ▸ hadj⟩⟩
  all_goals simp [mem_fig1H2]
private def fig1Paths2 (m₁ m₂ : ℕ) : Finset (Finset (Fig1Vert m₁ m₂)) :=
  ({2, 3, 4, 5} : Finset (Fin 30)).image (fun a ↦ ({Sum.inl a} : Finset (Fig1Vert m₁ m₂)))
private lemma biUnion_fig1Paths2 (m₁ m₂ : ℕ) :
    (fig1Paths2 m₁ m₂).biUnion id = ({2, 3, 4, 5} : Finset (Fin 30)).image Sum.inl := by
  ext x; simp [fig1Paths2]; tauto
private lemma fig1Paths2_pendant {m₁ m₂ : ℕ} {a : Fin 30} (ha2 : 2 ≤ a.val) (ha6 : a.val < 6) :
    IsPendantPath (fig1Tree m₁ m₂) (fig1H2 m₁ m₂) ({Sum.inl a} : Finset (Fig1Vert m₁ m₂)) := by
  refine isPendantPath_singleton (mem_fig1H2.mpr ⟨a, ha6, rfl⟩)
    (by rw [fig1H2_degree ha6, fig1Core_H2_deg_2_5 a ha2 ha6]) fun w hw hadj _ ↦ ?_
  obtain ⟨b, hb6, rfl⟩ := mem_fig1H2.mp (Finset.mem_sdiff.mp hw).1
  rw [fig1H2_degree hb6, fig1Core_H2_deg_lt2 b
    (fig1Core_H2_adj_2_5 a b ha2 ha6 hb6 (fig1Tree_adj_inl_inl.mp hadj))]
private lemma fig1_pendantPathsFinset_H2 (m₁ m₂ : ℕ) :
    pendantPathsFinset (fig1Tree m₁ m₂) (fig1H2 m₁ m₂) = fig1Paths2 m₁ m₂ := by
  ext C; rw [mem_pendantPathsFinset, fig1Paths2, Finset.mem_image]
  refine ⟨fun hC ↦ ?_, fun ⟨a, ha, e⟩ ↦ e ▸ (fin30_mem_2_5.mp ha).elim fig1Paths2_pendant⟩
  obtain ⟨x, hx⟩ := hC.nonempty; obtain ⟨a, ha6, rfl⟩ := mem_fig1H2.mp (hC.subset hx)
  have ha2 : 2 ≤ a.val := by_contra fun hlt2 ↦ by
    have h2 : _ ≤ 2 := hC.degree_le_two hx
    rw [fig1H2_degree ha6, fig1Core_H2_deg_lt2 a (by omega)] at h2; omega
  exact ⟨a, fin30_mem_2_5.mpr ⟨ha2, ha6⟩, by_contra fun hne ↦ Finset.disjoint_left.mp
    (hC.disjoint_of_ne (fig1Paths2_pendant ha2 ha6) (fun h ↦ hne h.symm)) hx (by simp)⟩
private lemma fig1_repairedAttachStep_H2 (m₁ m₂ : ℕ) :
    repairedAttachStep (fig1Tree m₁ m₂) (fig1H2 m₁ m₂) = {Sum.inl 0, Sum.inl 1} := by
  have hbi {x : Fig1Vert m₁ m₂} : x ∈ (fig1Paths2 m₁ m₂).biUnion id ↔
      ∃ a : Fin 30, 2 ≤ a.val ∧ a.val < 6 ∧ x = Sum.inl a := by
    rw [biUnion_fig1Paths2, Finset.mem_image]; simp only [fin30_mem_2_5, eq_comm, and_assoc]
  ext q; rw [mem_repairedAttachStep, fig1_pendantPathsFinset_H2, hbi]; constructor
  · rintro ⟨hqH, hqn, _⟩; obtain ⟨a, ha6, rfl⟩ := mem_fig1H2.mp hqH
    rcases fin30_lt2_cases (a := a) (by_contra fun h ↦ hqn ⟨a, by omega, ha6, rfl⟩) with
      rfl | rfl <;> simp
  · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    have hm {x : Fin 30} (y : Fin 30) (hy : 2 ≤ y.val ∧ y.val < 6) (hxy : fig1CoreAdj x y = true) :
        Sum.inl y ∈ ((fig1Paths2 m₁ m₂).biUnion id).filter ((fig1Tree m₁ m₂).Adj (Sum.inl x)) :=
      Finset.mem_filter.mpr ⟨hbi.mpr ⟨y, hy.1, hy.2, rfl⟩, fig1Tree_adj_inl_inl.mpr hxy⟩
    rcases hq with rfl | rfl <;> refine ⟨mem_fig1H2.mpr ⟨_, by decide, rfl⟩,
      fun ⟨_, _, _, h⟩ ↦ by obtain rfl := Sum.inl.inj h; omega, Finset.one_lt_card.mpr ?_⟩
    exacts [⟨_, hm 2 (by decide) (by decide), _, hm 3 (by decide) (by decide), by simp⟩,
      ⟨_, hm 4 (by decide) (by decide), _, hm 5 (by decide) (by decide), by simp⟩]
private lemma fig1_repairedPendantPathsStep_H2 (m₁ m₂ : ℕ) :
    repairedPendantPathsStep (fig1Tree m₁ m₂) (fig1H2 m₁ m₂) = fig1Paths2 m₁ m₂ := by
  ext C; rw [mem_repairedPendantPathsStep, ← mem_pendantPathsFinset,
    fig1_pendantPathsFinset_H2, fig1_repairedAttachStep_H2]
  refine ⟨And.left, fun hC ↦ ⟨hC, fun c hc q hq hadj ↦ ?_⟩⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨b, hb6, rfl⟩ := mem_fig1H2.mp (Finset.mem_sdiff.mp hq).1
  rw [Finset.mem_singleton.mp hc] at hadj; have h := fin30_mem_2_5.mp ha
  rcases fin30_lt2_cases (fig1Core_H2_adj_2_5 a b h.1 h.2 hb6 (fig1Tree_adj_inl_inl.mp hadj)) with
    rfl | rfl <;> simp

/-- Level 1 attachment set of `fig1Tree m₁ m₂` is `fig1Q1 m₁ m₂` (cardinality `8`). -/
theorem fig1Tree_pendantAttachAt_one (m₁ m₂ : ℕ) :
    pendantAttachAt (fig1Tree m₁ m₂) 1 = fig1Q1 m₁ m₂ := by
  rw [pendantAttachAt_succ, pendantDecompLevelH_one, fig1_repairedAttachStep_univ]
/-- Level 1 of `fig1Tree m₁ m₂` produces `16` committed maximal pendant paths. -/
theorem card_fig1Tree_pendantDecompPathsAt_one (m₁ m₂ : ℕ) :
    (pendantDecompPathsAt (fig1Tree m₁ m₂) 1).card = 16 := by
  rw [pendantDecompPathsAt_succ, pendantDecompLevelH_one,
    fig1_repairedPendantPathsStep_univ, fig1Paths1_card]
/-- Level 2 remaining vertex set of `fig1Tree m₁ m₂` is `{Sum.inl 0, ..., Sum.inl 5}`. -/
theorem fig1Tree_pendantDecompLevelH_two (m₁ m₂ : ℕ) :
    pendantDecompLevelH (fig1Tree m₁ m₂) 2 =
      {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5} := by
  rw [fig1_levelH_two, fig1H2, fig1CoreH2]; simp [Finset.image_insert]
/-- Level 2 attachment set of `fig1Tree m₁ m₂` is `{Sum.inl 0, Sum.inl 1}` (cardinality `2`). -/
theorem fig1Tree_pendantAttachAt_two (m₁ m₂ : ℕ) :
    pendantAttachAt (fig1Tree m₁ m₂) 2 = {Sum.inl 0, Sum.inl 1} := by
  rw [pendantAttachAt_succ, fig1_levelH_two, fig1_repairedAttachStep_H2]
/-- Level 2 committed maximal pendant paths of `fig1Tree m₁ m₂` are `{Sum.inl 2..5}`. -/
theorem fig1Tree_pendantDecompPathsAt_two (m₁ m₂ : ℕ) :
    pendantDecompPathsAt (fig1Tree m₁ m₂) 2 =
      {({Sum.inl 2} : Finset (Fig1Vert m₁ m₂)), {Sum.inl 3}, {Sum.inl 4}, {Sum.inl 5}} := by
  rw [pendantDecompPathsAt_succ, fig1_levelH_two, fig1_repairedPendantPathsStep_H2, fig1Paths2]
  simp [Finset.image_insert]
/-- Level 3 remaining vertex set of `fig1Tree m₁ m₂` is empty. -/
theorem fig1Tree_pendantDecompLevelH_three (m₁ m₂ : ℕ) :
    pendantDecompLevelH (fig1Tree m₁ m₂) 3 = ∅ := by
  rw [pendantDecompLevelH_succ_eq_repairedRemainStep (fig1Tree m₁ m₂) (by decide),
    fig1_levelH_two, repairedRemainStep_def, repairedPendantVertsStep_def,
    fig1_repairedPendantPathsStep_H2, fig1_repairedAttachStep_H2, biUnion_fig1Paths2,
    fig1H2, fig1CoreH2]
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨a, ha, rfl⟩ h; apply h; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Exact two-stage peeling counts for the parametric Figure 1 tree:
`|P*(T)| = 20`, `|P(T)| = 20 + m₁ + m₂`, and `|P(T)| + |P*(T)| = |V(T)| + 10`. -/
theorem pendantDecomp_fig1Tree (m₁ m₂ : ℕ) :
    (pendantDecompPaths (fig1Tree m₁ m₂)).card = 20 ∧
      (pendantDecompVerts (fig1Tree m₁ m₂)).card = 20 + m₁ + m₂ ∧
      (pendantDecompVerts (fig1Tree m₁ m₂)).card + (pendantDecompPaths (fig1Tree m₁ m₂)).card =
        Fintype.card (Fig1Vert m₁ m₂) + 10 := by
  have hT := (fig1Tree_isTree m₁ m₂).isAcyclic
  have hge3 := pendantDecomp_level_eq_empty (fig1Tree m₁ m₂) (by decide)
    (fig1Tree_pendantDecompLevelH_three m₁ m₂)
  have hle2 {α : Type} [DecidableEq α] (S : Finset α) (F : ℕ → Finset α)
      (hS : ∀ x, x ∈ S ↔ ∃ i, x ∈ F i) (hF0 : F 0 = ∅) (hFge : ∀ i, 3 ≤ i → F i = ∅) :
      S = F 1 ∪ F 2 := Finset.ext fun x ↦ (hS x).trans ⟨fun ⟨i, hi⟩ ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | h
    exacts [absurd (hF0 ▸ hi) (Finset.notMem_empty _), Finset.mem_union_left _ hi,
      Finset.mem_union_right _ hi, absurd (hFge i h ▸ hi) (Finset.notMem_empty _)],
    fun h ↦ (Finset.mem_union.mp h).elim (⟨1, ·⟩) (⟨2, ·⟩)⟩
  have hdisjP : Disjoint (pendantDecompPathsAt (fig1Tree m₁ m₂) 1)
      (pendantDecompPathsAt (fig1Tree m₁ m₂) 2) := Finset.disjoint_left.mpr fun C hC1 hC2 ↦ by
    rw [pendantDecompPathsAt_succ, pendantDecompLevelH_one,
      fig1_repairedPendantPathsStep_univ] at hC1
    rw [pendantDecompPathsAt_succ, fig1_levelH_two, fig1_repairedPendantPathsStep_H2,
      fig1Paths2, Finset.mem_image] at hC2
    obtain ⟨a, ha, rfl⟩ := hC2; have := fin30_mem_2_5.mp ha
    have hm : Sum.inl a ∈ ({Sum.inl a} : Finset (Fig1Vert m₁ m₂)) := by simp
    simp only [fig1Paths1, Finset.mem_insert, Finset.mem_image] at hC1
    rcases hC1 with h | h | ⟨b, hb, h⟩
    · rcases (mem_fig1Chain 27 Sum.inl).mp (h ▸ hm) with h' | ⟨_, h'⟩
      exacts [by have := congrArg Fin.val (Sum.inl.inj h'); omega, nomatch h']
    · rcases (mem_fig1Chain 16 Sum.inr).mp (h ▸ hm) with h' | ⟨_, h'⟩
      exacts [by have := congrArg Fin.val (Sum.inl.inj h'); omega, nomatch h']
    · have := (mem_fig1LeafIndices.mp hb).1
      have := congrArg Fin.val (Sum.inl.inj (Finset.mem_singleton.mp (h ▸ hm))); omega
  have hcardP : (pendantDecompPaths (fig1Tree m₁ m₂)).card = 20 := by
    rw [hle2 _ _ (fun _ ↦ mem_pendantDecompPaths_iff hT) (pendantDecompPathsAt_zero _)
        fun i hi ↦ (hge3 i hi).2.1, Finset.card_union_of_disjoint hdisjP,
      card_fig1Tree_pendantDecompPathsAt_one, fig1Tree_pendantDecompPathsAt_two]; simp
  have hcardQ : (pendantAttachVerts (fig1Tree m₁ m₂)).card = 10 := by
    rw [hle2 _ _ (fun _ ↦ mem_pendantAttachVerts_iff hT) (pendantAttachAt_zero _)
        fun i hi ↦ (hge3 i hi).2.2, fig1Tree_pendantAttachAt_one, fig1Tree_pendantAttachAt_two,
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨a, ha6, _, rfl⟩ := mem_fig1Q1.mp h1
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at h2
        rcases h2 with rfl | rfl <;> omega), fig1Q1_card, Finset.card_pair (by simp)]
  have hpart := (Finset.card_union_of_disjoint (disjoint_pendantDecompVerts_pendantAttachVerts
    (fig1Tree m₁ m₂))).symm.trans (by rw [pendantDecompVerts_union_pendantAttachVerts hT,
    Finset.card_univ])
  have : Fintype.card (Fig1Vert m₁ m₂) = 30 + m₁ + m₂ := by simp [Fig1Vert, add_assoc]
  exact ⟨hcardP, by omega, by omega⟩

/-- For all `m₁, m₂ : ℕ`, `sup (dFunc (fig1Tree m₁ m₂)) = Fintype.card (Fig1Vert m₁ m₂) + 10`. -/
theorem sup_dFunc_fig1Tree (m₁ m₂ : ℕ) :
    Finset.univ.sup (dFunc (fig1Tree m₁ m₂)) = Fintype.card (Fig1Vert m₁ m₂) + 10 := by
  rw [sup_dFunc_eq_card_pendantDecomp (fig1Tree_isTree m₁ m₂).isAcyclic,
    (pendantDecomp_fig1Tree m₁ m₂).2.2]

/-- Concrete Figure 1 specialization at `m₁ = m₂ = 3` (`36` vertices): `|P| = 26`, `|P*| = 20`,
and `dim = 46`. -/
theorem fig1Tree_three_three_witness :
    Fintype.card (Fig1Vert 3 3) = 36 ∧ (pendantDecompVerts (fig1Tree 3 3)).card = 26 ∧
      (pendantDecompPaths (fig1Tree 3 3)).card = 20 ∧
      (pendantDecompVerts (fig1Tree 3 3)).card + (pendantDecompPaths (fig1Tree 3 3)).card = 46 ∧
      Finset.univ.sup (dFunc (fig1Tree 3 3)) = 46 := by
  have : Fintype.card (Fig1Vert 3 3) = 36 := by simp [Fig1Vert]
  obtain ⟨_, _, _⟩ := pendantDecomp_fig1Tree 3 3; have := sup_dFunc_fig1Tree 3 3; omega

end Papers.arxiv_2305_18587
