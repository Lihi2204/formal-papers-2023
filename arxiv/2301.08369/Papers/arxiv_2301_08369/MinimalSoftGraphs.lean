module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.CyclesAndChains
public import Papers.arxiv_2301_08369.CliquesAndMultipartite
public import Papers.arxiv_2301_08369.LandscapeCatalog

/-!
# Universal Minimal `λ`-Soft Families

Formalizes the universal minimal `λ`-soft graph theorems supporting Sections 6.4–6.9 and 6.11
(`ck.tex:1368-1520, 1568-1595`) of Caputo and Knippel, *Eigenvectors of graph Laplacians: a
landscape* (`arXiv:2301.08369v1`), under standard Lean axioms.

## Main declarations

- **Global `1`-soft minimality**: `isLambdaSoftMinimal_one_iff` proves `IsLambdaSoftMinimal G 1 ↔
  Nonempty (G ≃g SimpleGraph.pathGraph 3)` over all finite graphs.
- **Infinite cycle minimal families**: `isLambdaSoftMinimal_cycleGraph_four_mul` proves every
  `cycleGraph (4 * q)` (`1 ≤ q`) is minimal `2`-soft (specializing to `graph5_7` and `cycleGraph 8`,
  refuting global uniqueness of minimal `2`-soft graphs); `isLambdaSoftMinimal_cycleGraph_three_mul`
  proves every `cycleGraph (3 * r)` (`1 ≤ r`) is minimal `3`-soft (specializing to `graph5_2` and
  `graph6_106`).
- **Complete tripartite minimal family**: `isLambdaSoftMinimal_completeTripartite` proves every
  `K_{a,b,c}` (`1 ≤ a, b, c`) is minimal `(a + b + c)`-soft, covering all seven tripartite minimal
  generators `5.2, 5.5, 5.13, 5.15, 6.9, 6.16, 6.37`.
-/

public section

open scoped Matrix BigOperators SimpleGraph

namespace Papers.arxiv_2301_08369

/-! ### Part 1: Universal Uniqueness of Minimal `1`-Soft Graphs (`P₃`) -/

section OneSoftMinimal

private lemma fin3_pathGraph_connected_min_edges (H : (SimpleGraph.pathGraph 3).Subgraph)
    (hconn : H.coe.Connected) (hverts : H.verts = Set.univ) : H = ⊤ := by
  classical
  have hreach1 : H.coe.Reachable ⟨0, hverts ▸ Set.mem_univ 0⟩ ⟨1, hverts ▸ Set.mem_univ 1⟩ :=
    hconn _ _
  have hreach2 : H.coe.Reachable ⟨2, hverts ▸ Set.mem_univ 2⟩ ⟨1, hverts ▸ Set.mem_univ 1⟩ :=
    hconn _ _
  have h01 : H.Adj 0 1 := by
    have h1 : ∃ w : H.verts, H.coe.Adj ⟨0, hverts ▸ Set.mem_univ 0⟩ w := by
      rcases hreach1 with ⟨p⟩
      cases p with
      | cons h _ => exact ⟨_, h⟩
    obtain ⟨⟨w, hw⟩, h0w⟩ := h1
    have hpg : (SimpleGraph.pathGraph 3).Adj 0 w := H.adj_sub h0w
    have hw1 : w = 1 := by fin_cases w <;> simp_all [SimpleGraph.pathGraph_adj]
    exact hw1 ▸ h0w
  have h21 : H.Adj 2 1 := by
    have h2 : ∃ w : H.verts, H.coe.Adj ⟨2, hverts ▸ Set.mem_univ 2⟩ w := by
      rcases hreach2 with ⟨p⟩
      cases p with
      | cons h _ => exact ⟨_, h⟩
    obtain ⟨⟨w, hw⟩, h2w⟩ := h2
    have hpg : (SimpleGraph.pathGraph 3).Adj 2 w := H.adj_sub h2w
    have hw1 : w = 1 := by fin_cases w <;> simp_all [SimpleGraph.pathGraph_adj]
    exact hw1 ▸ h2w
  ext u v
  · simp [hverts]
  · refine ⟨fun h ↦ H.adj_sub h, fun h ↦ ?_⟩
    fin_cases u <;> fin_cases v
    all_goals dsimp at h ⊢
    all_goals first
      | exact h01
      | exact h01.symm
      | exact h21
      | exact h21.symm
      | (exfalso; simp [SimpleGraph.pathGraph_adj] at h)

private lemma isLapEigenvector_pathGraph_three_one :
    IsLapEigenvector (SimpleGraph.pathGraph 3) 1 ![1, 0, -1] := by
  classical
  rw [isLapEigenvector_iff]
  refine ⟨fun h0 ↦ by simpa using congr_fun h0 0, ?_⟩
  have hn0 : (SimpleGraph.pathGraph 3).neighborFinset 0 = {1} := by decide
  have hn1 : (SimpleGraph.pathGraph 3).neighborFinset 1 = {0, 2} := by decide
  have hn2 : (SimpleGraph.pathGraph 3).neighborFinset 2 = {1} := by decide
  ext i
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  fin_cases i <;> dsimp
  · rw [hn0]; simp
  · rw [hn1]; simp [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
  · rw [hn2]; simp

/-- `IsLambdaSoftMinimal` is invariant under graph isomorphism. -/
theorem IsLambdaSoftMinimal.of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : H ≃g G) {lam : ℝ}
    (h : IsLambdaSoftMinimal G lam) : IsLambdaSoftMinimal H lam := by
  classical
  rw [isLambdaSoftMinimal_iff] at h ⊢
  refine ⟨e.symm.connected_iff.mp h.1, h.2.1.of_iso e, fun K hK _ hKconn hKsoft ↦ ?_⟩
  let K' : G.Subgraph :=
    { verts := e '' K.verts
      Adj := fun a b ↦ K.Adj (e.symm a) (e.symm b)
      adj_sub := fun hadj ↦ e.symm.map_rel_iff.mp (K.adj_sub hadj)
      edge_vert := fun hadj ↦ ⟨_, K.edge_vert hadj, by simp⟩
      symm := ⟨fun _ _ ha ↦ K.adj_symm ha⟩ }
  let eK : K'.coe ≃g K.coe :=
    { toFun := fun x ↦ ⟨e.symm x.1, by rcases x.2 with ⟨b, hb, hbe⟩; simpa [← hbe] using hb⟩
      invFun := fun y ↦ ⟨e y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp)
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hKtop : K' ≠ ⊤ := by
    intro hK'
    apply hK
    ext u v
    · have hmem : e u ∈ (⊤ : G.Subgraph).verts := Set.mem_univ _
      rw [← hK'] at hmem
      rcases hmem with ⟨w, hw, hwq⟩
      simp only [SimpleGraph.Subgraph.verts_top, Set.mem_univ, iff_true]
      exact e.injective hwq ▸ hw
    · refine ⟨fun ha ↦ K.adj_sub ha, fun ha ↦ ?_⟩
      have hadjK : K'.Adj (e u) (e v) := by rw [hK']; exact e.map_rel_iff.mpr ha
      simpa [K'] using hadjK
  exact h.2.2 K' hKtop (eK.connected_iff.mpr hKconn) (hKsoft.of_iso eK)

/-- `SimpleGraph.pathGraph 3` is minimal `1`-soft. -/
theorem isLambdaSoftMinimal_pathGraph_three :
    IsLambdaSoftMinimal (SimpleGraph.pathGraph 3) 1 := by
  classical
  rw [isLambdaSoftMinimal_iff]
  refine ⟨SimpleGraph.connected_pathGraph_add_one 2,
    (isLambdaSoftGraph_iff _).mpr ⟨![1, 0, -1], isLapEigenvector_pathGraph_three_one, 1, rfl⟩, ?_⟩
  intro H hH _ hHconn hHsoft
  have h3 : 3 ≤ Fintype.card H.verts := Connected.three_le_card_of_isLambdaSoftGraph hHconn hHsoft
  have hle : Fintype.card H.verts ≤ Fintype.card (Fin 3) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hcard : Fintype.card H.verts = 3 := by simp only [Fintype.card_fin] at hle; omega
  have hverts : H.verts = Set.univ := by
    have hto : H.verts.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Set.toFinset_card, hcard, Fintype.card_fin])
    ext v; simpa using Finset.ext_iff.mp hto v
  exact hH (fin3_pathGraph_connected_min_edges H hHconn hverts)

/-- Global uniqueness of minimal `1`-soft graphs: a finite graph is minimal `1`-soft if and only
if it is isomorphic to `SimpleGraph.pathGraph 3`. -/
theorem isLambdaSoftMinimal_one_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsLambdaSoftMinimal G 1 ↔ Nonempty (G ≃g SimpleGraph.pathGraph 3) := by
  classical
  constructor
  · intro hmin
    rw [isLambdaSoftMinimal_iff] at hmin
    obtain ⟨hconn, hsoft, hno⟩ := hmin
    rcases (isLambdaSoftGraph_iff G).mp hsoft with ⟨x, hx, s₀, hxs₀⟩
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, x w₀ ≠ 0 := by
      by_contra h; push Not at h; exact hx.ne_zero (funext h)
    obtain ⟨p⟩ := hconn s₀ w₀
    have hex_edge : ∃ s u : V, G.Adj s u ∧ x s = 0 ∧ x u ≠ 0 := by
      clear hsoft hno
      induction p with
      | nil => exact absurd hxs₀ hw₀
      | @cons a b c hadj q ih =>
        by_cases hxb : x b = 0
        · exact ih hxb hw₀
        · exact ⟨a, b, hadj, hxs₀, hxb⟩
    obtain ⟨s, u, hadj_su, hxs, hxu⟩ := hex_edge
    obtain ⟨y, hy, hys, hyu_pos⟩ :
        ∃ y : V → ℝ, IsLapEigenvector G 1 y ∧ y s = 0 ∧ 0 < y u := by
      rcases lt_or_gt_of_ne hxu with hneg | hpos
      · exact ⟨-x, hx.neg, by simp [hxs], by simp [hneg]⟩
      · exact ⟨x, hx, hxs, hpos⟩
    have hsum_nb : ∑ v ∈ G.neighborFinset s, y v = 0 := by
      have heq := hy.degree_mul_sub_sum_eq s; rw [hys] at heq; linarith
    have hu_mem : u ∈ G.neighborFinset s := (G.mem_neighborFinset s u).mpr hadj_su
    obtain ⟨v, hv_mem, hyv_neg⟩ : ∃ v ∈ G.neighborFinset s, y v < 0 := by
      by_contra h; push Not at h
      have hge := Finset.single_le_sum (fun w hw ↦ h w hw) hu_mem
      linarith
    have hadj_sv : G.Adj s v := (G.mem_neighborFinset s v).mp hv_mem
    have hsu : s ≠ u := G.ne_of_adj hadj_su
    have hsv : s ≠ v := G.ne_of_adj hadj_sv
    have huv : u ≠ v := fun h ↦ by subst h; linarith
    let H : G.Subgraph :=
      { verts := {u, s, v}
        Adj := fun a b ↦ (a = s ∧ (b = u ∨ b = v)) ∨ (b = s ∧ (a = u ∨ a = v))
        adj_sub := by
          rintro a b (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
          exacts [hadj_su, hadj_sv, hadj_su.symm, hadj_sv.symm]
        edge_vert := by
          rintro a b (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> simp
        symm := ⟨by rintro a b (h | h); exacts [Or.inr h, Or.inl h]⟩ }
    let f : Fin 3 → H.verts := fun i ↦ match i with
      | 0 => ⟨u, by simp [H]⟩
      | 1 => ⟨s, by simp [H]⟩
      | 2 => ⟨v, by simp [H]⟩
    let g : H.verts → Fin 3 := fun w ↦
      if w.1 = u then 0 else if w.1 = s then 1 else 2
    let eH : SimpleGraph.pathGraph 3 ≃g H.coe :=
      { toFun := f
        invFun := g
        left_inv := fun i ↦ by
          fin_cases i
          · simp [f, g]
          · simp [f, g, hsu]
          · simp [f, g, huv.symm, hsv.symm]
        right_inv := by
          rintro ⟨w, hw⟩; simp only [H, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl | rfl
          · simp [f, g]
          · simp [f, g, hsu]
          · simp [f, g, huv.symm, hsv.symm]
        map_rel_iff' := fun {a b} ↦ by
          fin_cases a <;> fin_cases b <;>
            simp [SimpleGraph.Subgraph.coe_adj, f, H, SimpleGraph.pathGraph_adj,
              hsu, hsu.symm, hsv, hsv.symm, huv, huv.symm] }
    have hHtop : H = ⊤ := by
      by_contra hne
      exact hno H hne (eH.connected_iff.mp (SimpleGraph.connected_pathGraph_add_one 2))
        ((isLambdaSoftGraph_iff _).mpr ⟨![1, 0, -1] ∘ eH.symm,
          isLapEigenvector_pathGraph_three_one.comp_iso eH.symm, eH 1, by simp⟩)
    let eG : G ≃g H.coe :=
      { toFun := fun v ↦ ⟨v, hHtop ▸ Set.mem_univ v⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ by
          change H.Adj a b ↔ G.Adj a b; rw [hHtop]; rfl }
    exact ⟨eG.trans eH.symm⟩
  · rintro ⟨e⟩
    exact isLambdaSoftMinimal_pathGraph_three.of_iso e

end OneSoftMinimal

/-! ### Part 2: Cycle Subgraphs, `2`-Soft and `3`-Soft Minimal Families, and `C₈` -/

section CycleAndPathMinimal

private lemma pathGraph_two_eig_abs_eq (k : ℕ) {x : Fin k → ℝ}
    (hx : IsLapEigenvector (SimpleGraph.pathGraph k) 2 x) :
    ∀ j : Fin k, x j = x ⟨0, j.pos⟩ ∨ x j = -x ⟨0, j.pos⟩ := by
  classical
  intro j
  have hk : 1 ≤ k := j.pos
  have hrec0 : ∀ (h1 : 1 < k), x ⟨1, h1⟩ = -x ⟨0, hk⟩ := by
    intro h1
    have h := hx.sum_neighborFinset_sub_eq ⟨0, hk⟩
    have hnb : (SimpleGraph.pathGraph k).neighborFinset ⟨0, hk⟩ = {⟨1, h1⟩} := by
      ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hnb, Finset.sum_singleton] at h; linarith
  have hstep : ∀ (t : ℕ) (ht : t + 2 < k), x ⟨t + 2, ht⟩ = -x ⟨t, by omega⟩ := by
    intro t ht
    have h := hx.sum_neighborFinset_sub_eq ⟨t + 1, by omega⟩
    have hnb : (SimpleGraph.pathGraph k).neighborFinset ⟨t + 1, by omega⟩ =
        {⟨t, by omega⟩, ⟨t + 2, ht⟩} := by
      ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hnb, Finset.sum_pair (by simp [Fin.ext_iff])] at h; linarith
  obtain ⟨m, hm⟩ := j
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m'
    · exact Or.inl rfl
    · exact Or.inr (hrec0 hm)
    · have := ih m' (by omega) (by omega)
      rw [hstep m' hm]
      rcases this with heq | heq
      · exact Or.inr (by rw [heq])
      · exact Or.inl (by rw [heq, neg_neg])

/-- No path graph `SimpleGraph.pathGraph k` is `2`-soft. -/
theorem not_isLambdaSoftGraph_pathGraph_two (k : ℕ) :
    ¬ IsLambdaSoftGraph (SimpleGraph.pathGraph k) 2 := by
  rw [isLambdaSoftGraph_iff]
  rintro ⟨x, hx, s, hxs⟩
  apply hx.ne_zero
  funext j
  have hs := pathGraph_two_eig_abs_eq k hx s
  have hj := pathGraph_two_eig_abs_eq k hx j
  have h0 : x ⟨0, j.pos⟩ = 0 := by rcases hs with h | h <;> linarith
  rcases hj with h | h <;> simp [h, h0]

private lemma pathGraph_three_eig_cases (k : ℕ) {x : Fin k → ℝ}
    (hx : IsLapEigenvector (SimpleGraph.pathGraph k) 3 x) :
    ∀ j : Fin k, x j = x ⟨0, j.pos⟩ ∨ x j = -2 * x ⟨0, j.pos⟩ := by
  classical
  have h01 : ∀ (h1 : 1 < k), x ⟨1, h1⟩ = -2 * x ⟨0, by omega⟩ := by
    intro h1
    have h := hx.sum_neighborFinset_sub_eq ⟨0, by omega⟩
    have hnb : (SimpleGraph.pathGraph k).neighborFinset ⟨0, by omega⟩ = {⟨1, h1⟩} := by
      ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hnb, Finset.sum_singleton] at h; linarith
  have hstep : ∀ (t : ℕ) (ht : t + 2 < k),
      x ⟨t + 2, ht⟩ = -x ⟨t + 1, by omega⟩ - x ⟨t, by omega⟩ := by
    intro t ht
    have h := hx.sum_neighborFinset_sub_eq ⟨t + 1, by omega⟩
    have hnb : (SimpleGraph.pathGraph k).neighborFinset ⟨t + 1, by omega⟩ =
        {⟨t, by omega⟩, ⟨t + 2, ht⟩} := by
      ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hnb, Finset.sum_pair (by simp [Fin.ext_iff])] at h; linarith
  have hmod : ∀ (m : ℕ) (hm : m < k),
      (m % 3 = 0 → x ⟨m, hm⟩ = x ⟨0, by omega⟩) ∧
      (m % 3 = 1 → x ⟨m, hm⟩ = -2 * x ⟨0, by omega⟩) ∧
      (m % 3 = 2 → x ⟨m, hm⟩ = x ⟨0, by omega⟩) := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | m'
      · exact ⟨fun _ ↦ rfl, fun h ↦ by omega, fun h ↦ by omega⟩
      · refine ⟨fun h ↦ by omega, fun _ ↦ h01 hm, fun h ↦ by omega⟩
      · have ih1 := ih (m' + 1) (by omega) (by omega)
        have ih0 := ih m' (by omega) (by omega)
        have hs := hstep m' hm
        have hrem : m' % 3 = 0 ∨ m' % 3 = 1 ∨ m' % 3 = 2 := by omega
        rcases hrem with r0 | r1 | r2
        · refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ?_⟩
          rw [hs, ih1.2.1 (by omega), ih0.1 r0]; ring
        · refine ⟨fun _ ↦ ?_, fun h ↦ by omega, fun h ↦ by omega⟩
          rw [hs, ih1.2.2 (by omega), ih0.2.1 r1]; ring
        · refine ⟨fun h ↦ by omega, fun _ ↦ ?_, fun h ↦ by omega⟩
          rw [hs, ih1.1 (by omega), ih0.2.2 r2]; ring
  intro j
  have := hmod j.1 j.2
  have hrem : j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2 := by omega
  rcases hrem with r0 | r1 | r2
  · exact Or.inl (this.1 r0)
  · exact Or.inr (this.2.1 r1)
  · exact Or.inl (this.2.2 r2)

/-- No path graph `SimpleGraph.pathGraph k` is `3`-soft. -/
theorem not_isLambdaSoftGraph_pathGraph_three (k : ℕ) :
    ¬ IsLambdaSoftGraph (SimpleGraph.pathGraph k) 3 := by
  rw [isLambdaSoftGraph_iff]
  rintro ⟨x, hx, s, hxs⟩
  apply hx.ne_zero
  funext j
  have hs := pathGraph_three_eig_cases k hx s
  have hj := pathGraph_three_eig_cases k hx j
  have h0 : x ⟨0, j.pos⟩ = 0 := by rcases hs with h | h <;> linarith
  rcases hj with h | h <;> simp [h, h0]

/-- Every proper connected subgraph `H ≠ ⊤` of `SimpleGraph.cycleGraph n` (`3 ≤ n`) is isomorphic
to `SimpleGraph.pathGraph k` for some `1 ≤ k ≤ n`. -/
theorem exists_pathGraph_iso_of_subgraph_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {H : (SimpleGraph.cycleGraph n).Subgraph} (hH : H ≠ ⊤)
    (hconn : H.coe.Connected) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nonempty (H.coe ≃g SimpleGraph.pathGraph k) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hmiss : ∃ a : Fin n, ¬ H.Adj a (a + 1) := by
    by_cases hv : H.verts = Set.univ
    · have hex : ∃ u v : Fin n, (SimpleGraph.cycleGraph n).Adj u v ∧ ¬ H.Adj u v := by
        by_contra hall; push Not at hall; apply hH
        ext u v
        · simp [hv]
        · exact ⟨fun h ↦ H.adj_sub h, fun h ↦ hall u v h⟩
      obtain ⟨u, v, huvC, huvH⟩ := hex
      have hmem := (SimpleGraph.mem_neighborFinset (SimpleGraph.cycleGraph n) u v).mpr huvC
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [SimpleGraph.cycleGraph_neighborFinset] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨u - 1, fun h ↦ huvH (by simpa using h.symm)⟩
      · exact ⟨u, huvH⟩
    · have hex : ∃ a : Fin n, a ∉ H.verts := by
        by_contra hall; push Not at hall; apply hv; ext a; simp [hall a]
      obtain ⟨a, ha⟩ := hex
      exact ⟨a, fun h ↦ ha (H.edge_vert h)⟩
  obtain ⟨a, ha_not⟩ := hmiss
  let r₀ : Fin n := a + 1
  let f : Fin n → Fin n := fun v ↦ v - r₀
  have hf_bij : Function.Bijective f := (Equiv.subRight r₀).bijective
  have hn1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hadj_step : ∀ u v : Fin n, H.Adj u v →
      (f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val := by
    intro u v huv
    have hc := H.adj_sub huv
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hmem := (SimpleGraph.mem_neighborFinset (SimpleGraph.cycleGraph (m + 3)) u v).mpr hc
    rw [SimpleGraph.cycleGraph_neighborFinset] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hfu_lt := (f u).isLt; have hfv_lt := (f v).isLt
    rcases hmem with rfl | rfl
    · have hne0 : f u ≠ 0 := fun h ↦ by
        have hur : u = r₀ := sub_eq_zero.mp h
        have ha1 : a + 1 = u := hur.symm
        have ha0 : a = u - 1 := by rw [← ha1]; abel
        apply ha_not; rw [ha1, ha0]; exact huv.symm
      have hval : (f (u - 1)).val + 1 = (f u).val := by
        have hsub : f u = f (u - 1) + 1 := by simp [f]; abel
        rw [hsub, Fin.val_add, hn1]
        have hlt : (f (u - 1)).val < m + 2 := by
          by_contra hge
          have heq : (f (u - 1)).val = m + 2 := by omega
          have h0 : f u = 0 := Fin.ext (by
            have := congrArg Fin.val hsub; rw [Fin.val_add, hn1, heq] at this; simpa using this)
          exact hne0 h0
        rw [Nat.mod_eq_of_lt (by omega)]
      exact Or.inr hval
    · have hne0 : f (u + 1) ≠ 0 := fun h ↦ by
        have hvr : u + 1 = r₀ := sub_eq_zero.mp h
        have hau : u = a := add_right_cancel (hvr.trans (rfl : r₀ = a + 1))
        apply ha_not; rw [← hau]; exact huv
      have hval : (f u).val + 1 = (f (u + 1)).val := by
        have hsub : f (u + 1) = f u + 1 := by simp [f]; abel
        rw [hsub, Fin.val_add, hn1]
        have hlt : (f u).val < m + 2 := by
          by_contra hge
          have heq : (f u).val = m + 2 := by omega
          have h0 : f (u + 1) = 0 := Fin.ext (by
            have := congrArg Fin.val hsub; rw [Fin.val_add, hn1, heq] at this; simpa using this)
          exact hne0 h0
        rw [Nat.mod_eq_of_lt (by omega)]
      exact Or.inl hval
  let S : Finset ℕ := H.verts.toFinset.image (fun v ↦ (f v).val)
  have hS_ne : S.Nonempty := by
    obtain ⟨v₀⟩ := hconn.nonempty
    exact ⟨(f v₀.1).val, Finset.mem_image.mpr ⟨v₀.1, by simp [v₀.2], rfl⟩⟩
  let lo := S.min' hS_ne
  let hi := S.max' hS_ne
  have hlo_mem : lo ∈ S := Finset.min'_mem S hS_ne
  have hhi_mem : hi ∈ S := Finset.max'_mem S hS_ne
  have hlo_le_hi : lo ≤ hi := Finset.min'_le S hi hhi_mem
  have hhi_lt : hi < n := by
    rcases Finset.mem_image.mp hhi_mem with ⟨v, _, hv⟩; rw [← hv]; exact (f v).isLt
  have hcut : ∀ t : ℕ, lo ≤ t → t < hi →
      ∃ u v : Fin n, H.Adj u v ∧ (f u).val = t ∧ (f v).val = t + 1 := by
    intro t hlt_lo hlt_hi
    rcases Finset.mem_image.mp hlo_mem with ⟨u₀, hu₀, hfu₀⟩
    rcases Finset.mem_image.mp hhi_mem with ⟨v₀, hv₀, hfv₀⟩
    have hu₀' : u₀ ∈ H.verts := Set.mem_toFinset.mp hu₀
    have hv₀' : v₀ ∈ H.verts := Set.mem_toFinset.mp hv₀
    obtain ⟨p⟩ := hconn ⟨u₀, hu₀'⟩ ⟨v₀, hv₀'⟩
    have haux : ∀ {a b : H.verts} (q : H.coe.Walk a b),
        (f a.1).val ≤ t → t < (f b.1).val →
        ∃ u v : Fin n, H.Adj u v ∧ (f u).val = t ∧ (f v).val = t + 1 := by
      intro a b q ha hb
      induction q with
      | nil => omega
      | @cons x y z hxy q' ih =>
        have hstep := hadj_step x.1 y.1 hxy
        by_cases hy : (f y.1).val ≤ t
        · exact ih hy hb
        · rcases hstep with h1 | h2
          · have hx_eq : (f x.1).val = t := by omega
            exact ⟨x.1, y.1, hxy, hx_eq, h1.symm.trans (congrArg (· + 1) hx_eq)⟩
          · omega
    exact haux p (by change (f u₀).val ≤ t; rw [hfu₀]; exact hlt_lo)
      (by change t < (f v₀).val; rw [hfv₀]; exact hlt_hi)
  let k := hi - lo + 1
  have hk_pos : 1 ≤ k := by omega
  have hk_le : k ≤ n := by omega
  let toV : Fin k → H.verts := fun i ↦
    have hi_lt : lo + i.1 < n := by omega
    let w : Fin n := ⟨lo + i.1, hi_lt⟩ + r₀
    have hw_mem : w ∈ H.verts := by
      by_cases hhi : lo + i.1 = hi
      · rcases Finset.mem_image.mp hhi_mem with ⟨v₀, hv₀, hfv₀⟩
        have hfv : f w = f v₀ := by
          simp only [f, w]; rw [add_sub_cancel_right]; exact Fin.ext (hhi.trans hfv₀.symm)
        rw [hf_bij.1 hfv]; exact Set.mem_toFinset.mp hv₀
      · have hlt_hi : lo + i.1 < hi := by omega
        obtain ⟨u, _, huv, hu_eq, _⟩ := hcut (lo + i.1) (by omega) hlt_hi
        have hfu : f w = f u := by
          simp only [f, w]; rw [add_sub_cancel_right]; exact Fin.ext hu_eq.symm
        rw [hf_bij.1 hfu]; exact H.edge_vert huv
    ⟨w, hw_mem⟩
  have hfw : ∀ i : Fin k, (f (toV i).1).val = lo + i.1 := fun i ↦ by simp [toV, f]
  have htoV_inj : Function.Injective toV := fun i j hij ↦ by
    have h1 := hfw i; have h2 := hfw j; rw [congrArg Subtype.val hij] at h1
    exact Fin.ext (by omega)
  have htoV_surj : Function.Surjective toV := by
    rintro ⟨w, hw⟩
    have hmem : (f w).val ∈ S := Finset.mem_image.mpr ⟨w, Set.mem_toFinset.mpr hw, rfl⟩
    have hlo' : lo ≤ (f w).val := Finset.min'_le S _ hmem
    have hhi' : (f w).val ≤ hi := Finset.le_max' S _ hmem
    refine ⟨⟨(f w).val - lo, by omega⟩, Subtype.ext (hf_bij.1 ?_)⟩
    simp only [toV, f, add_sub_cancel_right]
    exact Fin.ext (by change lo + ((f w).val - lo) = (f w).val; omega)
  have hfwd : ∀ i j : Fin k, i.1 + 1 = j.1 → H.coe.Adj (toV i) (toV j) := by
    intro i j hij
    obtain ⟨u, v, huv, hu, hv⟩ := hcut (lo + i.1) (by omega) (by have := j.isLt; omega)
    have hui : (toV i).1 = u := hf_bij.1 (Fin.ext (by rw [hfw i, hu]))
    have hvj : (toV j).1 = v := hf_bij.1 (Fin.ext (by rw [hfw j, hv]; omega))
    change H.Adj (toV i).1 (toV j).1
    rwa [hui, hvj]
  let eP : SimpleGraph.pathGraph k ≃g H.coe :=
    { toEquiv := Equiv.ofBijective toV ⟨htoV_inj, htoV_surj⟩
      map_rel_iff' := by
        intro i j
        simp only [SimpleGraph.pathGraph_adj]
        constructor
        · intro h
          change H.Adj (toV i).1 (toV j).1 at h
          rcases hadj_step (toV i).1 (toV j).1 h with h1 | h2
          · left; have := hfw i; have := hfw j; omega
          · right; have := hfw i; have := hfw j; omega
        · rintro (h1 | h2)
          · exact hfwd i j h1
          · exact (hfwd j i h2).symm }
  exact ⟨k, hk_pos, hk_le, ⟨eP.symm⟩⟩

/-- Every cycle `SimpleGraph.cycleGraph (4 * q)` (`1 ≤ q`) is minimal `2`-soft. -/
theorem isLambdaSoftMinimal_cycleGraph_four_mul {q : ℕ} (hq : 1 ≤ q) :
    IsLambdaSoftMinimal (SimpleGraph.cycleGraph (4 * q)) 2 := by
  classical
  rw [isLambdaSoftMinimal_iff]
  have heig2 : cycleEigenvalue (4 * q) q = 2 := by
    rw [cycleEigenvalue_def]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (q : ℝ) * Real.pi / ((4 * q : ℕ) : ℝ) = Real.pi / 4 := by
      push_cast; field_simp [hq_ne]
    rw [harg, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨((isCycle_iff _).mp (isCycle_cycleGraph (by omega))).1,
    heig2 ▸ isLambdaSoftGraph_cycleGraph_of_lt_half (by omega) hq (by omega), ?_⟩
  intro H hH _ hHconn hHsoft
  obtain ⟨k, _, _, ⟨e⟩⟩ := exists_pathGraph_iso_of_subgraph_cycleGraph (by omega) hH hHconn
  exact not_isLambdaSoftGraph_pathGraph_two k (hHsoft.of_iso e.symm)

/-- Appendix A graph `5.7` (`C₄`) is minimal `2`-soft. -/
theorem isLambdaSoftMinimal_graph5_7 : IsLambdaSoftMinimal graph5_7 2 := by
  rw [graph5_7_eq_cycleGraph]
  simpa using isLambdaSoftMinimal_cycleGraph_four_mul (q := 1) le_rfl

/-- `SimpleGraph.cycleGraph 8` is minimal `2`-soft and not isomorphic to `cycleGraph 4`,
refuting global uniqueness of minimal `2`-soft graphs across all orders (`ck.tex:1580-1581`). -/
theorem isLambdaSoftMinimal_cycleGraph_eight_and_ne :
    IsLambdaSoftMinimal (SimpleGraph.cycleGraph 8) 2 ∧
      ¬ Nonempty (SimpleGraph.cycleGraph 8 ≃g SimpleGraph.cycleGraph 4) := by
  refine ⟨by simpa using isLambdaSoftMinimal_cycleGraph_four_mul (q := 2) (by decide), ?_⟩
  rintro ⟨e⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp at hcard

/-- Every cycle `SimpleGraph.cycleGraph (3 * r)` (`1 ≤ r`) is minimal `3`-soft. -/
theorem isLambdaSoftMinimal_cycleGraph_three_mul {r : ℕ} (hr : 1 ≤ r) :
    IsLambdaSoftMinimal (SimpleGraph.cycleGraph (3 * r)) 3 := by
  classical
  rw [isLambdaSoftMinimal_iff]
  have heig3 : cycleEigenvalue (3 * r) r = 3 := by
    rw [cycleEigenvalue_def]
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (r : ℝ) * Real.pi / ((3 * r : ℕ) : ℝ) = Real.pi / 3 := by
      push_cast; field_simp [hr_ne]
    rw [harg, Real.sin_pi_div_three]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨((isCycle_iff _).mp (isCycle_cycleGraph (by omega))).1,
    heig3 ▸ isLambdaSoftGraph_cycleGraph_of_lt_half (by omega) hr (by omega), ?_⟩
  intro H hH _ hHconn hHsoft
  obtain ⟨k, _, _, ⟨e⟩⟩ := exists_pathGraph_iso_of_subgraph_cycleGraph (by omega) hH hHconn
  exact not_isLambdaSoftGraph_pathGraph_three k (hHsoft.of_iso e.symm)

/-- Appendix A graph `5.2` (`K₃ ≃g C₃`) is minimal `3`-soft. -/
theorem isLambdaSoftMinimal_graph5_2 : IsLambdaSoftMinimal graph5_2 3 := by
  let e : graph5_2 ≃g SimpleGraph.cycleGraph 3 :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b; simp only [Equiv.refl_apply, SimpleGraph.cycleGraph_adj]
        change _ ↔ (mkFinGraph 3 (crs5Edges 1)).Adj a b; revert a b; decide }
  exact (isLambdaSoftMinimal_cycleGraph_three_mul (r := 1) le_rfl).of_iso e

/-- Appendix A graph `6.106` (`C₆`) is minimal `3`-soft. -/
theorem isLambdaSoftMinimal_graph6_106 : IsLambdaSoftMinimal graph6_106 3 := by
  rw [graph6_106_eq_cycleGraph]
  simpa using isLambdaSoftMinimal_cycleGraph_three_mul (r := 2) (by decide)

end CycleAndPathMinimal

/-! ### Part 3: Complete Tripartite Minimal `(a + b + c)`-Soft Graphs -/

section TripartiteMinimal

private lemma fin3_ne_eq_neg_add {a b c : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    c = -(a + b) := by
  revert a b c hab hca hcb; decide

/-- Every complete tripartite graph `K_{a,b,c}` (`1 ≤ a`, `1 ≤ b`, `1 ≤ c`) is minimal
`(a + b + c)`-soft (`ck.tex:371-376, 1568-1595`). -/
theorem isLambdaSoftMinimal_completeTripartite {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    IsLambdaSoftMinimal
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![a, b, c] i)))
      ((a + b + c : ℕ) : ℝ) := by
  classical
  let s : Fin 3 → ℕ := ![a, b, c]
  let V := Σ i : Fin 3, Fin (s i)
  let G : SimpleGraph V := SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (s i))
  have hs : ∀ i : Fin 3, 1 ≤ s i := fun i ↦ by fin_cases i <;> assumption
  have hsum_s : ∑ j : Fin 3, s j = a + b + c := by simp [Fin.sum_univ_three, s]
  have hcardV : Fintype.card V = a + b + c := by
    simp [V, Fintype.card_sigma, Fin.sum_univ_three, s]
  have hconn : G.Connected :=
    { nonempty := ⟨⟨0, ⟨0, ha⟩⟩⟩
      preconnected := fun u v ↦ by
        by_cases huv : u.1 = v.1
        · let w : V := ⟨u.1 + 1, ⟨0, hs (u.1 + 1)⟩⟩
          have huw : u.1 ≠ w.1 := by
            intro heq; have : (0 : Fin 3) = 1 := by simp [w] at heq
            exact absurd this (by decide)
          have hwv : w.1 ≠ v.1 := by rw [← huv]; exact huw.symm
          exact (show G.Adj u w by simpa [G] using huw).reachable.trans
            (show G.Adj w v by simpa [G] using hwv).reachable
        · exact (show G.Adj u v by simpa [G] using huv).reachable }
  have hsoft : IsLambdaSoftGraph G ((a + b + c : ℕ) : ℝ) := by
    rw [isLambdaSoftGraph_iff]
    refine ⟨multipartitePartConstVec s 1, ?_, ⟨2, ⟨0, hc⟩⟩, ?_⟩
    · simpa [hsum_s] using
        isLapEigenvector_multipartitePartConstVec hs (i := (1 : Fin 3)) (by decide)
    · simp [multipartitePartConstVec_def]
  rw [isLambdaSoftMinimal_iff]
  refine ⟨hconn, hsoft, fun H hH _ hHconn hHsoft ↦ ?_⟩
  rcases (isLambdaSoftGraph_iff _).mp hHsoft with ⟨x, hx, s₀, hxs₀⟩
  have hle_card : ((a + b + c : ℕ) : ℝ) ≤ (Fintype.card H.verts : ℝ) :=
    SimpleGraph.le_card_of_lapMatrix_eigenvector H.coe hx.ne_zero hx.mulVec_eq
  have hcard_ge : a + b + c ≤ Fintype.card H.verts := by exact_mod_cast hle_card
  have hcard_le : Fintype.card H.verts ≤ Fintype.card V :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hcard_eq : Fintype.card H.verts = Fintype.card V := by omega
  have hverts : H.verts = Set.univ := by
    have hto : H.verts.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [V, Set.toFinset_card] using hcard_eq)
    ext v; simpa using Finset.ext_iff.mp hto v
  let eH : H.spanningCoe ≃g H.coe :=
    { toFun := fun v ↦ ⟨v, hverts ▸ Set.mem_univ v⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  let y : V → ℝ := x ∘ eH
  have hy : IsLapEigenvector H.spanningCoe ((a + b + c : ℕ) : ℝ) y := hx.comp_iso eH
  have hys₀ : y s₀.1 = 0 := by
    have he : eH s₀.1 = s₀ := Subtype.ext rfl
    dsimp [y]; rw [he, hxs₀]
  have hmiss : ∃ u₀ v₀ : V, G.Adj u₀ v₀ ∧ ¬ H.Adj u₀ v₀ := by
    by_contra hall; push Not at hall; apply hH
    ext u v
    · simp [hverts]
    · exact ⟨fun h ↦ H.adj_sub h, fun h ↦ hall u v h⟩
  obtain ⟨u₀, v₀, hu₀v₀G, hu₀v₀H⟩ := hmiss
  have huv_part : u₀.1 ≠ v₀.1 := by simpa [G] using hu₀v₀G
  have huv_compl : H.spanningCoeᶜ.Adj u₀ v₀ :=
    ⟨fun h ↦ huv_part (congrArg Sigma.fst h), fun h ↦ hu₀v₀H h⟩
  have hsame_reach : ∀ u v : V, u.1 = v.1 → H.spanningCoeᶜ.Reachable u v := by
    intro u v huv
    by_cases heq : u = v
    · subst heq; exact SimpleGraph.Reachable.refl u
    · refine SimpleGraph.Adj.reachable ⟨heq, fun h ↦ ?_⟩
      exact (show u.1 ≠ v.1 by simpa [G] using H.adj_sub h) huv
  have hlam_ne : ((a + b + c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_y : ∑ v : V, y v = 0 := hy.sum_eq_zero hlam_ne
  have hcompl_lap : H.spanningCoeᶜ.lapMatrix ℝ *ᵥ y = 0 := by
    have hadd := congr_arg (· *ᵥ y) (SimpleGraph.lapMatrix_add_compl ℝ H.spanningCoe)
    rw [Matrix.add_mulVec, hy.mulVec_eq] at hadd
    have htop : (⊤ : SimpleGraph V).lapMatrix ℝ *ᵥ y = ((a + b + c : ℕ) : ℝ) • y := by
      ext v
      rw [SimpleGraph.lapMatrix_top_mulVec_apply, hsum_y, sub_zero, hcardV,
        Pi.smul_apply, smul_eq_mul]
    rw [htop] at hadd
    ext v
    have hv := congr_fun hadd v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
    change (H.spanningCoeᶜ.lapMatrix ℝ *ᵥ y) v = 0
    linarith
  have hreach_eq : ∀ u v : V, H.spanningCoeᶜ.Reachable u v → y u = y v :=
    (SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable
      (G := H.spanningCoeᶜ)).mp hcompl_lap
  let R : Finset V := Finset.univ.filter fun v : V ↦ H.spanningCoeᶜ.Reachable u₀ v
  let U : Finset V := Finset.univ.filter fun v : V ↦ ¬ H.spanningCoeᶜ.Reachable u₀ v
  have hR_u₀ : u₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u₀⟩
  have hU_part : ∀ v ∈ U, v.1 = -(u₀.1 + v₀.1) := fun v hv ↦ by
    have hnr : ¬ H.spanningCoeᶜ.Reachable u₀ v := (Finset.mem_filter.mp hv).2
    exact fin3_ne_eq_neg_add huv_part
      (fun heq ↦ hnr (hsame_reach u₀ v heq.symm))
      (fun heq ↦ hnr (huv_compl.reachable.trans (hsame_reach v₀ v heq.symm)))
  have hsum_split : ∑ v ∈ R, y v + ∑ v ∈ U, y v = 0 := by
    simpa [R, U, hsum_y] using
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
        (fun v : V ↦ H.spanningCoeᶜ.Reachable u₀ v) y
  apply hy.ne_zero
  ext v
  by_cases hsR : H.spanningCoeᶜ.Reachable u₀ s₀.1
  · have hyR : ∀ w ∈ R, y w = 0 := fun w hw ↦ by
      rw [← hreach_eq u₀ w (Finset.mem_filter.mp hw).2, hreach_eq u₀ s₀.1 hsR, hys₀]
    have hsumU : ∑ w ∈ U, y w = 0 := by
      have hsumR : ∑ w ∈ R, y w = 0 := Finset.sum_eq_zero hyR
      linarith
    by_cases hvR : H.spanningCoeᶜ.Reachable u₀ v
    · exact hyR v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR⟩)
    · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR⟩
      have hU_const : ∑ w ∈ U, y w = (U.card : ℝ) * y v := by
        calc ∑ w ∈ U, y w = ∑ _w ∈ U, y v := Finset.sum_congr rfl fun w hw ↦
              hreach_eq w v (hsame_reach w v ((hU_part w hw).trans (hU_part v hvU).symm))
          _ = (U.card : ℝ) * y v := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hU_const] at hsumU
      have hU_pos : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨v, hvU⟩).ne'
      exact (mul_eq_zero.mp hsumU).resolve_left hU_pos
  · have hsU : s₀.1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsR⟩
    have hyU : ∀ w ∈ U, y w = 0 := fun w hw ↦ by
      rw [hreach_eq w s₀.1 (hsame_reach w s₀.1 ((hU_part w hw).trans (hU_part s₀.1 hsU).symm)),
        hys₀]
    have hsumR : ∑ w ∈ R, y w = 0 := by
      have hsumU : ∑ w ∈ U, y w = 0 := Finset.sum_eq_zero hyU
      linarith
    have hR_const : ∑ w ∈ R, y w = (R.card : ℝ) * y u₀ := by
      calc ∑ w ∈ R, y w = ∑ _w ∈ R, y u₀ := Finset.sum_congr rfl fun w hw ↦
            (hreach_eq u₀ w (Finset.mem_filter.mp hw).2).symm
        _ = (R.card : ℝ) * y u₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hR_const] at hsumR
    have hR_pos : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨u₀, hR_u₀⟩).ne'
    have hyu₀ : y u₀ = 0 := (mul_eq_zero.mp hsumR).resolve_left hR_pos
    by_cases hvR : H.spanningCoeᶜ.Reachable u₀ v
    · exact (hreach_eq u₀ v hvR).symm.trans hyu₀
    · exact hyU v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR⟩)

private theorem isLambdaSoftMinimal_of_tripartite_iso {n : ℕ} (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (G : SimpleGraph (Fin n)) (lam : ℝ)
    (e : G ≃g SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![a, b, c] i)))
    (hlam : lam = ((a + b + c : ℕ) : ℝ)) :
    IsLambdaSoftMinimal G lam := by
  rw [hlam]
  exact (isLambdaSoftMinimal_completeTripartite ha hb hc).of_iso e

private def tripartiteFinIso {n : ℕ} (a b c : ℕ) (G : SimpleGraph (Fin n))
    (f : Fin n → Σ i : Fin 3, Fin (![a, b, c] i))
    (g : (Σ i : Fin 3, Fin (![a, b, c] i)) → Fin n)
    (hl : ∀ v, g (f v) = v) (hr : ∀ x, f (g x) = x)
    (hrel : ∀ u v, G.Adj u v ↔ (f u).1 ≠ (f v).1) :
    G ≃g SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![a, b, c] i)) where
  toFun := f
  invFun := g
  left_inv := hl
  right_inv := hr
  map_rel_iff' := fun {u v} ↦ (hrel u v).symm

/-- Appendix A graph `5.5` (`K_{2,1,1}`) is minimal `4`-soft. -/
theorem isLambdaSoftMinimal_graph5_5 : IsLambdaSoftMinimal graph5_5 4 :=
  isLambdaSoftMinimal_of_tripartite_iso 2 1 1 (by decide) (by decide) (by decide) graph5_5 4
    (tripartiteFinIso 2 1 1 graph5_5
      ![⟨1, ⟨0, by decide⟩⟩, ⟨0, ⟨0, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩]
      (fun x ↦ match x with
        | ⟨0, j⟩ => (![1, 3] : Fin 2 → Fin 4) j
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => 2)
      (by decide) (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl) (by decide))
    (by norm_num)

/-- Appendix A graph `5.13` (`K_{2,2,1}`) is minimal `5`-soft. -/
theorem isLambdaSoftMinimal_graph5_13 : IsLambdaSoftMinimal graph5_13 5 :=
  isLambdaSoftMinimal_of_tripartite_iso 2 2 1 (by decide) (by decide) (by decide) graph5_13 5
    (tripartiteFinIso 2 2 1 graph5_13
      ![⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩,
        ⟨0, ⟨1, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩]
      (fun x ↦ match x with
        | ⟨0, j⟩ => (![0, 3] : Fin 2 → Fin 5) j
        | ⟨1, j⟩ => (![1, 4] : Fin 2 → Fin 5) j
        | ⟨2, _⟩ => 2)
      (by decide) (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl) (by decide))
    (by norm_num)

/-- Appendix A graph `5.15` (`K_{3,1,1}`) is minimal `5`-soft. -/
theorem isLambdaSoftMinimal_graph5_15 : IsLambdaSoftMinimal graph5_15 5 :=
  isLambdaSoftMinimal_of_tripartite_iso 3 1 1 (by decide) (by decide) (by decide) graph5_15 5
    (tripartiteFinIso 3 1 1 graph5_15
      ![⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩,
        ⟨0, ⟨2, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩]
      (fun x ↦ match x with
        | ⟨0, j⟩ => (![0, 1, 3] : Fin 3 → Fin 5) j
        | ⟨1, _⟩ => 2
        | ⟨2, _⟩ => 4)
      (by decide) (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl) (by decide))
    (by norm_num)

/-- Appendix A graph `6.9` (`K_{2,2,2}`) is minimal `6`-soft. -/
theorem isLambdaSoftMinimal_graph6_9 : IsLambdaSoftMinimal graph6_9 6 :=
  isLambdaSoftMinimal_of_tripartite_iso 2 2 2 (by decide) (by decide) (by decide) graph6_9 6
    (tripartiteFinIso 2 2 2 graph6_9
      ![⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩,
        ⟨0, ⟨1, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩, ⟨2, ⟨1, by decide⟩⟩]
      (fun x ↦ match x with
        | ⟨0, j⟩ => (![0, 3] : Fin 2 → Fin 6) j
        | ⟨1, j⟩ => (![1, 4] : Fin 2 → Fin 6) j
        | ⟨2, j⟩ => (![2, 5] : Fin 2 → Fin 6) j)
      (by decide) (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl) (by decide))
    (by norm_num)

/-- Appendix A graph `6.16` (`K_{3,2,1}`) is minimal `6`-soft. -/
theorem isLambdaSoftMinimal_graph6_16 : IsLambdaSoftMinimal graph6_16 6 :=
  isLambdaSoftMinimal_of_tripartite_iso 3 2 1 (by decide) (by decide) (by decide) graph6_16 6
    (tripartiteFinIso 3 2 1 graph6_16
      ![⟨1, ⟨0, by decide⟩⟩, ⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩,
        ⟨0, ⟨1, by decide⟩⟩, ⟨2, ⟨0, by decide⟩⟩, ⟨0, ⟨2, by decide⟩⟩]
      (fun x ↦ match x with
        | ⟨0, j⟩ => (![1, 3, 5] : Fin 3 → Fin 6) j
        | ⟨1, j⟩ => (![0, 2] : Fin 2 → Fin 6) j
        | ⟨2, _⟩ => 4)
      (by decide) (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl) (by decide))
    (by norm_num)

/-- Appendix A graph `6.37` (`K_{4,1,1}`) is minimal `6`-soft. -/
theorem isLambdaSoftMinimal_graph6_37 : IsLambdaSoftMinimal graph6_37 6 :=
  isLambdaSoftMinimal_of_tripartite_iso 4 1 1 (by decide) (by decide) (by decide) graph6_37 6
    (tripartiteFinIso 4 1 1 graph6_37
      ![⟨1, ⟨0, by decide⟩⟩, ⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩,
        ⟨2, ⟨0, by decide⟩⟩, ⟨0, ⟨2, by decide⟩⟩, ⟨0, ⟨3, by decide⟩⟩]
      (fun x ↦ match x with
        | ⟨0, j⟩ => (![1, 2, 4, 5] : Fin 4 → Fin 6) j
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => 3)
      (by decide) (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl) (by decide))
    (by norm_num)

end TripartiteMinimal

end Papers.arxiv_2301_08369
