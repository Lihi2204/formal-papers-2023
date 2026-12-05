module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Hosseini, Mehdi Alaeiyan,
   Zohreh Aliannejadi, "Classification of 3-GNDB Graphs", arXiv:2312.14835,
   https://arxiv.org/abs/2312.14835. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_14835.Classification

/-!
# Sharpness and Discrepancy Witnesses (`Counterexamples.lean`)

This module compiles zero-`sorry` witnesses illustrating the boundary hypotheses and proof
clarifications documented under `## Formalization Notes` in `Papers/arxiv_2312_14835/README.md`:

1. `isKGNDB_completeGraph_fin3_one` and `not_forall_isBipartite_of_isKGNDB_one`: the triangle
   `K₃` (`⊤ : SimpleGraph (Fin 3)`) is connected, nonempty, and `1`-GNDB with `γ = 1` (hence
   also distance-balanced and nicely distance-balanced), yet is not bipartite, confirming that
   Theorem 2.1 requires `k ≥ 2`.
2. `edgeless_fin1_vacuous_balance_not_iso_K26`: the `1`-vertex edgeless graph
   `⊥ : SimpleGraph (Fin 1)` is connected and vacuously satisfies edge-balance for `k = 3`,
   `γ = 2`, while not being isomorphic to `K_{2, 6}`, confirming the necessity of the Abstract's
   standing nonempty-graph (`G ≠ ⊥`) requirement.
3. `reversed_edge_degree_ne_three_mul_in_K13`: in `K_{1, 3}`, reversing an edge `(ℓ, c)` from
   leaf to center yields `deg(ℓ) = 1 ≠ 3 * deg(c) = 9`, confirming that `deg(a) = 3 * deg(b)`
   in Theorem 2.2 refers to the consistent orientation `|W_{ab}| = 3 |W_{ba}|` (or the
   symmetric disjunction `deg(a) = 3 * deg(b) ∨ deg(b) = 3 * deg(a)` on unoriented edges).
4. `pathGraph4`, `diam_pathGraph4_eq_three`, and `not_isThreeGNDB_pathGraph4`: the `4`-vertex
   path `P₄` of length `3` has diameter `3`, is connected and bipartite, and is not `3`-GNDB
   (formalizing the `d = 3` case on line 157 of `JART.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2312_14835

open SimpleGraph

section K3CounterexampleForKEqualOne

theorem closerSet_top_of_ne {V : Type*} {a b : V} (hab : a ≠ b) :
    closerSet (⊤ : SimpleGraph V) a b = {a} := by
  classical
  ext x
  simp only [mem_closerSet, Set.mem_singleton_iff]
  by_cases hxa : x = a
  · subst hxa
    rw [dist_self, dist_top_of_ne hab]
    simp
  · by_cases hxb : x = b
    · subst hxb
      rw [dist_self, dist_top_of_ne hab.symm]
      simp [hxa]
    · rw [dist_top_of_ne hxa, dist_top_of_ne hxb]
      simp [hxa]

/-- The complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`) is `1`-GNDB with `γ = 1`. -/
theorem isKGNDB_completeGraph_fin3_one :
    IsKGNDB (⊤ : SimpleGraph (Fin 3)) 1 1 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have hne : (⊤ : SimpleGraph (Fin 3)) ≠ ⊥ :=
    ne_bot_of_connected_nontrivial hconn
  refine ⟨hconn, hne, Nat.zero_lt_one, Nat.zero_lt_one, ?_⟩
  intro a b hab
  have hne_ab : a ≠ b := hab.ne
  left
  rw [closerSet_top_of_ne hne_ab, closerSet_top_of_ne hne_ab.symm,
    Set.ncard_singleton, Set.ncard_singleton, one_mul]
  exact ⟨rfl, rfl⟩

/-- `K₃` is also both distance-balanced (`DB`) and nicely distance-balanced (`NDB`). -/
theorem isNicelyDistanceBalanced_completeGraph_fin3 :
    IsNicelyDistanceBalanced (⊤ : SimpleGraph (Fin 3)) ∧
      IsDistanceBalanced (⊤ : SimpleGraph (Fin 3)) := by
  have hndb1 : IsNicelyDistanceBalancedWith (⊤ : SimpleGraph (Fin 3)) 1 :=
    isNicelyDistanceBalancedWith_iff_isKGNDB_one.mpr isKGNDB_completeGraph_fin3_one
  refine ⟨⟨1, hndb1⟩, hndb1.1, hndb1.2.1, fun a b hab ↦ ?_⟩
  obtain ⟨ha, hb⟩ := hndb1.2.2.2 hab
  rw [ha, hb]

/-- `K₃` (`⊤ : SimpleGraph (Fin 3)`) is not bipartite. -/
theorem not_isBipartite_completeGraph_fin3 :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  rintro ⟨c⟩
  have hadj01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have hadj02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  have hadj12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h01 : (c 0).val ≠ (c 1).val := mt Fin.ext (c.valid hadj01)
  have h02 : (c 0).val ≠ (c 2).val := mt Fin.ext (c.valid hadj02)
  have h12 : (c 1).val ≠ (c 2).val := mt Fin.ext (c.valid hadj12)
  have hc0 : (c 0).val < 2 := (c 0).isLt
  have hc1 : (c 1).val < 2 := (c 1).isLt
  have hc2 : (c 2).val < 2 := (c 2).isLt
  omega

/-- Refutation showing Theorem 2.1 fails at `k = 1` without the `2 ≤ k` hypothesis. -/
theorem not_forall_isBipartite_of_isKGNDB_one :
    ¬ (∀ (G : SimpleGraph (Fin 3)) (γ : ℕ), IsKGNDB G 1 γ → G.IsBipartite) := by
  intro hall
  exact not_isBipartite_completeGraph_fin3
    (hall (⊤ : SimpleGraph (Fin 3)) 1 isKGNDB_completeGraph_fin3_one)

end K3CounterexampleForKEqualOne

section EdgelessAndOrientationWitnesses

/-- The `1`-vertex edgeless graph `⊥ : SimpleGraph (Fin 1)` is connected and vacuously satisfies
the edge-closer condition for `k = 3, γ = 2`, yet is not isomorphic to `K_{2, 6}` (justifying
the standing `G ≠ ⊥` nonempty-graph requirement from Abstract line 58). -/
theorem edgeless_fin1_vacuous_balance_not_iso_K26 :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      (∀ ⦃a b : Fin 1⦄, (⊥ : SimpleGraph (Fin 1)).Adj a b →
        ((closerSet (⊥ : SimpleGraph (Fin 1)) a b).ncard = 6 ∧
          (closerSet (⊥ : SimpleGraph (Fin 1)) b a).ncard = 2)) ∧
      ¬ Nonempty ((⊥ : SimpleGraph (Fin 1)) ≃g completeBipartiteGraph (Fin 2) (Fin 6)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
    have huv : u = v := Subsingleton.elim u v
    subst huv
    exact Reachable.refl u
  · intro a b hab
    exact False.elim hab
  · rintro ⟨e⟩
    have hcard : Fintype.card (Fin 1) = Fintype.card (Fin 2 ⊕ Fin 6) :=
      Fintype.card_congr e.toEquiv
    norm_num at hcard

/-- In `K_{1, 3}`, a leaf-to-center ordered pair `(Sum.inr 0, Sum.inl 0)` is adjacent in a
diameter-`2` `3`-GNDB graph, satisfies `deg(inl 0) = 3 * deg(inr 0)`, and refutes the naive
orientation-insensitive reading `deg(inr 0) = 3 * deg(inl 0)` of Theorem 2.2. -/
theorem reversed_edge_degree_ne_three_mul_in_K13
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 3)).Adj] :
    let G := completeBipartiteGraph (Fin 1) (Fin 3)
    IsThreeGNDB G 1 ∧
      G.diam = 2 ∧
      G.Adj (Sum.inr 0) (Sum.inl 0) ∧
      G.degree (Sum.inl 0) = 3 * G.degree (Sum.inr 0) ∧
      G.degree (Sum.inr 0) ≠ 3 * G.degree (Sum.inl 0) := by
  dsimp only
  let G := completeBipartiteGraph (Fin 1) (Fin 3)
  have hG : IsThreeGNDB G 1 :=
    isThreeGNDB_completeBipartiteGraph (n := 1) (by decide)
  have hd : G.diam = 2 :=
    diam_completeBipartiteGraph_eq_two (k := 3) (n := 1) (by decide) (by decide)
  have hadj : G.Adj (Sum.inr 0) (Sum.inl 0) := by
    simp [G]
  have hnb_c : G.neighborSet (Sum.inl 0) = Sum.inr '' Set.univ := by
    ext x
    rcases x with a | b
    · simp [G]
    · simp [G]
  have hnb_l : G.neighborSet (Sum.inr 0) = {Sum.inl 0} := by
    ext x
    rcases x with a | b
    · have ha : a = (0 : Fin 1) := Subsingleton.elim a 0
      subst ha
      simp [G]
    · simp [G]
  have hdeg_c : G.degree (Sum.inl 0) = 3 := by
    rw [degree_eq_neighborSet_ncard, hnb_c,
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdeg_l : G.degree (Sum.inr 0) = 1 := by
    rw [degree_eq_neighborSet_ncard, hnb_l, Set.ncard_singleton]
  dsimp only [G] at hdeg_c hdeg_l
  refine ⟨hG, hd, hadj, ?_, ?_⟩
  · omega
  · omega

end EdgelessAndOrientationWitnesses

section PathGraphFourDiameterThree

/-- The `4`-vertex path graph `P₄` (path of length `3`, realizing diameter `3` on `4` vertices
in Section 2, line 157 of `JART.tex`). -/
def pathGraph4 : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

instance : DecidableRel pathGraph4.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

theorem connected_pathGraph4 : pathGraph4.Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
  have h01 : pathGraph4.Adj 0 1 := Or.inl rfl
  have h12 : pathGraph4.Adj 1 2 := Or.inl rfl
  have h23 : pathGraph4.Adj 2 3 := Or.inl rfl
  have reach0 : ∀ x : Fin 4, pathGraph4.Reachable 0 x := by
    intro x
    match x with
    | ⟨0, _⟩ => exact Reachable.refl 0
    | ⟨1, _⟩ => exact h01.reachable
    | ⟨2, _⟩ => exact h01.reachable.trans h12.reachable
    | ⟨3, _⟩ => exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact (reach0 u).symm.trans (reach0 v)

theorem isBipartite_pathGraph4 : pathGraph4.IsBipartite := by
  refine ⟨⟨fun i : Fin 4 ↦ ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩, ?_⟩⟩
  intro i j hij
  change (⟨i.val % 2, _⟩ : Fin 2) ≠ ⟨j.val % 2, _⟩
  rw [Ne, Fin.ext_iff]
  dsimp only
  rcases hij with h1 | h2
  · omega
  · omega

theorem walk_abs_diff_le_length_pathGraph4 :
    ∀ {u v : Fin 4} (p : pathGraph4.Walk u v),
      v.val ≤ u.val + p.length ∧ u.val ≤ v.val + p.length
  | _, _, Walk.nil => by
    simp
  | u, _, Walk.cons (v := x) hx rest => by
    have ih := walk_abs_diff_le_length_pathGraph4 rest
    have hx' : u.val + 1 = x.val ∨ x.val + 1 = u.val := hx
    simp only [Walk.length_cons]
    omega

theorem dist_zero_le_three_pathGraph4 (x : Fin 4) : pathGraph4.dist 0 x ≤ 3 := by
  have h01 : pathGraph4.Adj 0 1 := Or.inl rfl
  have h12 : pathGraph4.Adj 1 2 := Or.inl rfl
  have h23 : pathGraph4.Adj 2 3 := Or.inl rfl
  match x with
  | ⟨0, _⟩ =>
    change pathGraph4.dist 0 0 ≤ 3
    simp
  | ⟨1, _⟩ =>
    change pathGraph4.dist 0 1 ≤ 3
    have hle1 : pathGraph4.dist 0 1 ≤ (Walk.cons h01 Walk.nil).length :=
      dist_le (Walk.cons h01 Walk.nil)
    simp only [Walk.length_cons, Walk.length_nil] at hle1
    omega
  | ⟨2, _⟩ =>
    change pathGraph4.dist 0 2 ≤ 3
    have hle2 : pathGraph4.dist 0 2 ≤ (Walk.cons h01 (Walk.cons h12 Walk.nil)).length :=
      dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle2
    omega
  | ⟨3, _⟩ =>
    change pathGraph4.dist 0 3 ≤ 3
    have hle3 : pathGraph4.dist 0 3 ≤
        (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))).length :=
      dist_le (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil)))
    simp only [Walk.length_cons, Walk.length_nil] at hle3
    omega

theorem dist_two_le_one_of_ne_zero_pathGraph4 {x : Fin 4} (hx0 : x ≠ 0) :
    pathGraph4.dist x 2 ≤ 1 := by
  have h12 : pathGraph4.Adj 1 2 := Or.inl rfl
  have h32 : pathGraph4.Adj 3 2 := Or.inr rfl
  match x with
  | ⟨0, _⟩ =>
    exact False.elim (hx0 rfl)
  | ⟨1, _⟩ =>
    change pathGraph4.dist 1 2 ≤ 1
    rw [dist_eq_one_iff_adj.mpr h12]
  | ⟨2, _⟩ =>
    change pathGraph4.dist 2 2 ≤ 1
    simp
  | ⟨3, _⟩ =>
    change pathGraph4.dist 3 2 ≤ 1
    rw [dist_eq_one_iff_adj.mpr h32]

theorem diam_pathGraph4_eq_three : pathGraph4.diam = 3 := by
  have hd03_le : pathGraph4.dist 0 3 ≤ 3 := dist_zero_le_three_pathGraph4 3
  have hd03_ge : 3 ≤ pathGraph4.dist 0 3 := by
    obtain ⟨p, hp⟩ := connected_pathGraph4.exists_walk_length_eq_dist 0 3
    have hb := (walk_abs_diff_le_length_pathGraph4 p).1
    change 3 ≤ (0 : Fin 4).val + p.length at hb
    omega
  have hd03 : pathGraph4.dist 0 3 = 3 := by omega
  have hge3 : 3 ≤ pathGraph4.diam := by
    rw [← hd03]
    exact dist_le_diam_of_connected connected_pathGraph4 0 3
  have hle3 : pathGraph4.diam ≤ 3 := by
    have hed : pathGraph4.ediam ≤ 3 := by
      rw [ediam_le_iff]
      intro u v
      rw [← (connected_pathGraph4 u v).coe_dist_eq_edist]
      suffices h : pathGraph4.dist u v ≤ 3 by exact_mod_cast h
      by_cases hu0 : u = 0
      · subst hu0
        exact dist_zero_le_three_pathGraph4 v
      · by_cases hv0 : v = 0
        · subst hv0
          rw [dist_comm]
          exact dist_zero_le_three_pathGraph4 u
        · have hu2 : pathGraph4.dist u 2 ≤ 1 := dist_two_le_one_of_ne_zero_pathGraph4 hu0
          have h2v : pathGraph4.dist 2 v ≤ 1 := by
            rw [dist_comm]
            exact dist_two_le_one_of_ne_zero_pathGraph4 hv0
          have htri : pathGraph4.dist u v ≤ pathGraph4.dist u 2 + pathGraph4.dist 2 v :=
            connected_pathGraph4.dist_triangle
          omega
    exact ENat.toNat_le_toNat hed (ENat.natCast_ne_top 3)
  omega

/-- `P₄` (`pathGraph4`) has `4` vertices, is connected and bipartite of diameter `3`, and is not
`3`-GNDB for any `γ` (confirming Section 2, line 157 of `JART.tex`). -/
theorem not_isThreeGNDB_pathGraph4 (γ : ℕ) :
    ¬ IsThreeGNDB pathGraph4 γ := by
  intro hG
  have hcard : Fintype.card (Fin 4) = 4 * γ := hG.card_vertices_eq
  simp only [Fintype.card_fin] at hcard
  have hγ1 : γ = 1 := by omega
  subst hγ1
  have hd2 : pathGraph4.diam = 2 := hG.diam_eq_two_of_one
  rw [diam_pathGraph4_eq_three] at hd2
  omega

end PathGraphFourDiameterThree

end Papers.arxiv_2312_14835
