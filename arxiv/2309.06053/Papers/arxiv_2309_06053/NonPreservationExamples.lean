module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Richard Guo, Qingyuan Zhao, "Confounder
   selection via iterative graph expansion", arXiv:2309.06053, https://arxiv.org/abs/2309.06053,
   DOI: https://doi.org/10.1214/25-aos2577. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06053.Preservation
public import Papers.arxiv_2309_06053.ArrowheadPreservation

/-!
# Counterexamples for Endpoint-Tail and Multi-Collider Non-Preservation (`Remark 3` & `Figure 2`)

This module formalizes the finite counterexample ADMGs of `Figure 2` and the negative observations
of `Remark 3` in Section 4 of `arXiv:2309.06053` (*Confounder selection via iterative graph
expansion* by F. Richard Guo and Qingyuan Zhao) under standard Lean axioms.

## Main declarations

- Explicit ADMG definitions and acyclicity proofs:
  `fig2G`, `fig2G'`, `fig2G''`, `fig2F`, `fig2F'`, `isADMG_fig2G`, `isADMG_fig2G'`,
  `isADMG_fig2G''`, `isADMG_fig2F`, `isADMG_fig2F'`.
- Exact latent-projection identifications:
  `fig2G'_matches_latentProjection`, `fig2G''_matches_latentProjection_fig2G'`,
  `fig2G''_matches_latentProjection_fig2G`, `fig2F'_matches_latentProjection`.
- Negative preservation counterexamples (`Figure 2` and `Remark 3`):
  `fig2_obs_i` (non-preservation of `unblockedTailTailPaths`),
  `fig2_obs_ii` and `remark3_not_preserve_tailHead` (non-preservation of `unblockedTailHeadPaths`),
  `fig2_obs_iii` (non-preservation of `unblockedMultiArcConfoundingPaths`).
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

section SingletonLatentProjection

private lemma latentProjection_compl_singleton_directed_adj_of_isADMG {V : Type*}
    {G : DirectedMixedGraph V} (hG : G.IsADMG) (k : V) (S : Set V) (hS : ∀ x, x ∈ S ↔ x ≠ k)
    (u v : S) :
    (G.latentProjection S).directed.Adj u v ↔
      G.directed.Adj u.1 v.1 ∨ (G.directed.Adj u.1 k ∧ G.directed.Adj k v.1) := by
  have hne_step : ∀ {a b : V}, G.directed.Adj a b → a ≠ b := fun hab heq ↦ by
    subst heq
    exact isADMG_iff_forall_not_transGen.mp hG _ (.single hab)
  have hd : ∀ {a b : V} (ha : a ≠ k) (hb : b ≠ k),
      (∃ p : G.Walk a b, 0 < p.length ∧ p.IsPath ∧ p.IsDirected ∧
        ∀ z ∈ p.interiorSupport, z ∉ S) ↔
      G.directed.Adj a b ∨ (G.directed.Adj a k ∧ G.directed.Adj k b) := by
    intro a b ha hb
    refine ⟨fun ⟨p, hl, hp, hdir, hint⟩ ↦ ?_, fun hor ↦ ?_⟩
    · cases p with
      | nil => simp at hl
      | @cons _ m _ s₁ q =>
        obtain ⟨hs₁, hq⟩ := Walk.isDirected_cons.mp hdir
        cases q with
        | nil => exact .inl hs₁.adj
        | @cons _ m₂ _ s₂ r =>
          have hm : m = k := not_not.mp ((hS m).not.mp (hint m (by simp)))
          subst m
          obtain ⟨hs₂, _⟩ := Walk.isDirected_cons.mp hq
          cases r with
          | nil => exact .inr ⟨hs₁.adj, hs₂.adj⟩
          | cons _ _ =>
            have hm₂ : m₂ = k := not_not.mp ((hS m₂).not.mp (hint m₂ (by simp)))
            subst m₂
            rw [Walk.isPath_iff, Walk.support_cons, Walk.support_cons, List.nodup_cons,
              List.nodup_cons] at hp
            exact (hp.2.1 (Walk.start_mem_support _)).elim
    · rcases hor with hab | ⟨hak, hkb⟩
      · exact ⟨.single (.fwd hab), by simp, Walk.isPath_cons_nil_iff.mpr (hne_step hab),
          by simp, by simp⟩
      · have hab : a ≠ b := fun heq ↦ by
          subst heq
          exact isADMG_iff_forall_not_transGen.mp hG a ((TransGen.single hak).tail hkb)
        refine ⟨.cons (.fwd hak) (.single (.fwd hkb)), by simp, ?_, by simp, ?_⟩
        · rw [Walk.isPath_iff, Walk.support_cons, Walk.support_cons, Walk.support_nil]
          simp [ha, hab, hb.symm]
        · intro z hz hzS
          simp only [Walk.interiorSupport_cons_cons, Walk.interiorSupport_cons_nil,
            List.mem_singleton] at hz
          exact (hS z).mp hzS hz
  rw [latentProjection_directed_adj]
  exact hd ((hS u.1).mp u.2) ((hS v.1).mp v.2)

private lemma latentProjection_compl_singleton_bidirected_adj {V : Type*}
    (k : V) (G : DirectedMixedGraph V) (S : Set V) (hS : ∀ x, x ∈ S ↔ x ≠ k) (u v : S) :
    (G.latentProjection S).bidirected.Adj u v ↔
      u.1 ≠ v.1 ∧ (G.bidirected.Adj u.1 v.1 ∨
        (G.directed.Adj k u.1 ∧ G.directed.Adj k v.1) ∨
        (G.bidirected.Adj u.1 k ∧ G.directed.Adj k v.1) ∨
        (G.directed.Adj k u.1 ∧ G.bidirected.Adj k v.1)) := by
  have hb : ∀ {a b : V} (ha : a ≠ k) (hb : b ≠ k),
      (∃ p : G.Walk a b, 0 < p.length ∧ p.IsPath ∧ p.IsColliderFree ∧
        p.hasInitHead = true ∧ p.hasTermHead = true ∧
        ∀ z ∈ p.interiorSupport, z ∉ S) ↔
      a ≠ b ∧ (G.bidirected.Adj a b ∨
        (G.directed.Adj k a ∧ G.directed.Adj k b) ∨
        (G.bidirected.Adj a k ∧ G.directed.Adj k b) ∨
        (G.directed.Adj k a ∧ G.bidirected.Adj k b)) := by
    intro a b ha hb
    refine ⟨fun ⟨p, hl, hp, hcf, hi, ht, hint⟩ ↦ ?_, fun ⟨hab, hor⟩ ↦ ?_⟩
    · refine ⟨hp.ne_of_length_pos hl, ?_⟩
      cases p with
      | nil => simp at hl
      | @cons _ m _ s₁ q =>
        rw [Walk.hasInitHead_cons] at hi
        cases q with
        | nil =>
          rw [Walk.hasTermHead_cons_nil] at ht
          exact .inl (Step.isBidir_iff_hasInitHead_and_hasTermHead.mpr ⟨hi, ht⟩).adj
        | @cons _ m₂ _ s₂ r =>
          have hm : m = k := not_not.mp ((hS m).not.mp (hint m (by simp)))
          subst m
          cases r with
          | nil =>
            rw [Walk.hasTermHead_cons_cons, Walk.hasTermHead_cons_nil] at ht
            rw [Walk.isColliderFree_iff, Walk.colliders_cons_cons] at hcf
            cases s₁ with
            | fwd _ => simp at hi
            | bwd h1 =>
              cases s₂ with
              | fwd h2 => exact .inr (.inl ⟨h1, h2⟩)
              | bwd _ => simp at ht
              | bidir h2 => exact .inr (.inr (.inr ⟨h1, h2⟩))
            | bidir h1 =>
              cases s₂ with
              | fwd h2 => exact .inr (.inr (.inl ⟨h1, h2⟩))
              | bwd _ => simp at ht
              | bidir _ => simp at hcf
          | cons _ _ =>
            have hm₂ : m₂ = k := not_not.mp ((hS m₂).not.mp (hint m₂ (by simp)))
            subst m₂
            rw [Walk.isPath_iff, Walk.support_cons, Walk.support_cons, List.nodup_cons,
              List.nodup_cons] at hp
            exact (hp.2.1 (Walk.start_mem_support _)).elim
    · have hnodup : [a, k, b].Nodup := by simp [ha, hab, hb.symm]
      have hint_k : ∀ z ∈ ([k] : List V), z ∉ S := by
        intro z hz hzS
        simp only [List.mem_singleton] at hz
        exact (hS z).mp hzS hz
      rcases hor with hab_bi | ⟨hka, hkb⟩ | ⟨hak, hkb⟩ | ⟨hka, hkb⟩
      · exact ⟨.single (.bidir hab_bi), by simp, Walk.isPath_cons_nil_iff.mpr hab,
          Walk.isColliderFree_cons_nil _, by simp, by simp, by simp⟩
      · refine ⟨.cons (.bwd hka) (.single (.fwd hkb)), by simp, Walk.isPath_iff.mpr ?_,
          Walk.isColliderFree_iff.mpr ?_, by simp, by simp, fun z hz ↦ hint_k z ?_⟩
        · simpa [Walk.support_cons, Walk.support_nil] using hnodup
        · simp [Walk.colliders_cons_cons, Walk.colliders_cons_nil]
        · simpa [Walk.interiorSupport_cons_cons, Walk.interiorSupport_cons_nil] using hz
      · refine ⟨.cons (.bidir hak) (.single (.fwd hkb)), by simp, Walk.isPath_iff.mpr ?_,
          Walk.isColliderFree_iff.mpr ?_, by simp, by simp, fun z hz ↦ hint_k z ?_⟩
        · simpa [Walk.support_cons, Walk.support_nil] using hnodup
        · simp [Walk.colliders_cons_cons, Walk.colliders_cons_nil]
        · simpa [Walk.interiorSupport_cons_cons, Walk.interiorSupport_cons_nil] using hz
      · refine ⟨.cons (.bwd hka) (.single (.bidir hkb)), by simp, Walk.isPath_iff.mpr ?_,
          Walk.isColliderFree_iff.mpr ?_, by simp, by simp, fun z hz ↦ hint_k z ?_⟩
        · simpa [Walk.support_cons, Walk.support_nil] using hnodup
        · simp [Walk.colliders_cons_cons, Walk.colliders_cons_nil]
        · simpa [Walk.interiorSupport_cons_cons, Walk.interiorSupport_cons_nil] using hz
  rw [latentProjection_bidirected_adj]
  exact hb ((hS u.1).mp u.2) ((hS v.1).mp v.2)

end SingletonLatentProjection

/-! ### `Figure 2` ADMGs and latent-projection identifications -/

section CounterexampleGraphs

/-- Six-vertex ADMG on `Fin 6` (`0 = A, 1 = B, 2 = C, 3 = D, 4 = E, 5 = F`) with directed edges
`A → E, B → F, B → D, F → A, A → C, E → C` and bidirected edge `E ↔ F`. -/
def fig2G : DirectedMixedGraph (Fin 6) where
  directed := ⟨fun u v ↦
    (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 5) ∨ (u = 1 ∧ v = 3) ∨
      (u = 5 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 4 ∧ v = 2)⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;> exact absurd h' (by decide)⟩ }

@[simp, grind =] theorem fig2G_directed_adj (u v : Fin 6) :
    fig2G.directed.Adj u v ↔
      (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 5) ∨ (u = 1 ∧ v = 3) ∨
        (u = 5 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 4 ∧ v = 2) := by rfl

@[simp, grind =] theorem fig2G_bidirected_adj (u v : Fin 6) :
    fig2G.bidirected.Adj u v ↔ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) := by rfl

/-- Five-vertex marginal ADMG on `Fin 5` (`0 = A, 1 = B, 2 = C, 3 = D, 4 = F`) obtained by
marginalizing `E` out of `fig2G`, with directed edges `F → A, B → F, B → D, A → C` and bidirected
edge `F ↔ C`. -/
def fig2G' : DirectedMixedGraph (Fin 5) where
  directed := ⟨fun u v ↦
    (u = 4 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2)⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 4)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;> exact absurd h' (by decide)⟩ }

@[simp, grind =] theorem fig2G'_directed_adj (u v : Fin 5) :
    fig2G'.directed.Adj u v ↔
      (u = 4 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2) := by rfl

@[simp, grind =] theorem fig2G'_bidirected_adj (u v : Fin 5) :
    fig2G'.bidirected.Adj u v ↔ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 4) := by rfl

/-- Four-vertex marginal ADMG on `Fin 4` (`0 = A, 1 = B, 2 = C, 3 = D`) obtained by marginalizing
`F` out of `fig2G'`, with directed edges `B → A, B → D, A → C` and bidirected edge `A ↔ C`. -/
def fig2G'' : DirectedMixedGraph (Fin 4) where
  directed := ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2)⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;> exact absurd h' (by decide)⟩ }

@[simp, grind =] theorem fig2G''_directed_adj (u v : Fin 4) :
    fig2G''.directed.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2) := by rfl

@[simp, grind =] theorem fig2G''_bidirected_adj (u v : Fin 4) :
    fig2G''.bidirected.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by rfl

/-- Five-vertex ADMG on `Fin 5` (`0 = A, 1 = B, 2 = C, 3 = D, 4 = E`) with directed edges
`D → A, E → D, D → C` and bidirected edges `D ↔ E, E ↔ B`. -/
def fig2F : DirectedMixedGraph (Fin 5) where
  directed := ⟨fun u v ↦ (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 2)⟩
  bidirected :=
    { Adj := fun u v ↦
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨h', rfl⟩ | ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;>
          exact absurd h' (by decide)⟩ }

@[simp, grind =] theorem fig2F_directed_adj (u v : Fin 5) :
    fig2F.directed.Adj u v ↔ (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by rfl

@[simp, grind =] theorem fig2F_bidirected_adj (u v : Fin 5) :
    fig2F.bidirected.Adj u v ↔
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4) := by rfl

/-- Four-vertex marginal ADMG on `Fin 4` (`0 = A, 1 = B, 2 = C, 3 = D`) obtained by marginalizing
`E` out of `fig2F`, with directed edges `D → A, D → C` and bidirected edge `D ↔ B`. -/
def fig2F' : DirectedMixedGraph (Fin 4) where
  directed := ⟨fun u v ↦ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2)⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;> exact absurd h' (by decide)⟩ }

@[simp, grind =] theorem fig2F'_directed_adj (u v : Fin 4) :
    fig2F'.directed.Adj u v ↔ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2) := by rfl

@[simp, grind =] theorem fig2F'_bidirected_adj (u v : Fin 4) :
    fig2F'.bidirected.Adj u v ↔ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := by rfl

private lemma isADMG_of_rank {n : ℕ} {G : DirectedMixedGraph (Fin n)} (f : Fin n → ℕ)
    (hstep : ∀ u v : Fin n, G.directed.Adj u v → f u < f v) : G.IsADMG := by
  rw [isADMG_iff_forall_not_transGen]
  intro v hv
  have hlt : ∀ {a b : Fin n}, TransGen G.directed.Adj a b → f a < f b := by
    intro a b ht
    induction ht with
    | single hadj => exact hstep _ _ hadj
    | tail _ hadj ih => exact ih.trans (hstep _ _ hadj)
  exact Nat.lt_irrefl _ (hlt hv)

/-- `fig2G` is an acyclic directed mixed graph. -/
theorem isADMG_fig2G : fig2G.IsADMG := by
  refine isADMG_of_rank ![2, 0, 4, 1, 3, 1] ?_
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    decide

/-- `fig2G'` is an acyclic directed mixed graph. -/
theorem isADMG_fig2G' : fig2G'.IsADMG := by
  refine isADMG_of_rank ![2, 0, 3, 1, 1] ?_
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- `fig2G''` is an acyclic directed mixed graph. -/
theorem isADMG_fig2G'' : fig2G''.IsADMG := by
  refine isADMG_of_rank ![1, 0, 2, 1] ?_
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- `fig2F` is an acyclic directed mixed graph. -/
theorem isADMG_fig2F : fig2F.IsADMG := by
  refine isADMG_of_rank ![2, 0, 2, 1, 0] ?_
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- `fig2F'` is an acyclic directed mixed graph. -/
theorem isADMG_fig2F' : fig2F'.IsADMG := by
  refine isADMG_of_rank ![1, 0, 1, 0] ?_
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Observed vertex subset `{A, B, C, D, F} = {x : Fin 6 | x ≠ 4}` for marginalizing `E = 4` out of
`fig2G`. -/
def fig2SetG' : Set (Fin 6) := {x : Fin 6 | x ≠ 4}

lemma fig2SetG'_def : fig2SetG' = {x : Fin 6 | x ≠ 4} := by rfl

@[simp, grind =] theorem mem_fig2SetG'_iff {x : Fin 6} : x ∈ fig2SetG' ↔ x ≠ 4 := by rfl

/-- Observed vertex subset `{A, B, C, D} = {x : Fin 6 | x.1 < 4}` in `Fin 6`. -/
def fig2SetG'' : Set (Fin 6) := {x : Fin 6 | x.1 < 4}

lemma fig2SetG''_def : fig2SetG'' = {x : Fin 6 | x.1 < 4} := by rfl

@[simp, grind =] theorem mem_fig2SetG''_iff {x : Fin 6} : x ∈ fig2SetG'' ↔ x.1 < 4 := by rfl

/-- Observed vertex subset `{A, B, C, D} = {x : Fin 5 | x ≠ 4}` in `Fin 5`. -/
def fig2SubSet4 : Set (Fin 5) := {x : Fin 5 | x ≠ 4}

lemma fig2SubSet4_def : fig2SubSet4 = {x : Fin 5 | x ≠ 4} := by rfl

@[simp, grind =] theorem mem_fig2SubSet4_iff {x : Fin 5} : x ∈ fig2SubSet4 ↔ x ≠ 4 := by rfl

/-- Order-preserving vertex identification of `Fin 5` (`{A, B, C, D, F}`) with `fig2SetG'`. -/
def fig2MapG' (u : Fin 5) : fig2SetG' :=
  ⟨![0, 1, 2, 3, 5] u, mem_fig2SetG'_iff.mpr (by fin_cases u <;> decide)⟩

lemma fig2MapG'_def :
    fig2MapG' = fun u ↦
      ⟨![0, 1, 2, 3, 5] u, mem_fig2SetG'_iff.mpr (by fin_cases u <;> decide)⟩ := by rfl

@[simp] theorem fig2MapG'_val (u : Fin 5) : (fig2MapG' u).1 = ![0, 1, 2, 3, 5] u := by rfl

/-- Vertex identification of `Fin 4` (`{A, B, C, D}`) with `fig2SubSet4` in `Fin 5`. -/
def fig2Map4Of5 (u : Fin 4) : fig2SubSet4 :=
  ⟨⟨u.1, Nat.lt_trans u.2 (by decide)⟩, mem_fig2SubSet4_iff.mpr (by fin_cases u <;> decide)⟩

lemma fig2Map4Of5_def :
    fig2Map4Of5 = fun u ↦
      ⟨⟨u.1, Nat.lt_trans u.2 (by decide)⟩, mem_fig2SubSet4_iff.mpr (by fin_cases u <;> decide)⟩ :=
  by rfl

@[simp] theorem fig2Map4Of5_val (u : Fin 4) :
    (fig2Map4Of5 u).1 = ⟨u.1, Nat.lt_trans u.2 (by decide)⟩ := by rfl

/-- Vertex identification of `Fin 4` (`{A, B, C, D}`) with `fig2SetG''` in `Fin 6`. -/
def fig2Map4Of6 (u : Fin 4) : fig2SetG'' :=
  ⟨⟨u.1, Nat.lt_trans u.2 (by decide)⟩, mem_fig2SetG''_iff.mpr u.2⟩

lemma fig2Map4Of6_def :
    fig2Map4Of6 = fun u ↦ ⟨⟨u.1, Nat.lt_trans u.2 (by decide)⟩, mem_fig2SetG''_iff.mpr u.2⟩ := by
  rfl

@[simp] theorem fig2Map4Of6_val (u : Fin 4) :
    (fig2Map4Of6 u).1 = ⟨u.1, Nat.lt_trans u.2 (by decide)⟩ := by rfl

/-- `fig2G'` matches the latent projection `fig2G.latentProjection fig2SetG'` on both directed and
bidirected edges. -/
theorem fig2G'_matches_latentProjection (u v : Fin 5) :
    (fig2G'.directed.Adj u v ↔
        (fig2G.latentProjection fig2SetG').directed.Adj (fig2MapG' u) (fig2MapG' v)) ∧
      (fig2G'.bidirected.Adj u v ↔
        (fig2G.latentProjection fig2SetG').bidirected.Adj (fig2MapG' u) (fig2MapG' v)) := by
  refine ⟨?_, ?_⟩
  · rw [latentProjection_compl_singleton_directed_adj_of_isADMG isADMG_fig2G 4 fig2SetG'
      (fun _ ↦ mem_fig2SetG'_iff)]
    simp only [fig2G'_directed_adj, fig2G_directed_adj, fig2MapG'_val]
    fin_cases u <;> fin_cases v <;> decide
  · rw [latentProjection_compl_singleton_bidirected_adj 4 fig2G fig2SetG'
      (fun _ ↦ mem_fig2SetG'_iff)]
    simp only [fig2G'_bidirected_adj, fig2G_bidirected_adj, fig2G_directed_adj, fig2MapG'_val]
    fin_cases u <;> fin_cases v <;> simp

/-- `fig2G''` matches the latent projection `fig2G'.latentProjection fig2SubSet4` on both directed
and bidirected edges. -/
theorem fig2G''_matches_latentProjection_fig2G' (u v : Fin 4) :
    (fig2G''.directed.Adj u v ↔
        (fig2G'.latentProjection fig2SubSet4).directed.Adj (fig2Map4Of5 u) (fig2Map4Of5 v)) ∧
      (fig2G''.bidirected.Adj u v ↔
        (fig2G'.latentProjection fig2SubSet4).bidirected.Adj (fig2Map4Of5 u) (fig2Map4Of5 v)) := by
  refine ⟨?_, ?_⟩
  · rw [latentProjection_compl_singleton_directed_adj_of_isADMG isADMG_fig2G' 4 fig2SubSet4
      (fun _ ↦ mem_fig2SubSet4_iff)]
    simp only [fig2G''_directed_adj, fig2G'_directed_adj, fig2Map4Of5_val]
    fin_cases u <;> fin_cases v <;> decide
  · rw [latentProjection_compl_singleton_bidirected_adj 4 fig2G' fig2SubSet4
      (fun _ ↦ mem_fig2SubSet4_iff)]
    simp only [fig2G''_bidirected_adj, fig2G'_bidirected_adj, fig2G'_directed_adj, fig2Map4Of5_val]
    fin_cases u <;> fin_cases v <;> decide

private lemma fig2MapG'_bijective : Function.Bijective fig2MapG' := by
  refine ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;>
    simp_all [Subtype.ext_iff], fun ⟨y, hy⟩ ↦ ?_⟩
  have hy' : y ≠ 4 := mem_fig2SetG'_iff.mp hy
  fin_cases y
  · exact ⟨0, Subtype.ext rfl⟩
  · exact ⟨1, Subtype.ext rfl⟩
  · exact ⟨2, Subtype.ext rfl⟩
  · exact ⟨3, Subtype.ext rfl⟩
  · exact (hy' rfl).elim
  · exact ⟨4, Subtype.ext rfl⟩

/-- `fig2G''` matches the direct latent projection `fig2G.latentProjection fig2SetG''` onto
`{A, B, C, D}` on both directed and bidirected edges. -/
theorem fig2G''_matches_latentProjection_fig2G (u v : Fin 4) :
    (fig2G''.directed.Adj u v ↔
        (fig2G.latentProjection fig2SetG'').directed.Adj (fig2Map4Of6 u) (fig2Map4Of6 v)) ∧
      (fig2G''.bidirected.Adj u v ↔
        (fig2G.latentProjection fig2SetG'').bidirected.Adj (fig2Map4Of6 u) (fig2Map4Of6 v)) := by
  let e : Fin 5 ≃ fig2SetG' := Equiv.ofBijective fig2MapG' fig2MapG'_bijective
  have htr := transport_latentProjection_adj e
    (fun a b ↦ (fig2G'_matches_latentProjection a b).1)
    (fun a b ↦ (fig2G'_matches_latentProjection a b).2)
    fig2SubSet4 (fig2Map4Of5 u) (fig2Map4Of5 v)
  have himg : Subtype.val '' (e '' fig2SubSet4) = fig2SetG'' := by
    ext x
    simp only [Set.mem_image, mem_fig2SubSet4_iff, mem_fig2SetG''_iff]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hez : (e z).1 = (fig2MapG' z).1 := rfl
      rw [hez]
      fin_cases z <;> simp_all
    · fin_cases x
      · exact ⟨e 0, ⟨0, by decide, rfl⟩, rfl⟩
      · exact ⟨e 1, ⟨1, by decide, rfl⟩, rfl⟩
      · exact ⟨e 2, ⟨2, by decide, rfl⟩, rfl⟩
      · exact ⟨e 3, ⟨3, by decide, rfl⟩, rfl⟩
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
  have heu : (e (fig2Map4Of5 u).1).1 = (fig2Map4Of6 u).1 := by
    fin_cases u <;> rfl
  have hev : (e (fig2Map4Of5 v).1).1 = (fig2Map4Of6 v).1 := by
    fin_cases v <;> rfl
  obtain ⟨hd'', hb''⟩ := fig2G''_matches_latentProjection_fig2G' u v
  refine ⟨hd''.trans (htr.1.trans ?_), hb''.trans (htr.2.trans ?_)⟩
  · rw [isADMG_fig2G.latentProjection_latentProjection_directed_adj_iff]
    simp only [latentProjection_directed_adj, himg, heu, hev]
  · rw [isADMG_fig2G.latentProjection_latentProjection_bidirected_adj_iff]
    simp only [latentProjection_bidirected_adj, himg, heu, hev]

/-- `fig2F'` matches the latent projection `fig2F.latentProjection fig2SubSet4` onto `{A, B, C, D}`
on both directed and bidirected edges. -/
theorem fig2F'_matches_latentProjection (u v : Fin 4) :
    (fig2F'.directed.Adj u v ↔
        (fig2F.latentProjection fig2SubSet4).directed.Adj (fig2Map4Of5 u) (fig2Map4Of5 v)) ∧
      (fig2F'.bidirected.Adj u v ↔
        (fig2F.latentProjection fig2SubSet4).bidirected.Adj (fig2Map4Of5 u) (fig2Map4Of5 v)) := by
  refine ⟨?_, ?_⟩
  · rw [latentProjection_compl_singleton_directed_adj_of_isADMG isADMG_fig2F 4 fig2SubSet4
      (fun _ ↦ mem_fig2SubSet4_iff)]
    simp only [fig2F'_directed_adj, fig2F_directed_adj, fig2Map4Of5_val]
    fin_cases u <;> fin_cases v <;> decide
  · rw [latentProjection_compl_singleton_bidirected_adj 4 fig2F fig2SubSet4
      (fun _ ↦ mem_fig2SubSet4_iff)]
    simp only [fig2F'_bidirected_adj, fig2F_bidirected_adj, fig2F_directed_adj, fig2Map4Of5_val]
    fin_cases u <;> fin_cases v <;> decide

end CounterexampleGraphs

/-! ### Non-preservation observations (`Remark 3` and `Figure 2`) -/

section NonPreservation

private lemma fig2G''_step_from_three {y : Fin 4} (s : fig2G''.Step 3 y) : y = 1 := by
  cases s with
  | fwd h =>
    rcases (fig2G''_directed_adj 3 y).mp h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
      exact absurd h' (by decide)
  | bwd h =>
    rcases (fig2G''_directed_adj y 3).mp h with ⟨_, h'⟩ | ⟨hy, _⟩ | ⟨_, h'⟩
    · exact absurd h' (by decide)
    · exact hy
    · exact absurd h' (by decide)
  | bidir h =>
    rcases (fig2G''_bidirected_adj 3 y).mp h with ⟨h', _⟩ | ⟨h', _⟩ <;>
      exact absurd h' (by decide)

private lemma fig2G''_step_to_one {x : Fin 4} (s : fig2G''.Step x 1) :
    (x = 0 ∧ s.IsBwd) ∨ x = 3 := by
  cases s with
  | fwd h =>
    rcases (fig2G''_directed_adj x 1).mp h with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
      exact absurd h' (by decide)
  | bwd h =>
    rcases (fig2G''_directed_adj 1 x).mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h', _⟩
    · exact .inl ⟨rfl, Step.isBwd_bwd h⟩
    · exact .inr rfl
    · exact absurd h' (by decide)
  | bidir h =>
    rcases (fig2G''_bidirected_adj x 1).mp h with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
      exact absurd h' (by decide)

private lemma fig2G''_path_hasInitHead_to_one_or_three {b : Fin 4} (hb : b = 1 ∨ b = 3)
    (p : fig2G''.Walk 0 b) (hl : 0 < p.length) (hp : p.IsPath) :
    p.hasInitHead = true := by
  have h1 : ∀ (q : fig2G''.Walk 0 1), 0 < q.length → q.IsPath → q.hasInitHead = true := by
    intro q _ hqp
    have hq_rev := hqp.reverse
    cases hrev : q.reverse with
    | @cons _ m _ s r =>
      rcases fig2G''_step_to_one s.reverse with ⟨rfl, hs_bwd⟩ | rfl
      · cases r with
        | nil =>
          have hq_eq : q = Walk.single s.reverse := by
            rw [← Walk.reverse_reverse q, hrev]; simp
          rw [hq_eq, Walk.hasInitHead_cons]
          exact hs_bwd.hasInitHead
        | cons s₂ r₂ =>
          have hsub : (Walk.cons s₂ r₂).IsSubwalk q.reverse :=
            hrev ▸ Walk.isSubwalk_iff.mpr ⟨.single s, .nil, by simp⟩
          exact ((hsub.isPath hq_rev).ne_of_length_pos (by simp) rfl).elim
      · cases r with
        | @cons _ k _ s₂ r₂ =>
          have hk1 : k = 1 := fig2G''_step_from_three s₂
          subst hk1
          rw [hrev, Walk.isPath_iff, Walk.support_cons, Walk.support_cons,
            List.nodup_cons] at hq_rev
          exact (hq_rev.1 (List.mem_cons_of_mem 3 r₂.start_mem_support)).elim
  rcases hb with rfl | rfl
  · exact h1 p hl hp
  · have hp_rev := hp.reverse
    cases hrev : p.reverse with
    | @cons _ m _ s r =>
      have hm1 : m = 1 := fig2G''_step_from_three s
      subst hm1
      have hq : r.reverse.IsPath := by
        rw [Walk.isPath_reverse_iff]
        exact (Walk.isSubwalk_iff.mpr ⟨.single s, .nil, by simp⟩).isPath (hrev ▸ hp_rev)
      have hr_pos : 0 < r.reverse.length := Walk.length_pos_of_ne (by decide) r.reverse
      have hp_eq : p = r.reverse.append (.single s.reverse) := by
        rw [← Walk.reverse_reverse p, hrev]; simp
      rw [hp_eq, Walk.hasInitHead_append_of_length_pos _ hr_pos]
      exact h1 r.reverse hr_pos hq

/-- Non-preservation of ancestrally unblocked tail–tail paths (`unblockedTailTailPaths`) under
successive marginalizations `fig2G`, `fig2G'`, and `fig2G''`. -/
theorem fig2_obs_i :
    (unblockedTailTailPaths fig2G 0 1 {2}).Nonempty ∧
      (unblockedTailTailPaths fig2G' 0 1 {2}).Nonempty ∧
      unblockedTailTailPaths fig2G'' 0 1 {2} = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · let s₁ : fig2G.Step 0 4 := .fwd (by simp)
    let s₂ : fig2G.Step 4 5 := .bidir (by simp)
    let s₃ : fig2G.Step 5 1 := .bwd (by simp)
    let p : fig2G.Walk 0 1 := .cons s₁ (.cons s₂ (.single s₃))
    refine ⟨p, mem_unblockedTailTailPaths_iff.mpr ⟨mem_tailTailPaths_iff.mpr
      ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p, s₁], by simp [p, s₃]⟩, ?_⟩⟩
    rw [Walk.isAncestrallyUnblocked_iff]
    refine ⟨by simp [p, s₁, s₂, s₃], fun z hz ↦ ?_⟩
    simp only [p, s₁, s₂, s₃, Walk.colliders_cons_cons, Walk.colliders_cons_nil,
      Step.hasTermHead_fwd, Step.hasInitHead_bidir, Step.hasTermHead_bidir, Step.hasInitHead_bwd,
      Bool.and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact mem_ancestorSet_iff_reflTransGen.mpr ⟨2, rfl, .single (by simp)⟩
    · exact mem_ancestorSet_iff_reflTransGen.mpr
        ⟨2, rfl, Relation.ReflTransGen.head (b := 0) (by simp) (.single (by simp))⟩
  · let s₁ : fig2G'.Step 0 2 := .fwd (by simp)
    let s₂ : fig2G'.Step 2 4 := .bidir (by simp)
    let s₃ : fig2G'.Step 4 1 := .bwd (by simp)
    let p : fig2G'.Walk 0 1 := .cons s₁ (.cons s₂ (.single s₃))
    refine ⟨p, mem_unblockedTailTailPaths_iff.mpr ⟨mem_tailTailPaths_iff.mpr
      ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p, s₁], by simp [p, s₃]⟩, ?_⟩⟩
    rw [Walk.isAncestrallyUnblocked_iff]
    refine ⟨by simp [p, s₁, s₂, s₃], fun z hz ↦ ?_⟩
    simp only [p, s₁, s₂, s₃, Walk.colliders_cons_cons, Walk.colliders_cons_nil,
      Step.hasTermHead_fwd, Step.hasInitHead_bidir, Step.hasTermHead_bidir, Step.hasInitHead_bwd,
      Bool.and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact mem_ancestorSet_iff_reflTransGen.mpr ⟨2, rfl, .refl⟩
    · exact mem_ancestorSet_iff_reflTransGen.mpr
        ⟨2, rfl, Relation.ReflTransGen.head (b := 0) (by simp) (.single (by simp))⟩
  · ext p
    simp only [mem_unblockedTailTailPaths_iff, mem_tailTailPaths_iff, mem_empty_iff_false,
      iff_false, not_and]
    intro ⟨hl, hp, hi, _⟩ _
    rw [fig2G''_path_hasInitHead_to_one_or_three (.inl rfl) p hl hp] at hi
    exact Bool.noConfusion hi

/-- Non-preservation of ancestrally unblocked tail–head paths (`unblockedTailHeadPaths`) under
successive marginalizations `fig2G`, `fig2G'`, and `fig2G''`, where `fig2G''` instead carries an
ancestrally unblocked confounding path `A ← B → D`. -/
theorem fig2_obs_ii :
    (unblockedTailHeadPaths fig2G 0 3 {2}).Nonempty ∧
      (unblockedTailHeadPaths fig2G' 0 3 {2}).Nonempty ∧
      unblockedTailHeadPaths fig2G'' 0 3 {2} = ∅ ∧
      (unblockedConfoundingPaths fig2G'' 0 3 {2}).Nonempty := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let s₁ : fig2G.Step 0 4 := .fwd (by simp)
    let s₂ : fig2G.Step 4 5 := .bidir (by simp)
    let s₃ : fig2G.Step 5 1 := .bwd (by simp)
    let s₄ : fig2G.Step 1 3 := .fwd (by simp)
    let p : fig2G.Walk 0 3 := .cons s₁ (.cons s₂ (.cons s₃ (.single s₄)))
    refine ⟨p, mem_unblockedTailHeadPaths_iff.mpr ⟨mem_tailHeadPaths_iff.mpr
      ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p, s₁], by simp [p, s₄]⟩, ?_⟩⟩
    rw [Walk.isAncestrallyUnblocked_iff]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [p, s₁, s₂, s₃, s₄, Walk.nonColliders_cons_cons, Walk.nonColliders_cons_nil,
        Step.hasTermHead_fwd, Step.hasInitHead_bidir, Step.hasTermHead_bidir, Step.hasInitHead_bwd,
        Step.hasTermHead_bwd, Step.hasInitHead_fwd, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hz
      subst hz; decide
    · simp only [p, s₁, s₂, s₃, s₄, Walk.colliders_cons_cons, Walk.colliders_cons_nil,
        Step.hasTermHead_fwd, Step.hasInitHead_bidir, Step.hasTermHead_bidir, Step.hasInitHead_bwd,
        Step.hasTermHead_bwd, Step.hasInitHead_fwd, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact mem_ancestorSet_iff_reflTransGen.mpr ⟨2, rfl, .single (by simp)⟩
      · exact mem_ancestorSet_iff_reflTransGen.mpr
          ⟨2, rfl, Relation.ReflTransGen.head (b := 0) (by simp) (.single (by simp))⟩
  · let s₁ : fig2G'.Step 0 2 := .fwd (by simp)
    let s₂ : fig2G'.Step 2 4 := .bidir (by simp)
    let s₃ : fig2G'.Step 4 1 := .bwd (by simp)
    let s₄ : fig2G'.Step 1 3 := .fwd (by simp)
    let p : fig2G'.Walk 0 3 := .cons s₁ (.cons s₂ (.cons s₃ (.single s₄)))
    refine ⟨p, mem_unblockedTailHeadPaths_iff.mpr ⟨mem_tailHeadPaths_iff.mpr
      ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p, s₁], by simp [p, s₄]⟩, ?_⟩⟩
    rw [Walk.isAncestrallyUnblocked_iff]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [p, s₁, s₂, s₃, s₄, Walk.nonColliders_cons_cons, Walk.nonColliders_cons_nil,
        Step.hasTermHead_fwd, Step.hasInitHead_bidir, Step.hasTermHead_bidir, Step.hasInitHead_bwd,
        Step.hasTermHead_bwd, Step.hasInitHead_fwd, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hz
      subst hz; decide
    · simp only [p, s₁, s₂, s₃, s₄, Walk.colliders_cons_cons, Walk.colliders_cons_nil,
        Step.hasTermHead_fwd, Step.hasInitHead_bidir, Step.hasTermHead_bidir, Step.hasInitHead_bwd,
        Step.hasTermHead_bwd, Step.hasInitHead_fwd, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact mem_ancestorSet_iff_reflTransGen.mpr ⟨2, rfl, .refl⟩
      · exact mem_ancestorSet_iff_reflTransGen.mpr
          ⟨2, rfl, Relation.ReflTransGen.head (b := 0) (by simp) (.single (by simp))⟩
  · ext p
    simp only [mem_unblockedTailHeadPaths_iff, mem_tailHeadPaths_iff, mem_empty_iff_false,
      iff_false, not_and]
    intro ⟨hl, hp, hi, _⟩ _
    rw [fig2G''_path_hasInitHead_to_one_or_three (.inr rfl) p hl hp] at hi
    exact Bool.noConfusion hi
  · let s₁ : fig2G''.Step 0 1 := .bwd (by simp)
    let s₂ : fig2G''.Step 1 3 := .fwd (by simp)
    let p : fig2G''.Walk 0 3 := .cons s₁ (.single s₂)
    refine ⟨p, mem_unblockedConfoundingPaths_iff.mpr ⟨mem_confoundingPaths_iff.mpr
      ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p, s₁], by simp [p, s₂]⟩, ?_⟩⟩
    rw [Walk.isAncestrallyUnblocked_iff]
    refine ⟨fun z hz ↦ ?_, by simp [p, s₁, s₂]⟩
    simp only [p, s₁, s₂, Walk.nonColliders_cons_cons, Walk.nonColliders_cons_nil,
      Step.hasTermHead_bwd, Step.hasInitHead_fwd, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
      List.mem_singleton] at hz
    subst hz; decide

/-- Direct witness on `fig2G` and its latent projection `fig2G.latentProjection fig2SetG''` that
nonemptiness of `unblockedTailHeadPaths` is not preserved under marginalization. -/
theorem remark3_not_preserve_tailHead :
    (unblockedTailHeadPaths fig2G 0 3 {2}).Nonempty ∧
      unblockedTailHeadPaths (fig2G.latentProjection fig2SetG'')
        (fig2Map4Of6 0) (fig2Map4Of6 3) {x : fig2SetG'' | x.1 ∈ ({2} : Set (Fin 6))} = ∅ := by
  refine ⟨fig2_obs_ii.1, ?_⟩
  have hbij : Function.Bijective fig2Map4Of6 := by
    refine ⟨fun a b h ↦ Fin.ext (by simpa [Subtype.ext_iff] using h),
      fun ⟨y, hy⟩ ↦ ⟨⟨y.1, mem_fig2SetG''_iff.mp hy⟩, Subtype.ext (Fin.ext rfl)⟩⟩
  let e : Fin 4 ≃ fig2SetG'' := Equiv.ofBijective fig2Map4Of6 hbij
  have fd : ∀ x y, (fig2G.latentProjection fig2SetG'').directed.Adj x y →
      fig2G''.directed.Adj (e.symm x) (e.symm y) := by
    intro x y h
    rw [(fig2G''_matches_latentProjection_fig2G _ _).1]
    change (fig2G.latentProjection fig2SetG'').directed.Adj (e (e.symm x)) (e (e.symm y))
    simpa using h
  have fb : ∀ x y, (fig2G.latentProjection fig2SetG'').bidirected.Adj x y →
      fig2G''.bidirected.Adj (e.symm x) (e.symm y) := by
    intro x y h
    rw [(fig2G''_matches_latentProjection_fig2G _ _).2]
    change (fig2G.latentProjection fig2SetG'').bidirected.Adj (e (e.symm x)) (e (e.symm y))
    simpa using h
  ext q
  simp only [mem_unblockedTailHeadPaths_iff, mem_tailHeadPaths_iff, mem_empty_iff_false, iff_false,
    not_and]
  intro ⟨hl, hq_path, hi, _⟩ _
  let p₀ := mapWalkHom e.symm fd fb q
  obtain ⟨hpl, hpsupp, _, hpinit, _, _, _, _⟩ := mapWalkHom_props e.symm fd fb q
  obtain ⟨p, hpl', hpsupp', _, hpinit', _, _, _, _⟩ :=
    castWalk_exists (e.symm_apply_apply 0) (e.symm_apply_apply 3) p₀
  have hp_path : p.IsPath :=
    Walk.isPath_iff.mpr (hpsupp' ▸ hpsupp ▸ (Walk.isPath_iff.mp hq_path).map e.symm.injective)
  have hp_hi : p.hasInitHead = true :=
    fig2G''_path_hasInitHead_to_one_or_three (.inr rfl) p (hpl'.symm ▸ hpl.symm ▸ hl) hp_path
  exact Bool.noConfusion (hp_hi.symm.trans (hpinit'.trans (hpinit.trans hi)))

/-- Non-preservation of ancestrally unblocked multi-collider confounding paths
(`unblockedMultiArcConfoundingPaths`) when marginalizing `fig2F` onto `fig2F'`. -/
theorem fig2_obs_iii :
    (unblockedMultiArcConfoundingPaths fig2F 0 1 {2}).Nonempty ∧
      unblockedMultiArcConfoundingPaths fig2F' 0 1 {2} = ∅ := by
  refine ⟨?_, ?_⟩
  · let s₁ : fig2F.Step 0 3 := .bwd (by simp)
    let s₂ : fig2F.Step 3 4 := .bidir (by simp)
    let s₃ : fig2F.Step 4 1 := .bidir (by simp)
    let p : fig2F.Walk 0 1 := .cons s₁ (.cons s₂ (.single s₃))
    refine ⟨p, mem_unblockedMultiArcConfoundingPaths_iff.mpr
      ⟨mem_multiArcConfoundingPaths_iff.mpr ⟨mem_confoundingPaths_iff.mpr
        ⟨by simp [p], Walk.isPath_iff.mpr (by simp [p]), by simp [p, s₁], by simp [p, s₃]⟩,
        by simp [p, s₁, s₂, s₃]⟩, ?_⟩⟩
    rw [Walk.isAncestrallyUnblocked_iff]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [p, s₁, s₂, s₃, Walk.nonColliders_cons_cons, Walk.nonColliders_cons_nil,
        Step.hasTermHead_bwd, Step.hasInitHead_bidir, Step.hasTermHead_bidir, Bool.false_and,
        Bool.and_self, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hz
      subst hz; decide
    · simp only [p, s₁, s₂, s₃, Walk.colliders_cons_cons, Walk.colliders_cons_nil,
        Step.hasTermHead_bwd, Step.hasInitHead_bidir, Step.hasTermHead_bidir, Bool.false_and,
        Bool.and_self, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hz
      subst hz
      exact mem_ancestorSet_iff_reflTransGen.mpr
        ⟨2, rfl, Relation.ReflTransGen.head (b := 3) (by simp) (.single (by simp))⟩
  · ext p
    simp only [mem_unblockedMultiArcConfoundingPaths_iff, mem_multiArcConfoundingPaths_iff,
      mem_confoundingPaths_iff, mem_empty_iff_false, iff_false, not_and]
    intro ⟨⟨hl, hp, _, _⟩, hcol_ne⟩ _
    cases p with
    | @cons _ m _ s₁ q =>
      have hm3 : m = 3 := by
        cases s₁ with
        | fwd h =>
          rcases (fig2F'_directed_adj 0 m).mp h with ⟨h', _⟩ | ⟨h', _⟩ <;>
            exact absurd h' (by decide)
        | bwd h =>
          rcases (fig2F'_directed_adj m 0).mp h with ⟨hm, _⟩ | ⟨_, h'⟩
          · exact hm
          · exact absurd h' (by decide)
        | bidir h =>
          rcases (fig2F'_bidirected_adj 0 m).mp h with ⟨h', _⟩ | ⟨h', _⟩ <;>
            exact absurd h' (by decide)
      subst hm3
      have hs₁_term : s₁.hasTermHead = false := by
        cases s₁ with
        | fwd h =>
          rcases (fig2F'_directed_adj 0 3).mp h with ⟨h', _⟩ | ⟨h', _⟩ <;>
            exact absurd h' (by decide)
        | bwd _ => simp
        | bidir h =>
          rcases (fig2F'_bidirected_adj 0 3).mp h with ⟨h', _⟩ | ⟨h', _⟩ <;>
            exact absurd h' (by decide)
      cases q with
      | @cons _ k _ s₂ r =>
        cases r with
        | nil =>
          exact hcol_ne (by simp [Walk.colliders_cons_cons, hs₁_term])
        | @cons _ w _ s₃ r₂ =>
          have hk : k = 2 := by
            cases s₂ with
            | fwd h =>
              rcases (fig2F'_directed_adj 3 k).mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · rw [Walk.isPath_iff, Walk.support_cons, Walk.support_cons, List.nodup_cons] at hp
                exact (hp.1 (List.mem_cons_of_mem 3 (Walk.cons s₃ r₂).start_mem_support)).elim
              · rfl
            | bwd h =>
              rcases (fig2F'_directed_adj k 3).mp h with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
                exact absurd h' (by decide)
            | bidir h =>
              rcases (fig2F'_bidirected_adj 3 k).mp h with ⟨_, rfl⟩ | ⟨h', _⟩
              · have hp_sub : (Walk.cons s₃ r₂).IsSubwalk
                    (Walk.cons s₁ (Walk.cons (.bidir h) (Walk.cons s₃ r₂))) :=
                  Walk.isSubwalk_iff.mpr ⟨.cons s₁ (.single (.bidir h)), .nil, by simp⟩
                exact ((hp_sub.isPath hp).ne_of_length_pos (by simp) rfl).elim
              · exact absurd h' (by decide)
          subst hk
          have hw3 : w = 3 := by
            cases s₃ with
            | fwd h =>
              rcases (fig2F'_directed_adj 2 w).mp h with ⟨h', _⟩ | ⟨h', _⟩ <;>
                exact absurd h' (by decide)
            | bwd h =>
              rcases (fig2F'_directed_adj w 2).mp h with ⟨_, h'⟩ | ⟨hw, _⟩
              · exact absurd h' (by decide)
              · exact hw
            | bidir h =>
              rcases (fig2F'_bidirected_adj 2 w).mp h with ⟨h', _⟩ | ⟨h', _⟩ <;>
                exact absurd h' (by decide)
          subst hw3
          simp only [Walk.isPath_iff, Walk.support_cons, List.nodup_cons, List.mem_cons,
            not_or] at hp
          exact (hp.2.1.2 r₂.start_mem_support).elim

end NonPreservation

end Papers.arxiv_2309_06053
