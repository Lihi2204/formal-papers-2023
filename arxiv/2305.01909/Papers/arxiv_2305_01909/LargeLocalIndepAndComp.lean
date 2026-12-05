module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Sun, "Some Ramsey-type results",
   arXiv:2305.01909 (v1), https://arxiv.org/abs/2305.01909. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01909.ForbiddenFamilies

import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Large Local Independence Number and Large Local Component Count Characterizations

Formalizes the characterizations of forbidden finite graph families $\mathcal{H}$ admitting
uniformly bounded counts of vertices with large local independence number $\alpha(N(v))$ or large
neighborhood component count $c(N(v))$, together with their $h$-index formulations and the split
join counterexample separating the two boundedness properties.

## Main declarations

- **Implication from $\alpha(N(v))$ to $c(N(v))$**:
  `bounded_large_neighborComp_of_bounded_large_localIndep`.
- **Large local independence number characterization and $h$-index**:
  `bounded_large_localIndep_iff`, `bounded_localIndep_vertexHIndex_iff`.
- **Sharp large neighborhood component count characterization and $h$-index**:
  `bounded_large_neighborComp_iff`, `bounded_neighborComp_vertexHIndex_iff`.
- **Split-join neighborhood connectivity and counterexample family**:
  `splitJoin_neighborComponentCount_le_one`, `largeNeighborCompCounterexampleFamily`,
  `largeNeighborCompCounterexampleFamily_def`, `isFamilyFree_counterexample_splitJoin`,
  `counterexample_bounded_large_neighborComp_not_localIndep`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.01909v1`):
- `main.tex:233`: uniform boundedness of vertex-parameter $h$-index (`vertexHIndex`) across
  $\mathcal{H}$-free graphs (`bounded_localIndep_vertexHIndex_iff`,
  `bounded_neighborComp_vertexHIndex_iff`).
- `main.tex:234-246, 447-469`: implication `(1) → (2)`
  (`bounded_large_neighborComp_of_bounded_large_localIndep`), equivalence `(1) ↔ (3)` with
  $\{K_{n,n}, nK_{1,n}, K_n + E_n, K_n^n\}$ (`bounded_large_localIndep_iff`), and the sharp
  equivalence for `(2)` with $\{K_{n,n}, nK_{1,n}, K_n^n\}$ (`bounded_large_neighborComp_iff`).

## Formalization Notes

In `main.tex` (`arXiv:2305.01909v1`, Theorem
`\label{finite, local stable number}`, lines 234–246 and proof lines 450–452), condition `(2)`
(uniformly bounded count of vertices with $c(N(v)) \ge c_1$) is stated to be equivalent to `(1)`
and `(3)` ($\mathcal{H} \le \{K_{n,n}, nK_{1,n}, K_n + E_n, K_n^n\}$), via the claim on line 451
that $\#\{v \in V(K_n + E_n) : c(N(v)) \ge c_1\} = n$. In fact, every vertex $v$ of the split join
$K_m + E_m$ satisfies $c(N(v)) \le 1$ (`splitJoin_neighborComponentCount_le_one`), so the family
$\mathcal{H} = \{K_{2,2}, 2K_{1,2}, K_2^2\}$ (`largeNeighborCompCounterexampleFamily`) satisfies
`(2)` while every $K_m + E_m$ is $\mathcal{H}$-free (`isFamilyFree_counterexample_splitJoin`),
refuting `(2) → (3)` and `(2) → (1)` (`counterexample_bounded_large_neighborComp_not_localIndep`).
Deleting $K_n + E_n$ yields the sharp characterization
$\mathcal{H} \le \{K_{n,n}, nK_{1,n}, K_n^n\}$ (`bounded_large_neighborComp_iff`). See
`README.md#formalization-notes` for details.
-/

public section

namespace Papers.arxiv_2305_01909

open SimpleGraph

/-! ### 1. Parameter Lower Bounds on Test Graphs and $h$-Index Bridge -/

private lemma ncard_ge_of_embedding_le {W : Type*} [Finite W] {p : W → ℕ} {n c₁ : ℕ}
    (f : Fin n ↪ W) (hf : ∀ i : Fin n, c₁ ≤ p (f i)) :
    n ≤ {w : W | c₁ ≤ p w}.ncard := by
  have hsub : f '' Set.univ ⊆ {w : W | c₁ ≤ p w} := by
    rintro _ ⟨i, -, rfl⟩
    exact hf i
  calc
    n = (Set.univ : Set (Fin n)).ncard := by simp
    _ = (f '' Set.univ).ncard := (Set.ncard_image_of_injective Set.univ f.injective).symm
    _ ≤ {w : W | c₁ ≤ p w}.ncard := Set.ncard_le_ncard hsub

private lemma le_neighborComponentCount_of_isolated_neighbors {W : Type*} [Finite W]
    {G : SimpleGraph W} {v : W} {n : ℕ} (g : Fin n ↪ W)
    (hg_adj : ∀ j : Fin n, G.Adj v (g j))
    (hg_iso : ∀ (j : Fin n) (w : W), G.Adj v w → ¬ G.Adj (g j) w) :
    n ≤ G.neighborComponentCount v := by
  rw [neighborComponentCount_def]
  let φ : Fin n → (G.induce (G.neighborSet v)).ConnectedComponent :=
    fun j ↦ (G.induce (G.neighborSet v)).connectedComponentMk ⟨g j, hg_adj j⟩
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ h
    have hreach : (G.induce (G.neighborSet v)).Reachable
        ⟨g j₁, hg_adj j₁⟩ ⟨g j₂, hg_adj j₂⟩ := ConnectedComponent.eq.mp h
    obtain ⟨p⟩ := hreach
    generalize hx : (⟨g j₁, hg_adj j₁⟩ : G.neighborSet v) = x at p
    generalize hy : (⟨g j₂, hg_adj j₂⟩ : G.neighborSet v) = y at p
    cases p with
    | nil =>
      exact g.injective (congrArg Subtype.val (hx.trans hy.symm))
    | @cons _ u _ hadj _ =>
      subst hx
      exact False.elim (hg_iso j₁ u.1 u.2 hadj)
  simpa using Nat.card_le_card_of_injective φ hφ_inj

private lemma completeBipartite_neighborComponentCount_ge (n : ℕ) (i : Fin n) :
    n ≤ (completeBipartiteGraph (Fin n) (Fin n)).neighborComponentCount (Sum.inl i) := by
  refine le_neighborComponentCount_of_isolated_neighbors
    ⟨Sum.inr, Sum.inr_injective⟩ (fun j ↦ by simp) (fun j w hw hadj ↦ ?_)
  rcases w with k | k <;> simp at hw hadj

private lemma disjointStars_neighborComponentCount_ge (n : ℕ) (i : Fin n) :
    n ≤ ((⊥ : SimpleGraph (Fin n)) □
      completeBipartiteGraph (Fin 1) (Fin n)).neighborComponentCount (i, Sum.inl 0) := by
  let emb : Fin n ↪ Fin n × (Fin 1 ⊕ Fin n) :=
    ⟨fun j ↦ (i, Sum.inr j), fun _ _ h ↦ Sum.inr.inj (Prod.mk.inj h).2⟩
  have hemb : ∀ j, emb j = (i, Sum.inr j) := fun _ ↦ rfl
  refine le_neighborComponentCount_of_isolated_neighbors emb
    (fun j ↦ by rw [hemb]; simp [boxProd_adj])
    (fun j w hw hadj ↦ ?_)
  rw [hemb] at hadj
  rcases w with ⟨i', a | k⟩ <;> simp [boxProd_adj] at hw hadj

private lemma attachPendants_top_neighborComponentCount_ge (n : ℕ) (i : Fin n) :
    n ≤ ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)).neighborComponentCount
      (Sum.inl i) := by
  have hinj : Function.Injective
      (fun j : Fin n ↦ (Sum.inr ⟨i, j⟩ : Fin n ⊕ Σ _ : Fin n, Fin n)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
  refine le_neighborComponentCount_of_isolated_neighbors ⟨_, hinj⟩
    (fun j ↦ by simp [Function.Embedding.coeFn_mk, attachPendants_adj_inl_inr])
    (fun j w hw hadj ↦ ?_)
  rcases w with i' | p
  · simp only [Function.Embedding.coeFn_mk, attachPendants_adj_inr_inl] at hadj
    subst hadj
    exact ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)).loopless.irrefl _ hw
  · simp [Function.Embedding.coeFn_mk, attachPendants_adj_inr_inr] at hadj

private lemma splitJoin_localIndep_ge (n : ℕ) (i : Fin n) :
    n ≤ (((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin n))).induce
      (((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin n))).neighborSet
        (Sum.inl i))).indepNum := by
  let S := (⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin n))
  have hadj_inr : ∀ j : Fin n, Sum.inr j ∈ S.neighborSet (Sum.inl i) :=
    fun j ↦ join_adj_inl_inr (G := (⊤ : SimpleGraph (Fin n))) (H := (⊥ : SimpleGraph (Fin n))) i j
  let emb : Fin n ↪ S.neighborSet (Sum.inl i) :=
    ⟨fun j ↦ ⟨Sum.inr j, hadj_inr j⟩, fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩
  have hind : (S.induce (S.neighborSet (Sum.inl i))).IsIndepSet
      ((Finset.univ.map emb : Finset _) : Set _) := by
    intro x hx y hy _ hadj
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    have hadj' : S.Adj (Sum.inr j₁) (Sum.inr j₂) := hadj
    exact join_adj_inr.mp hadj'
  simpa using hind.card_le_indepNum

private lemma not_isFamilyFree_of_localIndep_witness.{u} {ℋ : FinGraphFamily} {c₁ c₂ n : ℕ}
    (hc : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G → {v : V | c₁ ≤ (G.induce (G.neighborSet v)).indepNum}.ncard < c₂)
    (hc₁ : c₁ ≤ n) (hc₂ : c₂ ≤ n) {W : Type} [Fintype W] (F : SimpleGraph W)
    (f : Fin n ↪ W) (hf : ∀ i : Fin n, n ≤ (F.induce (F.neighborSet (f i))).indepNum) :
    ∃ H ∈ ℋ, H.2 ⊴ (packFinGraph F).2 := by
  refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
  let F₀ := uliftGraph.{u} F
  have e : F₀ ≃g F := uliftGraphIso.{u} F
  have hlt := hc F₀ ((isFamilyFree_congr e).mpr hfree)
  have heq : {x : ULift.{u} W | c₁ ≤ (F₀.induce (F₀.neighborSet x)).indepNum}.ncard =
      {w : W | c₁ ≤ (F.induce (F.neighborSet w)).indepNum}.ncard :=
    (ncard_setOf_le_congr e.toEquiv (fun x ↦ indepNum_induce_neighborSet_congr e x) c₁).symm
  have hge : n ≤ {w : W | c₁ ≤ (F.induce (F.neighborSet w)).indepNum}.ncard :=
    ncard_ge_of_embedding_le f (fun i ↦ hc₁.trans (hf i))
  omega

private lemma not_isFamilyFree_of_neighborComp_witness.{u} {ℋ : FinGraphFamily} {c₁ c₂ n : ℕ}
    (hc : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G → {v : V | c₁ ≤ G.neighborComponentCount v}.ncard < c₂)
    (hc₁ : c₁ ≤ n) (hc₂ : c₂ ≤ n) {W : Type} [Fintype W] (F : SimpleGraph W)
    (f : Fin n ↪ W) (hf : ∀ i : Fin n, n ≤ F.neighborComponentCount (f i)) :
    ∃ H ∈ ℋ, H.2 ⊴ (packFinGraph F).2 := by
  refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
  let F₀ := uliftGraph.{u} F
  have e : F₀ ≃g F := uliftGraphIso.{u} F
  have hlt := hc F₀ ((isFamilyFree_congr e).mpr hfree)
  have heq : {x : ULift.{u} W | c₁ ≤ F₀.neighborComponentCount x}.ncard =
      {w : W | c₁ ≤ F.neighborComponentCount w}.ncard :=
    (ncard_setOf_le_congr e.toEquiv (fun x ↦ e.neighborComponentCount_eq x) c₁).symm
  have hge : n ≤ {w : W | c₁ ≤ F.neighborComponentCount w}.ncard :=
    ncard_ge_of_embedding_le f (fun i ↦ hc₁.trans (hf i))
  omega

private lemma bounded_vertexHIndex_familyFree_iff.{u} (ℋ : FinGraphFamily)
    (p : ∀ {V : Type u} [Fintype V], SimpleGraph V → V → ℕ) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G → vertexHIndex (p G) ≤ c) ↔
      ∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        IsFamilyFree ℋ G → {v : V | c₁ ≤ p G v}.ncard < c₂ := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c + 1, c + 1, fun G hfree ↦ vertexHIndex_le_iff.mp (hc G hfree)⟩
  · rintro ⟨c₁, c₂, hc⟩
    refine ⟨c₁ + c₂, fun {V} _ G hfree ↦ vertexHIndex_le_iff.mpr ?_⟩
    have hsub : {v : V | c₁ + c₂ + 1 ≤ p G v} ⊆ {v : V | c₁ ≤ p G v} :=
      fun _ (hv : c₁ + c₂ + 1 ≤ _) ↦ show c₁ ≤ _ by omega
    exact lt_of_le_of_lt (Set.ncard_le_ncard hsub) ((hc G hfree).trans_le (by omega))

/-! ### 2. Induced-Subgraph Embedding Constructors -/

private lemma isIndContained_completeBipartite_of_embeddings {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (a b : Fin n ↪ V) (hdisj : ∀ i j : Fin n, a i ≠ b j)
    (ha : ∀ i j : Fin n, i ≠ j → ¬ G.Adj (a i) (a j))
    (hb : ∀ i j : Fin n, i ≠ j → ¬ G.Adj (b i) (b j))
    (hab : ∀ i j : Fin n, G.Adj (a i) (b j)) :
    completeBipartiteGraph (Fin n) (Fin n) ⊴ G := by
  let φ : Fin n ⊕ Fin n → V := Sum.elim a b
  have hφ_inj : Function.Injective φ := fun x y h ↦ by
    rcases x with i | i <;> rcases y with j | j
    · exact congrArg Sum.inl (a.injective h)
    · exact False.elim (hdisj i j h)
    · exact False.elim (hdisj j i h.symm)
    · exact congrArg Sum.inr (b.injective h)
  refine ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
  intro x y
  change G.Adj (φ x) (φ y) ↔ _
  rcases x with i | i <;> rcases y with j | j
  · simp only [φ, Sum.elim_inl, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl,
      Bool.false_eq_true, and_false, false_and, or_self, iff_false]
    by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _
    · exact ha i j hij
  · simp [φ, hab i j]
  · simp [φ, (hab j i).symm]
  · simp only [φ, Sum.elim_inr, completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr,
      Bool.false_eq_true, and_false, false_and, or_self, iff_false]
    by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _
    · exact hb i j hij

private lemma isIndContained_disjointStars_of_embeddings {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (c : Fin n ↪ V) (l : Fin n → Fin n ↪ V)
    (hl_inj : ∀ i₁ k₁ i₂ k₂, l i₁ k₁ = l i₂ k₂ → i₁ = i₂ ∧ k₁ = k₂)
    (hcl_ne : ∀ i j k, c i ≠ l j k)
    (hc_ind : ∀ i j : Fin n, i ≠ j → ¬ G.Adj (c i) (c j))
    (hl_ind : ∀ i₁ k₁ i₂ k₂, ¬ G.Adj (l i₁ k₁) (l i₂ k₂))
    (hcl_adj : ∀ i j k, G.Adj (c i) (l j k) ↔ i = j) :
    ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)) ⊴ G := by
  let φ : Fin n × (Fin 1 ⊕ Fin n) → V :=
    fun p ↦ Sum.elim (fun _ ↦ c p.1) (fun k ↦ l p.1 k) p.2
  have hφ_inj : Function.Injective φ := fun ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h ↦ by
    rcases s₁ with a₁ | k₁ <;> rcases s₂ with a₂ | k₂
    · exact Prod.ext (c.injective h) (congrArg Sum.inl (Subsingleton.elim a₁ a₂))
    · exact False.elim (hcl_ne i₁ i₂ k₂ h)
    · exact False.elim (hcl_ne i₂ i₁ k₁ h.symm)
    · obtain ⟨hi, hk⟩ := hl_inj i₁ k₁ i₂ k₂ h
      exact Prod.ext hi (congrArg Sum.inr hk)
  refine ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
  rintro ⟨i₁, a₁ | k₁⟩ ⟨i₂, a₂ | k₂⟩
  · change G.Adj (c i₁) (c i₂) ↔ _
    simp only [boxProd_adj, bot_adj, false_and, completeBipartiteGraph_adj, Sum.isLeft_inl,
      Sum.isRight_inl, Bool.false_eq_true, and_false, or_self, iff_false]
    by_cases hij : i₁ = i₂
    · subst hij; exact G.loopless.irrefl _
    · exact hc_ind i₁ i₂ hij
  · change G.Adj (c i₁) (l i₂ k₂) ↔ _
    simp [boxProd_adj, hcl_adj i₁ i₂ k₂]
  · change G.Adj (l i₁ k₁) (c i₂) ↔ _
    simp [boxProd_adj, adj_comm, hcl_adj i₂ i₁ k₁, eq_comm]
  · change G.Adj (l i₁ k₁) (l i₂ k₂) ↔ _
    simp [boxProd_adj, hl_ind i₁ k₁ i₂ k₂]

private lemma isIndContained_splitJoin_of_embeddings {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (a b : Fin n ↪ V) (hdisj : ∀ i j : Fin n, a i ≠ b j)
    (ha : ∀ i j : Fin n, i ≠ j → G.Adj (a i) (a j))
    (hb : ∀ i j : Fin n, ¬ G.Adj (b i) (b j))
    (hab : ∀ i j : Fin n, G.Adj (a i) (b j)) :
    ((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin n))) ⊴ G := by
  let φ : Fin n ⊕ Fin n → V := Sum.elim a b
  have hφ_inj : Function.Injective φ := fun x y h ↦ by
    rcases x with i | i <;> rcases y with j | j
    · exact congrArg Sum.inl (a.injective h)
    · exact False.elim (hdisj i j h)
    · exact False.elim (hdisj j i h.symm)
    · exact congrArg Sum.inr (b.injective h)
  refine ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
  intro x y
  change G.Adj (φ x) (φ y) ↔ _
  rcases x with i | i <;> rcases y with j | j
  · simp only [φ, Sum.elim_inl, join_adj_inl, top_adj]
    exact ⟨fun hG hij ↦ G.loopless.irrefl _ (hij ▸ hG), ha i j⟩
  · simp [φ, join_adj_inl_inr, hab i j]
  · simp [φ, join_adj_inr_inl, (hab j i).symm]
  · simp [φ, join_adj_inr, hb i j]

private lemma isIndContained_attachPendants_top_of_embeddings {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (c : Fin n ↪ V) (l : Fin n → Fin n ↪ V)
    (hl_inj : ∀ i₁ k₁ i₂ k₂, l i₁ k₁ = l i₂ k₂ → i₁ = i₂ ∧ k₁ = k₂)
    (hcl_ne : ∀ i j k, c i ≠ l j k)
    (hc_clique : ∀ i j : Fin n, i ≠ j → G.Adj (c i) (c j))
    (hl_ind : ∀ i₁ k₁ i₂ k₂, ¬ G.Adj (l i₁ k₁) (l i₂ k₂))
    (hcl_adj : ∀ i j k, G.Adj (c i) (l j k) ↔ i = j) :
    ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)) ⊴ G := by
  let φ : Fin n ⊕ (Σ _ : Fin n, Fin n) → V :=
    Sum.elim c (fun p ↦ l p.1 p.2)
  have hφ_inj : Function.Injective φ := fun x y h ↦ by
    rcases x with i₁ | ⟨i₁, k₁⟩ <;> rcases y with i₂ | ⟨i₂, k₂⟩
    · exact congrArg Sum.inl (c.injective h)
    · exact False.elim (hcl_ne i₁ i₂ k₂ h)
    · exact False.elim (hcl_ne i₂ i₁ k₁ h.symm)
    · obtain ⟨hi, hk⟩ := hl_inj i₁ k₁ i₂ k₂ h
      subst hi hk
      rfl
  refine ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
  rintro (i₁ | ⟨i₁, k₁⟩) (i₂ | ⟨i₂, k₂⟩)
  · change G.Adj (c i₁) (c i₂) ↔ _
    rw [attachPendants_adj_inl_inl, top_adj]
    exact ⟨fun hG hij ↦ G.loopless.irrefl _ (hij ▸ hG), hc_clique i₁ i₂⟩
  · change G.Adj (c i₁) (l i₂ k₂) ↔ _
    rw [attachPendants_adj_inl_inr, hcl_adj i₁ i₂ k₂]
  · change G.Adj (l i₁ k₁) (c i₂) ↔ _
    rw [attachPendants_adj_inr_inl, adj_comm, hcl_adj i₂ i₁ k₁]
  · change G.Adj (l i₁ k₁) (l i₂ k₂) ↔ _
    rw [attachPendants_adj_inr_inr]
    exact iff_false_intro (hl_ind i₁ k₁ i₂ k₂)

/-! ### 3. Shared Multipartite and Multicolor Ramsey Extraction -/

private abbrev LocalEdgeColor (n : ℕ) : Type :=
  Bool × (Fin (3 * n) → Bool) × (Fin (3 * n) → Bool)

private noncomputable def localRamseyN2 (n : ℕ) : ℕ :=
  multicolorCliqueRamsey (fun _ : LocalEdgeColor n ↦ 2 * n)

private noncomputable def localRamseyN3 (n : ℕ) : ℕ :=
  multipartiteBicliqueRamsey (localRamseyN2 n) (3 * n)

private noncomputable def localRamseyN1 (n : ℕ) : ℕ :=
  localRamseyN2 n * localRamseyN3 n + localRamseyN2 n

private lemma exists_embedding_of_not_ncard_lt {V : Type*} [Finite V] {p : V → ℕ}
    {c₁ c₂ : ℕ} (h : ¬ {v : V | c₁ ≤ p v}.ncard < c₂) :
    ∃ v : Fin c₂ ↪ V, ∀ i : Fin c₂, c₁ ≤ p (v i) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter fun w ↦ c₁ ≤ p w
  have hScard : c₂ ≤ S.card := by
    have heq : (S : Set V) = {w : V | c₁ ≤ p w} := by ext w; simp [S]
    have hncard : S.card = {w : V | c₁ ≤ p w}.ncard := by
      rw [← heq, Set.ncard_coe_finset]
    omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
  have hTfin : Fintype.card T = c₂ := (Fintype.card_coe T).trans hTcard
  let eT : Fin c₂ ≃ T := (Fintype.equivFinOfCardEq hTfin).symm
  refine ⟨eT.toEmbedding.trans (Function.Embedding.subtype _), fun i ↦ ?_⟩
  exact (Finset.mem_filter.mp (hTS (eT i).2)).2

private lemma exists_disjoint_subsets_of_large_sets {V : Type*} {N₂ N₃ : ℕ}
    (v : Fin N₂ ↪ V) (A : Fin N₂ → Finset V)
    (hA : ∀ i : Fin N₂, N₂ * N₃ + N₂ ≤ (A i).card) :
    ∃ P : Fin N₂ → Finset V,
      (∀ i, P i ⊆ A i) ∧
      (∀ i, (P i).card = N₃) ∧
      (∀ i, Disjoint (P i) (Finset.univ.map v)) ∧
      Pairwise fun i j ↦ Disjoint (P i) (P j) := by
  classical
  suffices ∀ k : ℕ, (hk : k ≤ N₂) →
      ∃ P : Fin k → Finset V,
        (∀ i : Fin k, P i ⊆ A (Fin.castLE hk i)) ∧
        (∀ i : Fin k, (P i).card = N₃) ∧
        (∀ i : Fin k, Disjoint (P i) (Finset.univ.map v)) ∧
        Pairwise fun i j : Fin k ↦ Disjoint (P i) (P j) by
    simpa using this N₂ le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    intro hk1
    obtain ⟨P, hP_sub, hP_card, hP_v, hP_disj⟩ := ih (Nat.le_of_succ_le hk1)
    let i₀ : Fin N₂ := ⟨k, hk1⟩
    let used : Finset V := Finset.univ.map v ∪ Finset.univ.biUnion P
    have hused_card : used.card ≤ N₂ + k * N₃ := by
      calc
        used.card ≤ (Finset.univ.map v).card + (Finset.univ.biUnion P).card :=
          Finset.card_union_le _ _
        _ ≤ N₂ + ∑ i : Fin k, (P i).card := by
          rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
          exact Nat.add_le_add_left Finset.card_biUnion_le N₂
        _ = N₂ + k * N₃ := by simp [hP_card]
    have hsdiff : N₃ ≤ (A i₀ \ used).card := by
      have h1 : N₃ + (N₂ + k * N₃) ≤ N₂ * N₃ + N₂ := by
        have hmul : (k + 1) * N₃ ≤ N₂ * N₃ := Nat.mul_le_mul_right N₃ hk1
        linarith
      have h2 : (A i₀).card - used.card ≤ (A i₀ \ used).card := Finset.le_card_sdiff used (A i₀)
      have h3 := hA i₀
      omega
    obtain ⟨Q, hQ_sub, hQ_card⟩ := Finset.exists_subset_card_eq hsdiff
    have hQ_A : Q ⊆ A i₀ := hQ_sub.trans Finset.sdiff_subset
    have hQ_used : Disjoint Q used :=
      Finset.disjoint_left.mpr fun x hx hxu ↦ (Finset.mem_sdiff.mp (hQ_sub hx)).2 hxu
    let P' : Fin (k + 1) → Finset V :=
      fun j ↦ if hj : j.val < k then P ⟨j.val, hj⟩ else Q
    refine ⟨P', ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp only [P']
      split_ifs with hj
      · exact hP_sub ⟨j.val, hj⟩
      · have hjeq : Fin.castLE hk1 j = i₀ := Fin.ext (by simp [i₀]; omega)
        simpa [hjeq] using hQ_A
    · intro j
      dsimp only [P']
      split_ifs with hj
      · exact hP_card ⟨j.val, hj⟩
      · exact hQ_card
    · intro j
      dsimp only [P']
      split_ifs with hj
      · exact hP_v ⟨j.val, hj⟩
      · exact hQ_used.mono_right Finset.subset_union_left
    · intro j₁ j₂ hne
      dsimp only [P']
      split_ifs with hj₁ hj₂ hj₂'
      · refine hP_disj (fun h ↦ hne (Fin.ext ?_))
        have hv : (⟨j₁.val, hj₁⟩ : Fin k).val = (⟨j₂.val, hj₂⟩ : Fin k).val :=
          congrArg Fin.val h
        exact hv
      · refine (hQ_used.mono_right ?_).symm
        exact (Finset.subset_biUnion_of_mem P
          (Finset.mem_univ ⟨j₁.val, hj₁⟩)).trans Finset.subset_union_right
      · refine hQ_used.mono_right ?_
        exact (Finset.subset_biUnion_of_mem P
          (Finset.mem_univ ⟨j₂.val, hj₂'⟩)).trans Finset.subset_union_right
      · exact False.elim (hne (Fin.ext (by omega)))

private def finAddRightEmb {n : ℕ} : Fin n ↪ Fin (2 * n) where
  toFun s := ⟨n + s.val, by omega⟩
  inj' s₁ s₂ h := by
    have hv : n + s₁.val = n + s₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)

private lemma ramsey_monochromatic_clique_extraction {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hn : 1 ≤ n) (v : Fin (localRamseyN2 n) ↪ V)
    (A : Fin (localRamseyN2 n) → Finset V)
    (hA_card : ∀ i, localRamseyN1 n ≤ (A i).card)
    (hA_adj : ∀ i, ∀ x ∈ A i, G.Adj (v i) x)
    (hA_ind : ∀ i, G.IsIndepSet (A i : Set V))
    (hKnn : ¬ (completeBipartiteGraph (Fin n) (Fin n) ⊴ G))
    (hnStar : ¬ (((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)) ⊴ G)) :
    ∃ (e : Fin (2 * n) ↪o Fin (localRamseyN2 n))
      (u : Fin (localRamseyN2 n) → Fin (3 * n) ↪ V)
      (f_iu f_ui : Fin (3 * n) → Bool),
      (∀ i j, u i j ∈ A i) ∧
      (∀ i i' j, v i ≠ u i' j) ∧
      (∀ i₁ j₁ i₂ j₂, u i₁ j₁ = u i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) ∧
      (∀ i₁ j₁ i₂ j₂, ¬ G.Adj (u i₁ j₁) (u i₂ j₂)) ∧
      (∀ ⦃a b : Fin (2 * n)⦄, a ≠ b → G.Adj (v (e a)) (v (e b))) ∧
      (∀ ⦃a b : Fin (2 * n)⦄, a < b → ∀ j : Fin (3 * n),
        (G.Adj (v (e a)) (u (e b) j) ↔ f_iu j = true)) ∧
      (∀ ⦃a b : Fin (2 * n)⦄, a < b → ∀ j : Fin (3 * n),
        (G.Adj (v (e b)) (u (e a) j) ↔ f_ui j = true)) := by
  classical
  obtain ⟨P, hP_sub, hP_card, hP_v, hP_disj⟩ :=
    exists_disjoint_subsets_of_large_sets v A hA_card
  have hMR : IsMultipartiteBicliqueRamsey (localRamseyN3 n) (localRamseyN2 n) (3 * n) :=
    (isLeast_multipartiteBicliqueRamsey (localRamseyN2 n) (3 * n)).1
  obtain ⟨U, hU_sub, hU_disj, hU_adj⟩ :=
    hMR.exists_subset_disjoint G hP_disj (fun i ↦ (hP_card i).ge)
  have hu_card : ∀ i, Fintype.card (U i) = 3 * n :=
    fun i ↦ (Fintype.card_coe (U i)).trans (hU_sub i).2
  let u : Fin (localRamseyN2 n) → Fin (3 * n) ↪ V :=
    fun i ↦ (Fintype.equivFinOfCardEq (hu_card i)).symm.toEmbedding.trans
      (Function.Embedding.subtype _)
  have hu_memU : ∀ i j, u i j ∈ U i :=
    fun i j ↦ ((Fintype.equivFinOfCardEq (hu_card i)).symm j).2
  have hu_memA : ∀ i j, u i j ∈ A i :=
    fun i j ↦ hP_sub i ((hU_sub i).1 (hu_memU i j))
  have hvu_ne : ∀ i i' j, v i ≠ u i' j := fun i i' j h ↦ by
    have hv_mem : v i ∈ Finset.univ.map v := Finset.mem_map_of_mem v (Finset.mem_univ i)
    exact Finset.disjoint_right.mp (hP_v i') hv_mem (h ▸ (hU_sub i').1 (hu_memU i' j))
  have hu_inj : ∀ i₁ j₁ i₂ j₂, u i₁ j₁ = u i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ h
    by_cases hi : i₁ = i₂
    · subst hi
      exact ⟨rfl, (u i₁).injective h⟩
    · exact False.elim (Finset.disjoint_left.mp (hU_disj hi) (hu_memU i₁ j₁) (h ▸ hu_memU i₂ j₂))
  have hu_ind : ∀ i₁ j₁ i₂ j₂, ¬ G.Adj (u i₁ j₁) (u i₂ j₂) := by
    intro i₁ j₁ i₂ j₂ hadj
    by_cases hi : i₁ = i₂
    · subst hi
      exact hA_ind i₁ (hu_memA i₁ j₁) (hu_memA i₁ j₂) (G.ne_of_adj hadj) hadj
    · rcases hU_adj hi with hall | hnone
      · have hn3 : n ≤ 3 * n := by omega
        let a : Fin n ↪ V := (Fin.castLEEmb hn3).trans (u i₁)
        let b : Fin n ↪ V := (Fin.castLEEmb hn3).trans (u i₂)
        exact hKnn (isIndContained_completeBipartite_of_embeddings a b
          (fun r s h ↦ hi (hu_inj i₁ _ i₂ _ h).1)
          (fun r s _ hG ↦ hA_ind i₁ (hu_memA i₁ _) (hu_memA i₁ _) (G.ne_of_adj hG) hG)
          (fun r s _ hG ↦ hA_ind i₂ (hu_memA i₂ _) (hu_memA i₂ _) (G.ne_of_adj hG) hG)
          (fun r s ↦ hall _ (hu_memU i₁ _) _ (hu_memU i₂ _)))
      · exact hnone _ (hu_memU i₁ j₁) _ (hu_memU i₂ j₂) hadj
  let col : ∀ i i' : Fin (localRamseyN2 n), i < i' → LocalEdgeColor n :=
    fun i i' _ ↦
      (decide (G.Adj (v i) (v i')),
       fun j ↦ decide (G.Adj (v i) (u i' j)),
       fun j ↦ decide (G.Adj (v i') (u i j)))
  obtain ⟨⟨b_vv, f_iu, f_ui⟩, e, hmono⟩ :=
    exists_orderEmb_monochromatic_of_multicolorCliqueRamsey (2 * n) col
  have hf_iu : ∀ ⦃a b : Fin (2 * n)⦄, a < b → ∀ j : Fin (3 * n),
      (G.Adj (v (e a)) (u (e b) j) ↔ f_iu j = true) := by
    intro a b hab j
    have h1 := congrFun (congrArg (Prod.fst ∘ Prod.snd) (hmono hab)) j
    dsimp only [Function.comp_apply, col] at h1
    rw [← h1, decide_eq_true_iff]
  have hf_ui : ∀ ⦃a b : Fin (2 * n)⦄, a < b → ∀ j : Fin (3 * n),
      (G.Adj (v (e b)) (u (e a) j) ↔ f_ui j = true) := by
    intro a b hab j
    have h1 := congrFun (congrArg (Prod.snd ∘ Prod.snd) (hmono hab)) j
    dsimp only [Function.comp_apply, col] at h1
    rw [← h1, decide_eq_true_iff]
  have h_vv' : ∀ ⦃a b : Fin (2 * n)⦄, a < b → (G.Adj (v (e a)) (v (e b)) ↔ b_vv = true) := by
    intro a b hab
    have h1 := congrArg Prod.fst (hmono hab)
    dsimp only [col] at h1
    rw [← h1, decide_eq_true_iff]
  let embL : Fin n ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
  cases b_vv with
  | false =>
    have hv_ind : ∀ a b : Fin (2 * n), a ≠ b → ¬ G.Adj (v (e a)) (v (e b)) := by
      intro a b hab hadj
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Bool.false_ne_true ((h_vv' hlt).mp hadj)
      · exact hab rfl
      · exact Bool.false_ne_true ((h_vv' hgt).mp hadj.symm)
    by_cases hiu_ex : ∃ j₀ : Fin (3 * n), f_iu j₀ = true
    · obtain ⟨j₀, hj₀⟩ := hiu_ex
      let a : Fin n ↪ V := embL.trans (e.toEmbedding.trans v)
      let b : Fin n ↪ V := finAddRightEmb.trans ⟨fun idx ↦ u (e idx) j₀,
        fun x₁ x₂ h ↦ e.injective (hu_inj _ _ _ _ h).1⟩
      exact False.elim (hKnn (isIndContained_completeBipartite_of_embeddings a b
        (fun r s ↦ hvu_ne _ _ _)
        (fun r s hrs ↦ hv_ind _ _ (embL.injective.ne hrs))
        (fun r s _ ↦ hu_ind _ _ _ _)
        (fun r s ↦ (hf_iu (show embL r < finAddRightEmb s by
          change r.val < n + s.val; omega) j₀).mpr hj₀)))
    · by_cases hui_ex : ∃ j₀ : Fin (3 * n), f_ui j₀ = true
      · obtain ⟨j₀, hj₀⟩ := hui_ex
        let a : Fin n ↪ V := finAddRightEmb.trans (e.toEmbedding.trans v)
        let b : Fin n ↪ V := embL.trans ⟨fun idx ↦ u (e idx) j₀,
          fun x₁ x₂ h ↦ e.injective (hu_inj _ _ _ _ h).1⟩
        exact False.elim (hKnn (isIndContained_completeBipartite_of_embeddings a b
          (fun r s ↦ hvu_ne _ _ _)
          (fun r s hrs ↦ hv_ind _ _ (finAddRightEmb.injective.ne hrs))
          (fun r s _ ↦ hu_ind _ _ _ _)
          (fun r s ↦ (hf_ui (show embL s < finAddRightEmb r by
            change s.val < n + r.val; omega) j₀).mpr hj₀)))
      · push Not at hiu_ex hui_ex
        let embJ : Fin n ↪ Fin (3 * n) := Fin.castLEEmb (by omega)
        let c : Fin n ↪ V := embL.trans (e.toEmbedding.trans v)
        let l : Fin n → Fin n ↪ V := fun r ↦ embJ.trans (u (e (embL r)))
        refine False.elim (hnStar (isIndContained_disjointStars_of_embeddings c l
          (fun r₁ k₁ r₂ k₂ h ↦ ?_) (fun r s k ↦ hvu_ne _ _ _)
          (fun r s hrs ↦ hv_ind _ _ (embL.injective.ne hrs))
          (fun r₁ k₁ r₂ k₂ ↦ hu_ind _ _ _ _) (fun r s k ↦ ?_)))
        · obtain ⟨he_eq, hk_eq⟩ := hu_inj _ _ _ _ h
          exact ⟨embL.injective (e.injective he_eq), embJ.injective hk_eq⟩
        · constructor
          · intro hadj
            rcases lt_trichotomy r s with hlt | rfl | hgt
            · have hlt' : embL r < embL s := hlt
              exact False.elim (hiu_ex (embJ k) ((hf_iu hlt' (embJ k)).mp hadj))
            · rfl
            · have hgt' : embL s < embL r := hgt
              exact False.elim (hui_ex (embJ k) ((hf_ui hgt' (embJ k)).mp hadj))
          · rintro rfl
            exact hA_adj _ _ (hu_memA _ _)
  | true =>
    have hv_clique : ∀ ⦃a b : Fin (2 * n)⦄, a ≠ b → G.Adj (v (e a)) (v (e b)) := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact (h_vv' hlt).mpr rfl
      · exact False.elim (hab rfl)
      · exact ((h_vv' hgt).mpr rfl).symm
    exact ⟨e, u, f_iu, f_ui, hu_memA, hvu_ne, hu_inj, hu_ind, hv_clique, hf_iu, hf_ui⟩

private lemma isIndContained_attachPendants_of_good_leaves {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hn : 1 ≤ n) {v : Fin (localRamseyN2 n) ↪ V}
    {A : Fin (localRamseyN2 n) → Finset V}
    (hA_adj : ∀ i, ∀ x ∈ A i, G.Adj (v i) x)
    {e : Fin (2 * n) ↪o Fin (localRamseyN2 n)}
    {u : Fin (localRamseyN2 n) → Fin (3 * n) ↪ V}
    {f_iu f_ui : Fin (3 * n) → Bool}
    (hu_memA : ∀ i j, u i j ∈ A i)
    (hvu_ne : ∀ i i' j, v i ≠ u i' j)
    (hu_inj : ∀ i₁ j₁ i₂ j₂, u i₁ j₁ = u i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)
    (hu_ind : ∀ i₁ j₁ i₂ j₂, ¬ G.Adj (u i₁ j₁) (u i₂ j₂))
    (hv_clique : ∀ ⦃a b : Fin (2 * n)⦄, a ≠ b → G.Adj (v (e a)) (v (e b)))
    (hf_iu : ∀ ⦃a b : Fin (2 * n)⦄, a < b → ∀ j : Fin (3 * n),
      (G.Adj (v (e a)) (u (e b) j) ↔ f_iu j = true))
    (hf_ui : ∀ ⦃a b : Fin (2 * n)⦄, a < b → ∀ j : Fin (3 * n),
      (G.Adj (v (e b)) (u (e a) j) ↔ f_ui j = true))
    (hcard_bad :
      (Finset.univ.filter fun j : Fin (3 * n) ↦ f_iu j = true ∨ f_ui j = true).card ≤ 2 * n) :
    ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)) ⊴ G := by
  classical
  let bad : Finset (Fin (3 * n)) :=
    Finset.univ.filter fun j : Fin (3 * n) ↦ f_iu j = true ∨ f_ui j = true
  have hbad_le : bad.card ≤ 2 * n := hcard_bad
  have hgood_card : n ≤ (Finset.univ \ bad).card := by
    have h1 := Finset.le_card_sdiff bad Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hgood_card
  have hL_fin : Fintype.card L = n := (Fintype.card_coe L).trans hL_card
  let g : Fin n ↪ Fin (3 * n) :=
    (Fintype.equivFinOfCardEq hL_fin).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hg_not_bad : ∀ k : Fin n, ¬ (f_iu (g k) = true ∨ f_ui (g k) = true) := by
    intro k hbad
    have hmem : g k ∈ Finset.univ \ bad :=
      hL_sub ((Fintype.equivFinOfCardEq hL_fin).symm k).2
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
  let embL : Fin n ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
  let c : Fin n ↪ V := embL.trans (e.toEmbedding.trans v)
  let l : Fin n → Fin n ↪ V := fun r ↦ g.trans (u (e (embL r)))
  refine isIndContained_attachPendants_top_of_embeddings c l
    (fun r₁ k₁ r₂ k₂ h ↦ ?_) (fun r s k ↦ hvu_ne _ _ _)
    (fun r s hrs ↦ hv_clique (embL.injective.ne hrs))
    (fun r₁ k₁ r₂ k₂ ↦ hu_ind _ _ _ _) (fun r s k ↦ ?_)
  · obtain ⟨he_eq, hk_eq⟩ := hu_inj _ _ _ _ h
    exact ⟨embL.injective (e.injective he_eq), g.injective hk_eq⟩
  · constructor
    · intro hadj
      rcases lt_trichotomy r s with hlt | rfl | hgt
      · have hlt' : embL r < embL s := hlt
        exact False.elim (hg_not_bad k (Or.inl ((hf_iu hlt' (g k)).mp hadj)))
      · rfl
      · have hgt' : embL s < embL r := hgt
        exact False.elim (hg_not_bad k (Or.inr ((hf_ui hgt' (g k)).mp hadj)))
    · rintro rfl
      exact hA_adj _ _ (hu_memA _ _)

/-! ### 4. Main Characterizations for $\alpha(N(v))$ and $c(N(v))$ -/

/-- If a graph family $\mathcal{H}$ has uniformly bounded counts of vertices with large local
independence number $\alpha(N(v))$, then $\mathcal{H}$ also has uniformly bounded counts of
vertices with large neighborhood component count $c(N(v))$. -/
theorem bounded_large_neighborComp_of_bounded_large_localIndep.{u} (ℋ : FinGraphFamily) :
    (∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G → {v : V | c₁ ≤ (G.induce (G.neighborSet v)).indepNum}.ncard < c₂) →
      ∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        IsFamilyFree ℋ G → {v : V | c₁ ≤ G.neighborComponentCount v}.ncard < c₂ := by
  rintro ⟨c₁, c₂, hc⟩
  refine ⟨c₁, c₂, fun {V} _ G hfree ↦ ?_⟩
  have hsub : {v : V | c₁ ≤ G.neighborComponentCount v} ⊆
      {v : V | c₁ ≤ (G.induce (G.neighborSet v)).indepNum} :=
    fun v hv ↦ le_trans hv (G.neighborComponentCount_le_indepNum_induce_neighborSet v)
  exact lt_of_le_of_lt (Set.ncard_le_ncard hsub) (hc G hfree)

/-- Uniform boundedness of the number of vertices with large local independence number
$\alpha(N(v))$ across all finite $\mathcal{H}$-free graphs holds if and only if
$\mathcal{H} \le \{K_{n,n}, nK_{1,n}, K_n + E_n, K_n^n\}$ for some positive integer `n`. -/
theorem bounded_large_localIndep_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G →
        {v : V | c₁ ≤ (G.induce (G.neighborSet v)).indepNum}.ncard < c₂) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (largeLocalIndepForbiddenFamily n) := by
  constructor
  · rintro ⟨c₁, c₂, hc⟩
    let n := c₁ + c₂ + 2
    refine ⟨n, by omega, ?_⟩
    rw [largeLocalIndepForbiddenFamily_def, familyLe_insert_right, familyLe_insert_right,
      familyLe_insert_right, familyLe_singleton_right]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact not_isFamilyFree_of_localIndep_witness hc (by omega) (by omega)
        (completeBipartiteGraph (Fin n) (Fin n)) ⟨Sum.inl, Sum.inl_injective⟩ fun i ↦
        (completeBipartite_neighborComponentCount_ge n i).trans
          (neighborComponentCount_le_indepNum_induce_neighborSet _ _)
    · exact not_isFamilyFree_of_localIndep_witness hc (by omega) (by omega)
        ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n))
        ⟨fun i ↦ (i, Sum.inl 0), fun i₁ i₂ h ↦ (Prod.mk.inj h).1⟩ fun i ↦
        (disjointStars_neighborComponentCount_ge n i).trans
          (neighborComponentCount_le_indepNum_induce_neighborSet _ _)
    · exact not_isFamilyFree_of_localIndep_witness hc (by omega) (by omega)
        ((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin n)))
        ⟨Sum.inl, Sum.inl_injective⟩ (splitJoin_localIndep_ge n)
    · exact not_isFamilyFree_of_localIndep_witness hc (by omega) (by omega)
        ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n))
        ⟨Sum.inl, Sum.inl_injective⟩ fun i ↦
        (attachPendants_top_neighborComponentCount_ge n i).trans
          (neighborComponentCount_le_indepNum_induce_neighborSet _ _)
  · rintro ⟨n, hn, hle⟩
    refine ⟨localRamseyN1 n, localRamseyN2 n, fun {V} _ G hfree ↦ ?_⟩
    classical
    by_contra hnot_lt
    have hfreeL : IsFamilyFree (largeLocalIndepForbiddenFamily n) G := hle.isFamilyFree hfree
    have hKnn : ¬ (completeBipartiteGraph (Fin n) (Fin n) ⊴ G) :=
      (isInducedSubgraphFree_def G _).mp
        (hfreeL.free_of_mem_pack (by simp [largeLocalIndepForbiddenFamily_def]))
    have hnStar : ¬ (((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)) ⊴ G) :=
      (isInducedSubgraphFree_def G _).mp
        (hfreeL.free_of_mem_pack (by simp [largeLocalIndepForbiddenFamily_def]))
    have hJoin : ¬ (((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin n))) ⊴ G) :=
      (isInducedSubgraphFree_def G _).mp
        (hfreeL.free_of_mem_pack (by simp [largeLocalIndepForbiddenFamily_def]))
    have hPend : ¬ (((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)) ⊴ G) :=
      (isInducedSubgraphFree_def G _).mp
        (hfreeL.free_of_mem_pack (by simp [largeLocalIndepForbiddenFamily_def]))
    obtain ⟨v, hv⟩ := exists_embedding_of_not_ncard_lt hnot_lt
    have hA_ex : ∀ i : Fin (localRamseyN2 n), ∃ S : Finset V,
        localRamseyN1 n ≤ S.card ∧ (∀ x ∈ S, G.Adj (v i) x) ∧ G.IsIndepSet (S : Set V) := by
      intro i
      obtain ⟨S₀, hS₀_ind, hS₀_card⟩ :=
        exists_isNIndepSet_indepNum (G := G.induce (G.neighborSet (v i)))
      refine ⟨S₀.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
      · rw [Finset.card_map, hS₀_card]
        exact hv i
      · intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
        exact y.2
      · intro x hx y hy hxy hadj
        obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy
        exact hS₀_ind hx₀ hy₀ (fun h ↦ hxy (congrArg Subtype.val h)) hadj
    choose A hA_card hA_adj hA_ind using hA_ex
    obtain ⟨e, u, f_iu, f_ui, hu_memA, hvu_ne, hu_inj, hu_ind, hv_clique, hf_iu, hf_ui⟩ :=
      ramsey_monochromatic_clique_extraction hn v A hA_card hA_adj hA_ind hKnn hnStar
    let J : Finset (Fin (3 * n)) := Finset.univ.filter fun j ↦ f_iu j = true
    let J' : Finset (Fin (3 * n)) := Finset.univ.filter fun j ↦ f_ui j = true
    by_cases hJ : n ≤ J.card
    · obtain ⟨T, hTJ, hTcard⟩ := Finset.exists_subset_card_eq hJ
      have hTfin : Fintype.card T = n := (Fintype.card_coe T).trans hTcard
      let g : Fin n ↪ Fin (3 * n) :=
        (Fintype.equivFinOfCardEq hTfin).symm.toEmbedding.trans (Function.Embedding.subtype _)
      have hg : ∀ k : Fin n, f_iu (g k) = true := fun k ↦
        (Finset.mem_filter.mp (hTJ ((Fintype.equivFinOfCardEq hTfin).symm k).2)).2
      let embL : Fin n ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
      let a : Fin n ↪ V := embL.trans (e.toEmbedding.trans v)
      let b : Fin n ↪ V := g.trans (u (e ⟨n, by omega⟩))
      exact hJoin (isIndContained_splitJoin_of_embeddings a b
        (fun r k ↦ hvu_ne _ _ _)
        (fun r s hrs ↦ hv_clique (embL.injective.ne hrs))
        (fun k₁ k₂ ↦ hu_ind _ _ _ _)
        (fun r k ↦ (hf_iu (show embL r < ⟨n, by omega⟩ by exact r.isLt) (g k)).mpr (hg k)))
    · by_cases hJ' : n ≤ J'.card
      · obtain ⟨T, hTJ', hTcard⟩ := Finset.exists_subset_card_eq hJ'
        have hTfin : Fintype.card T = n := (Fintype.card_coe T).trans hTcard
        let g : Fin n ↪ Fin (3 * n) :=
          (Fintype.equivFinOfCardEq hTfin).symm.toEmbedding.trans (Function.Embedding.subtype _)
        have hg : ∀ k : Fin n, f_ui (g k) = true := fun k ↦
          (Finset.mem_filter.mp (hTJ' ((Fintype.equivFinOfCardEq hTfin).symm k).2)).2
        let a : Fin n ↪ V := finAddRightEmb.trans (e.toEmbedding.trans v)
        let b : Fin n ↪ V := g.trans (u (e ⟨0, by omega⟩))
        exact hJoin (isIndContained_splitJoin_of_embeddings a b
          (fun r k ↦ hvu_ne _ _ _)
          (fun r s hrs ↦ hv_clique (finAddRightEmb.injective.ne hrs))
          (fun k₁ k₂ ↦ hu_ind _ _ _ _)
          (fun r k ↦ (hf_ui (show (⟨0, by omega⟩ : Fin (2 * n)) < finAddRightEmb r by
            change 0 < n + r.val; omega) (g k)).mpr (hg k)))
      · have hbad_sub : (Finset.univ.filter fun j : Fin (3 * n) ↦
            f_iu j = true ∨ f_ui j = true) ⊆ J ∪ J' := by
          intro j hj
          rcases (Finset.mem_filter.mp hj).2 with h1 | h2
          · exact Finset.mem_union_left J' (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
          · exact Finset.mem_union_right J (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩)
        have hbad_card : (Finset.univ.filter fun j : Fin (3 * n) ↦
            f_iu j = true ∨ f_ui j = true).card ≤ 2 * n := by
          have h1 := Finset.card_le_card hbad_sub
          have h2 := Finset.card_union_le J J'
          omega
        exact hPend (isIndContained_attachPendants_of_good_leaves hn hA_adj hu_memA hvu_ne hu_inj
          hu_ind hv_clique hf_iu hf_ui hbad_card)

/-- $h$-index formulation of `bounded_large_localIndep_iff`: the local independence number
$h$-index is uniformly bounded across finite $\mathcal{H}$-free graphs if and only if
$\mathcal{H} \le \{K_{n,n}, nK_{1,n}, K_n + E_n, K_n^n\}$ for some `n ≥ 1`. -/
theorem bounded_localIndep_vertexHIndex_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G →
        vertexHIndex (fun v : V ↦ (G.induce (G.neighborSet v)).indepNum) ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (largeLocalIndepForbiddenFamily n) :=
  (bounded_vertexHIndex_familyFree_iff.{u} ℋ
    (fun G v ↦ (G.induce (G.neighborSet v)).indepNum)).trans (bounded_large_localIndep_iff.{u} ℋ)

/-- Sharp characterization of uniformly bounded counts of vertices with large neighborhood
component count $c(N(v))$: there exist constants `c₁, c₂` such that
`#{v : c₁ ≤ c(N(v))} < c₂` for every finite $\mathcal{H}$-free graph `G` if and only if
$\mathcal{H} \le \{K_{n,n}, nK_{1,n}, K_n^n\}$ for some positive integer `n`. -/
theorem bounded_large_neighborComp_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G → {v : V | c₁ ≤ G.neighborComponentCount v}.ncard < c₂) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (largeNeighborCompForbiddenFamily n) := by
  constructor
  · rintro ⟨c₁, c₂, hc⟩
    let n := c₁ + c₂ + 2
    refine ⟨n, by omega, ?_⟩
    rw [largeNeighborCompForbiddenFamily_def, familyLe_insert_right, familyLe_insert_right,
      familyLe_singleton_right]
    refine ⟨?_, ?_, ?_⟩
    · exact not_isFamilyFree_of_neighborComp_witness hc (by omega) (by omega)
        (completeBipartiteGraph (Fin n) (Fin n)) ⟨Sum.inl, Sum.inl_injective⟩
        (completeBipartite_neighborComponentCount_ge n)
    · exact not_isFamilyFree_of_neighborComp_witness hc (by omega) (by omega)
        ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n))
        ⟨fun i ↦ (i, Sum.inl 0), fun i₁ i₂ h ↦ (Prod.mk.inj h).1⟩
        (disjointStars_neighborComponentCount_ge n)
    · exact not_isFamilyFree_of_neighborComp_witness hc (by omega) (by omega)
        ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n))
        ⟨Sum.inl, Sum.inl_injective⟩ (attachPendants_top_neighborComponentCount_ge n)
  · rintro ⟨n, hn, hle⟩
    refine ⟨localRamseyN1 n, localRamseyN2 n, fun {V} _ G hfree ↦ ?_⟩
    classical
    by_contra hnot_lt
    have hfreeN : IsFamilyFree (largeNeighborCompForbiddenFamily n) G := hle.isFamilyFree hfree
    have hKnn : ¬ (completeBipartiteGraph (Fin n) (Fin n) ⊴ G) :=
      (isInducedSubgraphFree_def G _).mp
        (hfreeN.free_of_mem_pack (by simp [largeNeighborCompForbiddenFamily_def]))
    have hnStar : ¬ (((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)) ⊴ G) :=
      (isInducedSubgraphFree_def G _).mp
        (hfreeN.free_of_mem_pack (by simp [largeNeighborCompForbiddenFamily_def]))
    have hPend : ¬ (((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n)) ⊴ G) :=
      (isInducedSubgraphFree_def G _).mp
        (hfreeN.free_of_mem_pack (by simp [largeNeighborCompForbiddenFamily_def]))
    obtain ⟨v, hv⟩ := exists_embedding_of_not_ncard_lt hnot_lt
    have hA_ex : ∀ i : Fin (localRamseyN2 n), ∃ S : Finset V,
        localRamseyN1 n ≤ S.card ∧ (∀ x ∈ S, G.Adj (v i) x) ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ (hx : G.Adj (v i) x) (hy : G.Adj (v i) y),
          ¬ (G.induce (G.neighborSet (v i))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro i
      let H := G.induce (G.neighborSet (v i))
      let rep : H.ConnectedComponent → G.neighborSet (v i) := fun C ↦ C.exists_rep.choose
      have hrep : ∀ C : H.ConnectedComponent, H.connectedComponentMk (rep C) = C :=
        fun C ↦ C.exists_rep.choose_spec
      let φ : H.ConnectedComponent ↪ V :=
        ⟨fun C ↦ (rep C).1, fun C₁ C₂ h ↦ by
          have hsub : rep C₁ = rep C₂ := Subtype.ext h
          rw [← hrep C₁, ← hrep C₂, hsub]⟩
      refine ⟨Finset.univ.map φ, ?_, ?_, ?_⟩
      · rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card,
          ← neighborComponentCount_def]
        exact hv i
      · intro x hx
        obtain ⟨C, _, rfl⟩ := Finset.mem_map.mp hx
        exact (rep C).2
      · intro x hx y hy hxy hx_adj hy_adj hreach
        obtain ⟨C₁, _, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨C₂, _, rfl⟩ := Finset.mem_map.mp hy
        have hC : C₁ = C₂ := by
          rw [← hrep C₁, ← hrep C₂]
          exact ConnectedComponent.eq.mpr hreach
        exact hxy (congrArg φ hC)
    choose A hA_card hA_adj hA_sep using hA_ex
    have hA_ind : ∀ i, G.IsIndepSet (A i : Set V) := fun i x hx y hy hxy hadj ↦
      hA_sep i x hx y hy hxy (hA_adj i x hx) (hA_adj i y hy)
        (Adj.reachable (G := G.induce (G.neighborSet (v i))) hadj)
    obtain ⟨e, u, f_iu, f_ui, hu_memA, hvu_ne, hu_inj, hu_ind, hv_clique, hf_iu, hf_ui⟩ :=
      ramsey_monochromatic_clique_extraction hn v A hA_card hA_adj hA_ind hKnn hnStar
    let a₀ : Fin (2 * n) := ⟨0, by omega⟩
    let a₁ : Fin (2 * n) := ⟨1, by omega⟩
    have ha₀₁ : a₀ < a₁ := by change 0 < 1; omega
    let J : Finset (Fin (3 * n)) := Finset.univ.filter fun j ↦ f_iu j = true
    let J' : Finset (Fin (3 * n)) := Finset.univ.filter fun j ↦ f_ui j = true
    have hJ_le : J.card ≤ 1 := Finset.card_le_one_iff.mpr fun {j₁ j₂} hj₁ hj₂ ↦ by
      by_contra hne
      have hadj₁ : G.Adj (v (e a₀)) (u (e a₁) j₁) :=
        (hf_iu ha₀₁ j₁).mpr (Finset.mem_filter.mp hj₁).2
      have hadj₂ : G.Adj (v (e a₀)) (u (e a₁) j₂) :=
        (hf_iu ha₀₁ j₂).mpr (Finset.mem_filter.mp hj₂).2
      have hv₁₀ : G.Adj (v (e a₁)) (v (e a₀)) := hv_clique (ne_of_gt ha₀₁)
      have hu₁ : G.Adj (v (e a₁)) (u (e a₁) j₁) := hA_adj (e a₁) _ (hu_memA (e a₁) j₁)
      have hu₂ : G.Adj (v (e a₁)) (u (e a₁) j₂) := hA_adj (e a₁) _ (hu_memA (e a₁) j₂)
      let H₁ := G.induce (G.neighborSet (v (e a₁)))
      have hr₁ : H₁.Reachable ⟨u (e a₁) j₁, hu₁⟩ ⟨v (e a₀), hv₁₀⟩ := Adj.reachable hadj₁.symm
      have hr₂ : H₁.Reachable ⟨v (e a₀), hv₁₀⟩ ⟨u (e a₁) j₂, hu₂⟩ := Adj.reachable hadj₂
      exact hA_sep (e a₁) _ (hu_memA (e a₁) j₁) _ (hu_memA (e a₁) j₂)
        ((u (e a₁)).injective.ne hne) hu₁ hu₂ (hr₁.trans hr₂)
    have hJ'_le : J'.card ≤ 1 := Finset.card_le_one_iff.mpr fun {j₁ j₂} hj₁ hj₂ ↦ by
      by_contra hne
      have hadj₁ : G.Adj (v (e a₁)) (u (e a₀) j₁) :=
        (hf_ui ha₀₁ j₁).mpr (Finset.mem_filter.mp hj₁).2
      have hadj₂ : G.Adj (v (e a₁)) (u (e a₀) j₂) :=
        (hf_ui ha₀₁ j₂).mpr (Finset.mem_filter.mp hj₂).2
      have hv₀₁ : G.Adj (v (e a₀)) (v (e a₁)) := hv_clique (ne_of_lt ha₀₁)
      have hu₁ : G.Adj (v (e a₀)) (u (e a₀) j₁) := hA_adj (e a₀) _ (hu_memA (e a₀) j₁)
      have hu₂ : G.Adj (v (e a₀)) (u (e a₀) j₂) := hA_adj (e a₀) _ (hu_memA (e a₀) j₂)
      let H₀ := G.induce (G.neighborSet (v (e a₀)))
      have hr₁ : H₀.Reachable ⟨u (e a₀) j₁, hu₁⟩ ⟨v (e a₁), hv₀₁⟩ := Adj.reachable hadj₁.symm
      have hr₂ : H₀.Reachable ⟨v (e a₁), hv₀₁⟩ ⟨u (e a₀) j₂, hu₂⟩ := Adj.reachable hadj₂
      exact hA_sep (e a₀) _ (hu_memA (e a₀) j₁) _ (hu_memA (e a₀) j₂)
        ((u (e a₀)).injective.ne hne) hu₁ hu₂ (hr₁.trans hr₂)
    have hbad_sub : (Finset.univ.filter fun j : Fin (3 * n) ↦
        f_iu j = true ∨ f_ui j = true) ⊆ J ∪ J' := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with h1 | h2
      · exact Finset.mem_union_left J' (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
      · exact Finset.mem_union_right J (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩)
    have hbad_card : (Finset.univ.filter fun j : Fin (3 * n) ↦
        f_iu j = true ∨ f_ui j = true).card ≤ 2 * n := by
      have h1 := Finset.card_le_card hbad_sub
      have h2 := Finset.card_union_le J J'
      omega
    exact hPend (isIndContained_attachPendants_of_good_leaves hn hA_adj hu_memA hvu_ne hu_inj
      hu_ind hv_clique hf_iu hf_ui hbad_card)

/-- $h$-index formulation of `bounded_large_neighborComp_iff`: the neighborhood component count
$h$-index is uniformly bounded across finite $\mathcal{H}$-free graphs if and only if
$\mathcal{H} \le \{K_{n,n}, nK_{1,n}, K_n^n\}$ for some `n ≥ 1`. -/
theorem bounded_neighborComp_vertexHIndex_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree ℋ G →
        vertexHIndex (fun v : V ↦ G.neighborComponentCount v) ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (largeNeighborCompForbiddenFamily n) :=
  (bounded_vertexHIndex_familyFree_iff.{u} ℋ
    (fun G v ↦ G.neighborComponentCount v)).trans (bounded_large_neighborComp_iff.{u} ℋ)

/-! ### 5. Split-Join Counterexample Refuting `(2) → (3)` and `(2) → (1)` -/

/-- Every vertex of the split join $K_m + E_m$ has neighborhood component count $c(N(v)) \le 1$. -/
theorem splitJoin_neighborComponentCount_le_one (m : ℕ) (v : Fin m ⊕ Fin m) :
    ((⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin m))).neighborComponentCount v ≤ 1 := by
  let S := (⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin m))
  rw [neighborComponentCount_def, Finite.card_le_one_iff_subsingleton]
  refine ⟨ConnectedComponent.ind₂ fun x y ↦ ConnectedComponent.eq.mpr ?_⟩
  rcases v with i | j
  · by_cases hm : 2 ≤ m
    · let i' : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hi' : i ≠ i' := by
        intro h
        have hv := congrArg Fin.val h
        by_cases hi0 : i.val = 0 <;> simp [i', hi0] at hv
      have hzi : S.Adj (Sum.inl i) (Sum.inl i') :=
        (join_adj_inl (G := (⊤ : SimpleGraph (Fin m))) (H := (⊥ : SimpleGraph (Fin m)))).mpr hi'
      let z : S.neighborSet (Sum.inl i) := ⟨Sum.inl i', hzi⟩
      have hreach : ∀ w : S.neighborSet (Sum.inl i),
          (S.induce (S.neighborSet (Sum.inl i))).Reachable z w := by
        rintro ⟨k | k, hk⟩
        · by_cases hik : i' = k
          · subst hik; exact Reachable.refl z
          · have hadjk : (S.induce (S.neighborSet (Sum.inl i))).Adj z ⟨Sum.inl k, hk⟩ :=
              (join_adj_inl (G := (⊤ : SimpleGraph (Fin m)))
                (H := (⊥ : SimpleGraph (Fin m)))).mpr hik
            exact hadjk.reachable
        · have hadjk : (S.induce (S.neighborSet (Sum.inl i))).Adj z ⟨Sum.inr k, hk⟩ :=
            join_adj_inl_inr (G := (⊤ : SimpleGraph (Fin m)))
              (H := (⊥ : SimpleGraph (Fin m))) i' k
          exact hadjk.reachable
      exact (hreach x).symm.trans (hreach y)
    · have hm1 : m = 1 := by have := i.isLt; omega
      rcases x with ⟨kx | kx, hkx⟩
      · have hadj : S.Adj (Sum.inl i) (Sum.inl kx) := hkx
        exact False.elim ((join_adj_inl.mp hadj) (Fin.ext (by omega)))
      · rcases y with ⟨ky | ky, hky⟩
        · have hadj : S.Adj (Sum.inl i) (Sum.inl ky) := hky
          exact False.elim ((join_adj_inl.mp hadj) (Fin.ext (by omega)))
        · have hkxy : kx = ky := Fin.ext (by omega)
          subst hkxy
          exact Reachable.refl _
  · rcases x with ⟨kx | kx, hkx⟩
    · rcases y with ⟨ky | ky, hky⟩
      · by_cases hxy : kx = ky
        · subst hxy; exact Reachable.refl _
        · have hadjxy :
              (S.induce (S.neighborSet (Sum.inr j))).Adj ⟨Sum.inl kx, hkx⟩ ⟨Sum.inl ky, hky⟩ :=
            (join_adj_inl (G := (⊤ : SimpleGraph (Fin m)))
              (H := (⊥ : SimpleGraph (Fin m)))).mpr hxy
          exact hadjxy.reachable
      · have hadj : S.Adj (Sum.inr j) (Sum.inr ky) := hky
        exact False.elim (join_adj_inr.mp hadj)
    · have hadj : S.Adj (Sum.inr j) (Sum.inr kx) := hkx
      exact False.elim (join_adj_inr.mp hadj)

/-- Concrete finite forbidden family $\{K_{2,2}, 2K_{1,2}, K_2^2\}$ separating uniformly bounded
large neighborhood component count from uniformly bounded large local independence number. -/
noncomputable def largeNeighborCompCounterexampleFamily : FinGraphFamily :=
  largeNeighborCompForbiddenFamily 2

lemma largeNeighborCompCounterexampleFamily_def :
    largeNeighborCompCounterexampleFamily = largeNeighborCompForbiddenFamily 2 := by rfl

private lemma splitJoin_eq_inr_of_ne_of_not_adj {m : ℕ} {x y : Fin m ⊕ Fin m}
    (hne : x ≠ y)
    (hnadj : ¬ ((⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin m))).Adj x y) :
    ∃ i j : Fin m, x = Sum.inr i ∧ y = Sum.inr j := by
  rcases x with i | i <;> rcases y with j | j
  · exact False.elim (hnadj (join_adj_inl.mpr fun h ↦ hne (congrArg Sum.inl h)))
  · exact False.elim (hnadj (join_adj_inl_inr i j))
  · exact False.elim (hnadj (join_adj_inr_inl i j))
  · exact ⟨i, j, rfl, rfl⟩

private lemma splitJoin_not_adj_of_ne_not_adj_adj {m : ℕ} {W : Type*} {H : SimpleGraph W}
    (f : H ↪g (⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin m)))
    {a b c : W} (hab_ne : a ≠ b) (hab_nadj : ¬ H.Adj a b)
    (hac : H.Adj a c) (hbc : ¬ H.Adj b c) : False := by
  obtain ⟨i, j, ha, hb⟩ := splitJoin_eq_inr_of_ne_of_not_adj (f.injective.ne hab_ne)
    (mt f.map_rel_iff.mp hab_nadj)
  have hfc_adj : ((⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin m))).Adj
      (Sum.inr i) (f c) := ha ▸ f.map_rel_iff.mpr hac
  rcases hfc : f c with k | k
  · rw [hfc] at hfc_adj
    have hbc_adj : ((⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin m))).Adj (f b) (f c) := by
      rw [hb, hfc]
      exact join_adj_inr_inl j k
    exact hbc (f.map_rel_iff.mp hbc_adj)
  · rw [hfc] at hfc_adj
    exact join_adj_inr.mp hfc_adj

/-- Every split join $K_m + E_m$ is $\{K_{2,2}, 2K_{1,2}, K_2^2\}$-free. -/
theorem isFamilyFree_counterexample_splitJoin (m : ℕ) :
    IsFamilyFree largeNeighborCompCounterexampleFamily
      ((⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin m))) := by
  let S := (⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin m))
  rw [largeNeighborCompCounterexampleFamily_def, largeNeighborCompForbiddenFamily_def,
    isFamilyFree_insert, isFamilyFree_insert, isFamilyFree_singleton,
    isInducedSubgraphFree_packFinGraph, isInducedSubgraphFree_packFinGraph,
    isInducedSubgraphFree_packFinGraph]
  refine ⟨?_, ?_, ?_⟩
  · rw [isInducedSubgraphFree_def]
    rintro ⟨f⟩
    obtain ⟨i, _, ha, _⟩ := splitJoin_eq_inr_of_ne_of_not_adj
      (f.injective.ne (show (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inl 1 by decide))
      (mt f.map_rel_iff.mp (by simp))
    obtain ⟨k, _, hc, _⟩ := splitJoin_eq_inr_of_ne_of_not_adj
      (f.injective.ne (show (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 1 by decide))
      (mt f.map_rel_iff.mp (by simp))
    have hadj : S.Adj (f (Sum.inl 0)) (f (Sum.inr 0)) := f.map_rel_iff.mpr (by simp)
    rw [ha, hc] at hadj
    exact join_adj_inr.mp hadj
  · rw [isInducedSubgraphFree_def]
    rintro ⟨f⟩
    exact splitJoin_not_adj_of_ne_not_adj_adj f
      (a := ((0 : Fin 2), Sum.inl (0 : Fin 1)))
      (b := ((1 : Fin 2), Sum.inl (0 : Fin 1)))
      (c := ((0 : Fin 2), Sum.inr (0 : Fin 2)))
      (by decide) (by simp [boxProd_adj]) (by simp [boxProd_adj]) (by simp [boxProd_adj])
  · rw [isInducedSubgraphFree_def]
    rintro ⟨f⟩
    exact splitJoin_not_adj_of_ne_not_adj_adj f
      (a := (Sum.inr ⟨0, 0⟩ : Fin 2 ⊕ Σ _ : Fin 2, Fin 2))
      (b := (Sum.inr ⟨1, 0⟩ : Fin 2 ⊕ Σ _ : Fin 2, Fin 2))
      (c := (Sum.inl 0 : Fin 2 ⊕ Σ _ : Fin 2, Fin 2))
      (by decide) (by simp) (by simp) (by simp)

/-- Genuine-carrier counterexample showing that uniformly bounded counts of vertices with large
$c(N(v))$ (`(2)`) do not imply either $\mathcal{H} \le \{K_{n,n}, nK_{1,n}, K_n + E_n, K_n^n\}$
(`(3)`) or uniformly bounded counts of vertices with large $\alpha(N(v))$ (`(1)`). -/
theorem counterexample_bounded_large_neighborComp_not_localIndep.{u} :
    largeNeighborCompCounterexampleFamily.Nonempty ∧
      (∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        IsFamilyFree largeNeighborCompCounterexampleFamily G →
          {v : V | c₁ ≤ G.neighborComponentCount v}.ncard < c₂) ∧
      (¬ ∃ n : ℕ, 1 ≤ n ∧
        FamilyLe largeNeighborCompCounterexampleFamily (largeLocalIndepForbiddenFamily n)) ∧
      (¬ ∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        IsFamilyFree largeNeighborCompCounterexampleFamily G →
          {v : V | c₁ ≤ (G.induce (G.neighborSet v)).indepNum}.ncard < c₂) := by
  have hne : largeNeighborCompCounterexampleFamily.Nonempty :=
    ⟨packFinGraph (completeBipartiteGraph (Fin 2) (Fin 2)),
      by simp [largeNeighborCompCounterexampleFamily_def, largeNeighborCompForbiddenFamily_def]⟩
  have h2 : ∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree largeNeighborCompCounterexampleFamily G →
        {v : V | c₁ ≤ G.neighborComponentCount v}.ncard < c₂ :=
    (bounded_large_neighborComp_iff.{u} largeNeighborCompCounterexampleFamily).mpr
      ⟨2, by omega, by rw [largeNeighborCompCounterexampleFamily_def]; exact FamilyLe.refl _⟩
  have hnot3 : ¬ ∃ n : ℕ, 1 ≤ n ∧
      FamilyLe largeNeighborCompCounterexampleFamily (largeLocalIndepForbiddenFamily n) := by
    rintro ⟨n, -, hle⟩
    have hfree : IsFamilyFree (largeLocalIndepForbiddenFamily n)
        ((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin n))) :=
      hle.isFamilyFree (isFamilyFree_counterexample_splitJoin n)
    have hself : ((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin n))).IsInducedSubgraphFree
        ((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin n))) :=
      hfree.free_of_mem_pack (by simp [largeLocalIndepForbiddenFamily_def])
    exact (isInducedSubgraphFree_def _ _).mp hself (IsIndContained.refl _)
  have hnot1 : ¬ ∃ c₁ c₂ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsFamilyFree largeNeighborCompCounterexampleFamily G →
        {v : V | c₁ ≤ (G.induce (G.neighborSet v)).indepNum}.ncard < c₂ :=
    fun h1 ↦ hnot3 ((bounded_large_localIndep_iff.{u} _).mp h1)
  exact ⟨hne, h2, hnot3, hnot1⟩

end Papers.arxiv_2305_01909
