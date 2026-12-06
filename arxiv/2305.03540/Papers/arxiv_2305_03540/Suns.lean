module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Extended Suns, Suns, Special Paths, and Super Suns

Definitions and canonical non-vacuity witnesses for $k$-extended suns (`IsExtendedSun`),
$k$-suns (`IsSun`, `sunGraphFin`), induced sun containment and odd sun-freeness (`HasInducedSun`,
`HasInducedExtendedSun`, `IsOddSunFree`, `IsOddExtendedSunFree`), special paths
(`IsSpecialPath`), and $k$-super suns (`IsSuperSun`, `superSunGraphFin`, `IsOddSuperSunFree`).

## Main declarations

- **Extended suns & suns**: `IsExtendedSun`, `IsSun`, `IsSun.isExtendedSun`, `HasInducedSun`,
  `HasInducedExtendedSun`, `IsOddSunFree`, `IsOddExtendedSunFree`, `sunGraphFin`,
  `isSun_sunGraphFin`, `isExtendedSun_sunGraphFin`.
- **Special paths**: `IsSpecialPath`, `isSpecialPath_pathGraph_succ`,
  `isSpecialPath_top_fin_three`, `IsSpecialPath.exists_isSimplicial`.
- **Super suns**: `IsSuperSun`, `HasInducedSuperSun`, `IsOddSuperSunFree`, `superSunGraphFin`,
  `isSuperSun_superSunGraphFin`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`), Definition
`\ref{extendedsungraph}` (lines 106–109), Section 2 (lines 213–215), Section 3 (lines 263–270).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

/-! ### Extended Suns, Suns, Special Paths, and Super Suns -/

section SunsAndSpecialPaths

variable {V W : Type*}

/-- A graph `G` is a **$k$-extended sun** (`3 ≤ k`) if its vertex set partitions into a
$k$-vertex Hamiltonian subgraph `H_verts` with cycle `v : Fin k → V` and `k` pairwise disjoint
nonempty simplicial cliques `A i` each adjacent to `(A i \ {u}) ∪ {v i, v (i + 1)}`. -/
def IsExtendedSun (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (hk : 3 ≤ k), let _ : NeZero k := ⟨by omega⟩
    ∃ (H_verts : Set V) (v : Fin k → V) (A : Fin k → Set V),
      Function.Injective v ∧ Set.range v = H_verts ∧ (∀ i : Fin k, G.Adj (v i) (v (i + 1))) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ (∀ i, (A i).Nonempty) ∧
      (∀ i, G.IsClique (A i)) ∧ (⋃ i, A i) = H_vertsᶜ ∧ (∀ i, ∀ u ∈ A i, G.IsSimplicial u) ∧
      ∀ (i : Fin k) (u : V), u ∈ A i →
        ∀ w : V, G.Adj u w ↔ (w ∈ A i ∧ w ≠ u) ∨ w = v i ∨ w = v (i + 1)

lemma isExtendedSun_def (G : SimpleGraph V) (k : ℕ) :
    IsExtendedSun G k = (∃ (hk : 3 ≤ k), let _ : NeZero k := ⟨by omega⟩
      ∃ (H_verts : Set V) (v : Fin k → V) (A : Fin k → Set V),
        Function.Injective v ∧ Set.range v = H_verts ∧ (∀ i : Fin k, G.Adj (v i) (v (i + 1))) ∧
        Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ (∀ i, (A i).Nonempty) ∧
        (∀ i, G.IsClique (A i)) ∧ (⋃ i, A i) = H_vertsᶜ ∧ (∀ i, ∀ u ∈ A i, G.IsSimplicial u) ∧
        ∀ (i : Fin k) (u : V), u ∈ A i →
          ∀ w : V, G.Adj u w ↔ (w ∈ A i ∧ w ≠ u) ∨ w = v i ∨ w = v (i + 1)) := rfl

@[grind =] lemma isExtendedSun_iff (G : SimpleGraph V) (k : ℕ) :
    IsExtendedSun G k ↔ ∃ (hk : 3 ≤ k), let _ : NeZero k := ⟨by omega⟩
      ∃ (H_verts : Set V) (v : Fin k → V) (A : Fin k → Set V),
        Function.Injective v ∧ Set.range v = H_verts ∧ (∀ i : Fin k, G.Adj (v i) (v (i + 1))) ∧
        Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ (∀ i, (A i).Nonempty) ∧
        (∀ i, G.IsClique (A i)) ∧ (⋃ i, A i) = H_vertsᶜ ∧ (∀ i, ∀ u ∈ A i, G.IsSimplicial u) ∧
        ∀ (i : Fin k) (u : V), u ∈ A i →
          ∀ w : V, G.Adj u w ↔ (w ∈ A i ∧ w ≠ u) ∨ w = v i ∨ w = v (i + 1) := Iff.rfl

private lemma isExtendedSun_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} (hG : IsExtendedSun G k) : IsExtendedSun H k := by
  obtain ⟨hk, H_verts, v, A, hvinj, hvrange, hvadj, hAdisj, hAne, hAcl, hApart, hAsimp, hAadj⟩ := hG
  let _ : NeZero k := ⟨by omega⟩
  refine ⟨hk, e '' H_verts, fun i ↦ e (v i), fun i ↦ e '' A i, e.injective.comp hvinj,
    by ext w; simp [← hvrange], fun i ↦ e.map_adj_iff.mpr (hvadj i),
    fun i j hij ↦ (Set.disjoint_image_iff e.injective).mpr (hAdisj hij),
    fun i ↦ (hAne i).image e, ?_, ?_, ?_, ?_⟩
  · rintro i _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact e.map_adj_iff.mpr (hAcl i ha hb (e.injective.ne_iff.mp hne))
  · rw [← Set.image_iUnion, hApart]; ext w
    exact ⟨fun ⟨x, hx, hxw⟩ ⟨y, hy, hyw⟩ ↦ hx (e.injective (hxw.trans hyw.symm) ▸ hy),
      fun hw ↦ ⟨e.symm w, fun h ↦ hw ⟨e.symm w, h, e.apply_symm_apply w⟩, e.apply_symm_apply w⟩⟩
  · rintro i _ ⟨u, hu, rfl⟩; exact (e.isSimplicial_iff u).mpr (hAsimp i u hu)
  · rintro i _ ⟨u, hu, rfl⟩ w
    have hmem : ∀ y : W, (∃ x ∈ A i, e x = y) ↔ e.symm y ∈ A i := fun y ↦
      ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
       fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    have hsim := hAadj i u hu (e.symm w); rw [← e.map_adj_iff] at hsim
    simpa [Set.mem_image, hmem, e.apply_symm_apply, e.symm_apply_eq, e.injective.eq_iff] using hsim

theorem iso_isExtendedSun_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    IsExtendedSun G k ↔ IsExtendedSun H k := ⟨isExtendedSun_map e, isExtendedSun_map e.symm⟩

/-- A graph `G` is a **$k$-sun** (`3 ≤ k`) if its vertex set partitions via `Sum.elim v u` into a
Hamiltonian cycle `v : Fin k → V` and vertices `u : Fin k → V` with `N(u i) = {v i, v (i + 1)}`. -/
def IsSun (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (hk : 3 ≤ k), let _ : NeZero k := ⟨by omega⟩
    ∃ v u : Fin k → V, Function.Bijective (Sum.elim v u) ∧
      (∀ i : Fin k, G.Adj (v i) (v (i + 1))) ∧
      ∀ (i : Fin k) (w : V), G.Adj (u i) w ↔ w = v i ∨ w = v (i + 1)

lemma isSun_def (G : SimpleGraph V) (k : ℕ) :
    IsSun G k = (∃ (hk : 3 ≤ k), let _ : NeZero k := ⟨by omega⟩
      ∃ v u : Fin k → V, Function.Bijective (Sum.elim v u) ∧
        (∀ i : Fin k, G.Adj (v i) (v (i + 1))) ∧
        ∀ (i : Fin k) (w : V), G.Adj (u i) w ↔ w = v i ∨ w = v (i + 1)) := rfl

@[grind =] lemma isSun_iff (G : SimpleGraph V) (k : ℕ) :
    IsSun G k ↔ ∃ (hk : 3 ≤ k), let _ : NeZero k := ⟨by omega⟩
      ∃ v u : Fin k → V, Function.Bijective (Sum.elim v u) ∧
        (∀ i : Fin k, G.Adj (v i) (v (i + 1))) ∧
        ∀ (i : Fin k) (w : V), G.Adj (u i) w ↔ w = v i ∨ w = v (i + 1) := Iff.rfl

private lemma isSun_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} (hG : IsSun G k) : IsSun H k := by
  obtain ⟨hk, v, u, hbij, hvadj, huadj⟩ := hG; let _ : NeZero k := ⟨by omega⟩
  refine ⟨hk, fun i ↦ e (v i), fun i ↦ e (u i), ?_, fun i ↦ e.map_adj_iff.mpr (hvadj i),
    fun i w ↦ ?_⟩
  · rw [show Sum.elim (fun i ↦ e (v i)) (fun i ↦ e (u i)) = e ∘ Sum.elim v u by ext (i | i) <;> rfl]
    exact e.bijective.comp hbij
  · have hsim := huadj i (e.symm w); rw [← e.map_adj_iff] at hsim
    simpa [e.apply_symm_apply, e.symm_apply_eq] using hsim

theorem iso_isSun_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    IsSun G k ↔ IsSun H k := ⟨isSun_map e, isSun_map e.symm⟩

/-- Every $k$-sun is a $k$-extended sun. -/
theorem IsSun.isExtendedSun {G : SimpleGraph V} {k : ℕ} (h : IsSun G k) : IsExtendedSun G k := by
  obtain ⟨hk, v, u, hbij, hvadj, huadj⟩ := h; let _ : NeZero k := ⟨by omega⟩
  have hvinj : Function.Injective v := fun i j hij ↦
    Sum.inl.inj (hbij.injective (show Sum.elim v u (.inl i) = Sum.elim v u (.inl j) from hij))
  have huinj : Function.Injective u := fun i j hij ↦
    Sum.inr.inj (hbij.injective (show Sum.elim v u (.inr i) = Sum.elim v u (.inr j) from hij))
  refine ⟨hk, Set.range v, v, fun i ↦ {u i}, hvinj, rfl, hvadj,
    fun i j hij ↦ Set.disjoint_singleton.mpr (huinj.ne hij),
    fun i ↦ Set.singleton_nonempty (u i), fun i ↦ isClique_singleton (u i), ?_, ?_, ?_⟩
  · ext w; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_range]
    refine ⟨fun ⟨i, hwi⟩ ⟨j, hvj⟩ ↦ absurd (hbij.injective (show Sum.elim v u (.inl j) =
        Sum.elim v u (.inr i) from hvj.trans hwi)) (by simp), fun hnot ↦ ?_⟩
    rcases hbij.surjective w with ⟨x | x, hx⟩
    · exact (hnot ⟨x, hx⟩).elim
    · exact ⟨x, hx.symm⟩
  · rintro i x rfl a ha b hb hab
    rw [mem_neighborSet, huadj i a] at ha; rw [mem_neighborSet, huadj i b] at hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [(hab rfl).elim, hvadj i, (hvadj i).symm, (hab rfl).elim]
  · rintro i x hx w; rw [Set.mem_singleton_iff] at hx; subst hx; simp [huadj i w]

/-- A graph `G` has an **induced $k$-sun** if some subset of vertices induces a $k$-sun. -/
def HasInducedSun (G : SimpleGraph V) (k : ℕ) : Prop := ∃ S : Set V, IsSun (G.induce S) k

lemma hasInducedSun_def (G : SimpleGraph V) (k : ℕ) :
    HasInducedSun G k = ∃ S : Set V, IsSun (G.induce S) k := rfl

@[grind =] lemma hasInducedSun_iff (G : SimpleGraph V) (k : ℕ) :
    HasInducedSun G k ↔ ∃ S : Set V, IsSun (G.induce S) k := Iff.rfl

theorem HasInducedSun.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : HasInducedSun G k) (f : G ↪g H) : HasInducedSun H k :=
  let ⟨S, hS⟩ := h; let emb := f.comp (Embedding.induce S)
  ⟨Set.range emb, (iso_isSun_iff emb.isoInduceRange k).mp hS⟩

theorem HasInducedSun.of_induce {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (h : HasInducedSun (G.induce S) k) : HasInducedSun G k := h.of_embedding (Embedding.induce S)

theorem iso_hasInducedSun_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    HasInducedSun G k ↔ HasInducedSun H k :=
  ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ h.of_embedding e.symm.toEmbedding⟩

/-- `G` has an **induced $k$-extended sun** if some induced subgraph is a $k$-extended sun. -/
def HasInducedExtendedSun (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Set V, IsExtendedSun (G.induce S) k

lemma hasInducedExtendedSun_def (G : SimpleGraph V) (k : ℕ) :
    HasInducedExtendedSun G k = ∃ S : Set V, IsExtendedSun (G.induce S) k := rfl

@[grind =] lemma hasInducedExtendedSun_iff (G : SimpleGraph V) (k : ℕ) :
    HasInducedExtendedSun G k ↔ ∃ S : Set V, IsExtendedSun (G.induce S) k := Iff.rfl

theorem HasInducedExtendedSun.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : HasInducedExtendedSun G k) (f : G ↪g H) : HasInducedExtendedSun H k :=
  let ⟨S, hS⟩ := h; let emb := f.comp (Embedding.induce S)
  ⟨Set.range emb, (iso_isExtendedSun_iff emb.isoInduceRange k).mp hS⟩

theorem HasInducedExtendedSun.of_induce {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (h : HasInducedExtendedSun (G.induce S) k) : HasInducedExtendedSun G k :=
  h.of_embedding (Embedding.induce S)

theorem iso_hasInducedExtendedSun_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) : HasInducedExtendedSun G k ↔ HasInducedExtendedSun H k :=
  ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ h.of_embedding e.symm.toEmbedding⟩

theorem HasInducedSun.hasInducedExtendedSun {G : SimpleGraph V} {k : ℕ}
    (h : HasInducedSun G k) : HasInducedExtendedSun G k := let ⟨S, hS⟩ := h; ⟨S, hS.isExtendedSun⟩

/-- Every $k$-extended sun contains a $k$-sun as an induced subgraph. -/
theorem IsExtendedSun.hasInducedSun {G : SimpleGraph V} {k : ℕ} (h : IsExtendedSun G k) :
    HasInducedSun G k := by
  obtain ⟨hk, H_verts, v, A, hvinj, hvrange, hvadj, hAdisj, hAne, _, hApart, _, hAadj⟩ := h
  let _ : NeZero k := ⟨by omega⟩; choose u hu using hAne
  refine ⟨H_verts ∪ Set.range u, hk, fun i ↦ ⟨v i, Or.inl (hvrange ▸ ⟨i, rfl⟩)⟩,
    fun i ↦ ⟨u i, Or.inr ⟨i, rfl⟩⟩, ⟨?_, ?_⟩, fun i ↦ hvadj i, fun i w ↦ ?_⟩
  · rintro (i | i) (j | j) heq
    · exact congrArg Sum.inl (hvinj (congrArg Subtype.val heq))
    · have hval : v i = u j := congrArg Subtype.val heq
      have hmem : v i ∈ H_vertsᶜ := hApart ▸ Set.mem_iUnion.mpr ⟨j, hval ▸ hu j⟩
      exact absurd (hvrange ▸ ⟨i, rfl⟩) hmem
    · have hval : u i = v j := congrArg Subtype.val heq
      have hmem : v j ∈ H_vertsᶜ := hApart ▸ Set.mem_iUnion.mpr ⟨i, hval.symm ▸ hu i⟩
      exact absurd (hvrange ▸ ⟨j, rfl⟩) hmem
    · have hval : u i = u j := congrArg Subtype.val heq; by_contra hne
      exact Set.disjoint_left.mp (hAdisj fun h ↦ hne (congrArg Sum.inr h)) (hu i) (hval ▸ hu j)
  · rintro ⟨w, hwH | ⟨i, rfl⟩⟩
    · obtain ⟨i, rfl⟩ := hvrange ▸ hwH; exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i, rfl⟩
  · simp only [induce_adj, Subtype.ext_iff, hAadj i (u i) (hu i) w.1]
    refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1)) (fun h2 ↦ Or.inr (Or.inr h2))⟩
    rintro (⟨hwA, hne⟩ | hwi | hwi)
    · exfalso; rcases w.2 with hwH | ⟨j, hj⟩
      · exact (hApart ▸ Set.mem_iUnion.mpr ⟨i, hwA⟩) hwH
      · by_cases hij : i = j
        · subst hij; exact hne hj.symm
        · exact Set.disjoint_left.mp (hAdisj hij) hwA (hj ▸ hu j)
    · exact Or.inl hwi
    · exact Or.inr hwi

theorem HasInducedExtendedSun.hasInducedSun {G : SimpleGraph V} {k : ℕ}
    (h : HasInducedExtendedSun G k) : HasInducedSun G k :=
  let ⟨_, hS⟩ := h; hS.hasInducedSun.of_induce

/-- A graph `G` is **odd sun-free** if it contains no induced $k$-sun for any odd `k`. -/
def IsOddSunFree (G : SimpleGraph V) : Prop := ∀ k : ℕ, Odd k → ¬ HasInducedSun G k

lemma isOddSunFree_def (G : SimpleGraph V) :
    IsOddSunFree G = ∀ k : ℕ, Odd k → ¬ HasInducedSun G k := rfl

@[grind =] lemma isOddSunFree_iff (G : SimpleGraph V) :
    IsOddSunFree G ↔ ∀ k : ℕ, Odd k → ¬ HasInducedSun G k := Iff.rfl

theorem IsOddSunFree.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsOddSunFree H) (f : G ↪g H) : IsOddSunFree G :=
  fun k hk hsun ↦ hH k hk (hsun.of_embedding f)

theorem IsOddSunFree.induce {G : SimpleGraph V} (hG : IsOddSunFree G) (S : Set V) :
    IsOddSunFree (G.induce S) := hG.of_embedding (Embedding.induce S)

theorem iso_isOddSunFree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsOddSunFree G ↔ IsOddSunFree H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- A graph `G` is **odd extended sun-free** if it contains no induced odd extended sun. -/
def IsOddExtendedSunFree (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, Odd k → ¬ HasInducedExtendedSun G k

lemma isOddExtendedSunFree_def (G : SimpleGraph V) :
    IsOddExtendedSunFree G = ∀ k : ℕ, Odd k → ¬ HasInducedExtendedSun G k := rfl

@[grind =] lemma isOddExtendedSunFree_iff (G : SimpleGraph V) :
    IsOddExtendedSunFree G ↔ ∀ k : ℕ, Odd k → ¬ HasInducedExtendedSun G k := Iff.rfl

theorem IsOddExtendedSunFree.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsOddExtendedSunFree H) (f : G ↪g H) : IsOddExtendedSunFree G :=
  fun k hk hex ↦ hH k hk (hex.of_embedding f)

theorem IsOddExtendedSunFree.induce {G : SimpleGraph V} (hG : IsOddExtendedSunFree G) (S : Set V) :
    IsOddExtendedSunFree (G.induce S) := hG.of_embedding (Embedding.induce S)

theorem iso_isOddExtendedSunFree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsOddExtendedSunFree G ↔ IsOddExtendedSunFree H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

theorem IsOddExtendedSunFree.isOddSunFree {G : SimpleGraph V} (h : IsOddExtendedSunFree G) :
    IsOddSunFree G := fun k hk hsun ↦ h k hk hsun.hasInducedExtendedSun

theorem IsOddSunFree.isOddExtendedSunFree {G : SimpleGraph V} (h : IsOddSunFree G) :
    IsOddExtendedSunFree G := fun k hk hex ↦ h k hk hex.hasInducedSun

theorem isOddExtendedSunFree_iff_isOddSunFree (G : SimpleGraph V) :
    IsOddExtendedSunFree G ↔ IsOddSunFree G :=
  ⟨IsOddExtendedSunFree.isOddSunFree, IsOddSunFree.isOddExtendedSunFree⟩

private lemma fin_ne_add_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) : i ≠ i + 1 := by
  intro h; have h1 : (1 : Fin k) = 0 := by simpa using h.symm
  have hval : (1 : Fin k).val = 0 := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hval

/-- Canonical $k$-sun graph on `Fin k ⊕ Fin k` (`[NeZero k]`). -/
def sunGraphFin (k : ℕ) [NeZero k] : SimpleGraph (Fin k ⊕ Fin k) where
  Adj | .inl i, .inl j => i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
      | .inr i, .inl w => w = i ∨ w = i + 1
      | .inl w, .inr i => w = i ∨ w = i + 1
      | .inr _, .inr _ => False
  symm := ⟨by rintro (i | i) (j | j) h; exacts [⟨h.1.symm, h.2.symm⟩, h, h, h]⟩
  loopless := ⟨by rintro (i | i) h; exacts [h.1 rfl, h]⟩

/-- Non-vacuity witness for `IsSun` and `IsExtendedSun` for all `k ≥ 3`. -/
theorem isSun_sunGraphFin {k : ℕ} [NeZero k] (hk : 3 ≤ k) : IsSun (sunGraphFin k) k := by
  refine ⟨hk, Sum.inl, Sum.inr, ?_, fun i ↦ ⟨fin_ne_add_one hk i, Or.inl rfl⟩,
    fun i w ↦ by rcases w with w | w <;> simp [sunGraphFin]⟩
  rw [show Sum.elim (Sum.inl : Fin k → Fin k ⊕ Fin k) Sum.inr = id by ext (i | i) <;> rfl]
  exact Function.bijective_id

theorem isExtendedSun_sunGraphFin {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    IsExtendedSun (sunGraphFin k) k := (isSun_sunGraphFin hk).isExtendedSun

/-- A graph `G` is a **special path** if its vertex set partitions into an induced path
`p : Fin (n + 1) → V` (`1 ≤ n + 1`) and pairwise distinct simplicial vertices `u e` indexed by
`S : Set (Fin n)` forming free triangles on edges `e ∈ S` of `p`. -/
def IsSpecialPath (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (p : Fin (n + 1) → V) (S : Set (Fin n)) (u : S → V),
    Function.Injective p ∧ Function.Injective u ∧
    Disjoint (Set.range p) (Set.range u) ∧ Set.range p ∪ Set.range u = Set.univ ∧
    (∀ i j : Fin (n + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    ∀ (e : S) (w : V), G.Adj (u e) w ↔ w = p e.1.castSucc ∨ w = p e.1.succ

lemma isSpecialPath_def (G : SimpleGraph V) :
    IsSpecialPath G = (∃ (n : ℕ) (p : Fin (n + 1) → V) (S : Set (Fin n)) (u : S → V),
      Function.Injective p ∧ Function.Injective u ∧
      Disjoint (Set.range p) (Set.range u) ∧ Set.range p ∪ Set.range u = Set.univ ∧
      (∀ i j : Fin (n + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      ∀ (e : S) (w : V), G.Adj (u e) w ↔ w = p e.1.castSucc ∨ w = p e.1.succ) := rfl

@[grind =] lemma isSpecialPath_iff (G : SimpleGraph V) :
    IsSpecialPath G ↔ ∃ (n : ℕ) (p : Fin (n + 1) → V) (S : Set (Fin n)) (u : S → V),
      Function.Injective p ∧ Function.Injective u ∧
      Disjoint (Set.range p) (Set.range u) ∧ Set.range p ∪ Set.range u = Set.univ ∧
      (∀ i j : Fin (n + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      ∀ (e : S) (w : V), G.Adj (u e) w ↔ w = p e.1.castSucc ∨ w = p e.1.succ := Iff.rfl

private lemma isSpecialPath_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsSpecialPath G) : IsSpecialPath H := by
  obtain ⟨n, p, S, u, hpinj, huinj, hdisj, huniv, hpadj, huadj⟩ := hG
  refine ⟨n, fun i ↦ e (p i), S, fun s ↦ e (u s), e.injective.comp hpinj,
    e.injective.comp huinj, ?_, ?_, fun i j ↦ ?_, fun s w ↦ ?_⟩
  · change Disjoint (Set.range (e ∘ p)) (Set.range (e ∘ u))
    rw [Set.range_comp, Set.range_comp]; exact (Set.disjoint_image_iff e.injective).mpr hdisj
  · change Set.range (e ∘ p) ∪ Set.range (e ∘ u) = Set.univ
    rw [Set.range_comp, Set.range_comp, ← Set.image_union, huniv,
      Set.image_univ_of_surjective e.surjective]
  · simpa [e.map_adj_iff] using hpadj i j
  · have hsim := huadj s (e.symm w); rw [← e.map_adj_iff] at hsim
    simpa [e.apply_symm_apply, e.symm_apply_eq] using hsim

theorem iso_isSpecialPath_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsSpecialPath G ↔ IsSpecialPath H := ⟨isSpecialPath_map e, isSpecialPath_map e.symm⟩

/-- Every finite path graph `pathGraph (n + 1)` is a special path. -/
theorem isSpecialPath_pathGraph_succ (n : ℕ) : IsSpecialPath (pathGraph (n + 1)) :=
  ⟨n, id, ∅, isEmptyElim, Function.injective_id, isEmptyElim, by simp, by simp,
    fun _ _ ↦ pathGraph_adj, fun e ↦ e.2.elim⟩

/-- The triangle $K_3$ is a special path (`n = 1`, one edge with a triangle vertex). -/
theorem isSpecialPath_top_fin_three : IsSpecialPath (⊤ : SimpleGraph (Fin 3)) := by
  let p : Fin 2 → Fin 3 | 0 => 0 | 1 => 1
  refine ⟨1, p, Set.univ, fun _ ↦ 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]
  · intro a b _; exact Subtype.ext (Fin.eq_zero a.1 |>.trans (Fin.eq_zero b.1).symm)
  · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨⟨_, _⟩, h⟩; fin_cases i <;> simp [p] at h
  · ext w; fin_cases w <;> simp [p]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [p]
  · rintro ⟨e, _⟩ w; fin_cases e; fin_cases w <;> simp [p]

/-- Every special path contains a simplicial vertex (`p 0` or `u ⟨0, _⟩`). -/
theorem IsSpecialPath.exists_isSimplicial {G : SimpleGraph V} (h : IsSpecialPath G) :
    ∃ v : V, G.IsSimplicial v := by
  classical
  obtain ⟨n, p, S, u, hpinj, _, _, huniv, hpadj, huadj⟩ := h
  rcases n with _ | n
  · refine ⟨p 0, fun a ha _ _ _ ↦ ?_⟩; rw [mem_neighborSet] at ha
    rcases Set.eq_univ_iff_forall.mp huniv a with ⟨i, rfl⟩ | ⟨e, rfl⟩
    · have hi0 : i = 0 := Fin.eq_zero i; subst hi0; exact (G.irrefl ha).elim
    · exact Fin.elim0 e.1
  · by_cases h0 : (0 : Fin (n + 1)) ∈ S
    · refine ⟨u ⟨0, h0⟩, fun a ha b hb hab ↦ ?_⟩
      rw [mem_neighborSet, huadj ⟨0, h0⟩ a] at ha; rw [mem_neighborSet, huadj ⟨0, h0⟩ b] at hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact (hab rfl).elim | exact (hpadj 0 1).mpr (Or.inl rfl) |
          exact (hpadj 1 0).mpr (Or.inr rfl)
    · refine ⟨p 0, fun a ha b hb hab ↦ ?_⟩
      have huniq : ∀ z, G.Adj (p 0) z → z = p 1 := fun z hz ↦ by
        rcases Set.eq_univ_iff_forall.mp huniv z with ⟨j, rfl⟩ | ⟨e, rfl⟩
        · rcases (hpadj 0 j).mp hz with h1 | h1
          · exact congrArg p (Fin.ext (by simp only [Fin.val_zero] at h1; exact h1.symm))
          · simp only [Fin.val_zero] at h1; omega
        · rcases (huadj e (p 0)).mp hz.symm with he0 | he1
          · exact absurd ((Fin.ext (by simpa using congrArg Fin.val (hpinj he0.symm)) :
              e.1 = 0) ▸ e.2) h0
          · have := congrArg Fin.val (hpinj he1.symm); simp at this
      rw [mem_neighborSet] at ha hb; exact (hab ((huniq a ha).trans (huniq b hb).symm)).elim

/-- A graph `G` is a **$k$-super sun** (`3 ≤ k`) if its vertex set partitions into a $k$-vertex
Hamiltonian subgraph `H_verts` with cycle `v : Fin k → V` and `k` pairwise disjoint induced paths
`P_i` of `3 * m i + 1` vertices (`1 ≤ m i`) joining `v i` and `v (i + 1)` with no other edges. -/
def IsSuperSun (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (hk : 3 ≤ k), let _ : NeZero k := ⟨by omega⟩
    ∃ (H_verts : Set V) (v : Fin k → V) (m : Fin k → ℕ) (p : ∀ i : Fin k, Fin (3 * m i + 1) → V),
      Function.Injective v ∧ Set.range v = H_verts ∧ (∀ i : Fin k, G.Adj (v i) (v (i + 1))) ∧
      (∀ i : Fin k, 1 ≤ m i) ∧ (∀ i : Fin k, Function.Injective (p i)) ∧
      Pairwise (fun i j ↦ Disjoint (Set.range (p i)) (Set.range (p j))) ∧
      (⋃ i : Fin k, Set.range (p i)) = H_vertsᶜ ∧
      ∀ (i : Fin k) (j : Fin (3 * m i + 1)) (w : V), G.Adj (p i j) w ↔
        (∃ r : Fin (3 * m i + 1), w = p i r ∧ (j.val + 1 = r.val ∨ r.val + 1 = j.val)) ∨
        (j.val = 0 ∧ w = v i) ∨ (j.val = 3 * m i ∧ w = v (i + 1))

lemma isSuperSun_def (G : SimpleGraph V) (k : ℕ) :
    IsSuperSun G k = (∃ (hk : 3 ≤ k), let _ : NeZero k := ⟨by omega⟩
      ∃ (H_verts : Set V) (v : Fin k → V) (m : Fin k → ℕ)
          (p : ∀ i : Fin k, Fin (3 * m i + 1) → V),
        Function.Injective v ∧ Set.range v = H_verts ∧ (∀ i : Fin k, G.Adj (v i) (v (i + 1))) ∧
        (∀ i : Fin k, 1 ≤ m i) ∧ (∀ i : Fin k, Function.Injective (p i)) ∧
        Pairwise (fun i j ↦ Disjoint (Set.range (p i)) (Set.range (p j))) ∧
        (⋃ i : Fin k, Set.range (p i)) = H_vertsᶜ ∧
        ∀ (i : Fin k) (j : Fin (3 * m i + 1)) (w : V), G.Adj (p i j) w ↔
          (∃ r : Fin (3 * m i + 1), w = p i r ∧ (j.val + 1 = r.val ∨ r.val + 1 = j.val)) ∨
          (j.val = 0 ∧ w = v i) ∨ (j.val = 3 * m i ∧ w = v (i + 1))) := rfl

@[grind =] lemma isSuperSun_iff (G : SimpleGraph V) (k : ℕ) :
    IsSuperSun G k ↔ ∃ (hk : 3 ≤ k), let _ : NeZero k := ⟨by omega⟩
      ∃ (H_verts : Set V) (v : Fin k → V) (m : Fin k → ℕ)
          (p : ∀ i : Fin k, Fin (3 * m i + 1) → V),
        Function.Injective v ∧ Set.range v = H_verts ∧ (∀ i : Fin k, G.Adj (v i) (v (i + 1))) ∧
        (∀ i : Fin k, 1 ≤ m i) ∧ (∀ i : Fin k, Function.Injective (p i)) ∧
        Pairwise (fun i j ↦ Disjoint (Set.range (p i)) (Set.range (p j))) ∧
        (⋃ i : Fin k, Set.range (p i)) = H_vertsᶜ ∧
        ∀ (i : Fin k) (j : Fin (3 * m i + 1)) (w : V), G.Adj (p i j) w ↔
          (∃ r : Fin (3 * m i + 1), w = p i r ∧ (j.val + 1 = r.val ∨ r.val + 1 = j.val)) ∨
          (j.val = 0 ∧ w = v i) ∨ (j.val = 3 * m i ∧ w = v (i + 1)) := Iff.rfl

private lemma isSuperSun_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} (hG : IsSuperSun G k) : IsSuperSun H k := by
  obtain ⟨hk, H_verts, v, m, p, hvinj, hvrange, hvadj, hm, hpinj, hpdisj, hppart, hpadj⟩ := hG
  let _ : NeZero k := ⟨by omega⟩
  refine ⟨hk, e '' H_verts, fun i ↦ e (v i), m, fun i j ↦ e (p i j),
    e.injective.comp hvinj, by ext w; simp [← hvrange], fun i ↦ e.map_adj_iff.mpr (hvadj i),
    hm, fun i ↦ e.injective.comp (hpinj i), fun i j hij ↦ ?_, ?_, fun i j w ↦ ?_⟩
  · change Disjoint (Set.range (e ∘ p i)) (Set.range (e ∘ p j))
    rw [Set.range_comp, Set.range_comp]; exact (Set.disjoint_image_iff e.injective).mpr (hpdisj hij)
  · have hr : ∀ i, Set.range (fun x ↦ e (p i x)) = e '' Set.range (p i) := fun i ↦ by ext w; simp
    simp_rw [hr]; rw [← Set.image_iUnion, hppart]; ext w
    exact ⟨fun ⟨x, hx, hxw⟩ ⟨y, hy, hyw⟩ ↦ hx (e.injective (hxw.trans hyw.symm) ▸ hy),
      fun hw ↦ ⟨e.symm w, fun h ↦ hw ⟨e.symm w, h, e.apply_symm_apply w⟩, e.apply_symm_apply w⟩⟩
  · have hsim := hpadj i j (e.symm w); rw [← e.map_adj_iff] at hsim
    simpa [e.apply_symm_apply, e.symm_apply_eq] using hsim

theorem iso_isSuperSun_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    IsSuperSun G k ↔ IsSuperSun H k := ⟨isSuperSun_map e, isSuperSun_map e.symm⟩

/-- A graph `G` has an **induced $k$-super sun** if some subset induces a $k$-super sun. -/
def HasInducedSuperSun (G : SimpleGraph V) (k : ℕ) : Prop := ∃ S : Set V, IsSuperSun (G.induce S) k

lemma hasInducedSuperSun_def (G : SimpleGraph V) (k : ℕ) :
    HasInducedSuperSun G k = ∃ S : Set V, IsSuperSun (G.induce S) k := rfl

@[grind =] lemma hasInducedSuperSun_iff (G : SimpleGraph V) (k : ℕ) :
    HasInducedSuperSun G k ↔ ∃ S : Set V, IsSuperSun (G.induce S) k := Iff.rfl

theorem HasInducedSuperSun.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : HasInducedSuperSun G k) (f : G ↪g H) : HasInducedSuperSun H k :=
  let ⟨S, hS⟩ := h; let emb := f.comp (Embedding.induce S)
  ⟨Set.range emb, (iso_isSuperSun_iff emb.isoInduceRange k).mp hS⟩

theorem HasInducedSuperSun.of_induce {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (h : HasInducedSuperSun (G.induce S) k) : HasInducedSuperSun G k :=
  h.of_embedding (Embedding.induce S)

theorem iso_hasInducedSuperSun_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    HasInducedSuperSun G k ↔ HasInducedSuperSun H k :=
  ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ h.of_embedding e.symm.toEmbedding⟩

/-- A graph `G` is **odd super sun-free** if it contains no induced $k$-super sun for odd `k`. -/
def IsOddSuperSunFree (G : SimpleGraph V) : Prop := ∀ k : ℕ, Odd k → ¬ HasInducedSuperSun G k

lemma isOddSuperSunFree_def (G : SimpleGraph V) :
    IsOddSuperSunFree G = ∀ k : ℕ, Odd k → ¬ HasInducedSuperSun G k := rfl

@[grind =] lemma isOddSuperSunFree_iff (G : SimpleGraph V) :
    IsOddSuperSunFree G ↔ ∀ k : ℕ, Odd k → ¬ HasInducedSuperSun G k := Iff.rfl

theorem IsOddSuperSunFree.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsOddSuperSunFree H) (f : G ↪g H) : IsOddSuperSunFree G :=
  fun k hk hss ↦ hH k hk (hss.of_embedding f)

theorem IsOddSuperSunFree.induce {G : SimpleGraph V} (hG : IsOddSuperSunFree G) (S : Set V) :
    IsOddSuperSunFree (G.induce S) := hG.of_embedding (Embedding.induce S)

theorem iso_isOddSuperSunFree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsOddSuperSunFree G ↔ IsOddSuperSunFree H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Canonical $k$-super sun graph (`m_i = 1`, `4`-vertex paths) on `Fin k ⊕ (Fin k × Fin 4)`. -/
def superSunGraphFin (k : ℕ) [NeZero k] : SimpleGraph (Fin k ⊕ (Fin k × Fin 4)) where
  Adj | .inl i, .inl j => i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
      | .inr (i, r), .inr (j, s) => i = j ∧ (r.val + 1 = s.val ∨ s.val + 1 = r.val)
      | .inl w, .inr (i, r) => (r.val = 0 ∧ w = i) ∨ (r.val = 3 ∧ w = i + 1)
      | .inr (i, r), .inl w => (r.val = 0 ∧ w = i) ∨ (r.val = 3 ∧ w = i + 1)
  symm := ⟨by rintro (i | ⟨i, r⟩) (j | ⟨j, s⟩) h
              exacts [⟨h.1.symm, h.2.symm⟩, h, h, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨by rintro (i | ⟨i, r⟩) h; exacts [h.1 rfl, by omega]⟩

/-- Non-vacuity witness for `IsSuperSun` for all `k ≥ 3`. -/
theorem isSuperSun_superSunGraphFin {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    IsSuperSun (superSunGraphFin k) k := by
  refine ⟨hk, Set.range Sum.inl, Sum.inl, fun _ ↦ 1, fun i r ↦ Sum.inr (i, r),
    Sum.inl_injective, rfl, fun i ↦ ⟨fin_ne_add_one hk i, Or.inl rfl⟩, fun _ ↦ le_rfl,
    fun i r s h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2, fun i j hij ↦ ?_, ?_, fun i j w ↦ ?_⟩
  · change Disjoint (Set.range fun r ↦ Sum.inr (i, r)) (Set.range fun s ↦ Sum.inr (j, s))
    rw [Set.disjoint_left]; rintro _ ⟨r, rfl⟩ ⟨s, hs⟩
    exact hij (Prod.ext_iff.mp (Sum.inr.inj hs)).1.symm
  · ext (w | ⟨i, r⟩)
    · simp
    · simp only [Set.mem_iUnion, Set.mem_range, Sum.inr.injEq, Set.mem_compl_iff,
        reduceCtorEq, not_false_eq_true, exists_false, iff_true]; exact ⟨i, r, rfl⟩
  · rcases w with w | ⟨i', r⟩
    · simp only [superSunGraphFin, reduceCtorEq, false_and, exists_false, false_or,
        Sum.inl.injEq, Nat.mul_one]
    · simp only [superSunGraphFin, reduceCtorEq, and_false, or_false]
      refine ⟨fun ⟨hi, hr⟩ ↦ ⟨r, by rw [hi], hr⟩, fun ⟨r', hr', hval⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inr.inj hr'); exact ⟨rfl, hval⟩

end SunsAndSpecialPaths

end Papers.arxiv_2305_03540
