module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wei, "Cohen-Macaulay weighted chordal
   graphs", arXiv:2309.02414, https://arxiv.org/abs/2309.02414. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02414.Defs
import Mathlib.Order.PiLex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
import PaperLib.RingTheory.StanleyReisner.ShellableCM
import PaperLib.RingTheory.StanleyReisner.Defs
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import TauCeti.RingTheory.CohenMacaulay.Ring

/-!
# Polarization Shelling Proof of Theorem 3.1 `(c) ⇒ (a)`

This module proves that every unmixed weighted chordal graph `G` is Cohen–Macaulay over every
field `K` (implication `(c) ⇒ (a)` of Theorem 3.1 in Shuai Wei, *Cohen-Macaulay Weighted Chordal
Graphs*, `arXiv:2309.02414`), under standard Lean axioms only:

1. **Polarization and purity**: Polarize `I(G_λ)` into the squarefree monomial ideal `polIdeal G K`
   on variables `X_{v,t}` (`1 ≤ t ≤ maxWeight G v`). Minimal hitting sets of polarized edges
   correspond to cardinality-minimal weighted vertex covers, so unmixedness implies that the
   Stanley–Reisner complex `Δ_pol` is pure.
2. **PEO lexicographic shelling**: Using a perfect elimination ordering `σ` of `G.graph`, ordering
   the facets of `Δ_pol` by the lexicographic order on the level vectors of their complementary
   minimal hitting sets yields a shelling order. Hence `K[Δ_pol]` is Cohen–Macaulay.
3. **Depolarization regular sequence**: Iteratively quotienting by the non-zero-divisors
   `X_{v,t} - X_{v,1}` preserves Cohen–Macaulayness and recovers `K[X_v] / I(G_λ)`.
-/

namespace Papers.arxiv_2309_02414

public section

open MvPolynomial

/-! ### Section 1: Maximum incident weights and descent to minimal weighted covers -/

private noncomputable def maxWeight {V : Type*} [Fintype V] (G : WeightedGraph V) (v : V) : ℕ := by
  classical
  exact max 1 (Finset.univ.sup fun u : V ↦ if G.graph.Adj v u then G.weight v u else 0)

private lemma one_le_maxWeight {V : Type*} [Fintype V] (G : WeightedGraph V) (v : V) :
    1 ≤ maxWeight G v := by
  classical exact le_max_left _ _

private lemma maxWeight_pos {V : Type*} [Fintype V] (G : WeightedGraph V) (v : V) :
    0 < maxWeight G v :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_maxWeight G v)

private lemma weight_le_maxWeight {V : Type*} [Fintype V] (G : WeightedGraph V) {v u : V}
    (h : G.graph.Adj v u) : G.weight v u ≤ maxWeight G v := by
  classical
  have h1 : (if G.graph.Adj v u then G.weight v u else 0) ≤
      Finset.univ.sup (fun x : V ↦ if G.graph.Adj v x then G.weight v x else 0) :=
    Finset.le_sup (f := fun x : V ↦ if G.graph.Adj v x then G.weight v x else 0) (Finset.mem_univ u)
  simp only [h, ↓reduceIte] at h1
  exact h1.trans (le_max_right _ _)

/-- If no cover `c' ≤ c` has strictly smaller support, then `c.delta v ≤ maxWeight G v`. -/
private lemma delta_le_maxWeight_of_card_min {V : Type*} [Fintype V]
    {G : WeightedGraph V} {c : WeightedVertexCover G}
    (hmin : ∀ c' : WeightedVertexCover G, c'.Le c → c'.verts = c.verts)
    {v : V} (hv : v ∈ c.verts) : c.delta v ≤ maxWeight G v := by
  classical
  by_contra hlt
  push Not at hlt
  let c' : WeightedVertexCover G :=
    { verts := c.verts.erase v
      delta := c.delta
      delta_pos := fun x hx ↦ c.delta_pos x (Finset.mem_of_mem_erase hx)
      covers := fun x y hxy ↦ by
        rcases c.covers hxy with ⟨hx, hdx⟩ | ⟨hy, hdy⟩
        · have hxv : x ≠ v := fun h ↦
            absurd ((h ▸ hdx).trans (weight_le_maxWeight G (h ▸ hxy))) (not_le.mpr hlt)
          exact Or.inl ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, hdx⟩
        · have hyv : y ≠ v := fun h ↦ by
            subst h; rw [G.weight_symm] at hdy
            exact absurd (hdy.trans (weight_le_maxWeight G hxy.symm)) (not_le.mpr hlt)
          exact Or.inr ⟨Finset.mem_erase.mpr ⟨hyv, hy⟩, hdy⟩ }
  have hle : c'.Le c :=
    (WeightedVertexCover.le_def c' c).mpr ⟨Finset.erase_subset v c.verts, fun _ _ ↦ le_rfl⟩
  have hmem : v ∈ c.verts.erase v := by
    rw [show c.verts.erase v = c.verts from hmin c' hle]
    exact hv
  exact Finset.notMem_erase v c.verts hmem

/-- Every weighted vertex cover `c` dominates a minimal weighted vertex cover `c_min ≤ c`. -/
private lemma exists_minimal_le {V : Type*} [Finite V] {G : WeightedGraph V}
    (c : WeightedVertexCover G) :
    ∃ c_min : WeightedVertexCover G, c_min.Le c ∧ c_min.IsMinimal := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hne1 : ∃ k : ℕ, ∃ c₁ : WeightedVertexCover G, c₁.Le c ∧ c₁.verts.card = k :=
    ⟨c.verts.card, c, c.le_refl, rfl⟩
  obtain ⟨c₁, hc₁_le, hc₁_card⟩ := Nat.find_spec hne1
  have hc₁_supp : ∀ c' : WeightedVertexCover G, c'.Le c₁ → c'.verts = c₁.verts := fun c' hc' ↦
    Finset.eq_of_subset_of_card_le ((WeightedVertexCover.le_def c' c₁).mp hc').1 <|
      hc₁_card.symm ▸ Nat.find_min' hne1 ⟨c', WeightedVertexCover.le_trans hc' hc₁_le, rfl⟩
  have hbound : ∀ c' : WeightedVertexCover G, c'.Le c₁ →
      ∀ v ∈ c₁.verts, c'.delta v ≤ maxWeight G v := fun c' hc' v hv ↦
    delta_le_maxWeight_of_card_min (fun c'' hc'' ↦ by
      rw [hc₁_supp c'' (WeightedVertexCover.le_trans hc'' hc'), hc₁_supp c' hc'])
      ((hc₁_supp c' hc').symm ▸ hv)
  have hne2 : ∃ s : ℕ, ∃ c' : WeightedVertexCover G,
      c'.Le c₁ ∧ ∑ v ∈ c₁.verts, (maxWeight G v - c'.delta v) = s :=
    ⟨∑ v ∈ c₁.verts, (maxWeight G v - c₁.delta v), c₁, c₁.le_refl, rfl⟩
  obtain ⟨c_min, hmin_le, hmin_sum⟩ := Nat.find_spec hne2
  refine ⟨c_min, WeightedVertexCover.le_trans hmin_le hc₁_le,
    (WeightedVertexCover.isMinimal_def c_min).mpr fun c' hc' ↦ ?_⟩
  have hc'_le1 : c'.Le c₁ := WeightedVertexCover.le_trans hc' hmin_le
  refine (WeightedVertexCover.equiv_def c' c_min).mpr
    ⟨by rw [hc₁_supp c' hc'_le1, hc₁_supp c_min hmin_le], fun v hv ↦ ?_⟩
  have hsum_le : ∑ x ∈ c₁.verts, (maxWeight G x - c_min.delta x) ≤
      ∑ x ∈ c₁.verts, (maxWeight G x - c'.delta x) :=
    hmin_sum ▸ Nat.find_min' hne2 ⟨c', hc'_le1, rfl⟩
  have hterm : ∀ x ∈ c₁.verts, maxWeight G x - c'.delta x ≤ maxWeight G x - c_min.delta x :=
    fun x hx ↦ Nat.sub_le_sub_left
      (((WeightedVertexCover.le_def c' c_min).mp hc').2 x ((hc₁_supp c' hc'_le1).symm ▸ hx)) _
  have hv1 : v ∈ c₁.verts := hc₁_supp c' hc'_le1 ▸ hv
  have hsub : maxWeight G v - c'.delta v = maxWeight G v - c_min.delta v := by
    by_contra hne
    have hlt := Finset.sum_lt_sum hterm ⟨v, hv1, lt_of_le_of_ne (hterm v hv1) hne⟩
    omega
  have hb1 := hbound c_min hmin_le v hv1
  have hb2 := hbound c' hc'_le1 v hv1
  have hle_d := ((WeightedVertexCover.le_def c' c_min).mp hc').2 v hv
  omega

/-- On a nonempty finite vertex set, there exists a minimal cover of size `< Fintype.card V`. -/
private lemma exists_minimal_card_lt_card {V : Type*} [Fintype V] [Nonempty V]
    (G : WeightedGraph V) :
    ∃ c : WeightedVertexCover G, c.IsMinimal ∧ c.verts.card < Fintype.card V := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let c₀ : WeightedVertexCover G :=
    { verts := Finset.univ.erase v₀
      delta := fun _ ↦ 1
      delta_pos := fun _ _ ↦ Nat.zero_lt_one
      covers := fun u v huv ↦ by
        by_cases hu : u = v₀
        · have hv : v ≠ v₀ := fun h ↦ G.graph.ne_of_adj huv (hu.trans h.symm)
          exact Or.inr ⟨Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, G.weight_pos huv⟩
        · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩, G.weight_pos huv⟩ }
  obtain ⟨c, hcle, hcmin⟩ := exists_minimal_le c₀
  have hsub := ((WeightedVertexCover.le_def c c₀).mp hcle).1
  have hlt : c₀.verts.card < Fintype.card V :=
    Finset.card_erase_lt_of_mem (Finset.mem_univ v₀)
  exact ⟨c, hcmin, lt_of_le_of_lt (Finset.card_le_card hsub) hlt⟩

/-! ### Section 2: Polarization variables, hitting sets, and purity of `Δ_pol` -/

private abbrev PolVar {V : Type*} [Fintype V] (G : WeightedGraph V) :=
  Σ v : V, Fin (maxWeight G v)

private noncomputable def polEdge {V : Type*} [Fintype V] (G : WeightedGraph V)
    (u v : V) : Finset (PolVar G) := by
  classical
  exact Finset.univ.filter fun p : PolVar G ↦ (p.1 = u ∨ p.1 = v) ∧ p.2.1 < G.weight u v

private lemma mem_polEdge_iff {V : Type*} [Fintype V] {G : WeightedGraph V}
    {u v : V} {p : PolVar G} :
    p ∈ polEdge G u v ↔ (p.1 = u ∨ p.1 = v) ∧ p.2.1 < G.weight u v := by
  classical simp [polEdge]

private lemma polEdge_symm {V : Type*} [Fintype V] (G : WeightedGraph V)
    (u v : V) : polEdge G u v = polEdge G v u := by
  ext p; simp only [mem_polEdge_iff, G.weight_symm u v, or_comm]

private lemma polEdge_nonempty {V : Type*} [Fintype V] (G : WeightedGraph V)
    {u v : V} (h : G.graph.Adj u v) : (polEdge G u v).Nonempty :=
  ⟨⟨u, ⟨0, maxWeight_pos G u⟩⟩, mem_polEdge_iff.mpr ⟨Or.inl rfl, G.weight_pos h⟩⟩

private def IsHittingSet {V : Type*} [Fintype V] (G : WeightedGraph V)
    (H : Finset (PolVar G)) : Prop :=
  ∀ ⦃u v : V⦄, G.graph.Adj u v → ∃ p ∈ H, p ∈ polEdge G u v

private def IsMinHittingSet {V : Type*} [Fintype V] (G : WeightedGraph V)
    (H : Finset (PolVar G)) : Prop :=
  Minimal (IsHittingSet G) H

private lemma isHittingSet_univ {V : Type*} [Fintype V] (G : WeightedGraph V) :
    IsHittingSet G Finset.univ := fun _ _ huv ↦
  let ⟨p, hp⟩ := polEdge_nonempty G huv; ⟨p, Finset.mem_univ p, hp⟩

private lemma exists_minHittingSet_subset {V : Type*} [Fintype V]
    {G : WeightedGraph V} {H : Finset (PolVar G)} (hH : IsHittingSet G H) :
    ∃ H₀ ⊆ H, IsMinHittingSet G H₀ := by
  classical
  have hne : ∃ k : ℕ, ∃ H' ⊆ H, IsHittingSet G H' ∧ H'.card = k :=
    ⟨H.card, H, Finset.Subset.refl H, hH, rfl⟩
  obtain ⟨H₀, hsub, hhit, hcard⟩ := Nat.find_spec hne
  refine ⟨H₀, hsub, hhit, fun H' hhit' hH' ↦ ?_⟩
  have hle : H₀.card ≤ H'.card := hcard ▸ Nat.find_min' hne ⟨H', hH'.trans hsub, hhit', rfl⟩
  exact (Finset.eq_of_subset_of_card_le hH' hle).symm.subset

/-- Every minimal hitting set contains at most one polarized variable over each vertex `v`. -/
private lemma minHittingSet_unique_snd {V : Type*} [Fintype V]
    {G : WeightedGraph V} {H : Finset (PolVar G)} (hH : IsMinHittingSet G H)
    {v : V} {t₁ t₂ : Fin (maxWeight G v)}
    (h1 : (⟨v, t₁⟩ : PolVar G) ∈ H) (h2 : (⟨v, t₂⟩ : PolVar G) ∈ H) : t₁ = t₂ := by
  classical
  by_contra hne
  wlog hlt : t₁.1 < t₂.1 generalizing t₁ t₂
  · exact this h2 h1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
  have hhit : IsHittingSet G (H.erase ⟨v, t₂⟩) := by
    intro x y hxy
    obtain ⟨p, hpH, hpE⟩ := hH.1 hxy
    by_cases hpeq : p = ⟨v, t₂⟩
    · subst hpeq
      rw [mem_polEdge_iff] at hpE
      exact ⟨⟨v, t₁⟩, Finset.mem_erase.mpr ⟨fun heq ↦ hne (by simpa using heq), h1⟩,
        mem_polEdge_iff.mpr ⟨hpE.1, hlt.trans hpE.2⟩⟩
    · exact ⟨p, Finset.mem_erase.mpr ⟨hpeq, hpH⟩, hpE⟩
  exact (Finset.notMem_erase ⟨v, t₂⟩ H) (hH.2 hhit (Finset.erase_subset _ H) h2)

/-- Each minimal hitting set `H` has the same cardinality as some minimal weighted vertex cover. -/
private lemma exists_minimal_cover_card_eq_of_isMinHittingSet {V : Type*} [Fintype V]
    {G : WeightedGraph V} {H : Finset (PolVar G)} (hH : IsMinHittingSet G H) :
    ∃ c : WeightedVertexCover G, c.IsMinimal ∧ H.card = c.verts.card := by
  classical
  let deltaH : V → ℕ := fun v ↦
    if h : ∃ t : Fin (maxWeight G v), (⟨v, t⟩ : PolVar G) ∈ H then h.choose.1 + 1 else 1
  have hdelta_eq : ∀ {v : V} {t : Fin (maxWeight G v)}, (⟨v, t⟩ : PolVar G) ∈ H →
      deltaH v = t.1 + 1 := fun {v t} ht ↦ by
    have hex : ∃ t' : Fin (maxWeight G v), (⟨v, t'⟩ : PolVar G) ∈ H := ⟨t, ht⟩
    simp only [deltaH, hex, ↓reduceDIte]
    rw [minHittingSet_unique_snd hH hex.choose_spec ht]
  let cH : WeightedVertexCover G :=
    { verts := H.image Sigma.fst
      delta := deltaH
      delta_pos := fun v _ ↦ by dsimp only [deltaH]; split_ifs <;> omega
      covers := fun u v huv ↦ by
        obtain ⟨⟨w, t⟩, hmem, hedge⟩ := hH.1 huv
        rw [mem_polEdge_iff] at hedge
        have hwv : w ∈ H.image Sigma.fst := Finset.mem_image.mpr ⟨⟨w, t⟩, hmem, rfl⟩
        have hdw : deltaH w ≤ G.weight u v := by rw [hdelta_eq hmem]; exact hedge.2
        rcases hedge.1 with rfl | rfl
        · exact Or.inl ⟨hwv, hdw⟩
        · exact Or.inr ⟨hwv, hdw⟩ }
  have hcard_cH : H.card = cH.verts.card := by
    symm
    refine Finset.card_image_of_injOn fun ⟨v₁, t₁⟩ hp₁ ⟨v₂, t₂⟩ hp₂ hfst ↦ ?_
    dsimp only at hfst; subst hfst
    exact congrArg (Sigma.mk v₁) (minHittingSet_unique_snd hH hp₁ hp₂)
  obtain ⟨c_min, hle, hcmin⟩ := exists_minimal_le cH
  have hle' := (WeightedVertexCover.le_def c_min cH).mp hle
  have hverts_eq : c_min.verts = cH.verts := by
    let H' : Finset (PolVar G) := H.filter fun p ↦ p.1 ∈ c_min.verts
    have hhit' : IsHittingSet G H' := by
      intro u v huv
      have hcov : ∀ {x : V}, x ∈ c_min.verts → c_min.delta x ≤ G.weight u v →
          (x = u ∨ x = v) → ∃ p ∈ H', p ∈ polEdge G u v := by
        intro x hx hdx hxor
        obtain ⟨⟨w, t⟩, hwH, hwEq⟩ := Finset.mem_image.mp (hle'.1 hx)
        dsimp only at hwEq; subst hwEq
        have hdt : t.1 + 1 ≤ G.weight u v := by
          have hle_w : deltaH w ≤ c_min.delta w := hle'.2 w hx
          rw [hdelta_eq hwH] at hle_w
          exact hle_w.trans hdx
        exact ⟨⟨w, t⟩, Finset.mem_filter.mpr ⟨hwH, hx⟩,
          mem_polEdge_iff.mpr ⟨hxor, by dsimp; omega⟩⟩
      rcases c_min.covers huv with ⟨hu, hdu⟩ | ⟨hv, hdv⟩
      · exact hcov hu hdu (Or.inl rfl)
      · exact hcov hv hdv (Or.inr rfl)
    have hsub : H ⊆ H' := hH.2 hhit' (Finset.filter_subset _ H)
    refine Finset.Subset.antisymm hle'.1 fun v hv ↦ ?_
    obtain ⟨p, hpH, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (hsub hpH)).2
  exact ⟨c_min, hcmin, hcard_cH.trans (congrArg Finset.card hverts_eq.symm)⟩

private lemma minHittingSet_card_eq {V : Type*} [Fintype V]
    {G : WeightedGraph V} (hunm : G.IsUnmixed) {H₁ H₂ : Finset (PolVar G)}
    (h1 : IsMinHittingSet G H₁) (h2 : IsMinHittingSet G H₂) : H₁.card = H₂.card := by
  obtain ⟨c₁, hc₁, heq₁⟩ := exists_minimal_cover_card_eq_of_isMinHittingSet h1
  obtain ⟨c₂, hc₂, heq₂⟩ := exists_minimal_cover_card_eq_of_isMinHittingSet h2
  rw [heq₁, heq₂]; exact (G.isUnmixed_def.mp hunm) c₁ c₂ hc₁ hc₂

private lemma isMinHittingSet_of_card_eq {V : Type*} [Fintype V]
    {G : WeightedGraph V} (hunm : G.IsUnmixed) {H₀ H : Finset (PolVar G)}
    (h0 : IsMinHittingSet G H₀) (hH : IsHittingSet G H) (hcard : H.card = H₀.card) :
    IsMinHittingSet G H := by
  obtain ⟨H₁, hsub, hmin⟩ := exists_minHittingSet_subset hH
  have h1 : H₁.card = H.card := (minHittingSet_card_eq hunm hmin h0).trans hcard.symm
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq h1.symm)) ▸ hmin

private lemma card_V_le_card_PolVar {V : Type*} [Fintype V] (G : WeightedGraph V) :
    Fintype.card V ≤ Fintype.card (PolVar G) :=
  Fintype.card_le_of_injective (fun v : V ↦ (⟨v, ⟨0, maxWeight_pos G v⟩⟩ : PolVar G))
    (fun _ _ h ↦ congrArg Sigma.fst h)

/-! ### Section 3: PEO lexicographic shelling order and Cohen–Macaulayness of `K[Δ_pol]` -/

private lemma toLex_lt_iff {n : ℕ} {f g : Fin n → ℕ} :
    toLex f < toLex g ↔ ∃ p : Fin n, (∀ q < p, f q = g q) ∧ f p < g p :=
  Iff.rfl

private noncomputable def levelVec {V : Type*} [Fintype V] {n : ℕ}
    (G : WeightedGraph V) (σ : Fin n ≃ V) (H : Finset (PolVar G)) (k : Fin n) : ℕ := by
  classical
  exact if h : ∃ t : Fin (maxWeight G (σ k)), (⟨σ k, t⟩ : PolVar G) ∈ H then h.choose.1 + 1 else 0

private lemma levelVec_pos_iff {V : Type*} [Fintype V] {n : ℕ}
    {G : WeightedGraph V} {σ : Fin n ≃ V} {H : Finset (PolVar G)} {k : Fin n} :
    0 < levelVec G σ H k ↔ ∃ t : Fin (maxWeight G (σ k)), (⟨σ k, t⟩ : PolVar G) ∈ H := by
  classical
  unfold levelVec; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ Nat.succ_pos _⟩
  · exact ⟨fun h0 ↦ (Nat.not_lt_zero 0 h0).elim, fun h' ↦ (h h').elim⟩

private lemma levelVec_eq_zero_iff {V : Type*} [Fintype V] {n : ℕ}
    {G : WeightedGraph V} {σ : Fin n ≃ V} {H : Finset (PolVar G)} {k : Fin n} :
    levelVec G σ H k = 0 ↔ ∀ t : Fin (maxWeight G (σ k)), (⟨σ k, t⟩ : PolVar G) ∉ H :=
  ⟨fun h0 t ht ↦ by have := levelVec_pos_iff.mpr ⟨t, ht⟩; omega,
   fun hnot ↦ by_contra fun hne ↦ by
     obtain ⟨t, ht⟩ := levelVec_pos_iff.mp (Nat.pos_of_ne_zero hne)
     exact hnot t ht⟩

private lemma mem_iff_levelVec_eq {V : Type*} [Fintype V] {n : ℕ}
    {G : WeightedGraph V} {σ : Fin n ≃ V} {H : Finset (PolVar G)}
    (hH : IsMinHittingSet G H) {k : Fin n} {t : Fin (maxWeight G (σ k))} :
    (⟨σ k, t⟩ : PolVar G) ∈ H ↔ levelVec G σ H k = t.1 + 1 := by
  classical
  constructor
  · intro ht
    have hex : ∃ t' : Fin (maxWeight G (σ k)), (⟨σ k, t'⟩ : PolVar G) ∈ H := ⟨t, ht⟩
    simp only [levelVec, hex, ↓reduceDIte]
    rw [minHittingSet_unique_snd hH hex.choose_spec ht]
  · intro heq
    have hex : ∃ t' : Fin (maxWeight G (σ k)), (⟨σ k, t'⟩ : PolVar G) ∈ H :=
      levelVec_pos_iff.mp (by omega)
    simp only [levelVec, hex, ↓reduceDIte] at heq
    exact (Fin.ext (Nat.succ.inj heq) : hex.choose = t) ▸ hex.choose_spec

private lemma levelVec_injOn_minHittingSet {V : Type*} [Fintype V] {n : ℕ}
    {G : WeightedGraph V} {σ : Fin n ≃ V} {H₁ H₂ : Finset (PolVar G)}
    (h1 : IsMinHittingSet G H₁) (h2 : IsMinHittingSet G H₂)
    (heq : levelVec G σ H₁ = levelVec G σ H₂) : H₁ = H₂ := by
  ext ⟨v, t⟩
  have hv : σ (σ.symm v) = v := σ.apply_symm_apply v
  revert t
  rw [← hv]
  intro t
  rw [mem_iff_levelVec_eq h1, mem_iff_levelVec_eq h2, heq]

/-- If two minimal hitting sets agree on all variables over `σ r`, then their `levelVec` entries
at `r` are equal. -/
private lemma levelVec_eq_of_mem_iff {V : Type*} [Fintype V] {n : ℕ}
    {G : WeightedGraph V} {σ : Fin n ≃ V} {H₁ H₂ : Finset (PolVar G)}
    (h1 : IsMinHittingSet G H₁) (h2 : IsMinHittingSet G H₂) {r : Fin n}
    (hsame : ∀ u : Fin (maxWeight G (σ r)),
      (⟨σ r, u⟩ : PolVar G) ∈ H₁ ↔ (⟨σ r, u⟩ : PolVar G) ∈ H₂) :
    levelVec G σ H₁ r = levelVec G σ H₂ r := by
  by_cases h0 : 0 < levelVec G σ H₂ r
  · obtain ⟨u, hu⟩ := levelVec_pos_iff.mp h0
    rw [(mem_iff_levelVec_eq h1).mp ((hsame u).mpr hu), (mem_iff_levelVec_eq h2).mp hu]
  · have hz : levelVec G σ H₂ r = 0 := Nat.eq_zero_of_not_pos h0
    have hz' : levelVec G σ H₁ r = 0 :=
      levelVec_eq_zero_iff.mpr fun u hu ↦ (levelVec_eq_zero_iff.mp hz u) ((hsame u).mp hu)
    rw [hz', hz]

/-- Same-vertex swap helper used in Case 1 and Subcase 2a of the shelling proof. -/
private lemma swap_same_vertex {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : WeightedGraph V} (hunm : G.IsUnmixed) {σ : Fin n ≃ V}
    {H' H₀ : Finset (PolVar G)} (hH' : IsMinHittingSet G H') (hH₀ : IsMinHittingSet G H₀)
    {q : Fin n} (hpos : 0 < levelVec G σ H' q) (hlt : levelVec G σ H' q < levelVec G σ H₀ q) :
    ∃ y ∈ H₀, ∃ x ∈ H', x ∉ H₀ ∧
      IsMinHittingSet G (insert x (H₀.erase y)) ∧
      toLex (levelVec G σ (insert x (H₀.erase y))) < toLex (levelVec G σ H₀) := by
  obtain ⟨s, hs⟩ := levelVec_pos_iff.mp hpos
  obtain ⟨t, ht⟩ := levelVec_pos_iff.mp (lt_trans hpos hlt)
  have hs_eq := (mem_iff_levelVec_eq hH').mp hs
  have ht_eq := (mem_iff_levelVec_eq hH₀).mp ht
  have hst : s.1 < t.1 := by omega
  let x : PolVar G := ⟨σ q, s⟩
  let y : PolVar G := ⟨σ q, t⟩
  have hxnot : x ∉ H₀ := fun hx0 ↦ by have := minHittingSet_unique_snd hH₀ hx0 ht; omega
  let H_new : Finset (PolVar G) := insert x (H₀.erase y)
  have hhit : IsHittingSet G H_new := by
    intro u v huv
    obtain ⟨z, hzH, hzE⟩ := hH₀.1 huv
    by_cases hzy : z = y
    · subst hzy; rw [mem_polEdge_iff] at hzE
      exact ⟨x, Finset.mem_insert_self x _, mem_polEdge_iff.mpr ⟨hzE.1, hst.trans hzE.2⟩⟩
    · exact ⟨z, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy, hzH⟩), hzE⟩
  have hcard : H_new.card = H₀.card := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hxnot (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem ht]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨y, ht⟩)
  have hmin : IsMinHittingSet G H_new := isMinHittingSet_of_card_eq hunm hH₀ hhit hcard
  have hlex : toLex (levelVec G σ H_new) < toLex (levelVec G σ H₀) := by
    rw [toLex_lt_iff]
    refine ⟨q, fun r hr ↦ levelVec_eq_of_mem_iff hmin hH₀ fun u ↦ ?_, ?_⟩
    · have hne : σ r ≠ σ q := fun h ↦ hr.ne (σ.injective h)
      simp only [H_new, Finset.mem_insert, Finset.mem_erase, x, y]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact (hne (congrArg Sigma.fst h)).elim
        · exact h
      · exact fun h ↦ Or.inr ⟨fun heq ↦ hne (congrArg Sigma.fst heq), h⟩
    · rw [(mem_iff_levelVec_eq hmin).mp (Finset.mem_insert_self x _), ht_eq]; omega
  exact ⟨y, ht, x, hs, hxnot, hmin, hlex⟩

/-- Main 1-swap lemma: given `H' <_{lex} H₀` (for minimal hitting sets), there exist `y ∈ H₀` and
`x ∈ H' \ H₀` such that `insert x (H₀.erase y)` is a minimal hitting set strictly `<_{lex} H₀`. -/
private lemma exists_swap_lt_lex {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {G : WeightedGraph V} (hunm : G.IsUnmixed) {σ : Fin n ≃ V}
    (hσ : G.graph.IsPerfectElimination σ) {H' H₀ : Finset (PolVar G)}
    (hH' : IsMinHittingSet G H') (hH₀ : IsMinHittingSet G H₀)
    (hlt_lex : toLex (levelVec G σ H') < toLex (levelVec G σ H₀)) :
    ∃ y ∈ H₀, ∃ x ∈ H', x ∉ H₀ ∧
      IsMinHittingSet G (insert x (H₀.erase y)) ∧
      toLex (levelVec G σ (insert x (H₀.erase y))) < toLex (levelVec G σ H₀) := by
  classical
  obtain ⟨p, hagree, hp_lt⟩ := toLex_lt_iff.mp hlt_lex
  by_cases hp' : 0 < levelVec G σ H' p
  · exact swap_same_vertex hunm hH' hH₀ hp' hp_lt
  have hp'_zero : levelVec G σ H' p = 0 := Nat.eq_zero_of_not_pos hp'
  obtain ⟨tp, htp⟩ := levelVec_pos_iff.mp (by omega : 0 < levelVec G σ H₀ p)
  let yp : PolVar G := ⟨σ p, tp⟩
  have hnbhd' : ∀ q : Fin n, G.graph.Adj (σ p) (σ q) →
      0 < levelVec G σ H' q ∧ levelVec G σ H' q ≤ G.weight (σ p) (σ q) := by
    intro q hadj
    obtain ⟨⟨w, s⟩, hmem, hedge⟩ := hH'.1 hadj
    rw [mem_polEdge_iff] at hedge
    rcases hedge.1 with rfl | rfl
    · exact ((levelVec_eq_zero_iff.mp hp'_zero s) hmem).elim
    · have hsq := (mem_iff_levelVec_eq hH').mp hmem
      have hlt_s : s.1 < G.weight (σ p) (σ q) := hedge.2
      omega
  let B : Finset (Fin n) := Finset.univ.filter fun q : Fin n ↦
    G.graph.Adj (σ p) (σ q) ∧
      (levelVec G σ H₀ q = 0 ∨ G.weight (σ p) (σ q) < levelVec G σ H₀ q)
  -- Helper: any neighbor `σ r` of `σ p` with `r ∉ B` is hit by `H₀.erase yp`.
  have hhit_notB : ∀ {r : Fin n}, G.graph.Adj (σ p) (σ r) → r ∉ B →
      ∃ z' ∈ H₀.erase yp, z' ∈ polEdge G (σ p) (σ r) := by
    intro r hadj hrnotB
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hadj, not_or, not_lt] at hrnotB
    obtain ⟨tr, htr⟩ := levelVec_pos_iff.mp (Nat.pos_of_ne_zero hrnotB.1)
    have hne_y : (⟨σ r, tr⟩ : PolVar G) ≠ yp :=
      fun h ↦ (G.graph.ne_of_adj hadj).symm (congrArg Sigma.fst h)
    have htr_lt : tr.1 < G.weight (σ p) (σ r) := by
      have := (mem_iff_levelVec_eq hH₀).mp htr; omega
    exact ⟨⟨σ r, tr⟩, Finset.mem_erase.mpr ⟨hne_y, htr⟩, mem_polEdge_iff.mpr ⟨Or.inr rfl, htr_lt⟩⟩
  have hB_nonempty : B.Nonempty := by
    by_contra hBempty
    rw [Finset.not_nonempty_iff_eq_empty] at hBempty
    have hhit_er : IsHittingSet G (H₀.erase yp) := by
      intro u v huv
      obtain ⟨z, hzH, hzE⟩ := hH₀.1 huv
      by_cases hzy : z = yp
      · subst hzy; rw [mem_polEdge_iff] at hzE
        have hstep : ∀ w, G.graph.Adj (σ p) w → ∃ z' ∈ H₀.erase yp, z' ∈ polEdge G (σ p) w := by
          intro w hadj
          rw [← σ.apply_symm_apply w] at hadj ⊢
          exact hhit_notB hadj (by rw [hBempty]; exact Finset.notMem_empty _)
        rcases hzE.1 with rfl | rfl
        · exact hstep v huv
        · obtain ⟨z', h1, h2⟩ := hstep u huv.symm; exact ⟨z', h1, polEdge_symm G u (σ p) ▸ h2⟩
      · exact ⟨z, Finset.mem_erase.mpr ⟨hzy, hzH⟩, hzE⟩
    exact (Finset.notMem_erase yp H₀) (hH₀.2 hhit_er (Finset.erase_subset yp H₀) htp)
  have hB_gt : ∀ q ∈ B, p < q := by
    intro q hq
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hne : q ≠ p := fun h ↦ G.graph.ne_of_adj hq.1 (congrArg σ h.symm)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have haq := hagree q hlt; have hnb := hnbhd' q hq.1
      rcases hq.2 with h0 | hbig <;> omega
    · exact hgt
  by_cases h2a : ∃ q ∈ B, 0 < levelVec G σ H₀ q
  · obtain ⟨q, hqB, hqpos⟩ := h2a
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hqB
    have hnb := hnbhd' q hqB.1
    exact swap_same_vertex hunm hH' hH₀ hnb.1
      (lt_of_le_of_lt hnb.2 (hqB.2.resolve_left (Nat.ne_of_gt hqpos)))
  push Not at h2a
  obtain ⟨q, hqB⟩ := hB_nonempty
  have hB_unique : ∀ r ∈ B, r = q := by
    intro r hrB; by_contra hrq
    have hadj_qr : G.graph.Adj (σ q) (σ r) := hσ (hB_gt q hqB) (hB_gt r hrB) (Ne.symm hrq)
      (Finset.mem_filter.mp hqB).2.1 (Finset.mem_filter.mp hrB).2.1
    obtain ⟨⟨w, t⟩, hwH, hwE⟩ := hH₀.1 hadj_qr
    rw [mem_polEdge_iff] at hwE
    rcases hwE.1 with rfl | rfl
    · exact (levelVec_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h2a q hqB)) t) hwH
    · exact (levelVec_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h2a r hrB)) t) hwH
  have hq_adj : G.graph.Adj (σ p) (σ q) := (Finset.mem_filter.mp hqB).2.1
  have hnbq := hnbhd' q hq_adj
  obtain ⟨sq, hsq⟩ := levelVec_pos_iff.mp hnbq.1
  have hsq_lt : sq.1 < G.weight (σ p) (σ q) := by have := (mem_iff_levelVec_eq hH').mp hsq; omega
  let xq : PolVar G := ⟨σ q, sq⟩
  have hxq_not : xq ∉ H₀ := levelVec_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h2a q hqB)) sq
  let H_new : Finset (PolVar G) := insert xq (H₀.erase yp)
  have hhit : IsHittingSet G H_new := by
    intro u v huv
    obtain ⟨z, hzH, hzE⟩ := hH₀.1 huv
    by_cases hzy : z = yp
    · subst hzy; rw [mem_polEdge_iff] at hzE
      have hstep : ∀ w, G.graph.Adj (σ p) w → ∃ z' ∈ H_new, z' ∈ polEdge G (σ p) w := by
        intro w hadj
        rw [← σ.apply_symm_apply w] at hadj ⊢
        by_cases hrq : σ.symm w = q
        · rw [hrq]
          exact ⟨xq, Finset.mem_insert_self xq _, mem_polEdge_iff.mpr ⟨Or.inr rfl, hsq_lt⟩⟩
        · obtain ⟨z', h1, h2⟩ := hhit_notB hadj (fun hrB ↦ hrq (hB_unique _ hrB))
          exact ⟨z', Finset.mem_insert_of_mem h1, h2⟩
      rcases hzE.1 with rfl | rfl
      · exact hstep v huv
      · obtain ⟨z', h1, h2⟩ := hstep u huv.symm; exact ⟨z', h1, polEdge_symm G u (σ p) ▸ h2⟩
    · exact ⟨z, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy, hzH⟩), hzE⟩
  have hcard : H_new.card = H₀.card := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hxq_not (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem htp]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨yp, htp⟩)
  have hmin : IsMinHittingSet G H_new := isMinHittingSet_of_card_eq hunm hH₀ hhit hcard
  have hpq : p < q := hB_gt q hqB
  have hlex : toLex (levelVec G σ H_new) < toLex (levelVec G σ H₀) := by
    rw [toLex_lt_iff]
    refine ⟨p, fun r hr ↦ levelVec_eq_of_mem_iff hmin hH₀ fun u ↦ ?_, ?_⟩
    · have hne_p : σ r ≠ σ p := fun h ↦ hr.ne (σ.injective h)
      have hne_q : σ r ≠ σ q := fun h ↦ (lt_trans hr hpq).ne (σ.injective h)
      simp only [H_new, Finset.mem_insert, Finset.mem_erase, xq, yp]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact (hne_q (congrArg Sigma.fst h)).elim
        · exact h
      · exact fun h ↦ Or.inr ⟨fun heq ↦ hne_p (congrArg Sigma.fst heq), h⟩
    · have hp0 : levelVec G σ H_new p = 0 := levelVec_eq_zero_iff.mpr fun t ht ↦ by
        simp only [H_new, Finset.mem_insert, Finset.mem_erase, xq, yp] at ht
        rcases ht with h | ⟨hne, h0⟩
        · exact hpq.ne (σ.injective (congrArg Sigma.fst h))
        · exact hne (congrArg (Sigma.mk (σ p)) (minHittingSet_unique_snd hH₀ h0 htp))
      rw [hp0]; omega
  exact ⟨yp, htp, xq, hsq, hxq_not, hmin, hlex⟩

private noncomputable def polIdeal {V : Type*} [Fintype V]
    (G : WeightedGraph V) (K : Type*) [CommRing K] : Ideal (MvPolynomial (PolVar G) K) :=
  Ideal.span
    ((MvPolynomial.squarefreeMonomial K) ''
      {E : Finset (PolVar G) | ∃ u v : V, G.graph.Adj u v ∧ E = polEdge G u v})

private lemma finset_sum_single_apply {α : Type*} [DecidableEq α] (S : Finset α) (p : α) :
    (S.sum fun q ↦ Finsupp.single q (1 : ℕ)) p = if p ∈ S then 1 else 0 := by
  have := map_sum (Finsupp.applyAddHom (M := ℕ) p) (fun q ↦ Finsupp.single q (1 : ℕ)) S
  simp [Finsupp.single_apply, Finset.sum_ite_eq']

/-- Monomial membership characterization for any monomial-generated ideal over a nontrivial ring. -/
private lemma monomial_mem_span_monomial_iff {α : Type*} {K : Type*} [CommRing K] [Nontrivial K]
    (M : Set (α →₀ ℕ)) (e : α →₀ ℕ) :
    monomial e (1 : K) ∈ Ideal.span ((fun m ↦ monomial m (1 : K)) '' M) ↔
      ∃ m ∈ M, m ≤ e := by
  classical
  constructor
  · intro hmem
    have hsupp : ∀ g ∈ Ideal.span ((fun m ↦ monomial m (1 : K)) '' M),
        ∀ d ∈ g.support, ∃ m ∈ M, m ≤ d := by
      intro g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨m, hmM, rfl⟩ d hd
        rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ (one_ne_zero h).elim),
          Finset.mem_singleton] at hd
        exact ⟨m, hmM, hd ▸ le_rfl⟩
      · intro d hd; simp at hd
      · intro f₁ f₂ _ _ hf₁ hf₂ d hd
        rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
        · exact hf₁ d h1
        · exact hf₂ d h2
      · intro r f _ hf d hd
        rw [smul_eq_mul] at hd
        obtain ⟨d₁, _, d₂, hd₂, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul r f hd)
        obtain ⟨m, hmM, hmd₂⟩ := hf d₂ hd₂
        exact ⟨m, hmM, hmd₂.trans (hadd ▸ le_add_self)⟩
    refine hsupp (monomial e 1) hmem e ?_
    rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ (one_ne_zero h).elim)]
    exact Finset.mem_singleton_self e
  · rintro ⟨m, hmM, hme⟩
    have heq : monomial e (1 : K) = monomial (e - m) 1 * monomial m 1 := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hme]
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, hmM, rfl⟩)

/-- For a chordal unmixed weighted graph `G` on `[Nonempty V]`, the polarized ring
`MvPolynomial (PolVar G) K ⧸ polIdeal G K` is Cohen–Macaulay over any field `K`. -/
private lemma isCohenMacaulay_polQuot {V : Type*} [Fintype V] [Nonempty V]
    (G : WeightedGraph V) (hch : G.IsChordal) (hunm : G.IsUnmixed)
    (K : Type*) [Field K] :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial (PolVar G) K ⧸ polIdeal G K) := by
  classical
  obtain ⟨σ, hσ⟩ :=
    SimpleGraph.isChordal_iff_exists_isPerfectElimination.mp (G.isChordal_def.mp hch)
  let minHS : Finset (Finset (PolVar G)) := Finset.univ.filter (IsMinHittingSet G)
  let img : Finset (Lex (Fin (Fintype.card V) → ℕ)) :=
    minHS.image fun S ↦ toLex (levelVec G σ S)
  let emb : Fin img.card ↪o Lex (Fin (Fintype.card V) → ℕ) := img.orderEmbOfFin rfl
  have hex_H : ∀ j : Fin img.card,
      ∃ S : Finset (PolVar G), IsMinHittingSet G S ∧ toLex (levelVec G σ S) = emb j := fun j ↦ by
    obtain ⟨S, hS, hSeq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem img rfl j)
    exact ⟨S, (Finset.mem_filter.mp hS).2, hSeq⟩
  let H : Fin img.card → Finset (PolVar G) := fun j ↦ (hex_H j).choose
  have hH_min : ∀ j, IsMinHittingSet G (H j) := fun j ↦ (hex_H j).choose_spec.1
  have hH_emb : ∀ j, toLex (levelVec G σ (H j)) = emb j := fun j ↦ (hex_H j).choose_spec.2
  have hH_surj : ∀ S : Finset (PolVar G), IsMinHittingSet G S → ∃ j, H j = S := fun S hS ↦ by
    have hmem : toLex (levelVec G σ S) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, levelVec_injOn_minHittingSet (hH_min j) hS (ofLex.congr_arg ((hH_emb j).trans hj))⟩
  have hH_lt_iff : ∀ i j : Fin img.card,
      i < j ↔ toLex (levelVec G σ (H i)) < toLex (levelVec G σ (H j)) := fun i j ↦ by
    rw [hH_emb i, hH_emb j]; exact emb.lt_iff_lt.symm
  obtain ⟨H_base, _, hbase_min⟩ := exists_minHittingSet_subset (isHittingSet_univ G)
  obtain ⟨c_small, hc_small_min, hc_small_lt⟩ := exists_minimal_card_lt_card G
  obtain ⟨c_base, hc_base_min, hbase_eq⟩ :=
    exists_minimal_cover_card_eq_of_isMinHittingSet hbase_min
  have hbase_lt : H_base.card < Fintype.card (PolVar G) := by
    have h1 : H_base.card = c_small.verts.card :=
      hbase_eq.trans ((G.isUnmixed_def.mp hunm) c_base c_small hc_base_min hc_small_min)
    exact h1 ▸ lt_of_lt_of_le hc_small_lt (card_V_le_card_PolVar G)
  let d : ℕ := Fintype.card (PolVar G) - H_base.card - 1
  let F : Fin img.card → Finset (PolVar G) := fun j ↦ (H j)ᶜ
  have hshell : PreAbstractSimplicialComplex.IsShellingOrder d F := by
    rw [PreAbstractSimplicialComplex.isShellingOrder_iff_finset]
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · have hcj := minHittingSet_card_eq hunm (hH_min j) hbase_min
      change (H j)ᶜ.card = d + 1; rw [Finset.card_compl, hcj]; omega
    · obtain ⟨y, _, x, hxHi, hxnotHj, hmin_new, hlex_new⟩ :=
        exists_swap_lt_lex hunm hσ (hH_min i) (hH_min j) ((hH_lt_iff i j).mp hij)
      obtain ⟨k, hk_eq⟩ := hH_surj (insert x ((H j).erase y)) hmin_new
      refine ⟨k, x, (hH_lt_iff k j).mpr (hk_eq ▸ hlex_new), Finset.mem_compl.mpr hxnotHj, ?_, ?_⟩
      · intro z hz
        simp only [F, Finset.mem_inter, Finset.mem_compl, hk_eq, Finset.mem_insert,
          Finset.mem_erase] at hz ⊢
        refine ⟨?_, hz.2⟩
        rintro (rfl | ⟨_, h⟩)
        · exact hz.1 hxHi
        · exact hz.2 h
      · ext z
        simp only [F, Finset.mem_inter, Finset.mem_compl, Finset.mem_erase, hk_eq,
          Finset.mem_insert]
        constructor
        · rintro ⟨hn, hnz⟩
          exact ⟨fun hzx ↦ hn (Or.inl hzx), hnz⟩
        · rintro ⟨hzx, hnz⟩
          refine ⟨?_, hnz⟩
          rintro (rfl | ⟨_, h⟩)
          · exact hzx rfl
          · exact hnz h
  have hCM_SR : TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (PolVar G) K ⧸
        MvPolynomial.stanleyReisnerIdeal K (PreAbstractSimplicialComplex.ofFacets F).faceIdeal) :=
    hshell.isCohenMacaulay_stanleyReisnerRing
  have hideal :
      MvPolynomial.stanleyReisnerIdeal K (PreAbstractSimplicialComplex.ofFacets F).faceIdeal =
        polIdeal G K := by
    have hM1 : MvPolynomial.IsMonomialIdeal
        (MvPolynomial.stanleyReisnerIdeal K (PreAbstractSimplicialComplex.ofFacets F).faceIdeal) :=
      MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal K _
    have hM2 : MvPolynomial.IsMonomialIdeal (polIdeal G K) :=
      (MvPolynomial.isSquarefreeMonomialIdeal_span_image _).isMonomialIdeal
    rw [MvPolynomial.IsMonomialIdeal.ext_iff hM1 hM2]
    intro e
    have hlhs : monomial e (1 : K) ∈
        MvPolynomial.stanleyReisnerIdeal K (PreAbstractSimplicialComplex.ofFacets F).faceIdeal ↔
        ∃ u v : V, G.graph.Adj u v ∧ polEdge G u v ⊆ e.support := by
      rw [← PreAbstractSimplicialComplex.stanleyReisnerIdeal_def,
        PreAbstractSimplicialComplex.mem_stanleyReisnerIdeal_iff]
      have hsupp_eq : (monomial e (1 : K)).support = {e} := by
        rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ (one_ne_zero h).elim)]
      rw [hsupp_eq]
      simp only [Finset.mem_singleton, forall_eq,
        PreAbstractSimplicialComplex.mem_ofFacets_iff, not_and, not_exists]
      constructor
      · rintro ⟨hne, hnot⟩
        have hnot_hit : ¬ IsHittingSet G e.supportᶜ := fun hhit ↦ by
          obtain ⟨S, hSsub, hSmin⟩ := exists_minHittingSet_subset hhit
          obtain ⟨j, hj⟩ := hH_surj S hSmin
          exact hnot hne j fun p hp ↦ Finset.mem_compl.mpr fun hpS ↦
            (Finset.mem_compl.mp (hSsub (hj ▸ hpS))) hp
        unfold IsHittingSet at hnot_hit; push Not at hnot_hit
        obtain ⟨u, v, huv, hmiss⟩ := hnot_hit
        exact ⟨u, v, huv, fun p hp ↦ by_contra fun hn ↦ hmiss p (Finset.mem_compl.mpr hn) hp⟩
      · rintro ⟨u, v, huv, hsub⟩
        refine ⟨(polEdge_nonempty G huv).mono hsub, fun _ j hj ↦ ?_⟩
        obtain ⟨p, hpH, hpE⟩ := (hH_min j).1 huv
        exact (Finset.mem_compl.mp (hj (hsub hpE))) hpH
    have hrhs : monomial e (1 : K) ∈ polIdeal G K ↔
        ∃ u v : V, G.graph.Adj u v ∧ polEdge G u v ⊆ e.support := by
      have hpol_eq : polIdeal G K =
          Ideal.span ((fun m ↦ monomial m (1 : K)) ''
            {m : PolVar G →₀ ℕ | ∃ u v : V, G.graph.Adj u v ∧
              m = (polEdge G u v).sum fun p ↦ Finsupp.single p 1}) := by
        unfold polIdeal; congr 1; ext f
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
          exact ⟨_, ⟨u, v, huv, rfl⟩, (MvPolynomial.squarefreeMonomial_eq_monomial K _).symm⟩
        · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
          exact ⟨_, ⟨u, v, huv, rfl⟩, MvPolynomial.squarefreeMonomial_eq_monomial K _⟩
      rw [hpol_eq, monomial_mem_span_monomial_iff]
      constructor
      · rintro ⟨m, ⟨u, v, huv, rfl⟩, hme⟩
        refine ⟨u, v, huv, fun p hp ↦ Finsupp.mem_support_iff.mpr ?_⟩
        have h1 := finset_sum_single_apply (polEdge G u v) p
        have hle := hme p; simp only [hp, ↓reduceIte] at h1; omega
      · rintro ⟨u, v, huv, hsub⟩
        refine ⟨(polEdge G u v).sum fun p ↦ Finsupp.single p 1, ⟨u, v, huv, rfl⟩, fun p ↦ ?_⟩
        rw [finset_sum_single_apply]
        split_ifs with hp
        · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsub hp))
        · exact Nat.zero_le _
    exact hlhs.trans hrhs.symm
  exact (Ideal.quotEquivOfEq hideal).isCohenMacaulay

/-! ### Section 4: Depolarization via regular sequence `X_{v,t} - X_{v,1}` -/

private lemma coeff_X_mul_eq {α : Type*} {K : Type*} [CommRing K]
    (a : α) (f : MvPolynomial α K) (e : α →₀ ℕ) :
    (X a * f).coeff e =
      if 0 < e a then f.coeff (e - Finsupp.single a 1) else 0 := by
  classical
  have hX : (X a : MvPolynomial α K) = monomial (Finsupp.single a 1) 1 := rfl
  rw [hX, MvPolynomial.coeff_monomial_mul']
  by_cases h : 0 < e a
  · have hle : Finsupp.single a 1 ≤ e := fun x ↦ by
      by_cases hx : x = a
      · subst hx; simpa using Nat.succ_le_of_lt h
      · simp [hx]
    simp [h, hle]
  · have hnot : ¬ Finsupp.single a 1 ≤ e := fun hle ↦
      h (Nat.lt_of_succ_le (by simpa using hle a))
    simp [h, hnot]

/-- Elementary slice regularity lemma: `X w - X z` is a non-zero-divisor modulo a monomial ideal
whose generators satisfy `(m w = 0 ∧ m z ≤ t) ∨ (m w = 1 ∧ m z = t)`. -/
private lemma isSMulRegular_sub_X_mod_monomialIdeal {α : Type*}
    {K : Type*} [Field K] {z w : α} (hzw : z ≠ w) {t : ℕ}
    {M : Set (α →₀ ℕ)}
    (hM_pol : ∀ m ∈ M, (m w = 0 ∧ m z ≤ t) ∨ (m w = 1 ∧ m z = t)) :
    let I : Ideal (MvPolynomial α K) := Ideal.span ((fun m ↦ monomial m (1 : K)) '' M)
    IsSMulRegular (MvPolynomial α K ⧸ I) (Ideal.Quotient.mk I (X w - X z)) := by
  classical
  intro I
  have hI_mon : MvPolynomial.IsMonomialIdeal I :=
    MvPolynomial.isMonomialIdeal_span_monomial_image M
  intro q₁ q₂ heq
  obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
  have hmul : (X w - X z) * (f₁ - f₂) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, RingHom.map_sub _ f₁ f₂, mul_sub, sub_eq_zero]
    exact heq
  suffices hmem : f₁ - f₂ ∈ I from Ideal.Quotient.eq.mpr hmem
  set f := f₁ - f₂
  rw [hI_mon.mem_iff]
  intro e he
  rw [monomial_mem_span_monomial_iff]
  by_contra hnotM
  let e' : α →₀ ℕ := (e.erase z).erase w
  have he'z : e' z = 0 := by simp [e', Finsupp.erase_ne hzw, Finsupp.erase_same]
  have he'w : e' w = 0 := by simp [e', Finsupp.erase_same]
  let eOf : ℕ → ℕ → (α →₀ ℕ) := fun a b ↦ e' + Finsupp.single z a + Finsupp.single w b
  have heOf_z : ∀ a b, eOf a b z = a := fun a b ↦ by simp [eOf, he'z, hzw]
  have heOf_w : ∀ a b, eOf a b w = b := fun a b ↦ by simp [eOf, he'w, hzw.symm]
  have heOf_other : ∀ a b x, x ≠ z → x ≠ w → eOf a b x = e' x := fun a b x hxz hxw ↦ by
    simp [eOf, hxz.symm, hxw.symm]
  have he_eq : e = eOf (e z) (e w) := by
    ext x
    by_cases hxz : x = z
    · subst hxz; rw [heOf_z]
    · by_cases hxw : x = w
      · subst hxw; rw [heOf_w]
      · rw [heOf_other _ _ x hxz hxw]; simp [e', Finsupp.erase_ne hxw, Finsupp.erase_ne hxz]
  have heOf_sub_w : ∀ a b, eOf a (b + 1) - Finsupp.single w 1 = eOf a b := fun a b ↦ by
    ext x; by_cases hxw : x = w
    · subst hxw; simp [heOf_w]
    · simp [eOf, Finsupp.single_apply, hxw]
  have heOf_sub_z : ∀ a b, eOf (a + 1) b - Finsupp.single z 1 = eOf a b := fun a b ↦ by
    ext x; by_cases hxz : x = z
    · subst hxz; simp [heOf_z]
    · simp [eOf, Finsupp.single_apply, hxz]
  let P : ℕ → ℕ → Prop := fun a b ↦ ∃ m ∈ M, m ≤ eOf a b
  have hcz : ∀ a b, ¬ P a b → ((X w - X z) * f).coeff (eOf a b) = 0 := fun a b hnot ↦
    by_contra fun hne ↦ hnot ((monomial_mem_span_monomial_iff M (eOf a b)).mp
      (hI_mon.mem_iff.mp hmul _ (MvPolynomial.mem_support_iff.mpr hne)))
  have hrec0 : ∀ b, ¬ P 0 (b + 1) → f.coeff (eOf 0 b) = 0 := fun b hnot ↦ by
    have h := hcz 0 (b + 1) hnot
    rw [sub_mul, MvPolynomial.coeff_sub, coeff_X_mul_eq, coeff_X_mul_eq, heOf_w, heOf_z] at h
    simpa [heOf_sub_w] using h
  have hrec_step : ∀ a b, ¬ P (a + 1) (b + 1) →
      f.coeff (eOf (a + 1) b) = f.coeff (eOf a (b + 1)) := fun a b hnot ↦ by
    have h := hcz (a + 1) (b + 1) hnot
    rw [sub_mul, MvPolynomial.coeff_sub, coeff_X_mul_eq, coeff_X_mul_eq, heOf_w, heOf_z] at h
    simpa [heOf_sub_w, heOf_sub_z, sub_eq_zero] using h
  have hrec_b0 : ∀ a, ¬ P (a + 1) 0 → f.coeff (eOf a 0) = 0 := fun a hnot ↦ by
    have h := hcz (a + 1) 0 hnot
    rw [sub_mul, MvPolynomial.coeff_sub, coeff_X_mul_eq, coeff_X_mul_eq, heOf_w, heOf_z] at h
    simpa [heOf_sub_z] using h
  have hind : ∀ A : ℕ, (∀ a < A, ∀ b, ¬ P a (b + 1)) →
      ∀ a < A, ∀ b, f.coeff (eOf a b) = 0 := by
    intro A hno a; induction a with
    | zero => intro ha b; exact hrec0 b (hno 0 ha b)
    | succ a ih => intro ha b; rw [hrec_step a b (hno (a + 1) ha b)]; exact ih (by omega) (b + 1)
  let Good (m : α →₀ ℕ) : Prop := m ∈ M ∧ ∀ x, x ≠ z → x ≠ w → m x ≤ e' x
  have hP_iff : ∀ a b, P a b ↔ ∃ m, Good m ∧ m z ≤ a ∧ m w ≤ b := fun a b ↦
    ⟨fun ⟨m, hmM, hle⟩ ↦ ⟨m, ⟨hmM, fun x hxz hxw ↦ by simpa [heOf_other a b x hxz hxw] using hle x⟩,
        by simpa [heOf_z] using hle z, by simpa [heOf_w] using hle w⟩,
     fun ⟨m, ⟨hmM, hrest⟩, hmz, hmw⟩ ↦ ⟨m, hmM, fun x ↦ by
        by_cases hxz : x = z
        · subst hxz; simpa [heOf_z] using hmz
        · by_cases hxw : x = w
          · subst hxw; simpa [heOf_w] using hmw
          · rw [heOf_other a b x hxz hxw]; exact hrest x hxz hxw⟩⟩
  have hnotP_e : ¬ P (e z) (e w) := by dsimp only [P]; rwa [← he_eq]
  have hf_ne : f.coeff (eOf (e z) (e w)) ≠ 0 := by
    rw [← he_eq]; exact MvPolynomial.mem_support_iff.mp he
  by_cases h0 : ∃ m, Good m ∧ m w = 0
  · have hex_k : ∃ k : ℕ, ∃ m, Good m ∧ m w = 0 ∧ m z = k :=
      let ⟨m, hm, hmw⟩ := h0; ⟨m z, m, hm, hmw, rfl⟩
    let A := Nat.find hex_k
    obtain ⟨m₀, hm₀, hm₀w, hm₀z⟩ := Nat.find_spec hex_k
    have hA_le_t : A ≤ t := by rcases hM_pol m₀ hm₀.1 with ⟨_, hle⟩ | ⟨h1, _⟩ <;> omega
    have hez_lt : e z < A := by_contra fun hge ↦ by
      push Not at hge
      exact hnotP_e ((hP_iff _ _).mpr ⟨m₀, hm₀, hm₀z ▸ hge, hm₀w ▸ Nat.zero_le _⟩)
    have hno : ∀ a < A, ∀ b, ¬ P a (b + 1) := fun a ha b hP ↦ by
      obtain ⟨m, hm, hmz, _⟩ := (hP_iff a (b + 1)).mp hP
      rcases hM_pol m hm.1 with ⟨hmw0, _⟩ | ⟨_, hmzt⟩
      · have := Nat.find_min' hex_k ⟨m, hm, hmw0, rfl⟩; omega
      · omega
    exact hf_ne (hind A hno (e z) hez_lt (e w))
  · push Not at h0
    by_cases h1 : ∃ m, Good m
    · obtain ⟨m₀, hm₀⟩ := h1
      have hpol_all : ∀ m, Good m → m w = 1 ∧ m z = t := fun m hm ↦
        (hM_pol m hm.1).resolve_left fun ⟨hw0, _⟩ ↦ h0 m hm hw0
      have hP_C : ∀ a b, P a b ↔ t ≤ a ∧ 1 ≤ b := fun a b ↦ by
        rw [hP_iff]
        exact ⟨fun ⟨m, hm, hmz, hmw⟩ ↦ by have ⟨h1, h2⟩ := hpol_all m hm; omega,
               fun ⟨ha, hb⟩ ↦ let ⟨h1, h2⟩ := hpol_all m₀ hm₀; ⟨m₀, hm₀, h2 ▸ ha, h1 ▸ hb⟩⟩
      have hnot_cond : ¬ (t ≤ e z ∧ 1 ≤ e w) := (hP_C (e z) (e w)).not.mp hnotP_e
      by_cases hez : e z < t
      · exact hf_ne (hind t (fun a ha b hP ↦ by have := (hP_C a (b + 1)).mp hP; omega)
          (e z) hez (e w))
      · have hew : e w = 0 := by omega
        rw [hew] at hf_ne
        exact hf_ne (hrec_b0 (e z) (by rw [hP_C]; omega))
    · push Not at h1
      exact hf_ne (hind (e z + 1) (fun a _ b hP ↦
        let ⟨m, hm, _, _⟩ := (hP_iff a (b + 1)).mp hP; h1 m hm) (e z) (Nat.lt_succ_self _) (e w))

/-- Single depolarization step: quotienting by `X w - X z` preserves Cohen–Macaulayness and maps
the monomial ideal `I` to the collapsed monomial ideal on `{x : α // x ≠ w}`. -/
private lemma isCohenMacaulay_depolarize_step {α : Type*} [DecidableEq α]
    {K : Type*} [Field K] {z w : α} (hzw : z ≠ w) {t : ℕ}
    {M : Set (α →₀ ℕ)}
    (hM_ne : ∀ m ∈ M, m ≠ 0)
    (hM_pol : ∀ m ∈ M, (m w = 0 ∧ m z ≤ t) ∨ (m w = 1 ∧ m z = t))
    (hCM : TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial α K ⧸ Ideal.span ((fun m ↦ monomial m (1 : K)) '' M))) :
    let φ : α → {x : α // x ≠ w} := fun x ↦ if h : x = w then ⟨z, hzw⟩ else ⟨x, h⟩
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial {x : α // x ≠ w} K ⧸
        Ideal.span ((fun m ↦ monomial (Finsupp.mapDomain φ m) (1 : K)) '' M)) := by
  intro φ
  let I : Ideal (MvPolynomial α K) := Ideal.span ((fun m ↦ monomial m (1 : K)) '' M)
  let I' : Ideal (MvPolynomial {x : α // x ≠ w} K) :=
    Ideal.span ((fun m ↦ monomial (Finsupp.mapDomain φ m) (1 : K)) '' M)
  let r : MvPolynomial α K ⧸ I := Ideal.Quotient.mk I (X w - X z)
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial α K ⧸ I) [r] :=
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ r).mpr
      (isSMulRegular_sub_X_mod_monomialIdeal hzw hM_pol)
  have hne_top : Ideal.ofList [r] ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial α K ⧸ I) ∈ Ideal.span {r} := by
      have : Ideal.ofList [r] = Ideal.span {r} := by simp [Ideal.ofList]
      rw [← this, htop]; exact Submodule.mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hsub : (1 : MvPolynomial α K) - (X w - X z) * g ∈ I :=
      Ideal.Quotient.eq.mp (by simpa [r, map_mul] using hq)
    let ev0 : MvPolynomial α K →+* K := MvPolynomial.eval (fun _ ↦ (0 : K))
    have hI_ker : ∀ p ∈ I, ev0 p = 0 := fun p hp ↦ Submodule.span_induction (by
        rintro _ ⟨m, hmM, rfl⟩
        rw [MvPolynomial.eval_monomial, one_mul]
        obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr (hM_ne m hmM)
        exact Finset.prod_eq_zero ha (zero_pow (Finsupp.mem_support_iff.mp ha)))
      (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun _ _ _ ha ↦ by simp [smul_eq_mul, ha]) hp
    have h0 := hI_ker _ hsub; simp [ev0] at h0
  have hCM_q : TauCeti.Ring.IsCohenMacaulay ((MvPolynomial α K ⧸ I) ⧸ Ideal.ofList [r]) :=
    hCM.quotient_of_isWeaklyRegular hreg hne_top
  let f : MvPolynomial α K →+* MvPolynomial {x : α // x ≠ w} K :=
    (MvPolynomial.rename (R := K) φ).toRingHom
  have hf_surj : Function.Surjective f := fun g ↦ ⟨MvPolynomial.rename Subtype.val g, by
    change MvPolynomial.rename φ (MvPolynomial.rename Subtype.val g) = g
    rw [MvPolynomial.rename_rename]
    have hcomp : φ ∘ Subtype.val = id := funext fun ⟨x, hx⟩ ↦ by simp [φ, hx]
    rw [hcomp, MvPolynomial.rename_id]; rfl⟩
  have hf_map_I : Ideal.map f I = I' := by
    simp only [I, I', Ideal.map_span]; congr 1; ext p; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨m, hmM, rfl⟩, rfl⟩
      exact ⟨m, hmM, by simp [f, MvPolynomial.rename_monomial]⟩
    · rintro ⟨m, hmM, rfl⟩
      exact ⟨_, ⟨m, hmM, rfl⟩, by simp [f, MvPolynomial.rename_monomial]⟩
  have hf_ker : RingHom.ker f = Ideal.span {X w - X z} := by
    refine le_antisymm (fun p hp ↦ ?_)
      (by rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; simp [f, φ, hzw])
    let J : Ideal (MvPolynomial α K) := Ideal.span {X w - X z}
    let π : MvPolynomial α K →ₐ[K] MvPolynomial α K ⧸ J := Ideal.Quotient.mkₐ K J
    have hπ : π.comp ((MvPolynomial.rename (R := K) Subtype.val).comp
        (MvPolynomial.rename (R := K) φ)) = π := by
      apply MvPolynomial.algHom_ext; intro a
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, π, Ideal.Quotient.mkₐ_eq_mk]
      by_cases haw : a = w
      · subst haw; simp only [φ, dite_true]
        exact (Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
      · simp [φ, haw]
    have h0 : π p = 0 := by
      have := AlgHom.congr_fun hπ p
      simp only [AlgHom.comp_apply] at this
      have hfp : MvPolynomial.rename (R := K) φ p = 0 := RingHom.mem_ker.mp hp
      rw [← this, hfp, map_zero, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  let ψ : MvPolynomial α K →+* MvPolynomial {x : α // x ≠ w} K ⧸ I' :=
    (Ideal.Quotient.mk I').comp f
  have hψ_ker : RingHom.ker ψ = I ⊔ Ideal.span {X w - X z} := by
    ext p
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← hf_map_I]
    constructor
    · intro hp
      have hmem_img : f p ∈ (I : Set (MvPolynomial α K)).image f :=
        Submodule.span_induction (fun _ hy ↦ hy) ⟨0, I.zero_mem, map_zero f⟩
          (fun _ _ _ _ ⟨a, ha, hfa⟩ ⟨b, hb, hfb⟩ ↦
            ⟨a + b, I.add_mem ha hb, by rw [map_add, hfa, hfb]⟩)
          (fun c _ _ ⟨a, ha, hfa⟩ ↦ let ⟨c₀, hc₀⟩ := hf_surj c
            ⟨c₀ * a, I.mul_mem_left c₀ ha, by rw [map_mul, hc₀, hfa]; rfl⟩) hp
      obtain ⟨a, haI, hfa⟩ := hmem_img
      have hker : p - a ∈ Ideal.span {X w - X z} := by
        rw [← hf_ker, RingHom.mem_ker, map_sub, hfa, sub_self]
      rw [← add_sub_cancel a p]
      exact Submodule.add_mem_sup haI hker
    · intro hp
      obtain ⟨a, haI, b, hbJ, rfl⟩ := Submodule.mem_sup.mp hp
      have hfb : f b = 0 := by rwa [← RingHom.mem_ker, hf_ker]
      rw [map_add, hfb, add_zero]
      exact Ideal.mem_map_of_mem f haI
  have e1 : (MvPolynomial α K ⧸ I) ⧸ Ideal.ofList [r] ≃+*
      (MvPolynomial α K ⧸ I) ⧸ Ideal.map (Ideal.Quotient.mk I) (Ideal.span {X w - X z}) :=
    Ideal.quotEquivOfEq (by simp [Ideal.ofList, Ideal.map_span, r])
  have e2 := DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {X w - X z})
  have e3 : MvPolynomial α K ⧸ (I ⊔ Ideal.span {X w - X z}) ≃+*
      MvPolynomial {x : α // x ≠ w} K ⧸ I' :=
    (Ideal.quotEquivOfEq hψ_ker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (f := ψ)
        (Ideal.Quotient.mk_surjective.comp hf_surj))
  exact ((e1.trans e2).trans e3).isCohenMacaulay

/-! ### Partial depolarization state parametrized by `step : V → ℕ` -/

private abbrev StepVar {V : Type*} [Fintype V] (G : WeightedGraph V) (step : V → ℕ) :=
  {p : PolVar G // p.2.1 = 0 ∨ step p.1 ≤ p.2.1}

private noncomputable def stepMonomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (step : V → ℕ) (u v : V) : StepVar G step →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p : StepVar G step ↦
    if p.1.1 = u ∨ p.1.1 = v then
      if p.1.2.1 = 0 then min (step p.1.1) (G.weight u v)
      else if p.1.2.1 < G.weight u v then 1 else 0
    else 0

private lemma stepMonomial_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (step : V → ℕ) (u v : V) (p : StepVar G step) :
    stepMonomial G step u v p =
      if p.1.1 = u ∨ p.1.1 = v then
        if p.1.2.1 = 0 then min (step p.1.1) (G.weight u v)
        else if p.1.2.1 < G.weight u v then 1 else 0
      else 0 := by
  simp [stepMonomial]

private noncomputable def stepIdeal {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (step : V → ℕ) (K : Type*) [CommRing K] :
    Ideal (MvPolynomial (StepVar G step) K) :=
  Ideal.span
    ((fun m ↦ monomial m (1 : K)) ''
      {m : StepVar G step →₀ ℕ | ∃ u v : V, G.graph.Adj u v ∧ m = stepMonomial G step u v})

private lemma mapDomain_apply_eq_sum_filter {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (m : α →₀ ℕ) (q : β) :
    Finsupp.mapDomain f m q = ∑ p ∈ Finset.univ.filter (fun p : α ↦ f p = q), m p := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp [Finsupp.single_apply, Finset.sum_filter]

private lemma isCohenMacaulay_renameEquiv {α β : Type*} {K : Type*} [Field K]
    (e : α ≃ β) (I : Ideal (MvPolynomial α K)) (J : Ideal (MvPolynomial β K))
    (hmap : Ideal.map (MvPolynomial.rename (R := K) e) I = J)
    (hCM : TauCeti.Ring.IsCohenMacaulay (MvPolynomial α K ⧸ I)) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial β K ⧸ J) := by
  let re : MvPolynomial α K ≃+* MvPolynomial β K := (MvPolynomial.renameEquiv K e).toRingEquiv
  exact (Ideal.quotientEquiv I J re hmap.symm).isCohenMacaulay

/-- Single vertex-level increment `step ↦ Function.update step v (step v + 1)` preserves
Cohen–Macaulayness of `MvPolynomial (StepVar G step) K ⧸ stepIdeal G step K`. -/
private lemma isCohenMacaulay_step_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (K : Type*) [Field K]
    (step : V → ℕ) (hstep1 : ∀ x, 1 ≤ step x) (v : V) (hv : step v < maxWeight G v)
    (hCM : TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (StepVar G step) K ⧸ stepIdeal G step K)) :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (StepVar G (Function.update step v (step v + 1))) K ⧸
        stepIdeal G (Function.update step v (step v + 1)) K) := by
  classical
  let step' := Function.update step v (step v + 1)
  let z : StepVar G step := ⟨⟨v, ⟨0, maxWeight_pos G v⟩⟩, Or.inl rfl⟩
  let w : StepVar G step := ⟨⟨v, ⟨step v, hv⟩⟩, Or.inr le_rfl⟩
  have hzw : z ≠ w := fun h ↦ by
    have hval : (0 : ℕ) = step v := by simpa [z, w] using congrArg (fun p ↦ p.1.2.1) h
    have := hstep1 v; omega
  let M : Set (StepVar G step →₀ ℕ) :=
    {m | ∃ x y : V, G.graph.Adj x y ∧ m = stepMonomial G step x y}
  have hM_ne : ∀ m ∈ M, m ≠ 0 := by
    rintro _ ⟨x, y, hxy, rfl⟩ h0
    have hval := congrArg
      (fun f : StepVar G step →₀ ℕ ↦ f ⟨⟨x, ⟨0, maxWeight_pos G x⟩⟩, Or.inl rfl⟩) h0
    simp only [stepMonomial_apply, Finsupp.coe_zero, Pi.zero_apply, true_or, ↓reduceIte] at hval
    have := hstep1 x; have := G.weight_pos hxy; omega
  have hM_pol : ∀ m ∈ M, (m w = 0 ∧ m z ≤ step v) ∨ (m w = 1 ∧ m z = step v) := by
    rintro _ ⟨x, y, _, rfl⟩
    simp only [stepMonomial_apply, z, w]
    by_cases hxy : v = x ∨ v = y
    · simp only [hxy, ↓reduceIte, Nat.ne_of_gt (hstep1 v)]
      by_cases hlt : step v < G.weight x y
      · right; simp [hlt, min_eq_left (le_of_lt hlt)]
      · left; simp [hlt]
    · left; simp [hxy]
  have hCM1 := isCohenMacaulay_depolarize_step (K := K) hzw hM_ne hM_pol hCM
  let φ : StepVar G step → {p : StepVar G step // p ≠ w} :=
    fun p ↦ if h : p = w then ⟨z, hzw⟩ else ⟨p, h⟩
  have hiff : ∀ p : PolVar G,
      ((p.2.1 = 0 ∨ step p.1 ≤ p.2.1) ∧ p ≠ w.1) ↔ (p.2.1 = 0 ∨ step' p.1 ≤ p.2.1) := by
    intro ⟨u, s⟩
    by_cases huv : u = v
    · subst huv; simp only [step', Function.update_self, w]
      constructor
      · rintro ⟨h0 | hge, hne⟩
        · exact Or.inl h0
        · right
          have hsne : s.1 ≠ step u := fun hs ↦ hne (congrArg (Sigma.mk u) (Fin.ext hs))
          omega
      · rintro (h0 | hge)
        · exact ⟨Or.inl h0, fun heq ↦ by
            have : s.1 = step u := by simpa using congrArg (fun q : PolVar G ↦ q.2.1) heq
            have := hstep1 u; omega⟩
        · exact ⟨Or.inr (by omega), fun heq ↦ by
            have : s.1 = step u := by simpa using congrArg (fun q : PolVar G ↦ q.2.1) heq
            omega⟩
    · simp only [step', Function.update_of_ne huv, w]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ huv (congrArg Sigma.fst heq)⟩⟩
  let eqv : {p : StepVar G step // p ≠ w} ≃ StepVar G step' :=
    { toFun := fun ⟨⟨p, hp⟩, hne⟩ ↦ ⟨p, (hiff p).mp ⟨hp, fun h ↦ hne (Subtype.ext h)⟩⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨⟨p, ((hiff p).mpr hp).1⟩, fun h ↦ ((hiff p).mpr hp).2 (congrArg Subtype.val h)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine isCohenMacaulay_renameEquiv eqv _ (stepIdeal G step' K) ?_ hCM1
  simp only [stepIdeal, Ideal.map_span]; congr 1; ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq, M]
  have hmon_eq : ∀ x y : V,
      Finsupp.mapDomain eqv (Finsupp.mapDomain φ (stepMonomial G step x y)) =
        stepMonomial G step' x y := by
    intro x y
    rw [← Finsupp.mapDomain_comp]
    ext ⟨⟨u, s⟩, hus⟩
    rw [mapDomain_apply_eq_sum_filter]
    by_cases hzv : (⟨u, s⟩ : PolVar G) = z.1
    · have hu : u = v := congrArg Sigma.fst hzv
      subst hu
      have hs0 : s.1 = 0 := by simpa [z] using congrArg (fun p : PolVar G ↦ p.2.1) hzv
      have hfilt : Finset.univ.filter
          (fun p : StepVar G step ↦ (eqv ∘ φ) p = ⟨⟨u, s⟩, hus⟩) = {z, w} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases hpw : p = w
        · subst hpw; simp only [φ, dite_true, eqv, Equiv.coe_fn_mk, or_true, iff_true]
          exact Subtype.ext hzv.symm
        · simp only [φ, hpw, ↓reduceDIte, eqv, Equiv.coe_fn_mk, or_false]
          exact ⟨fun h ↦ Subtype.ext ((congrArg Subtype.val h).trans hzv),
                 fun h ↦ by subst h; exact Subtype.ext hzv.symm⟩
      rw [hfilt, Finset.sum_pair hzw]
      simp only [stepMonomial_apply, z, w, hs0, ↓reduceIte, step', Function.update_self]
      by_cases hxy : u = x ∨ u = y
      · simp only [hxy, ↓reduceIte, Nat.ne_of_gt (hstep1 u)]
        by_cases hlt : step u < G.weight x y
        · simp only [hlt, ↓reduceIte]; omega
        · simp only [hlt, ↓reduceIte]; omega
      · simp [hxy]
    · let p₀ : StepVar G step := (eqv.symm ⟨⟨u, s⟩, hus⟩).1
      have hp₀_ne : p₀ ≠ w := (eqv.symm ⟨⟨u, s⟩, hus⟩).2
      have hfilt : Finset.univ.filter
          (fun p : StepVar G step ↦ (eqv ∘ φ) p = ⟨⟨u, s⟩, hus⟩) = {p₀} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Finset.mem_singleton]
        by_cases hpw : p = w
        · subst hpw; simp only [φ, dite_true, eqv, Equiv.coe_fn_mk, hp₀_ne.symm, iff_false]
          intro h; exact hzv (congrArg Subtype.val h).symm
        · simp only [φ, hpw, ↓reduceDIte, eqv, Equiv.coe_fn_mk]
          exact ⟨fun h ↦ Subtype.ext
              (show p.1 = p₀.1 from congrArg (Subtype.val : StepVar G step' → PolVar G) h),
                 fun h ↦ by subst h; exact Subtype.ext rfl⟩
      rw [hfilt, Finset.sum_singleton]
      change stepMonomial G step x y p₀ = stepMonomial G step' x y ⟨⟨u, s⟩, hus⟩
      have hp₀_fst : p₀.1.1 = u := rfl
      have hp₀_snd : p₀.1.2.1 = s.1 := rfl
      simp only [stepMonomial_apply, hp₀_fst, hp₀_snd]
      by_cases huv : u = v
      · subst huv
        have hs_ne0 : s.1 ≠ 0 := fun h0 ↦ hzv (congrArg (Sigma.mk u) (Fin.ext h0))
        simp [hs_ne0]
      · simp [step', Function.update_of_ne huv]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, y, hxy, rfl⟩, by rw [MvPolynomial.rename_monomial, hmon_eq x y]⟩
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩, by rw [MvPolynomial.rename_monomial, hmon_eq x y]⟩

/-- Inductive descent from `step = fun _ ↦ 1` to `step = maxWeight G`. -/
private lemma isCohenMacaulay_step_to_maxWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (K : Type*) [Field K] :
    ∀ k : ℕ, ∀ step : V → ℕ,
      (∀ v, 1 ≤ step v) → (∀ v, step v ≤ maxWeight G v) →
      (∑ v : V, (maxWeight G v - step v)) = k →
      TauCeti.Ring.IsCohenMacaulay (MvPolynomial (StepVar G step) K ⧸ stepIdeal G step K) →
      TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (StepVar G (maxWeight G)) K ⧸ stepIdeal G (maxWeight G) K) := by
  intro k; induction k with
  | zero =>
    intro step _ h2 hsum hCM
    have heq : step = maxWeight G := funext fun v ↦ by
      have := (Finset.sum_eq_zero_iff.mp hsum) v (Finset.mem_univ v); have := h2 v; omega
    exact heq ▸ hCM
  | succ k ih =>
    intro step h1 h2 hsum hCM
    have hex : ∃ v : V, step v < maxWeight G v := by_contra fun hall ↦ by
      push Not at hall
      have h0 : ∑ v : V, (maxWeight G v - step v) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ Nat.sub_eq_zero_of_le (hall v)
      omega
    obtain ⟨v, hv⟩ := hex
    let step' := Function.update step v (step v + 1)
    have h1' : ∀ x, 1 ≤ step' x := fun x ↦ by
      by_cases hxv : x = v
      · subst hxv; simp [step']
      · simp [step', hxv, h1 x]
    have h2' : ∀ x, step' x ≤ maxWeight G x := fun x ↦ by
      by_cases hxv : x = v
      · subst hxv; simp only [step', Function.update_self]; omega
      · simp [step', hxv, h2 x]
    have hsum' : ∑ x : V, (maxWeight G x - step' x) = k := by
      have hsplit := (Finset.add_sum_erase Finset.univ (fun x ↦ maxWeight G x - step x)
        (Finset.mem_univ v)).symm
      have hsplit' := (Finset.add_sum_erase Finset.univ (fun x ↦ maxWeight G x - step' x)
        (Finset.mem_univ v)).symm
      have hrest : ∑ x ∈ Finset.univ.erase v, (maxWeight G x - step' x) =
          ∑ x ∈ Finset.univ.erase v, (maxWeight G x - step x) :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [step', Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hsplit', hrest]; simp only [step', Function.update_self]; omega
    exact ih step' h1' h2' hsum' (isCohenMacaulay_step_succ G K step h1 v hv hCM)

/-- Nonempty-vertex case of Theorem 3.1 `(c) ⇒ (a)`. -/
private lemma isCohenMacaulayOver_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (G : WeightedGraph V) (hch : G.IsChordal) (hunm : G.IsUnmixed)
    (K : Type*) [Field K] : G.IsCohenMacaulayOver K := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [G.isCohenMacaulayOver_def]
  have hCM_pol := isCohenMacaulay_polQuot G hch hunm K
  let eqv1 : PolVar G ≃ StepVar G (fun _ ↦ 1) :=
    { toFun := fun p ↦ ⟨p, by dsimp; omega⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hCM_step1 : TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (StepVar G (fun _ ↦ 1)) K ⧸ stepIdeal G (fun _ ↦ 1) K) := by
    refine isCohenMacaulay_renameEquiv eqv1 (polIdeal G K) (stepIdeal G (fun _ ↦ 1) K) ?_ hCM_pol
    simp only [polIdeal, stepIdeal, Ideal.map_span]; congr 1; ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    have hgen : ∀ u v : V, G.graph.Adj u v →
        MvPolynomial.rename eqv1 (MvPolynomial.squarefreeMonomial K (polEdge G u v)) =
          monomial (stepMonomial G (fun _ ↦ 1) u v) 1 := by
      intro u v huv
      rw [MvPolynomial.squarefreeMonomial_eq_monomial, MvPolynomial.rename_monomial]
      refine congrArg (fun m ↦ monomial m (1 : K)) ?_
      ext ⟨p, hp⟩
      rw [Finsupp.mapDomain_equiv_apply]
      change ((polEdge G u v).sum fun q ↦ Finsupp.single q (1 : ℕ)) p = _
      rw [finset_sum_single_apply, stepMonomial_apply]
      simp only [mem_polEdge_iff]
      by_cases h1 : p.1 = u ∨ p.1 = v
      · simp only [h1, ↓reduceIte, true_and]
        by_cases h2 : p.2.1 = 0
        · have hpos := G.weight_pos huv; simp only [h2, ↓reduceIte, hpos]; omega
        · simp only [h2, ↓reduceIte]
      · simp [h1]
    constructor
    · rintro ⟨_, ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨u, v, huv, rfl⟩, (hgen u v huv).symm⟩
    · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩, hgen u v huv⟩
  have hCM_max := isCohenMacaulay_step_to_maxWeight G K _ (fun _ ↦ 1)
    (fun _ ↦ le_rfl) (one_le_maxWeight G) rfl hCM_step1
  let eqv2 : StepVar G (maxWeight G) ≃ V :=
    { toFun := fun p ↦ p.1.1
      invFun := fun v ↦ ⟨⟨v, ⟨0, maxWeight_pos G v⟩⟩, Or.inl rfl⟩
      left_inv := fun ⟨⟨v, s⟩, hs⟩ ↦ by
        have hs0 : (⟨0, maxWeight_pos G v⟩ : Fin (maxWeight G v)) = s :=
          Fin.ext (hs.resolve_right (not_le.mpr s.2)).symm
        exact Subtype.ext (congrArg (Sigma.mk v) hs0)
      right_inv := fun _ ↦ rfl }
  refine isCohenMacaulay_renameEquiv eqv2 (stepIdeal G (maxWeight G) K)
    (G.weightedEdgeIdeal K) ?_ hCM_max
  rw [G.weightedEdgeIdeal_def]; simp only [stepIdeal, Ideal.map_span]; congr 1; ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  have hgen2 : ∀ u v : V, G.graph.Adj u v →
      MvPolynomial.rename eqv2 (monomial (stepMonomial G (maxWeight G) u v) (1 : K)) =
        X u ^ G.weight u v * X v ^ G.weight u v := by
    intro u v huv
    rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun m ↦ monomial m (1 : K)) ?_
    ext x
    rw [Finsupp.mapDomain_equiv_apply, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    change stepMonomial G (maxWeight G) u v ⟨⟨x, ⟨0, maxWeight_pos G x⟩⟩, Or.inl rfl⟩ = _
    rw [stepMonomial_apply]
    have huv_ne : u ≠ v := G.graph.ne_of_adj huv
    by_cases hxu : x = u
    · subst hxu
      have hle := weight_le_maxWeight G huv
      simp [huv_ne.symm, min_eq_right hle]
    · by_cases hxv : x = v
      · subst hxv
        have hle : G.weight u x ≤ maxWeight G x := by
          rw [G.weight_symm]; exact weight_le_maxWeight G huv.symm
        simp [Ne.symm hxu, min_eq_right hle]
      · simp [hxu, hxv, Ne.symm hxu, Ne.symm hxv]
  constructor
  · rintro ⟨_, ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩, rfl⟩
    exact ⟨u, v, huv, hgen2 u v huv⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨_, ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩, hgen2 u v huv⟩

/-! ### Main Theorems: Theorem 3.1 `(c) ⇒ (a)` -/

/-- Theorem 3.1 `(c) ⇒ (a)` over a fixed field `K`: every unmixed weighted chordal graph on a
finite vertex set is Cohen–Macaulay over `K`. -/
theorem isCohenMacaulayOver_of_isChordal_of_isUnmixed {V : Type*} [Finite V]
    (G : WeightedGraph V) (hch : G.IsChordal) (hunm : G.IsUnmixed)
    (K : Type*) [Field K] : G.IsCohenMacaulayOver K := by
  classical
  by_cases hne : Nonempty V
  · exact isCohenMacaulayOver_of_nonempty G hch hunm K
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [G.isCohenMacaulayOver_def]
    have hbot : G.weightedEdgeIdeal K = ⊥ := by
      rw [G.weightedEdgeIdeal_def, Ideal.span_eq_bot]
      rintro _ ⟨u, _, _, _⟩; exact (IsEmpty.false u).elim
    have e1 : MvPolynomial V K ⧸ G.weightedEdgeIdeal K ≃+* MvPolynomial V K :=
      (Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot (MvPolynomial V K))
    have e2 : MvPolynomial V K ≃+* K := MvPolynomial.isEmptyRingEquiv K V
    have : TauCeti.Ring.IsCohenMacaulay K := TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
    exact (e1.trans e2).symm.isCohenMacaulay

/-- Theorem 3.1 `(c) ⇒ (a)`: every unmixed weighted chordal graph on a finite vertex set is
Cohen–Macaulay over every field `K`. -/
theorem isCohenMacaulay_of_isChordal_of_isUnmixed.{u, v} {V : Type v} [Finite V]
    (G : WeightedGraph V) (hch : G.IsChordal) (hunm : G.IsUnmixed) :
    G.IsCohenMacaulay.{u} :=
  (G.isCohenMacaulay_def).mpr fun K _ ↦ isCohenMacaulayOver_of_isChordal_of_isUnmixed G hch hunm K

end

end Papers.arxiv_2309_02414
