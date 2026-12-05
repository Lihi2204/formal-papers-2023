module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Gexin Yu, "A
   sufficient condition for a hypergraph to have a Berge-$k$-factor", arXiv:2304.14172,
   https://arxiv.org/abs/2304.14172v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_14172/README.md.
-/

public import Papers.arxiv_2304_14172.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Biased Barriers and Strong-Deletion Helpers

Formalization under standard Lean axioms of the barrier theory (Section 2) and strong-deletion /
`Y`-cutset setup (Section 3) of *A sufficient condition for a hypergraph to have a Berge-$k$-factor*
(`arXiv:2304.14172v3`, by Yuping Gao, Songling Shan, and Gexin Yu):

- Deficit function `twoKDelta`, barriers `IsBarrier`, biased barriers `IsBiasedBarrier`, finite
  existence `exists_isBiasedBarrier_of_exists_barrier`, and the neighborhood/odd-component counter
  `barrierH` (`q(Z)` in Eq. (4)).
- Parity of the deficit function (`partialParityDelta_twoK_even`, Lemma 2.2).
- Structure of biased barriers (`biasedBarrier_properties`, Theorem 2.3(i)–(iv)).
- Strong-deletion component-count lower bounds (`le_strongDeleteCompCount_of_color`,
  `strongDeleteCompCount_empty_le_one`, `mul_le_ncard_of_isYTough`) and the lower bound
  `2 * k + 2 ≤ Y.ncard` when a `Y`-cutset exists
  (`two_mul_add_two_le_ncard_Y_of_exists_isYCutset`, Claim 3.1).
-/

public section

namespace Papers.arxiv_2304_14172

open SimpleGraph

section StrongDeletionHelpers

variable {V : Type*}

/-- Strong deletion of the empty set deletes no vertices. -/
@[simp]
theorem strongDeleteVerts_empty (G : SimpleGraph V) : strongDeleteVerts G ∅ = ∅ := by
  ext w; simp

/-- Coloring lower bound for `strongDeleteCompCount`: if a coloring on the surviving vertices of
`G ⊖ W` is constant across edges and attains every color in a finite set `S`, then `G ⊖ W` has at
least `S.card` connected components. -/
theorem le_strongDeleteCompCount_of_color [Finite V] {G : SimpleGraph V} {W : Set V}
    {α : Type*} (color : ↥(strongDeleteVerts G W)ᶜ → α)
    (hcolor : ∀ u v, (G.induce (strongDeleteVerts G W)ᶜ).Adj u v → color u = color v)
    (S : Finset α) (hS : ∀ a ∈ S, ∃ u, color u = a) :
    S.card ≤ strongDeleteCompCount G W := by
  classical
  let G' := G.induce (strongDeleteVerts G W)ᶜ
  have hreach : ∀ {u v}, G'.Reachable u v → color u = color v := by
    rintro u v ⟨p⟩
    induction p with
    | nil => rfl
    | @cons _ _ _ hadj _ ih => exact (hcolor _ _ hadj).trans ih
  let f : G'.ConnectedComponent → α :=
    Quot.lift color fun _ _ hr ↦ hreach hr
  have hfinCC : Finite G'.ConnectedComponent :=
    Finite.of_surjective G'.connectedComponentMk fun C ↦ C.ind fun x ↦ ⟨x, rfl⟩
  let _ : Fintype G'.ConnectedComponent := Fintype.ofFinite _
  have hsub : S ⊆ Finset.univ.image f := by
    intro a ha
    obtain ⟨u, hu⟩ := hS a ha
    exact Finset.mem_image.mpr ⟨G'.connectedComponentMk u, Finset.mem_univ _, hu⟩
  rw [strongDeleteCompCount_def, SimpleGraph.componentsCard_eq_fintypeCard]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- If `G` is `k`-`Y`-tough with `1 ≤ k`, then `G ⊖ ∅` has at most one connected component. -/
theorem strongDeleteCompCount_empty_le_one {G : SimpleGraph V} {Y : Set V} {k : ℕ}
    (hk : 1 ≤ k) (htough : IsYTough G Y k) :
    strongDeleteCompCount G ∅ ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ strongDeleteCompCount G ∅ := by omega
  have hineq := (isYTough_iff.mp htough) ∅ (isYCutset_iff.mpr ⟨Set.empty_subset Y, h2⟩)
  rw [Set.ncard_empty, Nat.cast_zero] at hineq
  have hpos : (0 : ℝ) < (k : ℝ) * (strongDeleteCompCount G ∅ : ℝ) := by positivity
  exact not_le.mpr hpos hineq

/-- If `G` is `k`-`Y`-tough with `1 ≤ k`, then `G` itself has at most one connected component. -/
theorem componentsCard_empty_le_one_of_isYTough {G : SimpleGraph V} {Y : Set V} {k : ℕ}
    (hk : 1 ≤ k) (htough : IsYTough G Y k) :
    G.componentsCard ∅ ≤ 1 := by
  have h := strongDeleteCompCount_empty_le_one hk htough
  rwa [strongDeleteCompCount_def, strongDeleteVerts_empty] at h

/-- A subset `W ⊆ Y` whose strong deletion produces at least two components is a `Y`-cutset. -/
theorem isYCutset_of_two_le_strongDeleteCompCount {G : SimpleGraph V} {Y W : Set V}
    (hWY : W ⊆ Y) (h2 : 2 ≤ strongDeleteCompCount G W) :
    IsYCutset G Y W :=
  isYCutset_iff.mpr ⟨hWY, h2⟩

/-- Natural-number toughness bound extracted from `IsYTough G Y k` whenever `W ⊆ Y` and
`2 ≤ m ≤ strongDeleteCompCount G W`. -/
theorem mul_le_ncard_of_isYTough {G : SimpleGraph V} {Y W : Set V} {k m : ℕ}
    (htough : IsYTough G Y k) (hWY : W ⊆ Y) (hm : 2 ≤ m)
    (hcomp : m ≤ strongDeleteCompCount G W) :
    k * m ≤ W.ncard := by
  have h2 : 2 ≤ strongDeleteCompCount G W := hm.trans hcomp
  have hineq := (isYTough_iff.mp htough) W (isYCutset_iff.mpr ⟨hWY, h2⟩)
  have hkm : (k : ℝ) * (m : ℝ) ≤ (k : ℝ) * (strongDeleteCompCount G W : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcomp) (Nat.cast_nonneg k)
  exact_mod_cast hkm.trans hineq

/-- Claim 3.1 (`\label{claim:Y-size}` of `arXiv:2304.14172v3`): if a finite bipartite graph `G`
with partition `(X, Y)` has no isolated `X`-vertices, is `k`-`Y`-tough, and admits a `Y`-cutset,
then `2 * k + 2 ≤ Y.ncard`. -/
theorem two_mul_add_two_le_ncard_Y_of_exists_isYCutset [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (hno : NoIsolatedX G X) {k : ℕ} (htough : IsYTough G Y k)
    (hcut : ∃ S, IsYCutset G Y S) :
    2 * k + 2 ≤ Y.ncard := by
  classical
  obtain ⟨S₀, hS₀cut⟩ := hcut
  obtain ⟨hS₀Y, hS₀comp⟩ := isYCutset_iff.mp hS₀cut
  let G₀ := G.induce (strongDeleteVerts G S₀)ᶜ
  have hfinCC : Finite G₀.ConnectedComponent :=
    Finite.of_surjective G₀.connectedComponentMk fun C ↦ C.ind fun x ↦ ⟨x, rfl⟩
  let _ : Fintype G₀.ConnectedComponent := Fintype.ofFinite _
  have hcard0 : 2 ≤ Fintype.card G₀.ConnectedComponent := by
    rwa [strongDeleteCompCount_def, SimpleGraph.componentsCard_eq_fintypeCard] at hS₀comp
  have hnt : Nontrivial G₀.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨C₁, C₂, hCne⟩ := exists_pair_ne G₀.ConnectedComponent
  have hYrep : ∀ C : G₀.ConnectedComponent,
      ∃ y : ↥(strongDeleteVerts G S₀)ᶜ, y.1 ∈ Y ∧ G₀.connectedComponentMk y = C := by
    intro C
    refine C.ind fun u ↦ ?_
    have huXY : u.1 ∈ X ∨ u.1 ∈ Y := by
      rw [← Set.mem_union, hcov]; exact Set.mem_univ _
    rcases huXY with huX | huY
    · obtain ⟨y, hy⟩ := (noIsolatedX_iff.mp hno) u.1 huX
      have hadj : G.Adj u.1 y := (G.mem_neighborSet u.1 y).mp hy
      have hyY : y ∈ Y := hXY.mem_of_mem_adj huX hadj
      have hy_not : y ∉ strongDeleteVerts G S₀ := by
        rw [mem_strongDeleteVerts_iff]
        rintro (hyS | ⟨s, hsS, hsy⟩)
        · exact u.2 (mem_strongDeleteVerts_iff.mpr (Or.inr ⟨y, hyS, hadj.symm⟩))
        · exact Set.disjoint_left.mp hXY.disjoint
            (hXY.mem_of_mem_adj' (hS₀Y hsS) hsy.symm) hyY
      refine ⟨⟨y, hy_not⟩, hyY, ?_⟩
      exact SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hadj.symm))
    · exact ⟨u, huY, rfl⟩
  obtain ⟨y₁, hy₁Y, hy₁C⟩ := hYrep C₁
  obtain ⟨y₂, hy₂Y, hy₂C⟩ := hYrep C₂
  have hy₁₂_ne : y₁.1 ≠ y₂.1 := fun h ↦
    hCne (hy₁C.symm.trans ((congrArg _ (Subtype.ext h)).trans hy₂C))
  have hno_pair : ∀ x ∈ X, G.neighborSet x ≠ ({y₁.1, y₂.1} : Set V) := by
    intro x hxX hns
    have hx_not : x ∉ strongDeleteVerts G S₀ := by
      rw [mem_strongDeleteVerts_iff]
      rintro (hxS | ⟨s, hsS, hsx⟩)
      · exact Set.disjoint_left.mp hXY.disjoint hxX (hS₀Y hxS)
      · have hs_mem : s ∈ ({y₁.1, y₂.1} : Set V) := by
          rw [← hns, SimpleGraph.mem_neighborSet]; exact hsx.symm
        rcases hs_mem with rfl | rfl
        · exact y₁.2 (mem_strongDeleteVerts_iff.mpr (Or.inl hsS))
        · exact y₂.2 (mem_strongDeleteVerts_iff.mpr (Or.inl hsS))
    have hadj₁ : G.Adj x y₁.1 := by
      rw [← SimpleGraph.mem_neighborSet, hns]; exact Set.mem_insert _ _
    have hadj₂ : G.Adj x y₂.1 := by
      rw [← SimpleGraph.mem_neighborSet, hns]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    let x' : ↥(strongDeleteVerts G S₀)ᶜ := ⟨x, hx_not⟩
    have h1 : G₀.Adj y₁ x' := SimpleGraph.induce_adj.mpr hadj₁.symm
    have h2 : G₀.Adj x' y₂ := SimpleGraph.induce_adj.mpr hadj₂
    have hreach : G₀.Reachable y₁ y₂ := h1.reachable.trans h2.reachable
    exact hCne (hy₁C.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans hy₂C))
  let S : Set V := Y \ {y₁.1, y₂.1}
  have hSY : S ⊆ Y := Set.sdiff_subset
  have hy_notS : ∀ y : V, y ∈ Y → y ∉ S → y ∉ strongDeleteVerts G S := fun y hyY hyS hmem ↦ by
    rw [mem_strongDeleteVerts_iff] at hmem
    rcases hmem with h | ⟨s, hsS, hsy⟩
    · exact hyS h
    · exact Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' (hSY hsS) hsy.symm) hyY
  let y₁' : ↥(strongDeleteVerts G S)ᶜ := ⟨y₁.1, hy_notS y₁.1 hy₁Y (by simp [S])⟩
  let y₂' : ↥(strongDeleteVerts G S)ᶜ := ⟨y₂.1, hy_notS y₂.1 hy₂Y (by simp [S])⟩
  let color : ↥(strongDeleteVerts G S)ᶜ → Bool := fun w ↦ decide (w.1 = y₁.1 ∨ G.Adj w.1 y₁.1)
  have hcolor_step : ∀ {a b : ↥(strongDeleteVerts G S)ᶜ},
      (G.induce (strongDeleteVerts G S)ᶜ).Adj a b →
      (a.1 = y₁.1 ∨ G.Adj a.1 y₁.1) → (b.1 = y₁.1 ∨ G.Adj b.1 y₁.1) := by
    intro a b hadj ha
    have hadjG : G.Adj a.1 b.1 := SimpleGraph.induce_adj.mp hadj
    rcases ha with ha1 | ha2
    · exact Or.inr (ha1 ▸ hadjG.symm)
    · have haX : a.1 ∈ X := hXY.mem_of_mem_adj' hy₁Y ha2
      have hbY : b.1 ∈ Y := hXY.mem_of_mem_adj haX hadjG
      have hb_notS : b.1 ∉ S := fun hbS ↦ b.2 (mem_strongDeleteVerts_iff.mpr (Or.inl hbS))
      have hb12 : b.1 = y₁.1 ∨ b.1 = y₂.1 := by
        simp only [S, Set.mem_sdiff, not_and, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_not] at hb_notS
        exact hb_notS hbY
      rcases hb12 with hb1 | hb2
      · exact Or.inl hb1
      · exfalso
        apply hno_pair a.1 haX
        ext w; rw [SimpleGraph.mem_neighborSet]
        refine ⟨fun haw ↦ ?_, fun hw ↦ ?_⟩
        · have hwY : w ∈ Y := hXY.mem_of_mem_adj haX haw
          by_contra hw12
          exact a.2 (mem_strongDeleteVerts_iff.mpr (Or.inr ⟨w, ⟨hwY, hw12⟩, haw.symm⟩))
        · rcases hw with rfl | rfl
          · exact ha2
          · exact hb2 ▸ hadjG
  have hcolor : ∀ u v, (G.induce (strongDeleteVerts G S)ᶜ).Adj u v → color u = color v := by
    intro u v huv
    simp only [color, decide_eq_decide]
    exact ⟨hcolor_step huv, hcolor_step huv.symm⟩
  have h2comp : 2 ≤ strongDeleteCompCount G S := by
    have hcard : ({true, false} : Finset Bool).card ≤ strongDeleteCompCount G S := by
      refine le_strongDeleteCompCount_of_color color hcolor {true, false} ?_
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact ⟨y₁', by simp [color, y₁']⟩
      · refine ⟨y₂', ?_⟩
        simp only [color, y₂', decide_eq_false_iff_not, not_or]
        exact ⟨hy₁₂_ne.symm, fun h ↦ Set.disjoint_left.mp hXY.disjoint
          (hXY.mem_of_mem_adj' hy₁Y h) hy₂Y⟩
    simpa using hcard
  have hkm : k * 2 ≤ S.ncard := mul_le_ncard_of_isYTough htough hSY le_rfl h2comp
  have hpair_sub : ({y₁.1, y₂.1} : Set V) ⊆ Y := by
    rintro z (rfl | rfl) <;> assumption
  have hS_add : S.ncard + ({y₁.1, y₂.1} : Set V).ncard = Y.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hpair_sub (Set.toFinite Y)
  rw [Set.ncard_pair hy₁₂_ne] at hS_add
  omega

end StrongDeletionHelpers

section BarrierDefs

variable {V : Type*}

/-- The Kano–Matsuda deficit function specialized to the bipartite `({0,2}, k)`-factor bounds
`twoKLower X k` and `twoKUpper X k`. -/
noncomputable def twoKDelta [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ)
    (A B : Finset V) : ℤ :=
  G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B

/-- Definitional unfolding of `twoKDelta`. -/
theorem twoKDelta_def [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ) (A B : Finset V) :
    twoKDelta G X k A B = G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B := (rfl)

/-- A pair `(A, B)` of disjoint vertex finsets is a *barrier* for `(G, X, k)` if its partial
parity deficit is strictly negative. -/
def IsBarrier [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ) (A B : Finset V) : Prop :=
  Disjoint A B ∧ G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B < 0

/-- Definitional unfolding of `IsBarrier`. -/
theorem isBarrier_def [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ) (A B : Finset V) :
    IsBarrier G X k A B =
      (Disjoint A B ∧ G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B < 0) := (rfl)

/-- Characterization of `IsBarrier`. -/
@[simp, grind =]
theorem isBarrier_iff [Finite V] {G : SimpleGraph V} {X : Set V} {k : ℕ} {A B : Finset V} :
    IsBarrier G X k A B ↔
      Disjoint A B ∧ G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B < 0 := Iff.rfl

/-- A *biased barrier* is a barrier `(A, B)` that minimizes `δ_G(A, B)`, then minimizes `|B|`, and
finally maximizes `|A|`. -/
def IsBiasedBarrier [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ) (A B : Finset V) : Prop :=
  IsBarrier G X k A B ∧
    (∀ A' B', IsBarrier G X k A' B' →
      G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B ≤
        G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A' B') ∧
    (∀ A' B', IsBarrier G X k A' B' →
      G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A' B' =
        G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B →
      B.card ≤ B'.card) ∧
    (∀ A' B', IsBarrier G X k A' B' →
      G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A' B' =
        G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B →
      B'.card = B.card →
      A'.card ≤ A.card)

/-- Definitional unfolding of `IsBiasedBarrier`. -/
theorem isBiasedBarrier_def [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ)
    (A B : Finset V) :
    IsBiasedBarrier G X k A B =
      (IsBarrier G X k A B ∧
        (∀ A' B', IsBarrier G X k A' B' →
          G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B ≤
            G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A' B') ∧
        (∀ A' B', IsBarrier G X k A' B' →
          G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A' B' =
            G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B →
          B.card ≤ B'.card) ∧
        (∀ A' B', IsBarrier G X k A' B' →
          G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A' B' =
            G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B →
          B'.card = B.card →
          A'.card ≤ A.card)) := (rfl)

/-- Every finite graph admitting a barrier admits a biased barrier. -/
theorem exists_isBiasedBarrier_of_exists_barrier [Finite V] {G : SimpleGraph V} {X : Set V}
    {k : ℕ} (hex : ∃ A B, IsBarrier G X k A B) :
    ∃ A B, IsBiasedBarrier G X k A B := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let δ : Finset V × Finset V → ℤ := fun p ↦
    G.partialParityDelta X (twoKLower X k) (twoKUpper X k) p.1 p.2
  let S₀ : Finset (Finset V × Finset V) :=
    Finset.univ.filter fun p ↦ IsBarrier G X k p.1 p.2
  have hS₀ : S₀.Nonempty := by
    obtain ⟨A, B, hAB⟩ := hex
    exact ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB⟩⟩
  let d₀ : ℤ := (S₀.image δ).min' (hS₀.image δ)
  let S₁ : Finset (Finset V × Finset V) := S₀.filter fun p ↦ δ p = d₀
  have hS₁ : S₁.Nonempty := by
    obtain ⟨p, hp, hdp⟩ := Finset.mem_image.mp (Finset.min'_mem (S₀.image δ) (hS₀.image δ))
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hdp⟩⟩
  let fB : Finset V × Finset V → ℕ := fun p ↦ p.2.card
  let b₀ : ℕ := (S₁.image fB).min' (hS₁.image fB)
  let S₂ : Finset (Finset V × Finset V) := S₁.filter fun p ↦ p.2.card = b₀
  have hS₂ : S₂.Nonempty := by
    obtain ⟨p, hp, hbp⟩ := Finset.mem_image.mp (Finset.min'_mem (S₁.image fB) (hS₁.image fB))
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hbp⟩⟩
  let fA : Finset V × Finset V → ℕ := fun p ↦ p.1.card
  let a₀ : ℕ := (S₂.image fA).max' (hS₂.image fA)
  obtain ⟨⟨A, B⟩, hAB₂, hAcard⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (S₂.image fA) (hS₂.image fA))
  have hAB₁ : (A, B) ∈ S₁ := (Finset.mem_filter.mp hAB₂).1
  have hBcard : B.card = b₀ := (Finset.mem_filter.mp hAB₂).2
  have hAB₀ : (A, B) ∈ S₀ := (Finset.mem_filter.mp hAB₁).1
  have hδAB : δ (A, B) = d₀ := (Finset.mem_filter.mp hAB₁).2
  refine ⟨A, B, (Finset.mem_filter.mp hAB₀).2, ?_, ?_, ?_⟩
  · intro A' B' h'
    have hp : (A', B') ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩
    rw [show G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B = d₀ from hδAB]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem δ hp)
  · intro A' B' h' hδ'
    have hp : (A', B') ∈ S₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩, hδ'.trans hδAB⟩
    rw [hBcard]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem fB hp)
  · intro A' B' h' hδ' hB'
    have hp₁ : (A', B') ∈ S₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩, hδ'.trans hδAB⟩
    have hp₂ : (A', B') ∈ S₂ := Finset.mem_filter.mpr ⟨hp₁, hB'.trans hBcard⟩
    rw [show A.card = a₀ from hAcard]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem fA hp₂)

/-- The finite set of ambient vertices belonging to a connected component `D` of `G - (A ∪ B)`. -/
noncomputable def compVerts [Finite V] {G : SimpleGraph V} {A B : Set V}
    (D : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) : Finset V := by
  classical exact (Set.toFinite D.supp).toFinset.image Subtype.val

/-- Definitional unfolding of `compVerts`. -/
theorem compVerts_def [Finite V] {G : SimpleGraph V} {A B : Set V}
    (D : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) :
    compVerts D = by classical exact (Set.toFinite D.supp).toFinset.image Subtype.val := (rfl)

/-- Coercion of `compVerts D` to a set equals `Subtype.val '' D.supp`. -/
@[simp]
theorem coe_compVerts [Finite V] {G : SimpleGraph V} {A B : Set V}
    (D : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) :
    (compVerts D : Set V) = Subtype.val '' D.supp := by
  classical
  ext v
  simp [compVerts_def]

/-- Membership characterization for `compVerts D`. -/
@[simp]
theorem mem_compVerts_iff [Finite V] {G : SimpleGraph V} {A B : Set V}
    {D : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent} {v : V} :
    v ∈ compVerts D ↔
      ∃ h : v ∈ ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).verts, ⟨v, h⟩ ∈ D.supp := by
  rw [← Finset.mem_coe, coe_compVerts]
  simp only [Set.mem_image, Subtype.exists]
  exact ⟨fun ⟨u, hu, hmem, heq⟩ ↦ ⟨heq ▸ hu, heq ▸ hmem⟩,
    fun ⟨hv, hmem⟩ ↦ ⟨v, hv, hmem, rfl⟩⟩

/-- Cardinality of `compVerts D` equals `D.supp.ncard`. -/
@[simp]
theorem card_compVerts [Finite V] {G : SimpleGraph V} {A B : Set V}
    (D : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) :
    (compVerts D).card = D.supp.ncard := by
  rw [← Set.ncard_coe_finset, coe_compVerts,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Distinct connected components of `G - (A ∪ B)` have disjoint vertex finsets. -/
theorem disjoint_compVerts [Finite V] {G : SimpleGraph V} {A B : Set V}
    {C₁ C₂ : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent}
    (hne : C₁ ≠ C₂) : Disjoint (compVerts C₁) (compVerts C₂) := by
  refine Finset.disjoint_left.mpr fun v h₁ h₂ ↦ hne ?_
  obtain ⟨hv₁, hm₁⟩ := mem_compVerts_iff.mp h₁
  obtain ⟨hv₂, hm₂⟩ := mem_compVerts_iff.mp h₂
  exact ConnectedComponent.eq_of_common_vertex hm₁ hm₂

/-- The barrier counter (Eq. (4), `\label{eq-hz}` of `arXiv:2304.14172v3`)
`q(Z) = |N_G(Z) ∩ B| + |{D odd component of G - (A ∪ B) : e_G(Z, D) ≥ 1}|` for `Z : Finset V`. -/
noncomputable def barrierH [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ)
    (A B Z : Finset V) : ℕ :=
  ((⋃ z ∈ (Z : Set V), G.neighborSet z) ∩ (B : Set V)).ncard +
    {D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
        (A : Set V) (B : Set V) |
      ∃ z ∈ Z, ∃ v ∈ D.supp, G.Adj z v.1}.ncard

/-- Definitional unfolding of `barrierH`. -/
theorem barrierH_def [Finite V] (G : SimpleGraph V) (X : Set V) (k : ℕ) (A B Z : Finset V) :
    barrierH G X k A B Z =
      ((⋃ z ∈ (Z : Set V), G.neighborSet z) ∩ (B : Set V)).ncard +
        {D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
            (A : Set V) (B : Set V) |
          ∃ z ∈ Z, ∃ v ∈ D.supp, G.Adj z v.1}.ncard := (rfl)

end BarrierDefs

section ParityAndBiasedBarrier

variable {V : Type*}

/-- Adjacency in `(⊤ : G.Subgraph).deleteVerts S` coincides with adjacency in `G`. -/
theorem deleteVerts_top_coe_adj {G : SimpleGraph V} {S : Set V}
    {a b : ((⊤ : G.Subgraph).deleteVerts S).verts} :
    ((⊤ : G.Subgraph).deleteVerts S).coe.Adj a b ↔ G.Adj a.1 b.1 := by
  change ((⊤ : G.Subgraph).deleteVerts S).Adj a.1 b.1 ↔ G.Adj a.1 b.1
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj,
    fun hadj ↦ ⟨Set.mem_univ _, a.2.2, Set.mem_univ _, b.2.2, hadj⟩⟩

private lemma even_crossEdgeCount_self [Finite V] (G : SimpleGraph V) (S : Finset V) :
    Even (G.crossEdgeCount S S) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let G' := G.induce (S : Set V)
  let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let _ : G'.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  have hcard : G.crossEdgeCount S S = ∑ u : (S : Set V), G'.degree u := by
    rw [SimpleGraph.crossEdgeCount_eq_sum_neighborFinset G S S]
    trans ∑ u ∈ S.attach, (G.neighborFinset u.1 ∩ S).card
    · exact (Finset.sum_attach S fun u ↦ (G.neighborFinset u ∩ S).card).symm
    rw [← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← G'.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw, w.2⟩
    · intro w hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      exact ⟨⟨w, hw.2⟩, (G'.mem_neighborFinset _ _).mpr hw.1, rfl⟩
  have hdeg2 : ∑ u : (S : Set V), G'.degree u = 2 * G'.edgeFinset.card := by
    convert G'.sum_degrees_eq_twice_card_edges
  rw [hcard, hdeg2]
  exact even_two_mul _

/-- Cross-edge count distributes over pairwise-disjoint finite unions on the right. -/
theorem crossEdgeCount_biUnion_right {ι : Type*} (G : SimpleGraph V) [DecidableEq V]
    (S : Finset V) (t : Finset ι) (f : ι → Finset V)
    (hdisj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (f i) (f j)) :
    G.crossEdgeCount S (t.biUnion f) = ∑ i ∈ t, G.crossEdgeCount S (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, SimpleGraph.crossEdgeCount_empty_right, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hdisj_i : Disjoint (f i) (s.biUnion f) := by
      refine Finset.disjoint_left.mpr fun x hx hbi ↦ ?_
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hbi
      exact (Finset.disjoint_left.mp (hdisj i (Finset.mem_insert_self i s) j
        (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))) hx) hxj
    rw [SimpleGraph.crossEdgeCount_union_right G hdisj_i]
    congr 1
    exact ih (fun a ha b hb hab ↦
      hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)

/-- The union of `compVerts C` over all components `C` of `G - (A ∪ B)` equals `univ \ (A ∪ B)`. -/
theorem biUnion_compVerts_eq_sdiff [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V)
    [Fintype ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent] :
    Finset.univ.biUnion (compVerts (G := G) (A := (A : Set V)) (B := (B : Set V))) =
      (Set.toFinite (Set.univ : Set V)).toFinset \ (A ∪ B) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compVerts_iff, Finset.mem_sdiff,
    Set.Finite.mem_toFinset, Set.mem_univ, Finset.mem_union]
  constructor
  · rintro ⟨C, hv, _⟩
    simpa [Set.mem_union] using hv.2
  · intro hv
    have hv' : v ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
      ⟨Set.mem_univ v, by simpa [Set.mem_union] using hv⟩
    exact ⟨((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.connectedComponentMk
      ⟨v, hv'⟩, hv', (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩

/-- The partial parity component weight expressed via `compVerts C`. -/
theorem partialParityCompWeight_eq_compVerts [Finite V] (G : SimpleGraph V) (f : V → ℤ)
    (A B : Finset V)
    (C : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent) :
    G.partialParityCompWeight f (A : Set V) (B : Set V) C =
      ∑ v ∈ compVerts C, f v + (G.crossEdgeCount (compVerts C) B : ℤ) := by
  classical
  rw [SimpleGraph.partialParityCompWeight_eq, compVerts_def]
  have h1 : ∑ v ∈ (Set.toFinite C.supp).toFinset, f v.1 =
      ∑ v ∈ (Set.toFinite C.supp).toFinset.image Subtype.val, f v :=
    (Finset.sum_image fun _ _ _ _ heq ↦ Subtype.ext heq).symm
  have h2 : (Set.toFinite (B : Set V)).toFinset = B := by ext x; simp
  rw [h1, h2]

/-- For `(twoKLower X k, twoKUpper X k)` with `W = X`, a component `C` is odd iff its weight is
congruent to `1` modulo `2`. -/
theorem isPartialParityOddComponent_twoK_iff [Finite V] (G : SimpleGraph V) (X : Set V)
    (k : ℕ) (A B : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) :
    G.IsPartialParityOddComponent X (twoKLower X k) (twoKUpper X k) A B C ↔
      G.partialParityCompWeight (twoKUpper X k) A B C ≡ 1 [ZMOD 2] := by
  rw [SimpleGraph.isPartialParityOddComponent_iff]
  exact and_iff_right fun v _ hvX ↦ by rw [twoKLower_of_notMem k hvX, twoKUpper_of_notMem k hvX]

private lemma odd_indicator_modEq (z : ℤ) :
    ((if z ≡ 1 [ZMOD 2] then (1 : ℤ) else 0)) ≡ z [ZMOD 2] := by
  rw [Int.ModEq]
  have h : z % 2 = 0 ∨ z % 2 = 1 := Int.emod_two_eq_zero_or_one z
  split_ifs with hz
  · rw [Int.ModEq] at hz; simpa using hz.symm
  · rw [Int.ModEq] at hz
    rcases h with h0 | h1
    · simpa using h0.symm
    · exact absurd h1 hz

/-- Sum of `twoKUpper X k` over a finite set `S` decomposed along `(X, Y)`. -/
theorem sum_twoKUpper_eq {X Y : Set V} (hdisj : Disjoint X Y)
    (hcov : X ∪ Y = Set.univ) (k : ℕ) (S : Finset V) :
    ∑ v ∈ S, twoKUpper X k v =
      2 * (((S : Set V) ∩ X).ncard : ℤ) + (k : ℤ) * (((S : Set V) ∩ Y).ncard : ℤ) := by
  classical
  let SX := S.filter (· ∈ X)
  let SY := S.filter (· ∈ Y)
  have hpart : S = SX ∪ SY := by
    ext v
    simp only [SX, SY, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have : v ∈ X ∨ v ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ v
      rcases this with hX | hY
      · exact Or.inl ⟨hv, hX⟩
      · exact Or.inr ⟨hv, hY⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hd : Disjoint SX SY := Finset.disjoint_left.mpr fun v h1 h2 ↦
    Set.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  conv_lhs => rw [hpart, Finset.sum_union hd]
  have hSX : ∑ v ∈ SX, twoKUpper X k v = 2 * (SX.card : ℤ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ twoKUpper_of_mem k (Finset.mem_filter.mp hv).2,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hSY : ∑ v ∈ SY, twoKUpper X k v = (k : ℤ) * (SY.card : ℤ) := by
    rw [Finset.sum_congr rfl fun v hv ↦
        twoKUpper_of_notMem k (Set.disjoint_right.mp hdisj (Finset.mem_filter.mp hv).2),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hSXc : SX.card = ((S : Set V) ∩ X).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [SX]
  have hSYc : SY.card = ((S : Set V) ∩ Y).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [SY]
  rw [hSX, hSY, hSXc, hSYc]

/-- Lemma 2.2 (`\label{lem:delta-A-B-even}` of `arXiv:2304.14172v3`): for a finite bipartite
graph with vertex partition `(X, Y)` and even `k * Y.ncard`, the partial parity deficit for
`(twoKLower X k, twoKUpper X k)` is even for all disjoint `A, B : Finset V`. -/
theorem partialParityDelta_twoK_even [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hdisj : Disjoint A B) :
    Even (G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let H := ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.ind fun x ↦ ⟨x, rfl⟩
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [SimpleGraph.partialParityDelta_eq]
  set U := (Set.toFinite (Set.univ : Set V)).toFinset
  set R := U \ (A ∪ B)
  have hR_eq : Finset.univ.biUnion
      (compVerts (G := G) (A := (A : Set V)) (B := (B : Set V))) = R :=
    biUnion_compVerts_eq_sdiff G A B
  have hcomp_pair : ∀ C₁ ∈ (Finset.univ : Finset H.ConnectedComponent),
      ∀ C₂ ∈ (Finset.univ : Finset H.ConnectedComponent),
      C₁ ≠ C₂ → Disjoint (compVerts C₁) (compVerts C₂) :=
    fun _ _ _ _ hne ↦ disjoint_compVerts hne
  have hdegB : ∑ v ∈ B, ((G.neighborFinset v \ A).card : ℤ) =
      (G.crossEdgeCount B B : ℤ) + (G.crossEdgeCount B R : ℤ) := by
    have h1 : ∑ v ∈ B, (G.neighborFinset v \ A).card = G.crossEdgeCount B (U \ A) := by
      rw [SimpleGraph.crossEdgeCount_eq_sum_neighborFinset]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1; ext w; simp [U, Finset.mem_sdiff, Finset.mem_inter]
    have hUA : U \ A = B ∪ R := by
      ext v
      simp only [U, R, Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_univ, true_and,
        Finset.mem_union, not_or]
      constructor
      · intro hv; by_cases hvB : v ∈ B <;> [exact Or.inl hvB; exact Or.inr ⟨hv, hvB⟩]
      · rintro (hvB | ⟨hvA, _⟩)
        · exact Finset.disjoint_right.mp hdisj hvB
        · exact hvA
    have hBR : Disjoint B R := Finset.disjoint_left.mpr fun v hvB hvR ↦
      (Finset.mem_sdiff.mp hvR).2 (Finset.mem_union_right _ hvB)
    rw [← Nat.cast_sum, h1, hUA, SimpleGraph.crossEdgeCount_union_right G hBR, Nat.cast_add]
  have hodd_card : (G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V) : ℤ) =
      ∑ C : H.ConnectedComponent,
        if G.partialParityCompWeight (twoKUpper X k) (A : Set V) (B : Set V) C ≡ 1 [ZMOD 2]
        then (1 : ℤ) else 0 := by
    rw [SimpleGraph.partialParityOddComponentsCard_def, Set.ncard_eq_toFinset_card',
      Finset.sum_boole]
    congr 1; congr 1
    ext C
    simp only [Set.mem_toFinset, SimpleGraph.mem_partialParityOddComponents_iff,
      isPartialParityOddComponent_twoK_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hodd_mod : (G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V) : ℤ) ≡
      ∑ v ∈ R, twoKUpper X k v + (G.crossEdgeCount B R : ℤ) [ZMOD 2] := by
    rw [hodd_card]
    have hsum_mod : (∑ C : H.ConnectedComponent,
        if G.partialParityCompWeight (twoKUpper X k) (A : Set V) (B : Set V) C ≡ 1 [ZMOD 2]
        then (1 : ℤ) else 0) ≡
        ∑ C : H.ConnectedComponent,
          G.partialParityCompWeight (twoKUpper X k) (A : Set V) (B : Set V) C [ZMOD 2] := by
      have hsub : ∀ s : Finset H.ConnectedComponent,
          (∑ C ∈ s,
            if G.partialParityCompWeight (twoKUpper X k) (A : Set V) (B : Set V) C ≡ 1 [ZMOD 2]
            then (1 : ℤ) else 0) ≡
          ∑ C ∈ s,
            G.partialParityCompWeight (twoKUpper X k) (A : Set V) (B : Set V) C [ZMOD 2] := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert c s hc ih =>
          rw [Finset.sum_insert hc, Finset.sum_insert hc]
          exact (odd_indicator_modEq _).add ih
      exact hsub Finset.univ
    have hsum_eq : ∑ C : H.ConnectedComponent,
          G.partialParityCompWeight (twoKUpper X k) (A : Set V) (B : Set V) C =
        ∑ v ∈ R, twoKUpper X k v + (G.crossEdgeCount B R : ℤ) := by
      simp_rw [partialParityCompWeight_eq_compVerts]
      rw [Finset.sum_add_distrib, ← hR_eq, Finset.sum_biUnion hcomp_pair, ← Nat.cast_sum,
        crossEdgeCount_biUnion_right G B Finset.univ _ hcomp_pair]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun C _ ↦ SimpleGraph.crossEdgeCount_comm G (compVerts C) B
    rwa [hsum_eq] at hsum_mod
  have hU_part : ∑ v ∈ U, twoKUpper X k v =
      ∑ v ∈ A, twoKUpper X k v + ∑ v ∈ B, twoKUpper X k v + ∑ v ∈ R, twoKUpper X k v := by
    have hUeq : U = (A ∪ B) ∪ R := by
      ext v; simp only [U, R, Finset.mem_union, Finset.mem_sdiff, Set.Finite.mem_toFinset,
        Set.mem_univ, true_and, true_iff]; tauto
    have hdisj_AB_R : Disjoint (A ∪ B) R := Finset.disjoint_sdiff
    conv_lhs => rw [hUeq, Finset.sum_union hdisj_AB_R, Finset.sum_union hdisj]
  have hU_even : Even (∑ v ∈ U, twoKUpper X k v) := by
    rw [sum_twoKUpper_eq hXY.disjoint hcov k U]
    have hUX : ((U : Set V) ∩ X).ncard = X.ncard := by
      congr 1; ext v; simp [U]
    have hUY : ((U : Set V) ∩ Y).ncard = Y.ncard := by
      congr 1; ext v; simp [U]
    rw [hUX, hUY]
    obtain ⟨m, hm⟩ := heven
    refine ⟨(X.ncard : ℤ) + (m : ℤ), ?_⟩
    have hmZ : (k : ℤ) * (Y.ncard : ℤ) = (m : ℤ) + (m : ℤ) := by exact_mod_cast hm
    omega
  have hfg_even : Even (∑ v ∈ B, (twoKUpper X k v - twoKLower X k v)) := by
    have hterm : ∀ v : V, Even (twoKUpper X k v - twoKLower X k v) := fun v ↦ by
      by_cases hv : v ∈ X
      · rw [twoKUpper_of_mem k hv, twoKLower_of_mem k hv]; exact ⟨1, by omega⟩
      · rw [twoKUpper_of_notMem k hv, twoKLower_of_notMem k hv]; exact ⟨0, by omega⟩
    have hall : ∀ S : Finset V, Even (∑ v ∈ S, (twoKUpper X k v - twoKLower X k v)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx]
        exact (hterm x).add ih
    exact hall B
  obtain ⟨eBB, heBB⟩ := even_crossEdgeCount_self G B
  obtain ⟨eU, heU⟩ := hU_even
  obtain ⟨eFG, heFG⟩ := hfg_even
  rw [hdegB]
  have hmod_zero : ∑ v ∈ A, twoKUpper X k v - ∑ v ∈ B, twoKLower X k v +
      ((G.crossEdgeCount B B : ℤ) + (G.crossEdgeCount B R : ℤ)) -
      (G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
        (A : Set V) (B : Set V) : ℤ) ≡ 0 [ZMOD 2] := by
    have hsub := Int.ModEq.sub_left
      (∑ v ∈ A, twoKUpper X k v - ∑ v ∈ B, twoKLower X k v +
        ((G.crossEdgeCount B B : ℤ) + (G.crossEdgeCount B R : ℤ))) hodd_mod
    refine hsub.trans ?_
    have hdiff : ∑ v ∈ B, twoKUpper X k v - ∑ v ∈ B, twoKLower X k v = eFG + eFG := by
      rw [← Finset.sum_sub_distrib, heFG]
    have hBBZ : (G.crossEdgeCount B B : ℤ) = (eBB : ℤ) + (eBB : ℤ) := by exact_mod_cast heBB
    have hcomb : ∑ v ∈ A, twoKUpper X k v - ∑ v ∈ B, twoKLower X k v +
        ((G.crossEdgeCount B B : ℤ) + (G.crossEdgeCount B R : ℤ)) -
        (∑ v ∈ R, twoKUpper X k v + (G.crossEdgeCount B R : ℤ)) =
        2 * (∑ v ∈ A, twoKUpper X k v + (eBB : ℤ) + eFG - eU) := by
      omega
    rw [hcomb]
    exact Int.modEq_zero_iff_dvd.mpr ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hmod_zero
  exact ⟨q, by omega⟩

/-- Congruence modulo `2` version of `partialParityDelta_twoK_even`. -/
theorem partialParityDelta_twoK_modEq_zero [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hdisj : Disjoint A B) :
    G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B ≡ 0 [ZMOD 2] := by
  obtain ⟨q, hq⟩ := partialParityDelta_twoK_even hXY hcov heven hdisj
  exact Int.modEq_zero_iff_dvd.mpr ⟨q, by omega⟩

/-- Component-preservation helper: if a connected component `C` of `G - S₁` avoids `S₂` and has
no edge to `S₁ \ S₂`, then `C` survives as a connected component `C'` of `G - S₂` with the exact
same vertex set. -/
private lemma exists_component_same_verts_of_no_adj_sdiff {G : SimpleGraph V}
    {S₁ S₂ : Set V} (C : ((⊤ : G.Subgraph).deleteVerts S₁).coe.ConnectedComponent)
    (havoid : ∀ v ∈ C.supp, v.1 ∉ S₂)
    (hnoadj : ∀ v ∈ C.supp, ∀ w ∈ S₁ \ S₂, ¬ G.Adj v.1 w) :
    ∃ C' : ((⊤ : G.Subgraph).deleteVerts S₂).coe.ConnectedComponent,
      Subtype.val '' C'.supp = Subtype.val '' C.supp := by
  let H₁ := ((⊤ : G.Subgraph).deleteVerts S₁).coe
  let H₂ := ((⊤ : G.Subgraph).deleteVerts S₂).coe
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
  let u₀' : ((⊤ : G.Subgraph).deleteVerts S₂).verts := ⟨u₀.1, ⟨Set.mem_univ _, havoid u₀ hu₀⟩⟩
  refine ⟨H₂.connectedComponentMk u₀', ?_⟩
  ext x
  simp only [Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨x', hx₂, hmem, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hmem
    obtain ⟨p⟩ := hmem.symm
    have hwalk : ∀ {a b : ((⊤ : G.Subgraph).deleteVerts S₂).verts} (w : H₂.Walk a b),
        (∃ ha₁ : a.1 ∈ ((⊤ : G.Subgraph).deleteVerts S₁).verts, ⟨a.1, ha₁⟩ ∈ C.supp) →
        (∃ hb₁ : b.1 ∈ ((⊤ : G.Subgraph).deleteVerts S₁).verts, ⟨b.1, hb₁⟩ ∈ C.supp) := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons a m b hadj _ ih =>
        rintro ⟨ha₁, haC⟩
        apply ih
        have hadjG : G.Adj a.1 m.1 := deleteVerts_top_coe_adj.mp hadj
        have hm₁_not : m.1 ∉ S₁ := fun hmS₁ ↦
          hnoadj ⟨a.1, ha₁⟩ haC m.1 ⟨hmS₁, m.2.2⟩ hadjG
        have hm₁ : m.1 ∈ ((⊤ : G.Subgraph).deleteVerts S₁).verts := ⟨Set.mem_univ _, hm₁_not⟩
        refine ⟨hm₁, ?_⟩
        rw [ConnectedComponent.mem_supp_iff] at haC ⊢
        have hadj1 : H₁.Adj ⟨a.1, ha₁⟩ ⟨m.1, hm₁⟩ := deleteVerts_top_coe_adj.mpr hadjG
        exact (ConnectedComponent.sound hadj1.reachable).symm.trans haC
    obtain ⟨hx₁, hxC⟩ := hwalk p ⟨u₀.2, hu₀⟩
    exact ⟨x', hx₁, hxC, rfl⟩
  · rintro ⟨x', hx₁, hxC, rfl⟩
    have hx₂ : x' ∈ ((⊤ : G.Subgraph).deleteVerts S₂).verts :=
      ⟨Set.mem_univ _, havoid ⟨x', hx₁⟩ hxC⟩
    refine ⟨x', hx₂, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    have hreach₁ : H₁.Reachable u₀ ⟨x', hx₁⟩ := by
      rw [ConnectedComponent.mem_supp_iff] at hu₀ hxC
      exact ConnectedComponent.eq.mp (hu₀.trans hxC.symm)
    obtain ⟨p⟩ := hreach₁
    have hlift : ∀ {a b : ((⊤ : G.Subgraph).deleteVerts S₁).verts} (w : H₁.Walk a b),
        (a ∈ C.supp) →
        ∀ (ha₂ : a.1 ∈ ((⊤ : G.Subgraph).deleteVerts S₂).verts)
          (hb₂ : b.1 ∈ ((⊤ : G.Subgraph).deleteVerts S₂).verts),
        H₂.Reachable ⟨a.1, ha₂⟩ ⟨b.1, hb₂⟩ := by
      intro a b w
      induction w with
      | nil => intro _ _ _; exact Reachable.refl _
      | @cons a m b hadj _ ih =>
        intro haC ha₂ hb₂
        have hadjG : G.Adj a.1 m.1 := deleteVerts_top_coe_adj.mp hadj
        have hmC : m ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff] at haC ⊢
          exact (ConnectedComponent.sound hadj.reachable).symm.trans haC
        have hm₂ : m.1 ∈ ((⊤ : G.Subgraph).deleteVerts S₂).verts :=
          ⟨Set.mem_univ _, havoid m hmC⟩
        have hadj2 : H₂.Adj ⟨a.1, ha₂⟩ ⟨m.1, hm₂⟩ := deleteVerts_top_coe_adj.mpr hadjG
        exact hadj2.reachable.trans (ih hmC hm₂ hb₂)
    exact (hlift p hu₀ u₀'.2 hx₂).symm

/-- Preserved odd components inject into odd components after modifying `(A, B)`. -/
private lemma card_preserved_odd_le [Finite V] {G : SimpleGraph V} {X : Set V} {k : ℕ}
    {A₁ B₁ A₂ B₂ : Finset V}
    (P : Set ((⊤ : G.Subgraph).deleteVerts ((A₁ : Set V) ∪ (B₁ : Set V))).coe.ConnectedComponent)
    (hP_odd : P ⊆ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
      (A₁ : Set V) (B₁ : Set V))
    (havoid : ∀ C ∈ P, ∀ v ∈ C.supp, v.1 ∉ (A₂ : Set V) ∪ (B₂ : Set V))
    (hnoadj : ∀ C ∈ P, ∀ v ∈ C.supp,
      ∀ w ∈ ((A₁ : Set V) ∪ (B₁ : Set V)) \ ((A₂ : Set V) ∪ (B₂ : Set V)), ¬ G.Adj v.1 w)
    (hB_same : ∀ C ∈ P, G.crossEdgeCount (compVerts C) B₂ = G.crossEdgeCount (compVerts C) B₁) :
    P.ncard ≤ G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
      (A₂ : Set V) (B₂ : Set V) := by
  classical
  have hex : ∀ C ∈ P,
      ∃ C' : ((⊤ : G.Subgraph).deleteVerts ((A₂ : Set V) ∪ (B₂ : Set V))).coe.ConnectedComponent,
        Subtype.val '' C'.supp = Subtype.val '' C.supp :=
    fun C hC ↦ exists_component_same_verts_of_no_adj_sdiff C (havoid C hC) (hnoadj C hC)
  let φ : ↥P →
      ((⊤ : G.Subgraph).deleteVerts ((A₂ : Set V) ∪ (B₂ : Set V))).coe.ConnectedComponent :=
    fun C ↦ Classical.choose (hex C.1 C.2)
  have hφ_verts : ∀ C : ↥P, Subtype.val '' (φ C).supp = Subtype.val '' C.1.supp :=
    fun C ↦ Classical.choose_spec (hex C.1 C.2)
  have hφ_compVerts : ∀ C : ↥P, compVerts (φ C) = compVerts C.1 := fun C ↦ by
    apply Finset.coe_injective
    rw [coe_compVerts, coe_compVerts, hφ_verts C]
  have hφ_odd : ∀ C : ↥P,
      φ C ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
        (A₂ : Set V) (B₂ : Set V) := by
    intro C
    rw [SimpleGraph.mem_partialParityOddComponents_iff, isPartialParityOddComponent_twoK_iff,
      partialParityCompWeight_eq_compVerts, hφ_compVerts C, hB_same C.1 C.2,
      ← partialParityCompWeight_eq_compVerts]
    exact (isPartialParityOddComponent_twoK_iff G X k _ _ C.1).mp (hP_odd C.2)
  have hφ_inj : Function.Injective φ := by
    intro C₁ C₂ hEq
    apply Subtype.ext
    have hverts : Subtype.val '' C₁.1.supp = Subtype.val '' C₂.1.supp :=
      (hφ_verts C₁).symm.trans ((congrArg (fun D ↦ Subtype.val '' D.supp) hEq).trans (hφ_verts C₂))
    obtain ⟨u, hu⟩ := C₁.1.nonempty_supp
    have hu₂ : u.1 ∈ Subtype.val '' C₂.1.supp := hverts ▸ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hwu⟩ := hu₂
    exact ConnectedComponent.eq_of_common_vertex hu (Subtype.ext hwu.symm ▸ hw)
  rw [SimpleGraph.partialParityOddComponentsCard_def, ← Nat.card_coe_set_eq,
    ← Set.ncard_univ (α := ↥P), ← Set.ncard_image_of_injective _ hφ_inj]
  exact Set.ncard_le_ncard (by rintro _ ⟨C, _, rfl⟩; exact hφ_odd C) (Set.toFinite _)

/-- Theorem 2.3(i) (`\label{lem2.2}` of `arXiv:2304.14172v3`): `B ⊆ Y`. -/
theorem IsBiasedBarrier.subset_Y [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hcov : X ∪ Y = Set.univ) {k : ℕ} {A B : Finset V} (hB : IsBiasedBarrier G X k A B) :
    (B : Set V) ⊆ Y := by
  classical
  intro v hvB
  by_contra hvY
  have hvX : v ∈ X := by
    have : v ∈ X ∨ v ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ v
    exact this.resolve_right hvY
  let B' := B.erase v
  have hdisj' : Disjoint A B' := hB.1.1.mono_right (Finset.erase_subset v B)
  have hB'_card : B'.card < B.card := Finset.card_erase_lt_of_mem hvB
  let O := G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k) (A : Set V) (B : Set V)
  let Bad := {C ∈ O | ∃ u ∈ C.supp, G.Adj u.1 v}
  let Good := O \ Bad
  have hGood_le : Good.ncard ≤
      G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
        (A : Set V) (B' : Set V) := by
    refine card_preserved_odd_le Good Set.sdiff_subset ?_ ?_ ?_
    · intro C _ u _ huAB'
      have huAB : u.1 ∉ (A : Set V) ∪ (B : Set V) := u.2.2
      exact huAB (by
        rcases huAB' with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.erase_subset _ _ h))
    · intro C hC u hu w hw hadj
      have hwv : w = v := by
        rcases hw.1 with hwA | hwB
        · exact absurd (Or.inl hwA) hw.2
        · by_contra hne
          exact hw.2 (Or.inr (Finset.mem_erase.mpr ⟨hne, hwB⟩))
      exact hC.2 ⟨hC.1, u, hu, hwv ▸ hadj⟩
    · intro C hC
      have hv_not : ∀ u ∈ compVerts C, ¬ G.Adj u v := fun u hu hadj ↦ by
        obtain ⟨huV, huC⟩ := mem_compVerts_iff.mp hu
        exact hC.2 ⟨hC.1, ⟨u, huV⟩, huC, hadj⟩
      have hB_eq : B = insert v B' := (Finset.insert_erase hvB).symm
      have hv_notB' : v ∉ B' := Finset.notMem_erase v B
      have hdisj_v : Disjoint ({v} : Finset V) B' := Finset.disjoint_singleton_left.mpr hv_notB'
      have hB_union : B = {v} ∪ B' := by rw [← Finset.insert_eq, ← hB_eq]
      have hce_eq : G.crossEdgeCount (compVerts C) B =
          G.crossEdgeCount (compVerts C) ({v} ∪ B') :=
        congrArg (G.crossEdgeCount (compVerts C)) hB_union
      rw [hce_eq, SimpleGraph.crossEdgeCount_union_right G hdisj_v]
      have hzero : G.crossEdgeCount (compVerts C) {v} = 0 := by
        rw [SimpleGraph.crossEdgeCount_def]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        simp [hv_not u hu]
      omega
  have hBad_le : Bad.ncard ≤ (G.neighborSet v \ ((A : Set V) ∪ (B : Set V))).ncard := by
    let f : ↥Bad → V := fun C ↦ (Classical.choose C.2.2).1
    have hf_mem : ∀ C : ↥Bad, f C ∈ G.neighborSet v \ ((A : Set V) ∪ (B : Set V)) := fun C ↦ by
      have hspec := Classical.choose_spec C.2.2
      exact ⟨(G.mem_neighborSet v _).mpr hspec.2.symm, (Classical.choose C.2.2).2.2⟩
    have hf_inj : Function.Injective f := fun C₁ C₂ hEq ↦ by
      apply Subtype.ext
      have h1 := (Classical.choose_spec C₁.2.2).1
      have h2 := (Classical.choose_spec C₂.2.2).1
      exact ConnectedComponent.eq_of_common_vertex h1 (Subtype.ext hEq.symm ▸ h2)
    rw [← Nat.card_coe_set_eq, ← Set.ncard_univ (α := ↥Bad),
      ← Set.ncard_image_of_injective _ hf_inj]
    exact Set.ncard_le_ncard (by rintro _ ⟨C, _, rfl⟩; exact hf_mem C) (Set.toFinite _)
  have hO_add : Good.ncard + Bad.ncard =
      G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
        (A : Set V) (B : Set V) := by
    rw [SimpleGraph.partialParityOddComponentsCard_def]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h ↦ h.1) (Set.toFinite O)
  have hdeg_le : (G.neighborSet v \ ((A : Set V) ∪ (B : Set V))).ncard ≤
      (G.neighborSet v \ (A : Set V)).ncard :=
    Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right Set.subset_union_left) (Set.toFinite _)
  have hsum_g : ∑ y ∈ B', twoKLower X k y = ∑ y ∈ B, twoKLower X k y := by
    have h := Finset.add_sum_erase B (twoKLower X k) hvB
    rw [twoKLower_of_mem k hvX, zero_add] at h
    exact h
  have hsum_d : ∑ y ∈ B', ((G.neighborSet y \ (A : Set V)).ncard : ℤ) =
      ∑ y ∈ B, ((G.neighborSet y \ (A : Set V)).ncard : ℤ) -
        ((G.neighborSet v \ (A : Set V)).ncard : ℤ) := by
    have h : ((G.neighborSet v \ (A : Set V)).ncard : ℤ) +
        ∑ y ∈ B', ((G.neighborSet y \ (A : Set V)).ncard : ℤ) =
        ∑ y ∈ B, ((G.neighborSet y \ (A : Set V)).ncard : ℤ) :=
      Finset.add_sum_erase B (fun y ↦ ((G.neighborSet y \ (A : Set V)).ncard : ℤ)) hvB
    omega
  have hδ_le : G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B' ≤
      G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B := by
    rw [SimpleGraph.partialParityDelta_def, SimpleGraph.partialParityDelta_def, hsum_g, hsum_d]
    omega
  have hbar' : IsBarrier G X k A B' := ⟨hdisj', lt_of_le_of_lt hδ_le hB.1.2⟩
  have hδ_ge := hB.2.1 A B' hbar'
  have hδ_eq : G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B' =
      G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B := le_antisymm hδ_le hδ_ge
  have hB_le := hB.2.2.1 A B' hbar' hδ_eq
  omega

/-- Auxiliary bound comparing `δ(A ∪ {v}, B)` with `δ(A, B)` when `v` lies in a component `D` of
`G - (A ∪ B)`. -/
private lemma delta_insert_le [Finite V] [DecidableEq V] {G : SimpleGraph V} {X : Set V} (k : ℕ)
    {A B : Finset V}
    (D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent)
    {v : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts}
    (hvD : v ∈ D.supp) (hvX : v.1 ∈ X)
    [Decidable (G.IsPartialParityOddComponent X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V) D)] :
    G.partialParityDelta X (twoKLower X k) (twoKUpper X k) (insert v.1 A) B ≤
      G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B + 2 -
        (G.crossEdgeCount {v.1} B : ℤ) +
        (if G.IsPartialParityOddComponent X (twoKLower X k) (twoKUpper X k)
            (A : Set V) (B : Set V) D then 1 else 0) := by
  classical
  have hvA : v.1 ∉ A := fun h ↦ v.2.2 (Or.inl h)
  have hvB : v.1 ∉ B := fun h ↦ v.2.2 (Or.inr h)
  let A' := insert v.1 A
  let O := G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k) (A : Set V) (B : Set V)
  let P := O \ {D}
  have hP_le : P.ncard ≤
      G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
        (A' : Set V) (B : Set V) := by
    refine card_preserved_odd_le P Set.sdiff_subset ?_ ?_ (fun _ _ ↦ rfl)
    · intro C hC u hu huAB'
      have huAB : u.1 ∉ (A : Set V) ∪ (B : Set V) := u.2.2
      rcases huAB' with huA' | huB
      · rcases Finset.mem_insert.mp huA' with heq | huA
        · exact hC.2 (ConnectedComponent.eq_of_common_vertex hu (Subtype.ext heq.symm ▸ hvD))
        · exact huAB (Or.inl huA)
      · exact huAB (Or.inr huB)
    · intro C _ u _ w hw _
      have hwsub : (A : Set V) ∪ (B : Set V) ⊆ (A' : Set V) ∪ (B : Set V) :=
        Set.union_subset_union_left _ (by intro x hx; exact Finset.mem_insert_of_mem hx)
      exact hw.2 (hwsub hw.1)
  have hO_le : (G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
        (A : Set V) (B : Set V) : ℤ) ≤
      (G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
        (A' : Set V) (B : Set V) : ℤ) +
        (if G.IsPartialParityOddComponent X (twoKLower X k) (twoKUpper X k)
            (A : Set V) (B : Set V) D then 1 else 0) := by
    rw [SimpleGraph.partialParityOddComponentsCard_def]
    change (O.ncard : ℤ) ≤ _
    by_cases hD : D ∈ O
    · have hadd : P.ncard + ({D} : Set _).ncard = O.ncard :=
        Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hD) (Set.toFinite O)
      rw [Set.ncard_singleton] at hadd
      have hD' : G.IsPartialParityOddComponent X (twoKLower X k) (twoKUpper X k)
          (A : Set V) (B : Set V) D := hD
      simp only [hD', ↓reduceIte]
      omega
    · have hPeq : P = O := Set.sdiff_singleton_eq_self hD
      rw [hPeq] at hP_le
      have hD' : ¬ G.IsPartialParityOddComponent X (twoKLower X k) (twoKUpper X k)
          (A : Set V) (B : Set V) D := hD
      simp only [hD', ↓reduceIte]
      omega
  have hsum_f : ∑ x ∈ A', twoKUpper X k x = ∑ x ∈ A, twoKUpper X k x + 2 := by
    rw [Finset.sum_insert hvA, twoKUpper_of_mem k hvX, add_comm]
  have hsum_d : ∑ y ∈ B, ((G.neighborSet y \ (A' : Set V)).ncard : ℤ) =
      ∑ y ∈ B, ((G.neighborSet y \ (A : Set V)).ncard : ℤ) -
        (G.crossEdgeCount {v.1} B : ℤ) := by
    have hce : (G.crossEdgeCount {v.1} B : ℤ) =
        ∑ y ∈ B, if G.Adj v.1 y then (1 : ℤ) else 0 := by
      rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> rfl
    rw [hce, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hset : G.neighborSet y \ (A' : Set V) = (G.neighborSet y \ (A : Set V)) \ {v.1} := by
      ext w
      simp only [A', Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert, Set.mem_singleton_iff,
        not_or]
      tauto
    rw [hset]
    by_cases hadj : G.Adj v.1 y
    · have hvmem : v.1 ∈ G.neighborSet y \ (A : Set V) :=
        ⟨(G.mem_neighborSet y v.1).mpr hadj.symm, hvA⟩
      have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hvmem)
        (Set.toFinite _)
      rw [Set.ncard_singleton] at hadd
      simp only [hadj, ↓reduceIte]; omega
    · have hvnot : v.1 ∉ G.neighborSet y \ (A : Set V) := fun h ↦
        hadj ((G.mem_neighborSet y v.1).mp h.1).symm
      rw [Set.sdiff_singleton_eq_self hvnot]
      simp only [hadj, ↓reduceIte, sub_zero]
  change G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A' B ≤ _
  rw [SimpleGraph.partialParityDelta_def, SimpleGraph.partialParityDelta_def, hsum_f, hsum_d]
  omega

/-- Theorem 2.3(ii) (`\label{lem2.2}` of `arXiv:2304.14172v3`): every vertex `v` in an odd
component `D` of `G - (A ∪ B)` sends at most one edge to `B`. -/
theorem IsBiasedBarrier.crossEdgeCount_le_one_of_odd [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V))
    {v : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts}
    (hvD : v ∈ D.supp) :
    G.crossEdgeCount {v.1} B ≤ 1 := by
  classical
  have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
  have hvXY : v.1 ∈ X ∨ v.1 ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ _
  rcases hvXY with hvX | hvY
  · by_contra hgt
    have hge2 : 2 ≤ G.crossEdgeCount {v.1} B := by omega
    have hvB : v.1 ∉ B := fun h ↦ v.2.2 (Or.inr h)
    have hvA : v.1 ∉ A := fun h ↦ v.2.2 (Or.inl h)
    have hdisj' : Disjoint (insert v.1 A) B := Finset.disjoint_insert_left.mpr ⟨hvB, hB.1.1⟩
    have hle := delta_insert_le k D hvD hvX
    have hD' : G.IsPartialParityOddComponent X (twoKLower X k) (twoKUpper X k)
        (A : Set V) (B : Set V) D := hD
    simp only [hD', ↓reduceIte] at hle
    obtain ⟨q₁, hq₁⟩ := partialParityDelta_twoK_even hXY hcov heven hB.1.1
    obtain ⟨q₂, hq₂⟩ := partialParityDelta_twoK_even hXY hcov heven hdisj'
    have hδ_le : G.partialParityDelta X (twoKLower X k) (twoKUpper X k) (insert v.1 A) B ≤
        G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B := by omega
    have hbar' : IsBarrier G X k (insert v.1 A) B := ⟨hdisj', lt_of_le_of_lt hδ_le hB.1.2⟩
    have hδ_eq : G.partialParityDelta X (twoKLower X k) (twoKUpper X k) (insert v.1 A) B =
        G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B :=
      le_antisymm hδ_le (hB.2.1 _ _ hbar')
    have hA_le := hB.2.2.2 (insert v.1 A) B hbar' hδ_eq rfl
    rw [Finset.card_insert_of_notMem hvA] at hA_le
    omega
  · have hzero : G.crossEdgeCount {v.1} B = 0 := by
      rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hna : ¬ G.Adj v.1 b := fun hadj ↦
        Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' (hBY hb) hadj) hvY
      simp [hna]
    omega

/-- Neighborhood-cardinality form of Theorem 2.3(ii). -/
theorem IsBiasedBarrier.ncard_neighborSet_inter_B_le_one_of_odd [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V))
    {v : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts}
    (hvD : v ∈ D.supp) :
    (G.neighborSet v.1 ∩ (B : Set V)).ncard ≤ 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  have hle := hB.crossEdgeCount_le_one_of_odd hXY hcov heven hD hvD
  rw [SimpleGraph.crossEdgeCount_eq_sum_neighborFinset, Finset.sum_singleton] at hle
  rwa [← G.coe_neighborFinset v.1, ← Finset.coe_inter, Set.ncard_coe_finset]

/-- Theorem 2.3(iii) (`\label{lem2.2}` of `arXiv:2304.14172v3`): every vertex `v` in an even
component `D` of `G - (A ∪ B)` has no edges to `B`. -/
theorem IsBiasedBarrier.crossEdgeCount_eq_zero_of_even [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∉ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V))
    {v : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts}
    (hvD : v ∈ D.supp) :
    G.crossEdgeCount {v.1} B = 0 := by
  classical
  have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
  have hvXY : v.1 ∈ X ∨ v.1 ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ _
  rcases hvXY with hvX | hvY
  · by_contra hne
    have hge1 : 1 ≤ G.crossEdgeCount {v.1} B := by omega
    have hvB : v.1 ∉ B := fun h ↦ v.2.2 (Or.inr h)
    have hvA : v.1 ∉ A := fun h ↦ v.2.2 (Or.inl h)
    have hdisj' : Disjoint (insert v.1 A) B := Finset.disjoint_insert_left.mpr ⟨hvB, hB.1.1⟩
    have hle := delta_insert_le k D hvD hvX
    have hD' : ¬ G.IsPartialParityOddComponent X (twoKLower X k) (twoKUpper X k)
        (A : Set V) (B : Set V) D := hD
    simp only [hD', ↓reduceIte] at hle
    obtain ⟨q₁, hq₁⟩ := partialParityDelta_twoK_even hXY hcov heven hB.1.1
    obtain ⟨q₂, hq₂⟩ := partialParityDelta_twoK_even hXY hcov heven hdisj'
    have hδ_le : G.partialParityDelta X (twoKLower X k) (twoKUpper X k) (insert v.1 A) B ≤
        G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B := by omega
    have hbar' : IsBarrier G X k (insert v.1 A) B := ⟨hdisj', lt_of_le_of_lt hδ_le hB.1.2⟩
    have hδ_eq : G.partialParityDelta X (twoKLower X k) (twoKUpper X k) (insert v.1 A) B =
        G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B :=
      le_antisymm hδ_le (hB.2.1 _ _ hbar')
    have hA_le := hB.2.2.2 (insert v.1 A) B hbar' hδ_eq rfl
    rw [Finset.card_insert_of_notMem hvA] at hA_le
    omega
  · rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hna : ¬ G.Adj v.1 b := fun hadj ↦
      Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' (hBY hb) hadj) hvY
    simp [hna]

/-- Disjoint-neighborhood form of Theorem 2.3(iii). -/
theorem IsBiasedBarrier.disjoint_neighborSet_B_of_even [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∉ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V))
    {v : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts}
    (hvD : v ∈ D.supp) :
    Disjoint (G.neighborSet v.1) (B : Set V) := by
  classical
  have hzero := hB.crossEdgeCount_eq_zero_of_even hXY hcov heven hD hvD
  rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton] at hzero
  rw [Set.disjoint_left]
  intro b hbv hbB
  have h1 := Finset.sum_eq_zero_iff.mp hzero b hbB
  have hadj : G.Adj v.1 b := (G.mem_neighborSet v.1 b).mp hbv
  simp only [hadj, ↓reduceIte] at h1
  exact one_ne_zero h1

/-- Theorem 2.3(iv) (`\label{lem2.2}` of `arXiv:2304.14172v3`): for every `Z ⊆ A ∩ X` with no
neighbors in `B`, `2 * Z.card ≤ barrierH G X k A B Z` (i.e., `q(Z) ≥ 2|Z|`). -/
theorem IsBiasedBarrier.two_mul_le_barrierH [Finite V] {G : SimpleGraph V} {X : Set V} {k : ℕ}
    {A B Z : Finset V} (hB : IsBiasedBarrier G X k A B)
    (hZ : (Z : Set V) ⊆ (A : Set V) ∩ X)
    (hZB : ∀ z ∈ Z, Disjoint (G.neighborSet z) (B : Set V)) :
    2 * Z.card ≤ barrierH G X k A B Z := by
  classical
  by_contra hlt
  have hZA : Z ⊆ A := fun z hz ↦ (hZ hz).1
  let A' := A \ Z
  have hdisj' : Disjoint A' B := hB.1.1.mono_left Finset.sdiff_subset
  let O := G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k) (A : Set V) (B : Set V)
  let Hit := {D ∈ O | ∃ z ∈ Z, ∃ v ∈ D.supp, G.Adj z v.1}
  let Good := O \ Hit
  have hGood_le : Good.ncard ≤
      G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
        (A' : Set V) (B : Set V) := by
    refine card_preserved_odd_le Good Set.sdiff_subset ?_ ?_ (fun _ _ ↦ rfl)
    · intro C _ u _ huAB'
      have huAB : u.1 ∉ (A : Set V) ∪ (B : Set V) := u.2.2
      exact huAB (by
        rcases huAB' with h | h
        · exact Or.inl (Finset.sdiff_subset h)
        · exact Or.inr h)
    · intro C hC u hu w hw hadj
      have hwZ : w ∈ Z := by
        rcases hw.1 with hwA | hwB
        · by_contra hwZ
          exact hw.2 (Or.inl (Finset.mem_sdiff.mpr ⟨hwA, hwZ⟩))
        · exact absurd (Or.inr hwB) hw.2
      exact hC.2 ⟨hC.1, w, hwZ, u, hu, hadj.symm⟩
  have hO_add : Good.ncard + Hit.ncard =
      G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
        (A : Set V) (B : Set V) := by
    rw [SimpleGraph.partialParityOddComponentsCard_def]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h ↦ h.1) (Set.toFinite O)
  have hHit_le : Hit.ncard ≤ barrierH G X k A B Z := by
    rw [barrierH_def]
    exact Nat.le_add_left _ _
  have hsum_f : ∑ x ∈ A', twoKUpper X k x = ∑ x ∈ A, twoKUpper X k x - 2 * (Z.card : ℤ) := by
    have hadd : ∑ x ∈ A', twoKUpper X k x + ∑ z ∈ Z, twoKUpper X k z =
        ∑ x ∈ A, twoKUpper X k x := Finset.sum_sdiff (f := twoKUpper X k) hZA
    have hZsum : ∑ z ∈ Z, twoKUpper X k z = 2 * (Z.card : ℤ) := by
      rw [Finset.sum_congr rfl fun z hz ↦ twoKUpper_of_mem k (hZ hz).2,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    omega
  have hsum_d : ∑ y ∈ B, ((G.neighborSet y \ (A' : Set V)).ncard : ℤ) =
      ∑ y ∈ B, ((G.neighborSet y \ (A : Set V)).ncard : ℤ) := by
    refine Finset.sum_congr rfl fun y hyB ↦ ?_
    congr 2
    ext w
    simp only [A', Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff, not_and, not_not]
    refine ⟨fun ⟨hwN, hw⟩ ↦ ⟨hwN, fun hwA ↦ ?_⟩, fun ⟨hwN, hwA⟩ ↦ ⟨hwN, fun h ↦ absurd h hwA⟩⟩
    exact Set.disjoint_left.mp (hZB w (hw hwA)) ((G.mem_neighborSet w y).mpr
      ((G.mem_neighborSet y w).mp hwN).symm) hyB
  have hδ_lt : G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A' B <
      G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B := by
    rw [SimpleGraph.partialParityDelta_def, SimpleGraph.partialParityDelta_def, hsum_f, hsum_d]
    omega
  have hbar' : IsBarrier G X k A' B := ⟨hdisj', lt_trans hδ_lt hB.1.2⟩
  have hδ_ge := hB.2.1 A' B hbar'
  omega

/-- Bundled structural properties of a biased barrier `(A, B)` (Theorem 2.3(i)–(iv),
`\label{lem2.2}` of `arXiv:2304.14172v3`) on a finite bipartite graph with partition `(X, Y)` and
even `k * Y.ncard`. -/
theorem biasedBarrier_properties [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B) :
    (B : Set V) ⊆ Y ∧
      (∀ D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
          (A : Set V) (B : Set V),
        ∀ v ∈ D.supp, G.crossEdgeCount {v.1} B ≤ 1) ∧
      (∀ D ∉ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
          (A : Set V) (B : Set V),
        ∀ v ∈ D.supp, G.crossEdgeCount {v.1} B = 0) ∧
      (∀ Z : Finset V, (Z : Set V) ⊆ (A : Set V) ∩ X →
        (∀ z ∈ Z, Disjoint (G.neighborSet z) (B : Set V)) →
        2 * Z.card ≤ barrierH G X k A B Z) :=
  ⟨hB.subset_Y hcov,
   fun _ hD _ hv ↦ hB.crossEdgeCount_le_one_of_odd hXY hcov heven hD hv,
   fun _ hD _ hv ↦ hB.crossEdgeCount_eq_zero_of_even hXY hcov heven hD hv,
   fun _ hZ hZB ↦ hB.two_mul_le_barrierH hZ hZB⟩

end ParityAndBiasedBarrier


end Papers.arxiv_2304_14172
