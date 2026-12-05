module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia
   Zhang, "A Characterization of $4$-Connected Graphs with no $ K_{3,3}+v $-Minor",
   arXiv:2310.12283, https://arxiv.org/abs/2310.12283. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12283.MinorFreeness

/-!
# Double Wheel Symmetries, Degree Bounds, and Single-Edge Additions

This module formalizes the dihedral and hub symmetries of double wheels $DW_n$, neighborhood and
degree exclusions, reusable minor/split helpers, and single-edge additions to double wheels under
standard Lean axioms (Section 3, `\label{lem3.8}` and `\label{lem3.9}` of Wei–Xu–Yang–Zhang,
`arXiv:2310.12283`):

1. **Double-wheel symmetries and split helpers**: rotational isomorphism `doubleWheelRotIso`,
   hub-swap isomorphism `doubleWheelHubSwapIso`, scoped decidability
   `instDecidableRelFourSplitFinset` for `Finset`-specified $4$-splits, graph monotonicity
   `fourSplit_mono_graph`, surjective-fiber minor construction `isMinor_of_surjective_fibers`,
   and minimal $3$-split extraction `exists_min_three_split`.
2. **Degree exclusions (`ncard_neighborSet_doubleWheel_ne_sub_one`,
   `degree_doubleWheel_ne_sub_one`)**: no vertex of `doubleWheel n` (`6 ≤ n`) has degree `n - 1`.
3. **Single-edge additions (`lem3_8_isMinor_k33PlusV_of_edgeAddition_doubleWheel_five`,
   `lem3_9_isMinor_k33PlusV_of_edgeAddition_doubleWheel`)**: every graph obtained by adding one new
   edge to `doubleWheel n` (`n ≥ 5`) contains `k33PlusV` as a minor.
-/

@[expose] public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

/-- Decidability of adjacency in a vertex $4$-split defined by `Finset` neighbor partitions. -/
scoped instance instDecidableRelFourSplitFinset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (A B : Finset V) :
    DecidableRel (G.fourSplit v (↑A : Set V) (↑B : Set V)).Adj := fun u w ↦ by
  rcases u with x | b₁ <;> rcases w with y | b₂
  · exact decidable_of_iff (G.Adj x.1 y.1) fourSplit_adj_inl_inl.symm
  · cases b₂ <;> [exact decidable_of_iff (x.1 ∈ A) (by simp);
      exact decidable_of_iff (x.1 ∈ B) (by simp)]
  · cases b₁ <;> [exact decidable_of_iff (y.1 ∈ A) (by simp);
      exact decidable_of_iff (y.1 ∈ B) (by simp)]
  · exact decidable_of_iff (b₁ ≠ b₂) fourSplit_adj_inr_inr.symm

end Papers.arxiv_2310_12283

end

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

/-! ### 1. Dihedral/Hub Symmetries, Degree Bounds & Combinatorial Helpers -/

/-- Rotational automorphism of `doubleWheel n` shifting rim vertex `i` to `i - k` while fixing
both hub vertices. -/
def doubleWheelRotIso {n : ℕ} [NeZero n] (k : Fin n) :
    doubleWheel n ≃g doubleWheel n where
  toFun := Sum.map (· - k) id
  invFun := Sum.map (· + k) id
  left_inv u := by rcases u with i | b <;> simp
  right_inv u := by rcases u with i | b <;> simp
  map_rel_iff' {u w} := by
    change (doubleWheel n).Adj (Sum.map (· - k) id u) (Sum.map (· - k) id w) ↔
      (doubleWheel n).Adj u w
    match n, ‹NeZero n›, k with
    | 0, _, k => exact k.elim0
    | 1, _, k => rcases u with i | b₁ <;> rcases w with j | b₂ <;> simp [cycleGraph_one_adj]
    | m + 2, _, k =>
      rcases u with i | b₁ <;> rcases w with j | b₂
      · simp only [Sum.map_inl, doubleWheel_adj_inl_inl, cycleGraph_adj, sub_sub_sub_cancel_right]
      · simp
      · simp
      · simp

/-- Pointwise evaluation formula for `doubleWheelRotIso`. -/
@[simp] theorem doubleWheelRotIso_apply {n : ℕ} [NeZero n] (k : Fin n) (u : Fin n ⊕ Bool) :
    doubleWheelRotIso k u = Sum.map (· - k) id u := by rfl

private def doubleWheelReflIso (n : ℕ) [NeZero n] : doubleWheel n ≃g doubleWheel n where
  toFun := Sum.map Neg.neg id
  invFun := Sum.map Neg.neg id
  left_inv u := by rcases u with i | b <;> simp
  right_inv u := by rcases u with i | b <;> simp
  map_rel_iff' {u w} := by
    change (doubleWheel n).Adj (Sum.map Neg.neg id u) (Sum.map Neg.neg id w) ↔
      (doubleWheel n).Adj u w
    match n, ‹NeZero n› with
    | 0, h => exact absurd rfl h.out
    | 1, _ => rcases u with i | b₁ <;> rcases w with j | b₂ <;> simp [cycleGraph_one_adj]
    | m + 2, _ =>
      rcases u with i | b₁ <;> rcases w with j | b₂
      · simp only [Sum.map_inl, doubleWheel_adj_inl_inl, cycleGraph_adj, neg_sub_neg]
        exact or_comm
      · simp
      · simp
      · simp

private lemma doubleWheelReflIso_apply (n : ℕ) [NeZero n] (u : Fin n ⊕ Bool) :
    doubleWheelReflIso n u = Sum.map Neg.neg id u := rfl

/-- Automorphism of `doubleWheel n` swapping the two hub vertices while fixing the rim. -/
def doubleWheelHubSwapIso (n : ℕ) : doubleWheel n ≃g doubleWheel n where
  toFun := Sum.map id Bool.not
  invFun := Sum.map id Bool.not
  left_inv u := by rcases u with i | (_ | _) <;> rfl
  right_inv u := by rcases u with i | (_ | _) <;> rfl
  map_rel_iff' {u w} := by
    change (doubleWheel n).Adj (Sum.map id Bool.not u) (Sum.map id Bool.not w) ↔
      (doubleWheel n).Adj u w
    rcases u with i | (_ | _) <;> rcases w with j | (_ | _) <;> simp

/-- Pointwise evaluation formula for `doubleWheelHubSwapIso`. -/
@[simp] theorem doubleWheelHubSwapIso_apply (n : ℕ) (u : Fin n ⊕ Bool) :
    doubleWheelHubSwapIso n u = Sum.map id Bool.not u := by rfl

private def isoSupSingletonEdgeLocal {U W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (u v : U) :
    G₁ ⊔ SimpleGraph.fromEdgeSet {s(u, v)} ≃g
      G₂ ⊔ SimpleGraph.fromEdgeSet {s(e u, e v)} where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    simp [sup_adj, fromEdgeSet_adj, e.map_rel_iff, e.injective.eq_iff, e.injective.ne_iff]

/-- Monotonicity of `SimpleGraph.fourSplit` with respect to subgraph ordering on the base graph. -/
theorem fourSplit_mono_graph {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (v : V) (A B : Set V) : G₁.fourSplit v A B ≤ G₂.fourSplit v A B := by
  intro u w hadj
  rcases u with x | b₁ <;> rcases w with y | b₂
  · exact fourSplit_adj_inl_inl.mpr (h (fourSplit_adj_inl_inl.mp hadj))
  · cases b₂
    · exact fourSplit_adj_inl_inr_false.mpr (fourSplit_adj_inl_inr_false.mp hadj)
    · exact fourSplit_adj_inl_inr_true.mpr (fourSplit_adj_inl_inr_true.mp hadj)
  · cases b₁
    · exact fourSplit_adj_inr_false_inl.mpr (fourSplit_adj_inr_false_inl.mp hadj)
    · exact fourSplit_adj_inr_true_inl.mpr (fourSplit_adj_inr_true_inl.mp hadj)
  · exact fourSplit_adj_inr_inr.mpr (fourSplit_adj_inr_inr.mp hadj)

/-- Constructs a minor witness `IsMinor H G` from a surjective map `φ : W → U` with section `sec`
whose fibers induce connected subgraphs of `G` and preserve all edges of `H`. -/
theorem isMinor_of_surjective_fibers {U W : Type*} {H : SimpleGraph U} {G : SimpleGraph W}
    (φ : W → U) (sec : U → W) (hsec : ∀ u, φ (sec u) = u)
    (hconn : ∀ u, (G.induce (φ ⁻¹' {u})).Connected)
    (hadj : ∀ u v, H.Adj u v → ∃ x, φ x = u ∧ ∃ y, φ y = v ∧ G.Adj x y) :
    IsMinor H G :=
  (isMinor_iff H G).mpr ⟨fun u ↦ φ ⁻¹' {u}, (isMinorModel_iff H G _).mpr
    ⟨fun u ↦ ⟨sec u, hsec u⟩, hconn,
      fun _ _ huv ↦ Set.disjoint_left.mpr fun _ hwu hwv ↦ huv (hwu.symm.trans hwv), hadj⟩⟩

/-- Any singleton subset induces a connected subgraph. -/
theorem singleton_induce_connected {W : Type*} (G : SimpleGraph W) (x : W) :
    (G.induce ({x} : Set W)).Connected := by
  rw [connected_iff]
  exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    obtain rfl : a = b := ha.trans hb.symm
    exact Reachable.refl _, ⟨⟨x, rfl⟩⟩⟩

/-- No vertex of `doubleWheel n` (`6 ≤ n`) has `neighborSet` cardinality `n - 1`: rim vertices
have degree `4` and hub vertices have degree `n + 1`. -/
theorem ncard_neighborSet_doubleWheel_ne_sub_one {n : ℕ} (hn : 6 ≤ n) (v : Fin n ⊕ Bool) :
    ((doubleWheel n).neighborSet v).ncard ≠ n - 1 := by
  rcases v with i | b
  · rw [ncard_neighborSet_doubleWheel_inl (by omega) i]; omega
  · rw [ncard_neighborSet_doubleWheel_inr n b]; omega

/-- No vertex of `doubleWheel n` (`6 ≤ n`) has degree `n - 1`: rim vertices have degree `4` and
hub vertices have degree `n + 1`. -/
theorem degree_doubleWheel_ne_sub_one {n : ℕ} (hn : 6 ≤ n) (v : Fin n ⊕ Bool) :
    (doubleWheel n).degree v ≠ n - 1 := by
  rcases v with i | b
  · rw [degree_doubleWheel_inl (by omega) i]; omega
  · rw [degree_doubleWheel_inr n b]; omega

/-- A vertex of `doubleWheel n` (`4 ≤ n`) with `4` neighbors must be a rim vertex `.inl i`. -/
theorem eq_inl_of_ncard_neighborSet_doubleWheel_eq_four {n : ℕ} (hn : 4 ≤ n)
    {v : Fin n ⊕ Bool} (hdeg : ((doubleWheel n).neighborSet v).ncard = 4) :
    ∃ i : Fin n, v = .inl i := by
  rcases v with i | b
  · exact ⟨i, rfl⟩
  · rw [ncard_neighborSet_doubleWheel_inr n b] at hdeg; omega

/-- A vertex of `doubleWheel n` (`4 ≤ n`) with `n + 1` neighbors must be a hub vertex `.inr b`. -/
theorem eq_inr_of_ncard_neighborSet_doubleWheel_eq_succ {n : ℕ} (hn : 4 ≤ n)
    {v : Fin n ⊕ Bool} (hdeg : ((doubleWheel n).neighborSet v).ncard = n + 1) :
    ∃ b : Bool, v = .inr b := by
  rcases v with i | b
  · rw [ncard_neighborSet_doubleWheel_inl (by omega) i] at hdeg; omega
  · exact ⟨b, rfl⟩

/-- Any covering `A ∪ B = N` with `N.ncard ≤ 6` and `3 ≤ A.ncard, B.ncard` shrinks to a covering
`A₀ ∪ B₀ = N` with `A₀ ⊆ A`, `B₀ ⊆ B`, and `A₀.ncard = 3`, `B₀.ncard = 3`. -/
theorem exists_min_three_split {α : Type*} [Finite α] {N A B : Set α}
    (hA : A ⊆ N) (hB : B ⊆ N) (hAB : A ∪ B = N) (hN : N.ncard ≤ 6)
    (hA3 : 3 ≤ A.ncard) (hB3 : 3 ≤ B.ncard) :
    ∃ A₀ B₀ : Set α, A₀ ⊆ A ∧ B₀ ⊆ B ∧ A₀ ∪ B₀ = N ∧ A₀.ncard = 3 ∧ B₀.ncard = 3 := by
  classical
  cases nonempty_fintype α
  let Nf : Finset α := N.toFinset
  let Af : Finset α := A.toFinset
  let Bf : Finset α := B.toFinset
  have hNf : Nf.card ≤ 6 := by rw [← Set.ncard_eq_toFinset_card' N]; exact hN
  have hAf3 : 3 ≤ Af.card := by rw [← Set.ncard_eq_toFinset_card' A]; exact hA3
  have hBf3 : 3 ≤ Bf.card := by rw [← Set.ncard_eq_toFinset_card' B]; exact hB3
  have hAfN : Af ⊆ Nf := fun x hx ↦ Set.mem_toFinset.mpr (hA (Set.mem_toFinset.mp hx))
  have hBfN : Bf ⊆ Nf := fun x hx ↦ Set.mem_toFinset.mpr (hB (Set.mem_toFinset.mp hx))
  have hABf : Af ∪ Bf = Nf := by
    ext x; simp only [Finset.mem_union, Set.mem_toFinset, Af, Bf, Nf]; exact Set.ext_iff.mp hAB x
  have hshrink : ∀ (X Y : Finset α), X ⊆ Nf → Y ⊆ Nf → X ∪ Y = Nf → 3 ≤ X.card → 3 ≤ Y.card →
      ∃ X₀ : Finset α, X₀ ⊆ X ∧ X₀ ∪ Y = Nf ∧ X₀.card = 3 := fun X Y _ hYN hXY hX3 hY3 ↦ by
    have hdiff_sub : Nf \ Y ⊆ X := fun x hx ↦
      (Finset.mem_union.mp (hXY ▸ (Finset.mem_sdiff.mp hx).1)).resolve_right
        (Finset.mem_sdiff.mp hx).2
    have hdiff_le : (Nf \ Y).card ≤ 3 := by have := Finset.card_sdiff_add_card_eq_card hYN; omega
    have hrem : 3 - (Nf \ Y).card ≤ (X \ (Nf \ Y)).card := by
      have := Finset.card_sdiff_add_card_eq_card hdiff_sub; omega
    obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint (Nf \ Y) D :=
      Finset.disjoint_left.mpr fun x hx hD ↦ (Finset.mem_sdiff.mp (hD_sub hD)).2 hx
    refine ⟨(Nf \ Y) ∪ D, Finset.union_subset hdiff_sub (hD_sub.trans Finset.sdiff_subset),
      Finset.Subset.antisymm (Finset.union_subset (Finset.union_subset Finset.sdiff_subset
        ((hD_sub.trans Finset.sdiff_subset).trans (hXY ▸ Finset.subset_union_left))) hYN)
        fun x hxN ↦ ?_, by rw [Finset.card_union_of_disjoint hdisj, hD_card]; omega⟩
    by_cases hxY : x ∈ Y
    · exact Finset.mem_union_right _ hxY
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxN, hxY⟩))
  obtain ⟨A₀f, hA₀A, hA₀Bf, hA₀3⟩ := hshrink Af Bf hAfN hBfN hABf hAf3 hBf3
  obtain ⟨B₀f, hB₀B, hB₀A₀f, hB₀3⟩ :=
    hshrink Bf A₀f hBfN (hA₀A.trans hAfN) (Finset.union_comm A₀f Bf ▸ hA₀Bf) hBf3 (by omega)
  refine ⟨↑A₀f, ↑B₀f, fun x hx ↦ Set.mem_toFinset.mp (hA₀A hx),
    fun x hx ↦ Set.mem_toFinset.mp (hB₀B hx), ?_, by simp [hA₀3], by simp [hB₀3]⟩
  ext x; have hx := Finset.ext_iff.mp (Finset.union_comm B₀f A₀f ▸ hB₀A₀f) x; simpa [Nf] using hx

/-- Away from wraparound `(a = 0 ∧ b = m - 1)`, difference `1` in `Fin m` (`m ≥ 3`) is exact
integer successor `a.val = b.val + 1`. -/
theorem fin_sub_val_eq_one_iff {m : ℕ} (hm : 3 ≤ m) {a b : Fin m}
    (h : ¬ (a.val = 0 ∧ b.val = m - 1)) :
    (a - b).val = 1 ↔ a.val = b.val + 1 := by
  have := a.isLt; have := b.isLt
  rw [Fin.sub_def]; simp only
  by_cases hlt : m - b.val + a.val < m
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Consecutive vertices `k` and `k + 1` (`k + 1 < n`) are adjacent in `cycleGraph n` (`n ≥ 3`). -/
theorem cycleGraph_adj_succ_of_lt (n k : ℕ) (hn : 3 ≤ n) (hk : k + 1 < n) :
    (cycleGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  rw [cycleGraph_adj']; right; rw [Fin.sub_def]; simp only
  rw [show n - k + (k + 1) = n + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Vertices `0` and `n - 1` are adjacent in `cycleGraph n` (`n ≥ 3`). -/
theorem cycleGraph_adj_zero_pred (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [cycleGraph_adj']; left; rw [Fin.sub_def]; simp only
  rw [show n - (n - 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]

private lemma cycleArc_connected {W : Type*} {G : SimpleGraph W} {n a b : ℕ}
    (f : Fin n → W) (hab : a ≤ b) (hb : b < n)
    (hf : ∀ (k : ℕ) (hk : k + 1 < n),
      a ≤ k → k + 1 ≤ b → G.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩)) :
    (G.induce (f '' {i : Fin n | a ≤ i.val ∧ i.val ≤ b})).Connected := by
  let S : Set W := f '' {i : Fin n | a ≤ i.val ∧ i.val ≤ b}
  have hmem : ∀ (k : ℕ) (hk : k < n), a ≤ k → k ≤ b → f ⟨k, hk⟩ ∈ S :=
    fun k hk h1 h2 ↦ ⟨⟨k, hk⟩, ⟨h1, h2⟩, rfl⟩
  have haS : f ⟨a, by omega⟩ ∈ S := hmem a (by omega) le_rfl hab
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨⟨f ⟨a, by omega⟩, haS⟩⟩⟩
  have hreach : ∀ (d : ℕ) (hd : a + d ≤ b),
      (G.induce S).Reachable ⟨f ⟨a, by omega⟩, haS⟩
        ⟨f ⟨a + d, by omega⟩, hmem (a + d) (by omega) (by omega) hd⟩ := by
    intro d; induction d with
    | zero => intro _; exact Reachable.refl _
    | succ d ih =>
      intro hd
      have hadj : (G.induce S).Adj
          ⟨f ⟨a + d, by omega⟩, hmem (a + d) (by omega) (by omega) (by omega)⟩
          ⟨f ⟨a + (d + 1), by omega⟩, hmem (a + (d + 1)) (by omega) (by omega) hd⟩ := by
        simpa [Nat.add_assoc] using hf (a + d) (by omega) (by omega) (by omega)
      exact (ih (by omega)).trans hadj.reachable
  have hto : ∀ z : S, (G.induce S).Reachable ⟨f ⟨a, by omega⟩, haS⟩ z := by
    rintro ⟨_, ⟨i, ⟨hai, hib⟩, rfl⟩⟩
    have heq : (⟨f i, ⟨i, ⟨hai, hib⟩, rfl⟩⟩ : S) =
        ⟨f ⟨a + (i.val - a), by omega⟩,
          hmem (a + (i.val - a)) (by omega) (by omega) (by omega)⟩ :=
      Subtype.ext (congrArg f (Fin.ext (by simp; omega)))
    rw [heq]; exact hreach (i.val - a) (by omega)
  exact (hto u).symm.trans (hto v)

/-! ### 2. Edge Additions to Double Wheels (Lemmas 3.8 & 3.9) -/

private def dw5PlusChord02 : SimpleGraph (Fin 5 ⊕ Bool) where
  Adj u w := (doubleWheel 5).Adj u w ∨
    (u = .inl 0 ∧ w = .inl 2) ∨ (u = .inl 2 ∧ w = .inl 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
    (fun h2 ↦ Or.inr (h2.elim (fun ⟨h3, h4⟩ ↦ Or.inr ⟨h4, h3⟩)
      (fun ⟨h3, h4⟩ ↦ Or.inl ⟨h4, h3⟩)))⟩
  loopless := ⟨fun u h ↦ h.elim ((doubleWheel 5).loopless.irrefl u)
    (fun h2 ↦ by rcases h2 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;> simp at h3)⟩

private local instance instDecidableRelDw5PlusChord02 : DecidableRel dw5PlusChord02.Adj :=
  fun u w ↦ inferInstanceAs (Decidable ((doubleWheel 5).Adj u w ∨
    (u = .inl 0 ∧ w = .inl 2) ∨ (u = .inl 2 ∧ w = .inl 0)))

private lemma isMinor_k33PlusV_dw5PlusChord02 : IsMinor k33PlusV dw5PlusChord02 := by
  let B : Option (Fin 3 ⊕ Fin 3) → Finset (Fin 5 ⊕ Bool)
    | none => {.inl 3} | some (.inl 0) => {.inl 2} | some (.inl 1) => {.inl 4}
    | some (.inl 2) => {.inl 1} | some (.inr 0) => {.inr false}
    | some (.inr 1) => {.inr true} | some (.inr 2) => {.inl 0}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma isMinor_dw5PlusChord02_doubleWheel_sup_chord {n m : ℕ} (hn : 5 ≤ n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 3) :
    IsMinor dw5PlusChord02
      (doubleWheel n ⊔ SimpleGraph.fromEdgeSet {s(.inl ⟨0, by omega⟩, .inl ⟨m, by omega⟩)}) := by
  let H := doubleWheel n ⊔ SimpleGraph.fromEdgeSet {s(.inl ⟨0, by omega⟩, .inl ⟨m, by omega⟩)}
  let col : Fin n → Fin 5 := fun x ↦
    if x.val = 0 then 0 else if x.val ≤ m - 1 then 1
    else if x.val = m then 2 else if x.val = m + 1 then 3 else 4
  let φ : Fin n ⊕ Bool → Fin 5 ⊕ Bool := Sum.map col id
  let secIdx : Fin 5 → Fin n
    | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨m, by omega⟩
    | 3 => ⟨m + 1, by omega⟩ | 4 => ⟨m + 2, by omega⟩
  let sec : Fin 5 ⊕ Bool → Fin n ⊕ Bool := Sum.map secIdx id
  have hφ_sec : ∀ u, φ (sec u) = u := by
    rintro (i | b)
    · match i with
      | 0 => simp [φ, sec, secIdx, col]
      | 1 | 2 | 3 | 4 =>
        simp only [φ, sec, secIdx, Sum.map_inl, col]
        split_ifs <;> first | rfl | contradiction | omega
    · rfl
  have hM1 : φ ⁻¹' {.inl 1} = Sum.inl '' {i : Fin n | 1 ≤ i.val ∧ i.val ≤ m - 1} := by
    ext w; rcases w with x | b
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, Sum.map_inl, Sum.inl.injEq,
        Set.mem_image]
      refine ⟨fun hx ↦ ⟨x, ?_, rfl⟩, fun ⟨y, ⟨h1, h2⟩, hy⟩ ↦ ?_⟩
      · simp only [Set.mem_ofPred_eq]
        simp only [col] at hx
        split_ifs at hx <;> omega
      · subst hy; simp only [col]; split_ifs <;> first | rfl | omega
    · simp [φ]
  have hM4 : φ ⁻¹' {.inl 4} = Sum.inl '' {i : Fin n | m + 2 ≤ i.val ∧ i.val ≤ n - 1} := by
    ext w; rcases w with x | b
    · have := x.isLt
      simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, Sum.map_inl, Sum.inl.injEq,
        Set.mem_image]
      refine ⟨fun hx ↦ ⟨x, ?_, rfl⟩, fun ⟨y, ⟨h1, h2⟩, hy⟩ ↦ ?_⟩
      · simp only [Set.mem_ofPred_eq]
        simp only [col] at hx
        split_ifs at hx <;> omega
      · subst hy; simp only [col]; split_ifs <;> first | rfl | omega
    · simp [φ]
  have hsing_eq : ∀ u : Fin 5 ⊕ Bool, u ≠ .inl 1 → u ≠ .inl 4 → φ ⁻¹' {u} = {sec u} := by
    intro u hu1 hu4
    ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hwu ↦ ?_, fun h ↦ h ▸ hφ_sec u⟩
    subst hwu; rcases w with x | b
    · dsimp only [φ, Sum.map_inl, col] at hu1 hu4 ⊢
      split_ifs at hu1 hu4 ⊢ with h0 h1 hm_eq hm1
      · exact congrArg Sum.inl (Fin.ext h0)
      · exact (hu1 rfl).elim
      · exact congrArg Sum.inl (Fin.ext hm_eq)
      · exact congrArg Sum.inl (Fin.ext hm1)
      · exact (hu4 rfl).elim
    · rfl
  have hf_step : ∀ (k : ℕ) (hk : k + 1 < n), H.Adj (.inl ⟨k, by omega⟩) (.inl ⟨k + 1, hk⟩) :=
    fun k hk ↦ Or.inl (doubleWheel_adj_inl_inl.mpr (cycleGraph_adj_succ_of_lt n k (by omega) hk))
  refine isMinor_of_surjective_fibers φ sec hφ_sec ?_ ?_
  · rintro (i | b)
    · fin_cases i
      · change (H.induce (φ ⁻¹' {.inl 0})).Connected
        rw [hsing_eq (.inl 0) (by decide) (by decide)]; exact singleton_induce_connected H _
      · change (H.induce (φ ⁻¹' {.inl 1})).Connected; rw [hM1]
        exact cycleArc_connected (Sum.inl : Fin n → Fin n ⊕ Bool) (by omega) (by omega)
          (fun k hk _ _ ↦ hf_step k hk)
      · change (H.induce (φ ⁻¹' {.inl 2})).Connected
        rw [hsing_eq (.inl 2) (by decide) (by decide)]; exact singleton_induce_connected H _
      · change (H.induce (φ ⁻¹' {.inl 3})).Connected
        rw [hsing_eq (.inl 3) (by decide) (by decide)]; exact singleton_induce_connected H _
      · change (H.induce (φ ⁻¹' {.inl 4})).Connected; rw [hM4]
        exact cycleArc_connected (Sum.inl : Fin n → Fin n ⊕ Bool) (by omega) (by omega)
          (fun k hk _ _ ↦ hf_step k hk)
    · rw [hsing_eq (.inr b) (by simp) (by simp)]; exact singleton_induce_connected H _
  · have hadj_rim : ∀ i j : Fin 5, dw5PlusChord02.Adj (.inl i) (.inl j) →
        i.val < j.val → ∃ x, φ x = .inl i ∧ ∃ y, φ y = .inl j ∧ H.Adj x y := by
      intro i j hij hlt
      match i, j with
      | 0, 1 => exact ⟨sec (.inl 0), hφ_sec _, sec (.inl 1), hφ_sec _, hf_step 0 (by omega)⟩
      | 0, 2 =>
        refine ⟨sec (.inl 0), hφ_sec _, sec (.inl 2), hφ_sec _, Or.inr ?_⟩
        rw [fromEdgeSet_adj, Set.mem_singleton_iff]
        exact ⟨rfl, by simp [sec, secIdx, Fin.ext_iff]; omega⟩
      | 0, 4 =>
        refine ⟨sec (.inl 0), hφ_sec _, .inl ⟨n - 1, by omega⟩, ?_,
          Or.inl (doubleWheel_adj_inl_inl.mpr (cycleGraph_adj_zero_pred n (by omega)))⟩
        simp only [φ, Sum.map_inl, col]; split_ifs <;> first | rfl | omega
      | 1, 2 =>
        refine ⟨.inl ⟨m - 1, by omega⟩, ?_, sec (.inl 2), hφ_sec _, ?_⟩
        · simp only [φ, Sum.map_inl, col]; split_ifs <;> first | rfl | omega
        · simpa [sec, secIdx, show m - 1 + 1 = m by omega] using hf_step (m - 1) (by omega)
      | 2, 3 => exact ⟨sec (.inl 2), hφ_sec _, sec (.inl 3), hφ_sec _, hf_step m (by omega)⟩
      | 3, 4 => exact ⟨sec (.inl 3), hφ_sec _, sec (.inl 4), hφ_sec _, hf_step (m + 1) (by omega)⟩
      | 0, 0 | 0, 3 | 1, 0 | 1, 1 | 1, 3 | 1, 4 | 2, 0 | 2, 1 | 2, 2 | 2, 4
      | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 =>
        exfalso; revert hij hlt; decide
    intro u v huv
    rcases u with i | b₁ <;> rcases v with j | b₂
    · rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact hadj_rim i j huv hlt
      · exact (dw5PlusChord02.loopless.irrefl (.inl i) (Fin.ext heq ▸ huv)).elim
      · obtain ⟨x, hx, y, hy, hxy⟩ := hadj_rim j i huv.symm hgt
        exact ⟨y, hy, x, hx, hxy.symm⟩
    · exact ⟨sec (.inl i), hφ_sec _, .inr b₂, rfl, Or.inl (doubleWheel_adj_inl_inr.mpr trivial)⟩
    · exact ⟨.inr b₁, rfl, sec (.inl j), hφ_sec _, Or.inl (doubleWheel_adj_inr_inl.mpr trivial)⟩
    · have hb : b₁ ≠ b₂ := by revert huv; cases b₁ <;> cases b₂ <;> decide
      exact ⟨.inr b₁, rfl, .inr b₂, rfl, Or.inl (doubleWheel_adj_inr_inr.mpr hb)⟩

private lemma isMinor_k33PlusV_of_edgeAddition_doubleWheel_of_five_le {n : ℕ} (hn : 5 ≤ n)
    {V : Type*} {G : SimpleGraph V} (h : IsEdgeAddition (doubleWheel n) G) :
    IsMinor k33PlusV G := by
  have : NeZero n := ⟨by omega⟩
  rw [isEdgeAddition_iff] at h
  obtain ⟨u, v, huv, hnadj, ⟨eG⟩⟩ := h
  rcases u with i | b₁ <;> rcases v with j | b₂
  · have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inl h)
    let rot := doubleWheelRotIso i
    let k : Fin n := j - i
    have hk_ne0 : k ≠ 0 := sub_ne_zero.mpr hij.symm
    have hzero_eq : (0 : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp)
    have hrot_i : rot (.inl i) = .inl ⟨0, by omega⟩ := by
      rw [doubleWheelRotIso_apply, Sum.map_inl, sub_self, hzero_eq]
    have hrot_j : rot (.inl j) = .inl k := rfl
    have hk_not_adj : ¬ (cycleGraph n).Adj ⟨0, by omega⟩ k := fun hadj ↦
      hnadj (rot.map_rel_iff.mp (by rw [hrot_i, hrot_j, doubleWheel_adj_inl_inl]; exact hadj))
    have hk_ge2 : 2 ≤ k.val := by
      have hk0 : k.val ≠ 0 := fun h0 ↦ hk_ne0 (Fin.ext (by simpa using h0))
      by_contra hlt
      exact hk_not_adj ((Fin.ext (by dsimp only; omega) : k = ⟨1, by omega⟩) ▸
        cycleGraph_adj_succ_of_lt n 0 (by omega) (by omega))
    have hk_le : k.val ≤ n - 2 := by
      have := k.isLt; by_contra hgt
      exact hk_not_adj ((Fin.ext (by dsimp only; omega) : k = ⟨n - 1, by omega⟩) ▸
        cycleGraph_adj_zero_pred n (by omega))
    refine (Iso.isMinor_congr_right
      (eG.trans (isoSupSingletonEdgeLocal rot (.inl i) (.inl j)))).mpr ?_
    rw [hrot_i, hrot_j]
    by_cases hle3 : k.val ≤ n - 3
    · exact isMinor_k33PlusV_dw5PlusChord02.trans
        (isMinor_dw5PlusChord02_doubleWheel_sup_chord hn hk_ge2 hle3)
    · have hkn2 : k.val = n - 2 := by omega
      let refl := doubleWheelReflIso n
      have hrefl0 : refl (.inl ⟨0, by omega⟩) = .inl ⟨0, by omega⟩ := by
        rw [← hzero_eq, doubleWheelReflIso_apply, Sum.map_inl, neg_zero]
      have hreflk : refl (.inl k) = .inl ⟨2, by omega⟩ := by
        rw [doubleWheelReflIso_apply, Sum.map_inl]; congr 1; ext; rw [Fin.neg_def]; dsimp only
        rw [hkn2, show n - (n - 2) = 2 by omega, Nat.mod_eq_of_lt (by omega)]
      refine (Iso.isMinor_congr_right
        (isoSupSingletonEdgeLocal refl (.inl ⟨0, by omega⟩) (.inl k))).mpr ?_
      rw [hrefl0, hreflk]
      exact isMinor_k33PlusV_dw5PlusChord02.trans
        (isMinor_dw5PlusChord02_doubleWheel_sup_chord hn (by decide) (by omega))
  · simp at hnadj
  · simp at hnadj
  · exact (hnadj (by simpa using huv)).elim

/-- Every graph obtained by adding a single new edge to `doubleWheel 5` contains `k33PlusV` as a
minor. -/
theorem lem3_8_isMinor_k33PlusV_of_edgeAddition_doubleWheel_five
    {V : Type*} {G : SimpleGraph V} (h : IsEdgeAddition (doubleWheel 5) G) :
    IsMinor k33PlusV G :=
  isMinor_k33PlusV_of_edgeAddition_doubleWheel_of_five_le (by decide) h

/-- Every graph obtained by adding a single new edge to `doubleWheel n` (`6 ≤ n`) contains
`k33PlusV` as a minor. -/
theorem lem3_9_isMinor_k33PlusV_of_edgeAddition_doubleWheel {n : ℕ} (hn : 6 ≤ n)
    {V : Type*} {G : SimpleGraph V} (h : IsEdgeAddition (doubleWheel n) G) :
    IsMinor k33PlusV G :=
  isMinor_k33PlusV_of_edgeAddition_doubleWheel_of_five_le (by omega) h

end Papers.arxiv_2310_12283
