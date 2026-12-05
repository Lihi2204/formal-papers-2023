module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Brewster, Kieka Mynhardt, Laura
   Teshima, "The Realizability of Theta Graphs as Reconfiguration Graphs of Minimum Independent
   Dominating Sets", arXiv:2305.17814, https://arxiv.org/abs/2305.17814. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17814.Defs

/-!
# Structural Properties and Operations on $i$-Graphs (Section 3)

This module proves the foundational structural results on token-sliding reconfiguration graphs of
independent dominating sets and $i$-graphs from Section 3 of the paper:

- General maximal-independent-set slide lemmas
  (`slideAdj_of_card_sdiff_one_of_isIndepDominatingSet`, `slideAdj_claw_iff`, `slideAdj_K1m`,
  `slideAdj_C4_struct`), applicable to both `iGraph` and `alphaGraph`.
- Private-neighbourhood characterization of non-isolated vertices (`obs_i_edge`), the symmetric
  difference distance lower bound (`obs_i_dist`), the claw/triangle criterion (`lem_i_claw`),
  distance-2 characterization (`obs_i_d2`), induced stars (`lem_i_K1m`), and induced 4-cycle
  structure (`prop_i_C4struct`).
- Non-realizability of the diamond $\mathfrak{D} \cong \Theta\langle 1,2,2\rangle$,
  $K_{2,3} \cong \Theta\langle 2,2,2\rangle$, and $\kappa = \Theta\langle 2,2,3\rangle$
  (`prop_i_diamond`), and realizability of the house graph
  $\mathcal{H} = \Theta\langle 1,2,3\rangle$ (`prop_i_house`).
- Closure of $i$-graphs under maximal-clique vertex expansion (`lem_i_cliqueRep`) and nonempty
  induced subgraphs (`lem_i_inducedI`, `coro_i_notInduced`).

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2305_17814

open PaperLib PaperLib.SimpleGraph SimpleGraph

public section

variable {V W U : Type*}

/-! ## General Maximal-Independent-Set Slide Lemmas -/

private lemma slide_reverse_data [DecidableEq V] {X Y : Finset V} {x y : V}
    (hx : x ∈ X) (hy : y ∉ X) (hY : Y = insert y (X.erase x)) :
    y ∈ Y ∧ x ∉ Y ∧ X = insert x (Y.erase y) := by
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  refine ⟨hY ▸ Finset.mem_insert_self y _, ?_, ?_⟩
  · intro h; rw [hY, Finset.mem_insert, Finset.mem_erase] at h
    rcases h with h | ⟨hne, _⟩
    · exact hxy h
    · exact hne rfl
  · rw [hY, Finset.erase_insert (fun h ↦ hy (Finset.mem_of_mem_erase h)), Finset.insert_erase hx]

/-- Two independent dominating sets of equal cardinality whose set difference has size 1 are
automatically token-slide adjacent: the removed vertex must be adjacent to the added vertex. -/
theorem slideAdj_of_card_sdiff_one_of_isIndepDominatingSet [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (hX : G.IsIndepDominatingSet (X : Set V))
    (hY : G.IsIndepDominatingSet (Y : Set V)) (hcard : X.card = Y.card)
    (hsdiff : (X \ Y).card = 1) : SlideAdj G X Y := by
  have hsdiffY : (Y \ X).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_inter X Y
    have h2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at h2
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsdiffY
  have hyY : y ∈ Y := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1
  have hyX : y ∉ X := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).2
  rcases (SimpleGraph.isDominatingSet_iff G (X : Set V)).mp hX.isDominatingSet y hyX with
    ⟨w, hwX, hwy⟩
  have hwx : w = x := by
    by_contra hne
    have hwY : w ∈ Y := by
      by_contra hwnotY
      have hmem : w ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hwX, hwnotY⟩
      rw [hx, Finset.mem_singleton] at hmem
      exact hne hmem
    exact hY.isIndepSet hwY hyY hwy.ne.symm hwy.symm
  subst hwx
  exact slideAdj_of_card_sdiff_one hx hy hwy.symm

/-- Two independent dominating sets of equal cardinality are token-slide adjacent iff their set
difference has cardinality 1. -/
theorem slideAdj_iff_card_sdiff_one_of_isIndepDominatingSet [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (hX : G.IsIndepDominatingSet (X : Set V))
    (hY : G.IsIndepDominatingSet (Y : Set V)) (hcard : X.card = Y.card) :
    SlideAdj G X Y ↔ (X \ Y).card = 1 :=
  ⟨fun h ↦ (SlideAdj.card_sdiff h).1,
    slideAdj_of_card_sdiff_one_of_isIndepDominatingSet hX hY hcard⟩

/-- General claw/triangle criterion for independent dominating sets: if `Y` is obtained from `X`
by sliding `x` to `y₁` and `Z ≠ X` is obtained from `Y` by sliding `y₂` to `z`, then `X` and `Z`
are token-slide adjacent iff `y₁ = y₂`. -/
theorem slideAdj_claw_iff [DecidableEq V] {G : SimpleGraph V} {X Y Z : Finset V}
    (hX : G.IsIndepDominatingSet (X : Set V)) (hZ : G.IsIndepDominatingSet (Z : Set V))
    {x y₁ y₂ z : V} (hx : x ∈ X) (hy₁ : y₁ ∉ X) (hxy₁ : G.Adj x y₁)
    (hY_eq : Y = insert y₁ (X.erase x)) (hy₂ : y₂ ∈ Y) (hz : z ∉ Y) (hy₂z : G.Adj y₂ z)
    (hZ_eq : Z = insert z (Y.erase y₂)) (hXZ : X ≠ Z) :
    SlideAdj G X Z ↔ y₁ = y₂ := by
  have hXY : SlideAdj G X Y := slideAdj_iff_insert_erase.mpr ⟨x, hx, y₁, hy₁, hxy₁, hY_eq⟩
  have hYZ : SlideAdj G Y Z := slideAdj_iff_insert_erase.mpr ⟨y₂, hy₂, z, hz, hy₂z, hZ_eq⟩
  have hcard : X.card = Z.card := by rw [← hXY.card_eq, ← hYZ.card_eq]
  constructor
  · intro hXZ_adj
    by_contra hne
    have hy₁Y : y₁ ∈ Y := hY_eq ▸ Finset.mem_insert_self y₁ _
    have hy₁Z : y₁ ∈ Z := hZ_eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hy₁Y⟩)
    have hzZ : z ∈ Z := hZ_eq ▸ Finset.mem_insert_self z _
    have hzx : z ≠ x := by rintro rfl; exact hZ.isIndepSet hzZ hy₁Z hxy₁.ne hxy₁
    have hzX : z ∉ X := fun hzX ↦
      hz (hY_eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzX⟩))
    have hzy₁ : z ≠ y₁ := fun h ↦ hz (h ▸ hy₁Y)
    have hsub : ({z, y₁} : Finset V) ⊆ Z \ X := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hzZ, hzX⟩
      · exact Finset.mem_sdiff.mpr ⟨hy₁Z, hy₁⟩
    have h2 : 2 ≤ (Z \ X).card := by
      calc 2 = ({z, y₁} : Finset V).card := (Finset.card_pair hzy₁).symm
        _ ≤ (Z \ X).card := Finset.card_le_card hsub
    have h1 : (Z \ X).card = 1 := (SlideAdj.card_sdiff hXZ_adj).2
    omega
  · rintro rfl
    have hZ' : Z = insert z (X.erase x) := by
      rw [hZ_eq, hY_eq, Finset.erase_insert (fun h ↦ hy₁ (Finset.mem_of_mem_erase h))]
    have hzX : z ∉ X := by
      intro hzX
      by_cases hzx : z = x
      · subst hzx; rw [Finset.insert_erase hx] at hZ'; exact hXZ hZ'.symm
      · exact hz (hY_eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzX⟩))
    have hsdiff : (X \ Z).card = 1 := by
      rw [(SlideAdj.sdiff_eq hx hzX hZ').1, Finset.card_singleton]
    exact slideAdj_of_card_sdiff_one_of_isIndepDominatingSet hX hZ hcard hsdiff

/-- General induced-star lemma for independent dominating sets: if `X` is token-slide adjacent to
`m` pairwise distinct, pairwise non-adjacent independent dominating sets `Y i`, then distinct `Y i`
remove distinct vertices from `X`, pairwise intersections have cardinality `X.card - 2`, and
`m ≤ X.card`. -/
theorem slideAdj_K1m [DecidableEq V] {G : SimpleGraph V} {X : Finset V} {m : ℕ}
    {Y : Fin m → Finset V} (hY : ∀ i, G.IsIndepDominatingSet (Y i : Set V))
    (hadj : ∀ i, SlideAdj G X (Y i)) (hinj : Function.Injective Y)
    (hind : ∀ i j, ¬ SlideAdj G (Y i) (Y j)) :
    (∀ i j, i ≠ j → X \ Y i ≠ X \ Y j) ∧
    (∀ i j, i ≠ j → (Y i ∩ Y j).card = X.card - 2) ∧
    m ≤ X.card := by
  have hrep : ∀ i, ∃ x ∈ X, ∃ y, y ∉ X ∧ G.Adj x y ∧ Y i = insert y (X.erase x) :=
    fun i ↦ slideAdj_iff_insert_erase.mp (hadj i)
  choose x hx y hy hxy hYeq using hrep
  have hx_inj : Function.Injective x := by
    intro i j hxeq
    by_contra hij
    obtain ⟨hyi_mem, hxi_not, hX_from_Yi⟩ := slide_reverse_data (hx i) (hy i) (hYeq i)
    exact hind i j ((slideAdj_claw_iff (hY i) (hY j) hyi_mem hxi_not (hxy i).symm hX_from_Yi
      (hx j) (hy j) (hxy j) (hYeq j) (hinj.ne hij)).mpr hxeq)
  have hsdiff_ne : ∀ i j, i ≠ j → X \ Y i ≠ X \ Y j := by
    intro i j hij hEq
    rw [(SlideAdj.sdiff_eq (hx i) (hy i) (hYeq i)).1,
      (SlideAdj.sdiff_eq (hx j) (hy j) (hYeq j)).1] at hEq
    exact hij (hx_inj (Finset.singleton_injective hEq))
  have hinter : ∀ i j, i ≠ j → (Y i ∩ Y j).card = X.card - 2 := by
    intro i j hij
    have hxij : x i ≠ x j := hx_inj.ne hij
    have hyij : y i ≠ y j := fun hyEq ↦
      (hY j).isIndepSet
        (hYeq j ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxij, hx i⟩))
        (hyEq ▸ hYeq j ▸ Finset.mem_insert_self (y j) _) (hxy i).ne (hxy i)
    have hcap : Y i ∩ Y j = (X.erase (x i)).erase (x j) := by
      ext v
      simp only [Finset.mem_inter, hYeq i, hYeq j, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hv1 | ⟨hvi, hvX⟩, hv2 | ⟨hvj, hvX'⟩⟩
        · exact (hyij (hv1.symm.trans hv2)).elim
        · exact (hy i (hv1 ▸ hvX')).elim
        · exact (hy j (hv2 ▸ hvX)).elim
        · exact ⟨hvj, hvi, hvX⟩
      · rintro ⟨hvj, hvi, hvX⟩
        exact ⟨Or.inr ⟨hvi, hvX⟩, Or.inr ⟨hvj, hvX⟩⟩
    rw [hcap, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxij.symm, hx j⟩),
      Finset.card_erase_of_mem (hx i)]
    omega
  have hm_le : m ≤ X.card := by
    have hcard_le := Fintype.card_le_of_injective
      (fun i : Fin m ↦ (⟨x i, hx i⟩ : {v // v ∈ X}))
      (fun i j h ↦ hx_inj (congrArg Subtype.val h))
    simpa [Fintype.card_coe] using hcard_le
  exact ⟨hsdiff_ne, hinter, hm_le⟩

/-- General induced-$C_4$ structure theorem for independent dominating sets: an induced 4-cycle
`X - A - Y - B - X` arises by sliding two independent tokens `x₁ → y₁` and `x₂ → y₂` in either
order, with no edges among `{x₁, x₂}`, `{y₁, y₂}`, `{x₁, y₂}`, or `{x₂, y₁}`. -/
theorem slideAdj_C4_struct [DecidableEq V] {G : SimpleGraph V} {X A B Y : Finset V}
    (hX : G.IsIndepDominatingSet (X : Set V)) (hA : G.IsIndepDominatingSet (A : Set V))
    (hB : G.IsIndepDominatingSet (B : Set V)) (hY : G.IsIndepDominatingSet (Y : Set V))
    (hXA : SlideAdj G X A) (hAY : SlideAdj G A Y) (hXB : SlideAdj G X B) (hBY : SlideAdj G B Y)
    (hXY : ¬ SlideAdj G X Y) (hAB : ¬ SlideAdj G A B) (hXY_ne : X ≠ Y) (hAB_ne : A ≠ B) :
    ∃ x₁ x₂ y₁ y₂ : V,
      x₁ ∈ X ∧ x₂ ∈ X ∧ x₁ ≠ x₂ ∧ y₁ ∉ X ∧ y₂ ∉ X ∧ y₁ ≠ y₂ ∧
      G.Adj x₁ y₁ ∧ G.Adj x₂ y₂ ∧ ¬ G.Adj x₁ y₂ ∧ ¬ G.Adj x₂ y₁ ∧ ¬ G.Adj y₁ y₂ ∧
      A = insert y₁ (X.erase x₁) ∧ B = insert y₂ (X.erase x₂) ∧
      Y = insert y₁ (insert y₂ ((X.erase x₁).erase x₂)) := by
  rcases slideAdj_iff_insert_erase.mp hXA with ⟨x₁, hx₁, y₁, hy₁, hxy₁, hAeq⟩
  rcases slideAdj_iff_insert_erase.mp hXB with ⟨x₂, hx₂, y₂, hy₂, hxy₂, hBeq⟩
  rcases slideAdj_iff_insert_erase.mp hAY with ⟨a, haA, c, hcA, hac, hYeqA⟩
  rcases slideAdj_iff_insert_erase.mp hBY with ⟨b, hbB, d, hdB, hbd, hYeqB⟩
  obtain ⟨hy₁A, hx₁_notA, hX_from_A⟩ := slide_reverse_data hx₁ hy₁ hAeq
  have hy₂B : y₂ ∈ B := hBeq ▸ Finset.mem_insert_self y₂ _
  have hx₁x₂ : x₁ ≠ x₂ := fun hEq ↦
    hAB ((slideAdj_claw_iff hA hB hy₁A hx₁_notA hxy₁.symm hX_from_A hx₂ hy₂ hxy₂ hBeq hAB_ne).mpr
      hEq)
  have hx₁B : x₁ ∈ B := hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁x₂, hx₁⟩)
  have hx₂A : x₂ ∈ A := hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁x₂.symm, hx₂⟩)
  have hnot_x₁y₂ : ¬ G.Adj x₁ y₂ := hB.isIndepSet hx₁B hy₂B (fun h ↦ hy₂ (h ▸ hx₁))
  have hnot_x₂y₁ : ¬ G.Adj x₂ y₁ := hA.isIndepSet hx₂A hy₁A (fun h ↦ hy₁ (h ▸ hx₂))
  have hy₁y₂ : y₁ ≠ y₂ := fun h ↦ hnot_x₁y₂ (h ▸ hxy₁)
  have hy₁a : y₁ ≠ a := fun hEq ↦
    hXY ((slideAdj_claw_iff hX hY hx₁ hy₁ hxy₁ hAeq haA hcA hac hYeqA hXY_ne).mpr hEq)
  have hy₂b : y₂ ≠ b := fun hEq ↦
    hXY ((slideAdj_claw_iff hX hY hx₂ hy₂ hxy₂ hBeq hbB hdB hbd hYeqB hXY_ne).mpr hEq)
  have hy₁Y : y₁ ∈ Y := hYeqA ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy₁a, hy₁A⟩)
  have hy₂Y : y₂ ∈ Y := hYeqB ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy₂b, hy₂B⟩)
  have hnot_y₁y₂ : ¬ G.Adj y₁ y₂ := hY.isIndepSet hy₁Y hy₂Y hy₁y₂
  have hy₂_notA : y₂ ∉ A := by
    intro h; rw [hAeq, Finset.mem_insert, Finset.mem_erase] at h
    rcases h with h | ⟨_, hXmem⟩
    · exact hy₁y₂ h.symm
    · exact hy₂ hXmem
  have hc_eq : c = y₂ := by
    have hmem : y₂ ∈ Y \ A := Finset.mem_sdiff.mpr ⟨hy₂Y, hy₂_notA⟩
    rw [(SlideAdj.sdiff_eq haA hcA hYeqA).2, Finset.mem_singleton] at hmem
    exact hmem.symm
  have ha_eq : a = x₂ := by
    by_contra hne
    have hx₂Y : x₂ ∈ Y :=
      hYeqA ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hx₂A⟩)
    exact hY.isIndepSet hx₂Y hy₂Y hxy₂.ne hxy₂
  have hY_final : Y = insert y₁ (insert y₂ ((X.erase x₁).erase x₂)) := by
    rw [hYeqA, hc_eq, ha_eq, hAeq]
    ext v
    simp only [Finset.mem_insert, Finset.mem_erase]
    have hy₁x₂ : y₁ ≠ x₂ := fun h ↦ hy₁ (h ▸ hx₂)
    constructor
    · rintro (rfl | ⟨hvx₂, rfl | ⟨hvx₁, hvX⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hvx₂, hvx₁, hvX⟩)
    · rintro (rfl | rfl | ⟨hvx₂, hvx₁, hvX⟩)
      · exact Or.inr ⟨hy₁x₂, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hvx₂, Or.inr ⟨hvx₁, hvX⟩⟩
  exact ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, hx₁x₂, hy₁, hy₂, hy₁y₂, hxy₁, hxy₂, hnot_x₁y₂, hnot_x₂y₁,
    hnot_y₁y₂, hAeq, hBeq, hY_final⟩

/-! ## Structural Properties of $i$-Graphs -/

/-- A vertex `X` of `iGraph G` has at least one neighbour iff some `v ∈ X` has an external private
neighbour `u` that dominates the entire private neighbourhood of `v` with respect to `X`. -/
theorem obs_i_edge {G : SimpleGraph V} (X : ISet G) :
    (∃ Y : ISet G, (iGraph G).Adj X Y) ↔
      ∃ v ∈ X.1, ∃ u ∈ extPrivateNbr G v (X.1 : Set V),
        ∀ w ∈ privateNbr G v (X.1 : Set V), w = u ∨ G.Adj u w := by
  classical
  constructor
  · rintro ⟨Y, hXY⟩
    rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hXY) with ⟨v, hvX, u, huX, hvu, hYeq⟩
    have huY : u ∈ Y.1 := hYeq ▸ Finset.mem_insert_self u _
    have hu_epn : u ∈ extPrivateNbr G v (X.1 : Set V) := by
      rw [mem_extPrivateNbr]
      refine ⟨hvu, huX, fun w hwX hwv ↦ ?_⟩
      have hwY : w ∈ Y.1 := hYeq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwv, hwX⟩)
      exact Y.2.1.isIndepSet hwY huY (fun h ↦ huX (h ▸ hwX))
    refine ⟨v, hvX, u, hu_epn, fun w hw_pn ↦ ?_⟩
    rw [mem_privateNbr] at hw_pn
    by_cases hwY : w ∈ Y.1
    · rw [hYeq, Finset.mem_insert, Finset.mem_erase] at hwY
      rcases hwY with rfl | ⟨hwv, hwX⟩
      · exact Or.inl rfl
      · exact (hw_pn.2 (Or.inl ⟨hwX, hwv⟩)).elim
    · rcases (SimpleGraph.isDominatingSet_iff G (Y.1 : Set V)).mp Y.2.1.isDominatingSet w hwY with
        ⟨z, hzY, hwz⟩
      rw [Finset.mem_coe, hYeq, Finset.mem_insert, Finset.mem_erase] at hzY
      rcases hzY with rfl | ⟨hzv, hzX⟩
      · exact Or.inr hwz.symm
      · exact (hw_pn.2 (Or.inr ⟨z, hzX, hzv, hwz.symm⟩)).elim
  · rintro ⟨v, hvX, u, hu_epn, hdom⟩
    rw [mem_extPrivateNbr] at hu_epn
    rcases hu_epn with ⟨hvu, huX, hno⟩
    let Yfin : Finset V := insert u (X.1.erase v)
    have hY_indep : G.IsIndepSet (Yfin : Set V) := by
      intro a ha b hb hab hadj
      simp only [Yfin, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
        Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | ⟨haX, hav⟩
      · rcases hb with rfl | ⟨hbX, hbv⟩
        · exact hab rfl
        · exact hno b hbX hbv hadj.symm
      · rcases hb with rfl | ⟨hbX, hbv⟩
        · exact hno a haX hav hadj
        · exact X.2.1.isIndepSet haX hbX hab hadj
    have hY_dom : G.IsDominatingSet (Yfin : Set V) := by
      rw [SimpleGraph.isDominatingSet_iff]
      intro w hwY
      by_cases hother : (w ∈ X.1 ∧ w ≠ v) ∨ ∃ z ∈ X.1, z ≠ v ∧ G.Adj z w
      · rcases hother with ⟨hwX, hwv⟩ | ⟨z, hzX, hzv, hzw⟩
        · exact (hwY (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwv, hwX⟩)))).elim
        · exact ⟨z, Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzv, hzX⟩)), hzw.symm⟩
      · have hw_pn : w ∈ privateNbr G v (X.1 : Set V) := by
          rw [mem_privateNbr]
          refine ⟨?_, hother⟩
          by_cases hwX : w ∈ X.1
          · by_cases hwv : w = v
            · exact Or.inl hwv
            · exact (hother (Or.inl ⟨hwX, hwv⟩)).elim
          · rcases (SimpleGraph.isDominatingSet_iff G (X.1 : Set V)).mp
              X.2.1.isDominatingSet w hwX with ⟨z, hzX, hwz⟩
            by_cases hzv : z = v
            · exact Or.inr (hzv ▸ hwz.symm)
            · exact (hother (Or.inr ⟨z, hzX, hzv, hwz.symm⟩)).elim
        rcases hdom w hw_pn with hwu | huw
        · exact (hwY (hwu ▸ Finset.mem_coe.mpr (Finset.mem_insert_self u _))).elim
        · exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), huw.symm⟩
    have hY_card : Yfin.card = G.indepDominationNumber := by
      rw [Finset.card_insert_of_notMem (fun h ↦ huX (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hvX]
      have hpos : 0 < X.1.card := Finset.card_pos.mpr ⟨v, hvX⟩
      have hXc := X.2.2
      omega
    refine ⟨⟨Yfin, ⟨hY_indep, hY_dom⟩, hY_card⟩, ?_⟩
    exact iGraph_adj.mpr (slideAdj_iff_insert_erase.mpr ⟨v, hvX, u, huX, hvu, rfl⟩)

private lemma card_sdiff_le_walk_length [DecidableEq V] {G : SimpleGraph V} {X Y : ISet G}
    (p : (iGraph G).Walk X Y) : (X.1 \ Y.1).card ≤ p.length := by
  induction p with
  | nil => simp
  | @cons A B C hAB p ih =>
    have hsub : A.1 \ C.1 ⊆ (A.1 \ B.1) ∪ (B.1 \ C.1) := by
      intro v hv; simp only [Finset.mem_sdiff, Finset.mem_union] at hv ⊢
      by_cases hvB : v ∈ B.1
      · exact Or.inr ⟨hvB, hv.2⟩
      · exact Or.inl ⟨hv.1, hvB⟩
    have h1 : (A.1 \ B.1).card = 1 := (SlideAdj.card_sdiff (iGraph_adj.mp hAB)).1
    calc (A.1 \ C.1).card
        ≤ ((A.1 \ B.1) ∪ (B.1 \ C.1)).card := Finset.card_le_card hsub
      _ ≤ (A.1 \ B.1).card + (B.1 \ C.1).card := Finset.card_union_le _ _
      _ ≤ 1 + p.length := by omega
      _ = (Walk.cons hAB p).length := by simp [Nat.add_comm]

/-- In `iGraph G`, the graph distance between two $i$-sets `X` and `Y` is at least `|X \ Y|`. -/
theorem obs_i_dist [DecidableEq V] {G : SimpleGraph V} (X Y : ISet G) :
    ((X.1 \ Y.1).card : ℕ∞) ≤ (iGraph G).edist X Y := by
  rw [SimpleGraph.edist_eq_sInf]
  apply le_sInf
  rintro d ⟨p, rfl⟩
  exact Nat.cast_le.mpr (card_sdiff_le_walk_length p)

/-- Claw/triangle criterion in `iGraph G`: along a two-step slide `X → Y → Z` (`X ≠ Z`) moving
`x` to `y₁` and then `y₂` to `z`, `X` and `Z` are adjacent in `iGraph G` iff `y₁ = y₂`. -/
theorem lem_i_claw [DecidableEq V] {G : SimpleGraph V} {X Y Z : ISet G}
    {x y₁ y₂ z : V} (hx : x ∈ X.1) (hy₁ : y₁ ∉ X.1) (hxy₁ : G.Adj x y₁)
    (hY : Y.1 = insert y₁ (X.1.erase x)) (hy₂ : y₂ ∈ Y.1) (hz : z ∉ Y.1) (hy₂z : G.Adj y₂ z)
    (hZ : Z.1 = insert z (Y.1.erase y₂)) (hXZ : X ≠ Z) :
    (iGraph G).Adj X Z ↔ y₁ = y₂ := by
  rw [iGraph_adj]
  exact slideAdj_claw_iff X.2.1 Z.2.1 hx hy₁ hxy₁ hY hy₂ hz hy₂z hZ (fun h ↦ hXZ (Subtype.ext h))

/-- Two $i$-sets at distance 2 in `iGraph G` satisfy `|X \ Y| = 2`. -/
theorem obs_i_d2 [DecidableEq V] {G : SimpleGraph V} {X Y : ISet G}
    (h : (iGraph G).edist X Y = 2) : (X.1 \ Y.1).card = 2 := by
  have hle : (X.1 \ Y.1).card ≤ 2 := by
    have h1 := obs_i_dist X Y; rw [h] at h1; exact_mod_cast h1
  have hne0 : (X.1 \ Y.1).card ≠ 0 := by
    intro h0
    have hsub : X.1 ⊆ Y.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have hXY : X = Y := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [X.2.2, Y.2.2]))
    subst hXY; simp at h
  have hne1 : (X.1 \ Y.1).card ≠ 1 := by
    intro h1
    have hadj : (iGraph G).Adj X Y := iGraph_adj.mpr
      (slideAdj_of_card_sdiff_one_of_isIndepDominatingSet X.2.1 Y.2.1 (X.2.2.trans Y.2.2.symm) h1)
    have hle1 : (iGraph G).edist X Y ≤ 1 := by
      simpa using SimpleGraph.edist_le (Walk.cons hadj Walk.nil)
    rw [h] at hle1
    exact absurd hle1 (by decide)
  omega

/-- Induced-star lemma in `iGraph G`: if `X` is adjacent to `m` pairwise distinct, pairwise
non-adjacent $i$-sets `Y i`, then the removed vertices `X \ Y i` are distinct, pairwise
intersections have size `i(G) - 2`, and `m ≤ i(G)`. -/
theorem lem_i_K1m [DecidableEq V] {G : SimpleGraph V} {X : ISet G} {m : ℕ} {Y : Fin m → ISet G}
    (hadj : ∀ i, (iGraph G).Adj X (Y i)) (hinj : Function.Injective Y)
    (hind : ∀ i j, ¬ (iGraph G).Adj (Y i) (Y j)) :
    (∀ i j, i ≠ j → X.1 \ (Y i).1 ≠ X.1 \ (Y j).1) ∧
    (∀ i j, i ≠ j → ((Y i).1 ∩ (Y j).1).card = G.indepDominationNumber - 2) ∧
    m ≤ G.indepDominationNumber := by
  have hres := slideAdj_K1m (fun i ↦ (Y i).2.1) (fun i ↦ iGraph_adj.mp (hadj i))
    (fun i j h ↦ hinj (Subtype.ext h)) (fun i j h ↦ hind i j (iGraph_adj.mpr h))
  simpa only [X.2.2] using hres

/-- Induced-$C_4$ structure theorem in `iGraph G`: any induced 4-cycle `X - A - Y - B - X`
arises from sliding two mutually non-adjacent pairs `x₁ → y₁` and `x₂ → y₂`. -/
theorem prop_i_C4struct [DecidableEq V] {G : SimpleGraph V} {X A B Y : ISet G}
    (hXA : (iGraph G).Adj X A) (hAY : (iGraph G).Adj A Y)
    (hXB : (iGraph G).Adj X B) (hBY : (iGraph G).Adj B Y)
    (hXY : ¬ (iGraph G).Adj X Y) (hAB : ¬ (iGraph G).Adj A B)
    (hXY_ne : X ≠ Y) (hAB_ne : A ≠ B) :
    ∃ x₁ x₂ y₁ y₂ : V,
      x₁ ∈ X.1 ∧ x₂ ∈ X.1 ∧ x₁ ≠ x₂ ∧ y₁ ∉ X.1 ∧ y₂ ∉ X.1 ∧ y₁ ≠ y₂ ∧
      G.Adj x₁ y₁ ∧ G.Adj x₂ y₂ ∧ ¬ G.Adj x₁ y₂ ∧ ¬ G.Adj x₂ y₁ ∧ ¬ G.Adj y₁ y₂ ∧
      A.1 = insert y₁ (X.1.erase x₁) ∧ B.1 = insert y₂ (X.1.erase x₂) ∧
      Y.1 = insert y₁ (insert y₂ ((X.1.erase x₁).erase x₂)) :=
  slideAdj_C4_struct X.2.1 A.2.1 B.2.1 Y.2.1 (iGraph_adj.mp hXA) (iGraph_adj.mp hAY)
    (iGraph_adj.mp hXB) (iGraph_adj.mp hBY) (fun h ↦ hXY (iGraph_adj.mpr h))
    (fun h ↦ hAB (iGraph_adj.mpr h)) (fun h ↦ hXY_ne (Subtype.ext h))
    (fun h ↦ hAB_ne (Subtype.ext h))

/-! ## Forbidden $i$-Graphs ($\mathfrak{D}$, $K_{2,3}$, $\kappa$) and the House Graph -/

/-- The diamond graph $\mathfrak{D} = K_4 - e$ is not an $i$-graph. -/
theorem not_isIGraph_diamond : ¬ IsIGraph diamondGraph := by
  intro hIso
  rcases isIGraph_iff.mp hIso with ⟨n, G, ⟨e⟩⟩
  let X := e 0; let A := e 1; let B := e 2; let Y := e 3
  have hXA : (iGraph G).Adj X A := e.map_rel_iff.mpr (by decide)
  have hAB : (iGraph G).Adj A B := e.map_rel_iff.mpr (by decide)
  have hXB : (iGraph G).Adj X B := e.map_rel_iff.mpr (by decide)
  have hYA : (iGraph G).Adj Y A := e.map_rel_iff.mpr (by decide)
  have hYB : (iGraph G).Adj Y B := e.map_rel_iff.mpr (by decide)
  have hnotXY : ¬ (iGraph G).Adj X Y := fun h ↦
    (by decide : ¬ diamondGraph.Adj 0 3) (e.map_rel_iff.mp h)
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hXA) with ⟨x, hxX, a₁, ha₁X, hxa₁, hA₁⟩
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hAB) with ⟨a₂, ha₂A, b, hbA, ha₂b, hBeq⟩
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hYA) with ⟨y, hyY, a₃, ha₃Y, hya₃, hA₃⟩
  have ha₁a₂ : a₁ = a₂ := (lem_i_claw hxX ha₁X hxa₁ hA₁ ha₂A hbA ha₂b hBeq
    (fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (e.injective h))).mp hXB
  have ha₃a₂ : a₃ = a₂ := (lem_i_claw hyY ha₃Y hya₃ hA₃ ha₂A hbA ha₂b hBeq
    (fun h ↦ (by decide : (3 : Fin 4) ≠ 2) (e.injective h))).mp hYB
  obtain ⟨ha₃A, hy_notA, hY_from_A⟩ := slide_reverse_data hyY ha₃Y hA₃
  have hXY : (iGraph G).Adj X Y :=
    (lem_i_claw hxX ha₁X hxa₁ hA₁ ha₃A hy_notA hya₃.symm hY_from_A
      (fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (e.injective h))).mpr (ha₁a₂.trans ha₃a₂.symm)
  exact hnotXY hXY

private def theta122IsoDiamond : theta3 1 2 2 ≃g diamondGraph where
  toFun
    | Sum.inl 0 => 1
    | Sum.inl 1 => 2
    | Sum.inr ⟨0, i⟩ => Fin.elim0 i
    | Sum.inr ⟨1, _⟩ => 0
    | Sum.inr ⟨2, _⟩ => 3
  invFun
    | 0 => Sum.inr ⟨1, ⟨0, by decide⟩⟩
    | 1 => Sum.inl 0
    | 2 => Sum.inl 1
    | 3 => Sum.inr ⟨2, ⟨0, by decide⟩⟩
  left_inv := by
    rintro (b | ⟨e, i⟩)
    · fin_cases b <;> rfl
    · fin_cases e
      · exact Fin.elim0 i
      · fin_cases i; rfl
      · fin_cases i; rfl
  right_inv := fun v ↦ by fin_cases v <;> rfl
  map_rel_iff' := fun {u v} ↦ by revert u v; decide

/-- The theta graph $\Theta\langle 1, 2, 2\rangle \cong \mathfrak{D}$ is not an $i$-graph. -/
theorem not_isIGraph_theta_1_2_2 : ¬ IsIGraph (theta3 1 2 2) :=
  fun h ↦ not_isIGraph_diamond (isIGraph_of_iso theta122IsoDiamond h)

private lemma sdiff_double_insert_erase [DecidableEq V] {X : Finset V} {x₁ x₂ y₁ y₂ : V}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∉ X) (hy₂ : y₂ ∉ X) :
    X \ insert y₁ (insert y₂ ((X.erase x₁).erase x₂)) = {x₁, x₂} ∧
    insert y₁ (insert y₂ ((X.erase x₁).erase x₂)) \ X = {y₁, y₂} := by
  have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ hy₁ (h ▸ hx₁)
  have hx₁y₂ : x₁ ≠ y₂ := fun h ↦ hy₂ (h ▸ hx₁)
  have hx₂y₁ : x₂ ≠ y₁ := fun h ↦ hy₁ (h ▸ hx₂)
  have hx₂y₂ : x₂ ≠ y₂ := fun h ↦ hy₂ (h ▸ hx₂)
  constructor
  · ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hvX, hnot⟩; by_contra h; push Not at h
      exact hnot (Or.inr (Or.inr ⟨h.2, h.1, hvX⟩))
    · rintro (rfl | rfl)
      · exact ⟨hx₁, by simp [hx₁y₁, hx₁y₂]⟩
      · exact ⟨hx₂, by simp [hx₂y₁, hx₂y₂]⟩
  · ext v; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | ⟨_, _, hvX⟩, hvnotX⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hvnotX hvX).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hy₁⟩
      · exact ⟨Or.inr (Or.inl rfl), hy₂⟩

/-- The complete bipartite graph $K_{2,3}$ is not an $i$-graph. -/
theorem not_isIGraph_completeBipartite_two_three :
    ¬ IsIGraph (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  intro hIso
  rcases isIGraph_iff.mp hIso with ⟨n, G, ⟨e⟩⟩
  let X := e (Sum.inl 0); let Y := e (Sum.inl 1)
  let A := e (Sum.inr 0); let B := e (Sum.inr 1); let C := e (Sum.inr 2)
  have hXA : (iGraph G).Adj X A := e.map_rel_iff.mpr (by simp)
  have hAY : (iGraph G).Adj A Y := e.map_rel_iff.mpr (by simp)
  have hXB : (iGraph G).Adj X B := e.map_rel_iff.mpr (by simp)
  have hBY : (iGraph G).Adj B Y := e.map_rel_iff.mpr (by simp)
  have hXC : (iGraph G).Adj X C := e.map_rel_iff.mpr (by simp)
  have hCY : (iGraph G).Adj C Y := e.map_rel_iff.mpr (by simp)
  have hnotXY : ¬ (iGraph G).Adj X Y := fun h ↦ by have := e.map_rel_iff.mp h; simp at this
  have hnotAB : ¬ (iGraph G).Adj A B := fun h ↦ by have := e.map_rel_iff.mp h; simp at this
  have hnotAC : ¬ (iGraph G).Adj A C := fun h ↦ by have := e.map_rel_iff.mp h; simp at this
  have hXY_ne : X ≠ Y := fun h ↦ by
    injection e.injective h with h0; exact (by decide : (0 : Fin 2) ≠ 1) h0
  have hAB_ne : A ≠ B := fun h ↦ by
    injection e.injective h with h0; exact (by decide : (0 : Fin 3) ≠ 1) h0
  have hAC_ne : A ≠ C := fun h ↦ by
    injection e.injective h with h0; exact (by decide : (0 : Fin 3) ≠ 2) h0
  rcases prop_i_C4struct hXA hAY hXB hBY hnotXY hnotAB hXY_ne hAB_ne with
    ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, _, hy₁, hy₂, _, _, _, _, _, _, hA₁, hB_eq, hY₁⟩
  rcases prop_i_C4struct hXA hAY hXC hCY hnotXY hnotAC hXY_ne hAC_ne with
    ⟨x₁', x₂', y₁', y₂', hx₁', hx₂', hx₁'x₂', hy₁', hy₂', hy₁'y₂', _, _, _, _, _, hA₂, hC_eq, hY₂⟩
  obtain ⟨hx1eq, hy1eq⟩ := SlideAdj.unique_witness hx₁ hy₁ hA₁ hx₁' hy₁' hA₂
  subst hx1eq hy1eq
  obtain ⟨hsX1, hsY1⟩ := sdiff_double_insert_erase hx₁ hx₂ hy₁ hy₂
  obtain ⟨hsX2, hsY2⟩ := sdiff_double_insert_erase hx₁ hx₂' hy₁ hy₂'
  rw [← hY₁] at hsX1 hsY1; rw [← hY₂] at hsX2 hsY2
  have hx2eq : x₂' = x₂ := by
    have hmem : x₂' ∈ ({x₁, x₂} : Finset (Fin n)) := by rw [← hsX1, hsX2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact (hx₁'x₂' h.symm).elim
    · exact h
  have hy2eq : y₂' = y₂ := by
    have hmem : y₂' ∈ ({y₁, y₂} : Finset (Fin n)) := by rw [← hsY1, hsY2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact (hy₁'y₂' h.symm).elim
    · exact h
  have hBC : B = C := Subtype.ext (by rw [hB_eq, hC_eq, hx2eq, hy2eq])
  injection e.injective hBC with h12
  exact (by decide : (1 : Fin 3) ≠ 2) h12

private def theta222IsoK23 : theta3 2 2 2 ≃g completeBipartiteGraph (Fin 2) (Fin 3) where
  toFun
    | Sum.inl b => Sum.inl b
    | Sum.inr ⟨e, _⟩ => Sum.inr e
  invFun
    | Sum.inl b => Sum.inl b
    | Sum.inr e => Sum.inr ⟨e, ⟨0, by fin_cases e <;> decide⟩⟩
  left_inv := by
    rintro (b | ⟨e, i⟩)
    · rfl
    · fin_cases e <;> fin_cases i <;> rfl
  right_inv := by rintro (b | e) <;> rfl
  map_rel_iff' := by
    have hno1 : ∀ x : Fin 3, ![2, 2, 2] x ≠ 1 := by decide
    rintro (b₁ | ⟨e₁, i₁⟩) (b₂ | ⟨e₂, i₂⟩)
    · fin_cases b₁ <;> fin_cases b₂ <;> simp [thetaGraph_adj_inl_inl, hno1]
    · fin_cases b₁ <;> fin_cases e₂ <;> fin_cases i₂ <;> simp [thetaGraph_adj_inl_inr]
    · fin_cases e₁ <;> fin_cases i₁ <;> fin_cases b₂ <;> simp [thetaGraph_adj_inr_inl]
    · fin_cases e₁ <;> fin_cases i₁ <;> fin_cases e₂ <;> fin_cases i₂ <;>
        simp [thetaGraph_adj_inr_inr]

/-- The theta graph $\Theta\langle 2, 2, 2\rangle \cong K_{2,3}$ is not an $i$-graph. -/
theorem not_isIGraph_theta_2_2_2 : ¬ IsIGraph (theta3 2 2 2) :=
  fun h ↦ not_isIGraph_completeBipartite_two_three (isIGraph_of_iso theta222IsoK23 h)

/-- The graph $\kappa = \Theta\langle 2, 2, 3\rangle$ is not an $i$-graph. -/
theorem not_isIGraph_kappa : ¬ IsIGraph kappaGraph := by
  intro hIso
  rcases isIGraph_iff.mp hIso with ⟨n, G, ⟨e⟩⟩
  let vX : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 3] i - 1) := Sum.inl 0
  let vY : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 3] i - 1) := Sum.inl 1
  let vA : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 3] i - 1) := Sum.inr ⟨0, ⟨0, by decide⟩⟩
  let vB : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 3] i - 1) := Sum.inr ⟨1, ⟨0, by decide⟩⟩
  let vC : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 3] i - 1) := Sum.inr ⟨2, ⟨0, by decide⟩⟩
  let vD : Fin 2 ⊕ Σ i : Fin 3, Fin (![2, 2, 3] i - 1) := Sum.inr ⟨2, ⟨1, by decide⟩⟩
  let X := e vX; let Y := e vY; let A := e vA; let B := e vB; let C := e vC; let D := e vD
  have hXA : (iGraph G).Adj X A := e.map_rel_iff.mpr (by decide)
  have hAY : (iGraph G).Adj A Y := e.map_rel_iff.mpr (by decide)
  have hXB : (iGraph G).Adj X B := e.map_rel_iff.mpr (by decide)
  have hBY : (iGraph G).Adj B Y := e.map_rel_iff.mpr (by decide)
  have hXC : (iGraph G).Adj X C := e.map_rel_iff.mpr (by decide)
  have hCD : (iGraph G).Adj C D := e.map_rel_iff.mpr (by decide)
  have hDY : (iGraph G).Adj D Y := e.map_rel_iff.mpr (by decide)
  have hnotXY : ¬ (iGraph G).Adj X Y := fun h ↦
    (by decide : ¬ kappaGraph.Adj vX vY) (e.map_rel_iff.mp h)
  have hnotAB : ¬ (iGraph G).Adj A B := fun h ↦
    (by decide : ¬ kappaGraph.Adj vA vB) (e.map_rel_iff.mp h)
  have hnotAC : ¬ (iGraph G).Adj A C := fun h ↦
    (by decide : ¬ kappaGraph.Adj vA vC) (e.map_rel_iff.mp h)
  have hnotBC : ¬ (iGraph G).Adj B C := fun h ↦
    (by decide : ¬ kappaGraph.Adj vB vC) (e.map_rel_iff.mp h)
  rcases prop_i_C4struct hXA hAY hXB hBY hnotXY hnotAB
      (fun h ↦ (by decide : vX ≠ vY) (e.injective h))
      (fun h ↦ (by decide : vA ≠ vB) (e.injective h)) with
    ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, hx₁x₂, hy₁, hy₂, _, hxy₁, hxy₂, _, _, _, hAeq, hBeq, hYeq⟩
  rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp hXC) with ⟨x₃, hx₃, y₃, hy₃, hxy₃, hCeq⟩
  obtain ⟨hy₁A, hx₁_notA, hA_back⟩ := slide_reverse_data hx₁ hy₁ hAeq
  obtain ⟨hy₂B, hx₂_notB, hB_back⟩ := slide_reverse_data hx₂ hy₂ hBeq
  have hx₁x₃ : x₁ ≠ x₃ := fun hEq ↦ hnotAC ((lem_i_claw hy₁A hx₁_notA hxy₁.symm hA_back hx₃ hy₃
    hxy₃ hCeq (fun h ↦ (by decide : vA ≠ vC) (e.injective h))).mpr hEq)
  have hx₂x₃ : x₂ ≠ x₃ := fun hEq ↦ hnotBC ((lem_i_claw hy₂B hx₂_notB hxy₂.symm hB_back hx₃ hy₃
    hxy₃ hCeq (fun h ↦ (by decide : vB ≠ vC) (e.injective h))).mpr hEq)
  have hy₃y₁ : y₃ ≠ y₁ := fun hEq ↦ A.2.1.isIndepSet
    (hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁x₃.symm, hx₃⟩)) hy₁A
    (fun h ↦ hy₁ (h ▸ hx₃)) (hEq ▸ hxy₃)
  have hy₃y₂ : y₃ ≠ y₂ := fun hEq ↦ B.2.1.isIndepSet
    (hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₂x₃.symm, hx₃⟩)) hy₂B
    (fun h ↦ hy₂ (h ▸ hx₃)) (hEq ▸ hxy₃)
  have hsub : ({x₁, x₂, y₃} : Finset (Fin n)) ⊆ C.1 \ Y.1 := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rcases hv with rfl | rfl | rfl
      · exact hCeq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁x₃, hx₁⟩)
      · exact hCeq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₂x₃, hx₂⟩)
      · exact hCeq ▸ Finset.mem_insert_self v _
    · rw [hYeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
      rcases hv with rfl | rfl | rfl
      · rintro (h | h | ⟨_, hne, _⟩)
        · exact hy₁ (h ▸ hx₁)
        · exact hy₂ (h ▸ hx₁)
        · exact hne rfl
      · rintro (h | h | ⟨hne, _, _⟩)
        · exact hy₁ (h ▸ hx₂)
        · exact hy₂ (h ▸ hx₂)
        · exact hne rfl
      · rintro (h | h | ⟨_, _, hXmem⟩)
        · exact hy₃y₁ h
        · exact hy₃y₂ h
        · exact hy₃ hXmem
  have hcard3 : ({x₁, x₂, y₃} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h ↦ hy₃ (h ▸ hx₂)
    · simp [hx₁x₂, show x₁ ≠ y₃ from fun h ↦ hy₃ (h ▸ hx₁)]
  have h3le : 3 ≤ (C.1 \ Y.1).card := hcard3 ▸ Finset.card_le_card hsub
  have hle2 : (C.1 \ Y.1).card ≤ 2 := by
    simpa using card_sdiff_le_walk_length (Walk.cons hCD (Walk.cons hDY Walk.nil))
  omega

/-- Bundled non-realizability of the diamond $\mathfrak{D}$, $K_{2,3}$, and $\kappa$. -/
theorem prop_i_diamond :
    ¬ IsIGraph diamondGraph ∧
    ¬ IsIGraph (completeBipartiteGraph (Fin 2) (Fin 3)) ∧
    ¬ IsIGraph kappaGraph :=
  ⟨not_isIGraph_diamond, not_isIGraph_completeBipartite_two_three, not_isIGraph_kappa⟩

/-- The 5-vertex seed graph (path `0-1-2` attached to triangle `2-3-4`) whose $i$-graph is the
house graph $\mathcal{H} = \Theta\langle 1, 2, 3\rangle$. -/
private def houseSeedGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(2, 4), s(3, 4)}

private lemma houseSeedGraph_adj_iff (u v : Fin 5) :
    houseSeedGraph.Adj u v ↔
      u ≠ v ∧ (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
        s(u, v) = s(2, 4) ∨ s(u, v) = s(3, 4)) := by
  unfold houseSeedGraph
  simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private instance instDecidableRelHouseSeedGraphAdj : DecidableRel houseSeedGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (houseSeedGraph_adj_iff u v).symm

private lemma houseSeedGraph_indepDominationNumber : houseSeedGraph.indepDominationNumber = 2 := by
  apply le_antisymm
  · exact SimpleGraph.indepDominationNumber_le_of_isIndepDominatingSet
      (S := ({0, 2} : Finset (Fin 5))) (by decide)
  · rw [SimpleGraph.le_indepDominationNumber_iff]
    exact (by decide : ∀ T : Finset (Fin 5),
      houseSeedGraph.IsIndepDominatingSet (T : Set (Fin 5)) → 2 ≤ T.card)

private lemma houseSeedGraph_iSets_mem (X : Finset (Fin 5)) :
    (houseSeedGraph.IsIndepDominatingSet (X : Set (Fin 5)) ∧ X.card = 2) ↔
      X = {0, 3} ∨ X = {0, 4} ∨ X = {0, 2} ∨ X = {1, 3} ∨ X = {1, 4} := by
  exact (by decide : ∀ T : Finset (Fin 5),
    (houseSeedGraph.IsIndepDominatingSet (T : Set (Fin 5)) ∧ T.card = 2) ↔
      T = {0, 3} ∨ T = {0, 4} ∨ T = {0, 2} ∨ T = {1, 3} ∨ T = {1, 4}) X

/-- The house graph $\mathcal{H} = \Theta\langle 1, 2, 3\rangle$ is an $i$-graph. -/
theorem prop_i_house : IsIGraph houseGraph := by
  let S03 : ISet houseSeedGraph :=
    ⟨{0, 3}, by decide, by simp [houseSeedGraph_indepDominationNumber]⟩
  let S04 : ISet houseSeedGraph :=
    ⟨{0, 4}, by decide, by simp [houseSeedGraph_indepDominationNumber]⟩
  let S02 : ISet houseSeedGraph :=
    ⟨{0, 2}, by decide, by simp [houseSeedGraph_indepDominationNumber]⟩
  let S13 : ISet houseSeedGraph :=
    ⟨{1, 3}, by decide, by simp [houseSeedGraph_indepDominationNumber]⟩
  let S14 : ISet houseSeedGraph :=
    ⟨{1, 4}, by decide, by simp [houseSeedGraph_indepDominationNumber]⟩
  let toF : (Fin 2 ⊕ Σ e : Fin 3, Fin (![1, 2, 3] e - 1)) → ISet houseSeedGraph
    | Sum.inl 0 => S03
    | Sum.inl 1 => S04
    | Sum.inr ⟨0, i⟩ => Fin.elim0 i
    | Sum.inr ⟨1, _⟩ => S02
    | Sum.inr ⟨2, ⟨0, _⟩⟩ => S13
    | Sum.inr ⟨2, ⟨1, _⟩⟩ => S14
  let invF : ISet houseSeedGraph → (Fin 2 ⊕ Σ e : Fin 3, Fin (![1, 2, 3] e - 1)) := fun X ↦
    if X.1 = {0, 3} then Sum.inl 0
    else if X.1 = {0, 4} then Sum.inl 1
    else if X.1 = {0, 2} then Sum.inr ⟨1, ⟨0, by decide⟩⟩
    else if X.1 = {1, 3} then Sum.inr ⟨2, ⟨0, by decide⟩⟩
    else Sum.inr ⟨2, ⟨1, by decide⟩⟩
  refine isIGraph_iff.mpr ⟨5, houseSeedGraph, ⟨{
    toFun := toF
    invFun := invF
    left_inv := by
      rintro (b | ⟨e, i⟩)
      · fin_cases b <;> decide
      · fin_cases e
        · exact Fin.elim0 i
        · fin_cases i; decide
        · fin_cases i <;> decide
    right_inv := by
      intro X
      have hX := (houseSeedGraph_iSets_mem X.1).mp
        ⟨X.2.1, X.2.2.trans houseSeedGraph_indepDominationNumber⟩
      ext1
      rcases hX with h | h | h | h | h <;> (simp only [invF, h]; decide)
    map_rel_iff' := by
      intro u v
      have hcardEq : ∀ A B : ISet houseSeedGraph,
          (iGraph houseSeedGraph).Adj A B ↔ (A.1 \ B.1).card = 1 := fun A B ↦ by
        rw [iGraph_adj]
        exact slideAdj_iff_card_sdiff_one_of_isIndepDominatingSet A.2.1 B.2.1
          (A.2.2.trans B.2.2.symm)
      rw [hcardEq]
      have hdec : ∀ a b : Fin 2 ⊕ Σ e : Fin 3, Fin (![1, 2, 3] e - 1),
          ((toF a).1 \ (toF b).1).card = 1 ↔ houseGraph.Adj a b := by decide
      exact hdec u v
  }⟩⟩

/-! ## Maximal-Clique Replacement and Induced Subgraph Closure -/

/-- The graph obtained from `H` by adding a new vertex `none` adjacent to precisely `some u`
for `u ∈ K`. -/
def addVertexAdjTo (H : SimpleGraph U) (K : Finset U) : SimpleGraph (Option U) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some y => y ∈ K
    | some x, none => x ∈ K
    | some x, some y => H.Adj x y
  symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact H.loopless.irrefl x h⟩

lemma addVertexAdjTo_def (H : SimpleGraph U) (K : Finset U) :
    (addVertexAdjTo H K).Adj = fun u v ↦
      match u, v with
      | none, none => False
      | none, some y => y ∈ K
      | some x, none => x ∈ K
      | some x, some y => H.Adj x y := by
  rfl

lemma addVertexAdjTo_adj_none_none {H : SimpleGraph U} {K : Finset U} :
    ¬ (addVertexAdjTo H K).Adj none none :=
  id

@[simp]
lemma addVertexAdjTo_adj_none_some {H : SimpleGraph U} {K : Finset U} (y : U) :
    (addVertexAdjTo H K).Adj none (some y) ↔ y ∈ K :=
  Iff.rfl

@[simp]
lemma addVertexAdjTo_adj_some_none {H : SimpleGraph U} {K : Finset U} (x : U) :
    (addVertexAdjTo H K).Adj (some x) none ↔ x ∈ K :=
  Iff.rfl

@[simp]
lemma addVertexAdjTo_adj_some_some {H : SimpleGraph U} {K : Finset U} (x y : U) :
    (addVertexAdjTo H K).Adj (some x) (some y) ↔ H.Adj x y :=
  Iff.rfl

/-- Every finite nonempty complete graph is an $i$-graph (realized by itself). -/
theorem isIGraph_top [Finite W] [Nonempty W] : IsIGraph (⊤ : SimpleGraph W) := by
  classical
  have hi : (⊤ : SimpleGraph W).indepDominationNumber = 1 := SimpleGraph.indepDominationNumber_top
  refine isIGraph_of_finite_seed (⊤ : SimpleGraph W) {
    toFun := fun w ↦ ⟨{w},
      by
        rw [Finset.coe_singleton, SimpleGraph.isIndepDominatingSet_singleton_iff]
        exact SimpleGraph.closedNeighborSet_top w,
      by simp [hi]⟩
    invFun := fun X ↦ (Finset.card_eq_one.mp (X.2.2.trans hi)).choose
    left_inv := fun w ↦ by
      have hspec := (Finset.card_eq_one.mp (by simp : ({w} : Finset W).card = 1)).choose_spec
      exact (Finset.singleton_injective hspec).symm
    right_inv := fun X ↦ Subtype.ext (Finset.card_eq_one.mp (X.2.2.trans hi)).choose_spec.symm
    map_rel_iff' := fun {u v} ↦ by
      simp only [iGraph_adj, Equiv.coe_fn_mk, SimpleGraph.top_adj, slideAdj_iff_insert_erase]
      constructor
      · rintro ⟨x, hx, y, hy, _, hEq⟩
        simp only [Finset.mem_singleton] at hx hy; subst hx
        have : y ∈ ({v} : Finset W) := hEq ▸ Finset.mem_insert_self y _
        rw [Finset.mem_singleton] at this; subst this
        exact Ne.symm hy
      · intro huv
        exact ⟨u, Finset.mem_singleton_self u, v, by simp [Ne.symm huv], huv, by simp⟩
  }

/-- Auxiliary graph on `Option V` adding a new vertex `none` adjacent precisely to `some v` for
`v ∉ S`. Shared by the Maximal Clique Replacement Lemma and the Deletion Lemma. -/
private def addVertexAdjOutside (G : SimpleGraph V) (S : Finset V) : SimpleGraph (Option V) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some y => y ∉ S
    | some x, none => x ∉ S
    | some x, some y => G.Adj x y
  symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.loopless.irrefl x h⟩

private lemma addVertexAdjOutside_isIndepSet_insert_none [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (addVertexAdjOutside G S).IsIndepSet
      ((insert none (S.image some) : Finset (Option V)) : Set (Option V)) := by
  intro a ha b hb hab hadj
  simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
    Finset.mem_coe] at ha hb
  rcases ha with rfl | ⟨u, hu, rfl⟩
  · rcases hb with rfl | ⟨v, hv, rfl⟩
    · exact hab rfl
    · exact hadj hv
  · rcases hb with rfl | ⟨v, hv, rfl⟩
    · exact hadj hu
    · exact hS hu hv (fun h ↦ hab (congrArg some h)) hadj

private lemma addVertexAdjOutside_isIndepDominatingSet_of_mem_none [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    {T : Finset (Option V)}
    (hT : (addVertexAdjOutside G S).IsIndepDominatingSet (T : Set (Option V)))
    (hnone : none ∈ T) :
    T = insert none (S.image some) := by
  have hsub : T ⊆ insert none (S.image some) := by
    intro a ha
    cases a with
    | none => exact Finset.mem_insert_self none _
    | some v =>
      by_contra hnot
      have hvS : v ∉ S := fun hv ↦
        hnot (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hv))
      exact hT.isIndepSet ha hnone (by simp) hvS
  have hmax := (SimpleGraph.isIndepDominatingSet_iff_maximal_isIndepSet _ _).mp hT
  have hrev := hmax.le_of_ge (addVertexAdjOutside_isIndepSet_insert_none hS)
    (Finset.coe_subset.mpr hsub)
  exact Finset.Subset.antisymm hsub (Finset.coe_subset.mp hrev)

private lemma addVertexAdjOutside_isIndepDominatingSet_insert_none [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (addVertexAdjOutside G S).IsIndepDominatingSet
      ((insert none (S.image some) : Finset (Option V)) : Set (Option V)) := by
  refine (SimpleGraph.isIndepDominatingSet_iff _ _).mpr
    ⟨addVertexAdjOutside_isIndepSet_insert_none hS, ?_⟩
  rw [SimpleGraph.isDominatingSet_iff]
  rintro (_ | v) hv
  · exact (hv (Finset.mem_coe.mpr (Finset.mem_insert_self none _))).elim
  · have hvS : v ∉ S := fun h ↦
      hv (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some h)))
    exact ⟨none, Finset.mem_coe.mpr (Finset.mem_insert_self none _), hvS⟩

private lemma addVertexAdjOutside_isIndepDominatingSet_image_some [DecidableEq V]
    {G : SimpleGraph V} {S X : Finset V} :
    (addVertexAdjOutside G S).IsIndepDominatingSet
      ((X.image some : Finset (Option V)) : Set (Option V)) ↔
      G.IsIndepDominatingSet (X : Set V) ∧ ¬ X ⊆ S := by
  rw [SimpleGraph.isIndepDominatingSet_iff, SimpleGraph.isIndepDominatingSet_iff,
    SimpleGraph.isDominatingSet_iff, SimpleGraph.isDominatingSet_iff]
  constructor
  · rintro ⟨hind, hdom⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u hu v hv huv hadj
      exact hind (Finset.mem_coe.mpr (Finset.mem_image_of_mem some hu))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem some hv))
        (fun h ↦ huv (Option.some.inj h)) hadj
    · intro u huX
      rcases hdom (some u) (by simpa using huX) with ⟨w, hw, huw⟩
      simp only [Finset.mem_coe, Finset.mem_image] at hw
      rcases hw with ⟨v, hvX, rfl⟩
      exact ⟨v, hvX, huw⟩
    · intro hsub
      rcases hdom none (by simp) with ⟨w, hw, hnw⟩
      simp only [Finset.mem_coe, Finset.mem_image] at hw
      rcases hw with ⟨v, hvX, rfl⟩
      exact hnw (hsub hvX)
  · rintro ⟨⟨hind, hdom⟩, hnsub⟩
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab hadj
      simp only [Finset.mem_coe, Finset.mem_image] at ha hb
      rcases ha with ⟨u, huX, rfl⟩; rcases hb with ⟨v, hvX, rfl⟩
      exact hind huX hvX (fun h ↦ hab (congrArg some h)) hadj
    · rintro (_ | u) hu
      · obtain ⟨v, hvX, hvS⟩ := Finset.not_subset.mp hnsub
        exact ⟨some v, Finset.mem_coe.mpr (Finset.mem_image_of_mem some hvX), hvS⟩
      · have huX : u ∉ X := fun h ↦ hu (Finset.mem_coe.mpr (Finset.mem_image_of_mem some h))
        rcases hdom u huX with ⟨v, hvX, huv⟩
        exact ⟨some v, Finset.mem_coe.mpr (Finset.mem_image_of_mem some hvX), huv⟩

private lemma exists_image_some_of_notMem_none [DecidableEq V] {T : Finset (Option V)}
    (hnone : none ∉ T) : ∃ X : Finset V, T = X.image some := by
  refine ⟨T.biUnion Option.toFinset, ?_⟩
  ext a; cases a with
  | none => simp [hnone]
  | some v =>
    simp only [Finset.mem_image, Finset.mem_biUnion, Option.mem_toFinset]
    constructor
    · intro hv; exact ⟨v, ⟨some v, hv, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨_ | u, hu, hwu⟩, hvw⟩
      · simp at hwu
      · cases Option.some.inj hwu; cases Option.some.inj hvw; exact hu

private lemma slideAdj_addVertexAdjOutside_image_some [DecidableEq V] {G : SimpleGraph V}
    {S X Y : Finset V} :
    SlideAdj (addVertexAdjOutside G S) (X.image some) (Y.image some) ↔ SlideAdj G X Y := by
  simp only [slideAdj_iff_insert_erase]
  constructor
  · rintro ⟨a, ha, b, hb, hadj, hEq⟩
    simp only [Finset.mem_image] at ha; rcases ha with ⟨x, hxX, rfl⟩
    cases b with
    | none =>
      have : (none : Option V) ∈ Y.image some := hEq ▸ Finset.mem_insert_self none _
      simp at this
    | some y =>
      refine ⟨x, hxX, y, fun h ↦ hb (Finset.mem_image_of_mem some h), hadj, ?_⟩
      ext z; simpa [Finset.mem_image, Finset.mem_insert, Finset.mem_erase] using
        Finset.ext_iff.mp hEq (some z)
  · rintro ⟨x, hxX, y, hyX, hadj, hEq⟩
    refine ⟨some x, Finset.mem_image_of_mem some hxX, some y, by simpa using hyX, hadj, ?_⟩
    ext a; cases a with
    | none => simp
    | some z =>
      simpa [Finset.mem_image, Finset.mem_insert, Finset.mem_erase] using Finset.ext_iff.mp hEq z

private lemma card_sdiff_insert_none_eq_one_iff [DecidableEq V] (S Y : Finset V) :
    (insert (none : Option V) (S.image some) \ Y.image some).card = 1 ↔ S ⊆ Y := by
  have hsd : insert (none : Option V) (S.image some) \ Y.image some =
      insert none ((S \ Y).image some) := by
    ext a; cases a <;> simp
  rw [hsd, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective _)]
  simp [Finset.sdiff_eq_empty_iff_subset]

/-- Max Clique Replacement Lemma: adding a new vertex adjacent to every vertex of a nonempty
maximal clique of an $i$-graph produces another $i$-graph. -/
theorem lem_i_cliqueRep {H : SimpleGraph U} (hH : IsIGraph H) {K : Finset U}
    (hK_ne : K.Nonempty) (hK_max : Maximal H.IsClique (K : Set U)) :
    IsIGraph (addVertexAdjTo H K) := by
  classical
  rcases isIGraph_iff.mp hH with ⟨n, G, ⟨e⟩⟩
  let K' : Finset (ISet G) := K.image e
  have hK'_ne : K'.Nonempty := hK_ne.image e
  have hK'_max : Maximal (iGraph G).IsClique (K' : Set (ISet G)) := by
    have himg : (K' : Set (ISet G)) = e '' (K : Set U) := by simp [K']
    rw [himg, maximal_isClique_iff]
    have hK_iff := maximal_isClique_iff.mp hK_max
    refine ⟨?_, fun X hXnot ↦ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      exact e.map_rel_iff.mpr (hK_iff.1 hu hv (fun h ↦ huv (congrArg e h)))
    · obtain ⟨u, huK, hnotadj⟩ := hK_iff.2 (e.symm X)
        (fun h ↦ hXnot ⟨e.symm X, h, e.apply_symm_apply X⟩)
      exact ⟨e u, ⟨u, huK, rfl⟩, fun hadj ↦ hnotadj
        (e.map_rel_iff.mp (show (iGraph G).Adj (e (e.symm X)) (e u) by simpa using hadj))⟩
  have hAddIso : addVertexAdjTo H K ≃g addVertexAdjTo (iGraph G) K' := {
    toEquiv := Equiv.optionCongr e.toEquiv
    map_rel_iff' := by
      rintro (_ | x) (_ | y)
      · simp
      · simp [K']
      · simp [K']
      · exact e.map_rel_iff
  }
  suffices h : IsIGraph (addVertexAdjTo (iGraph G) K') from isIGraph_of_iso hAddIso.symm h
  by_cases hk0 : G.indepDominationNumber = 0
  · have hempty : IsEmpty (Fin n) := (SimpleGraph.indepDominationNumber_eq_zero_iff G).mp hk0
    have hEqAll : ∀ X Y : ISet G, X = Y := fun X Y ↦ Subtype.ext (by ext v; exact hempty.elim v)
    obtain ⟨Z₀, hZ₀K⟩ := hK'_ne
    have htopIso : addVertexAdjTo (iGraph G) K' ≃g (⊤ : SimpleGraph (Option (ISet G))) := {
      toEquiv := Equiv.refl _
      map_rel_iff' := by
        rintro (_ | X) (_ | Y)
        · simp
        · simp [hEqAll Z₀ Y ▸ hZ₀K]
        · simp [hEqAll Z₀ X ▸ hZ₀K]
        · simp [hEqAll X Y]
    }
    have : Nonempty (Option (ISet G)) := ⟨none⟩
    exact isIGraph_of_iso htopIso.symm isIGraph_top
  · have hk_pos : 1 ≤ G.indepDominationNumber := Nat.one_le_iff_ne_zero.mpr hk0
    have hS_exists : ∃ S : Finset (Fin n),
        G.IsIndepSet (S : Set (Fin n)) ∧ S.card = G.indepDominationNumber - 1 ∧
        ∀ X : ISet G, S ⊆ X.1 ↔ X ∈ K' := by
      by_cases hcard1 : K'.card = 1
      · obtain ⟨X₀, hK'eq⟩ := Finset.card_eq_one.mp hcard1
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [X₀.2.2]; omega : 0 < X₀.1.card)
        refine ⟨X₀.1.erase v₀, X₀.2.1.isIndepSet.mono (by simp),
          by rw [Finset.card_erase_of_mem hv₀, X₀.2.2], fun X ↦ ?_⟩
        rw [hK'eq, Finset.mem_singleton]
        refine ⟨fun hsub ↦ ?_, fun h ↦ h ▸ Finset.erase_subset v₀ X₀.1⟩
        by_contra hne
        have hsd1 : (X₀.1 \ X.1).card = 1 := by
          have h1 : X₀.1 \ X.1 ⊆ {v₀} := fun u hu ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_singleton] at hu ⊢
            by_contra huv; exact hu.2 (hsub (Finset.mem_erase.mpr ⟨huv, hu.1⟩))
          have hle1 : (X₀.1 \ X.1).card ≤ 1 := by simpa using Finset.card_le_card h1
          have hne0 : (X₀.1 \ X.1).card ≠ 0 := fun h0 ↦
            hne (Subtype.ext (Finset.eq_of_subset_of_card_le
              (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
              (by rw [X₀.2.2, X.2.2]))).symm
          omega
        have hadj : (iGraph G).Adj X₀ X := iGraph_adj.mpr
          (slideAdj_of_card_sdiff_one_of_isIndepDominatingSet X₀.2.1 X.2.1
            (X₀.2.2.trans X.2.2.symm) hsd1)
        obtain ⟨Y, hYK, hnotadj⟩ := (maximal_isClique_iff.mp hK'_max).2 X (by simp [hK'eq, hne])
        rw [Finset.mem_coe, hK'eq, Finset.mem_singleton] at hYK; subst hYK
        exact hnotadj hadj.symm
      · have hcard2 : 1 < K'.card := by have := Finset.card_pos.mpr hK'_ne; omega
        obtain ⟨X₁, hX₁K, X₂, hX₂K, hX₁₂⟩ := Finset.one_lt_card.mp hcard2
        rcases slideAdj_iff_insert_erase.mp (iGraph_adj.mp (hK'_max.prop hX₁K hX₂K hX₁₂)) with
          ⟨x₁, hx₁, x₂, hx₂, hx₁₂, hX₂eq⟩
        let S : Finset (Fin n) := X₁.1.erase x₁
        have hS_sub_K' : ∀ X ∈ K', S ⊆ X.1 := by
          intro X hXK
          by_cases hX1 : X = X₁
          · rw [hX1]; exact Finset.erase_subset x₁ X₁.1
          · by_cases hX2 : X = X₂
            · subst hX2; rw [hX₂eq]; exact Finset.subset_insert x₂ S
            · rcases slideAdj_iff_insert_erase.mp
                (iGraph_adj.mp (hK'_max.prop hX₂K hXK (Ne.symm hX2))) with
                ⟨a, ha2, b, hb2, hab, hXeq⟩
              have ha_eq : x₂ = a :=
                (lem_i_claw hx₁ hx₂ hx₁₂ hX₂eq ha2 hb2 hab hXeq (Ne.symm hX1)).mp
                  (hK'_max.prop hX₁K hXK (Ne.symm hX1))
              subst ha_eq
              rw [hXeq, hX₂eq, Finset.erase_insert (fun h ↦ hx₂ (Finset.mem_of_mem_erase h))]
              exact Finset.subset_insert b S
        refine ⟨S, X₁.2.1.isIndepSet.mono (by simp [S]),
          by rw [Finset.card_erase_of_mem hx₁, X₁.2.2], fun X ↦ ⟨fun hSX ↦ ?_, hS_sub_K' X⟩⟩
        by_contra hXnotK
        obtain ⟨Y, hYK, hnotadj⟩ := (maximal_isClique_iff.mp hK'_max).2 X hXnotK
        have hsdiff1 : (X.1 \ Y.1).card = 1 := by
          have hinter := Finset.card_le_card (Finset.subset_inter hSX (hS_sub_K' Y hYK))
          rw [Finset.card_erase_of_mem hx₁, X₁.2.2] at hinter
          have hsum := Finset.card_sdiff_add_card_inter X.1 Y.1
          have hne0 : (X.1 \ Y.1).card ≠ 0 := fun h0 ↦ hXnotK
            (Subtype.ext (Finset.eq_of_subset_of_card_le
              (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
              (by rw [X.2.2, Y.2.2])) ▸ hYK)
          rw [X.2.2] at hsum; omega
        exact hnotadj (iGraph_adj.mpr (slideAdj_of_card_sdiff_one_of_isIndepDominatingSet
          X.2.1 Y.2.1 (X.2.2.trans Y.2.2.symm) hsdiff1))
    rcases hS_exists with ⟨S, hSind, hScard, hS_iff⟩
    let G' := addVertexAdjOutside G S
    let T₀ : Finset (Option (Fin n)) := insert none (S.image some)
    have hT₀_indDom := addVertexAdjOutside_isIndepDominatingSet_insert_none hSind
    have hT₀_card : T₀.card = G.indepDominationNumber := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective _), hScard]
      omega
    have hiG' : G'.indepDominationNumber = G.indepDominationNumber := by
      apply le_antisymm
      · exact hT₀_card ▸ SimpleGraph.indepDominationNumber_le_of_isIndepDominatingSet hT₀_indDom
      · rw [SimpleGraph.le_indepDominationNumber_iff]
        intro T hT
        by_cases hnone : none ∈ T
        · rw [addVertexAdjOutside_isIndepDominatingSet_of_mem_none hSind hT hnone, hT₀_card]
        · obtain ⟨X, rfl⟩ := exists_image_some_of_notMem_none hnone
          rw [Finset.card_image_of_injective _ (Option.some_injective _)]
          exact SimpleGraph.indepDominationNumber_le_of_isIndepDominatingSet
            (addVertexAdjOutside_isIndepDominatingSet_image_some.mp hT).1
    have hX_not_sub : ∀ X : ISet G, ¬ X.1 ⊆ S := fun X hsub ↦ by
      have := Finset.card_le_card hsub; rw [X.2.2, hScard] at this; omega
    let toF : Option (ISet G) → ISet G'
      | none => ⟨T₀, hT₀_indDom, hT₀_card.trans hiG'.symm⟩
      | some X => ⟨X.1.image some,
          addVertexAdjOutside_isIndepDominatingSet_image_some.mpr ⟨X.2.1, hX_not_sub X⟩,
          by rw [Finset.card_image_of_injective _ (Option.some_injective _), X.2.2, hiG']⟩
    have hbij : Function.Bijective toF := by
      refine ⟨?_, ?_⟩
      · rintro (_ | X) (_ | Y) hEq
        · rfl
        · exfalso; have := congrArg (fun Z : ISet G' ↦ none ∈ Z.1) hEq; simp [toF, T₀] at this
        · exfalso; have := congrArg (fun Z : ISet G' ↦ none ∈ Z.1) hEq; simp [toF, T₀] at this
        · congr 1; apply Subtype.ext; ext v
          have := Finset.ext_iff.mp (congrArg Subtype.val hEq) (some v)
          simpa [toF] using this
      · intro T
        by_cases hnone : none ∈ T.1
        · exact ⟨none, Subtype.ext
            (addVertexAdjOutside_isIndepDominatingSet_of_mem_none hSind T.2.1 hnone).symm⟩
        · obtain ⟨X, hXeq⟩ := exists_image_some_of_notMem_none hnone
          have hXdom := (addVertexAdjOutside_isIndepDominatingSet_image_some.mp (hXeq ▸ T.2.1)).1
          have hXcard : X.card = G.indepDominationNumber := by
            have := T.2.2
            rw [hXeq, Finset.card_image_of_injective _ (Option.some_injective _), hiG'] at this
            exact this
          exact ⟨some ⟨X, hXdom, hXcard⟩, Subtype.ext hXeq.symm⟩
    have hnone_adj : ∀ X : ISet G, (iGraph G').Adj (toF none) (toF (some X)) ↔ X ∈ K' := by
      intro X
      rw [iGraph_adj, slideAdj_iff_card_sdiff_one_of_isIndepDominatingSet (toF none).2.1
        (toF (some X)).2.1 ((toF none).2.2.trans (toF (some X)).2.2.symm), ← hS_iff X]
      exact card_sdiff_insert_none_eq_one_iff S X.1
    refine isIGraph_of_finite_seed G' {
      toEquiv := Equiv.ofBijective toF hbij
      map_rel_iff' := by
        rintro (_ | X) (_ | Y)
        · simp [toF]
        · simpa using hnone_adj Y
        · rw [addVertexAdjTo_adj_some_none, Equiv.ofBijective_apply, Equiv.ofBijective_apply,
            SimpleGraph.adj_comm, hnone_adj X]
        · simp only [addVertexAdjTo_adj_some_some, Equiv.ofBijective_apply, toF, iGraph_adj]
          exact slideAdj_addVertexAdjOutside_image_some
    }

private lemma isIGraph_delete_one {n : ℕ} (G : SimpleGraph (Fin n)) (X₀ : ISet G)
    (hother : ∃ Y : ISet G, Y ≠ X₀) :
    IsIGraph ((iGraph G).induce {X : ISet G | X ≠ X₀}) := by
  classical
  let G' := addVertexAdjOutside G X₀.1
  let T₀ : Finset (Option (Fin n)) := insert none (X₀.1.image some)
  have hT₀_card : T₀.card = G.indepDominationNumber + 1 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective _), X₀.2.2]
  have hnot_sub_iff : ∀ X : ISet G, ¬ X.1 ⊆ X₀.1 ↔ X ≠ X₀ := fun X ↦
    ⟨fun hnsub hEq ↦ hnsub (hEq ▸ Finset.Subset.refl _),
     fun hne hsub ↦ hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [X.2.2, X₀.2.2])))⟩
  obtain ⟨Y₀, hY₀_ne⟩ := hother
  have hY₀_indDom : G'.IsIndepDominatingSet ((Y₀.1.image some : Finset (Option (Fin n))) : Set _) :=
    addVertexAdjOutside_isIndepDominatingSet_image_some.mpr
      ⟨Y₀.2.1, (hnot_sub_iff Y₀).mpr hY₀_ne⟩
  have hiG' : G'.indepDominationNumber = G.indepDominationNumber := by
    apply le_antisymm
    · calc G'.indepDominationNumber
          ≤ (Y₀.1.image some).card :=
            SimpleGraph.indepDominationNumber_le_of_isIndepDominatingSet hY₀_indDom
        _ = G.indepDominationNumber := by
            rw [Finset.card_image_of_injective _ (Option.some_injective _), Y₀.2.2]
    · rw [SimpleGraph.le_indepDominationNumber_iff]
      intro T hT
      by_cases hnone : none ∈ T
      · rw [addVertexAdjOutside_isIndepDominatingSet_of_mem_none X₀.2.1.isIndepSet hT hnone,
          hT₀_card]
        omega
      · obtain ⟨X, rfl⟩ := exists_image_some_of_notMem_none hnone
        rw [Finset.card_image_of_injective _ (Option.some_injective _)]
        exact SimpleGraph.indepDominationNumber_le_of_isIndepDominatingSet
          (addVertexAdjOutside_isIndepDominatingSet_image_some.mp hT).1
  let toF : {X : ISet G // X ≠ X₀} → ISet G' := fun X ↦
    ⟨X.1.1.image some,
      addVertexAdjOutside_isIndepDominatingSet_image_some.mpr
        ⟨X.1.2.1, (hnot_sub_iff X.1).mpr X.2⟩,
      by rw [Finset.card_image_of_injective _ (Option.some_injective _), X.1.2.2, hiG']⟩
  have hbij : Function.Bijective toF := by
    refine ⟨fun X Y hEq ↦ ?_, fun T ↦ ?_⟩
    · apply Subtype.ext; apply Subtype.ext; ext v
      have := Finset.ext_iff.mp (congrArg Subtype.val hEq) (some v)
      simpa [toF] using this
    · have hnone : none ∉ T.1 := fun hn ↦ by
        have hEq := addVertexAdjOutside_isIndepDominatingSet_of_mem_none X₀.2.1.isIndepSet T.2.1 hn
        have hcard := T.2.2; rw [hEq, hT₀_card, hiG'] at hcard; omega
      obtain ⟨X, hXeq⟩ := exists_image_some_of_notMem_none hnone
      have hXpair := addVertexAdjOutside_isIndepDominatingSet_image_some.mp (hXeq ▸ T.2.1)
      have hXcard : X.card = G.indepDominationNumber := by
        have := T.2.2
        rw [hXeq, Finset.card_image_of_injective _ (Option.some_injective _), hiG'] at this
        exact this
      let Xsub : ISet G := ⟨X, hXpair.1, hXcard⟩
      exact ⟨⟨Xsub, (hnot_sub_iff Xsub).mp hXpair.2⟩, Subtype.ext hXeq.symm⟩
  refine isIGraph_of_finite_seed G' {
    toEquiv := Equiv.ofBijective toF hbij
    map_rel_iff' := fun {X Y} ↦ by
      simp only [Equiv.ofBijective_apply, toF, iGraph_adj, SimpleGraph.induce_adj]
      exact slideAdj_addVertexAdjOutside_image_some
  }

private lemma isIGraph_induce_of_card_compl :
    ∀ (m : ℕ) {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W},
      IsIGraph H → ∀ {S : Finset W}, S.Nonempty →
      (Finset.univ \ S).card = m → IsIGraph (H.induce (S : Set W))
  | 0, W, _, _, H, hH, S, _, hm => by
    have hSuniv : ∀ u : W, u ∈ S := fun u ↦ by
      by_contra hnot
      have hpos := Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩⟩
      omega
    exact isIGraph_of_iso {
      toFun := fun u ↦ ⟨u, hSuniv u⟩, invFun := Subtype.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl } hH
  | m + 1, W, _, _, H, hH, S, hS, hm => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    obtain ⟨y, hyS⟩ := hS
    have hyx : y ≠ x := fun h ↦ hxS (h ▸ hyS)
    rcases isIGraph_iff.mp hH with ⟨n, G, ⟨e⟩⟩
    have hdel : IsIGraph ((iGraph G).induce {Z : ISet G | Z ≠ e x}) :=
      isIGraph_delete_one G (e x) ⟨e y, fun h ↦ hyx (e.injective h)⟩
    let eDel : H.induce {u : W | u ≠ x} ≃g (iGraph G).induce {Z : ISet G | Z ≠ e x} := {
      toFun := fun u ↦ ⟨e u.1, fun h ↦ u.2 (e.injective h)⟩
      invFun := fun Z ↦ ⟨e.symm Z.1, fun h ↦ Z.2 (by rw [← e.apply_symm_apply Z.1, h])⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun Z ↦ Subtype.ext (e.apply_symm_apply Z.1)
      map_rel_iff' := fun {u v} ↦ e.map_rel_iff
    }
    let S' : Finset {u : W // u ≠ x} := Finset.univ.filter (fun u ↦ u.1 ∈ S)
    have hcard_compl' : (Finset.univ \ S').card = m := by
      have hbij : (Finset.univ \ S').card = ((Finset.univ \ S).erase x).card := by
        apply Finset.card_bij (fun u _ ↦ u.1)
        · intro u hu
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S', Finset.mem_filter] at hu
          exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u.1, hu⟩⟩
        · intro _ _ _ _ hEq; exact Subtype.ext hEq
        · intro v hv
          rw [Finset.mem_erase, Finset.mem_sdiff] at hv
          exact ⟨⟨v, hv.1⟩, by simp [S', hv.2.2], rfl⟩
      rw [hbij, Finset.card_erase_of_mem hx, hm]; omega
    have hIH := isIGraph_induce_of_card_compl m (isIGraph_of_iso eDel.symm hdel)
      ⟨⟨y, hyx⟩, by simp [S', hyS]⟩ hcard_compl'
    exact isIGraph_of_iso {
      toFun := fun u ↦ ⟨u.1.1, by simpa [S'] using u.2⟩
      invFun := fun u ↦ ⟨⟨u.1, fun h ↦ hxS (h ▸ u.2)⟩, by simp [S']⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl } hIH

/-- Deletion Lemma: every nonempty induced subgraph of an $i$-graph is an $i$-graph. -/
theorem lem_i_inducedI {H : SimpleGraph U} (hH : IsIGraph H) {S : Set U} (hS : S.Nonempty) :
    IsIGraph (H.induce S) := by
  classical
  rcases isIGraph_iff.mp hH with ⟨n, G, ⟨e⟩⟩
  have : Fintype U := Fintype.ofEquiv (ISet G) e.toEquiv.symm
  let Sfin : Finset U := S.toFinset
  have hSfin_ne : Sfin.Nonempty := by obtain ⟨u, hu⟩ := hS; exact ⟨u, Set.mem_toFinset.mpr hu⟩
  rw [← Set.coe_toFinset S]
  exact isIGraph_induce_of_card_compl (Finset.univ \ Sfin).card hH hSfin_ne rfl

/-- If a nonempty graph `H` is not an $i$-graph and embeds as an induced subgraph into `H'`, then
`H'` is not an $i$-graph. -/
theorem coro_i_notInduced [Nonempty U] {H : SimpleGraph U} {H' : SimpleGraph W}
    (hH : ¬ IsIGraph H) (hEmb : Nonempty (H ↪g H')) : ¬ IsIGraph H' := by
  intro hH'
  obtain ⟨f⟩ := hEmb
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hInd : IsIGraph (H'.induce (Set.range f)) := lem_i_inducedI hH' ⟨f u₀, u₀, rfl⟩
  let e : H ≃g H'.induce (Set.range f) := {
    toEquiv := Equiv.ofBijective (fun u ↦ ⟨f u, u, rfl⟩)
      ⟨fun u v h ↦ f.injective (congrArg Subtype.val h),
       fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
    map_rel_iff' := fun {u v} ↦ f.map_rel_iff
  }
  exact hH (isIGraph_of_iso e.symm hInd)

end

end Papers.arxiv_2305_17814
