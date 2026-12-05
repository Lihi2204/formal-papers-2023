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

public import Papers.arxiv_2310_12283.DoubleWheelAdditions

/-!
# Vertex $4$-Splits of $K_6 \setminus e$ and $K_6$

This module formalizes the $(K_{3,3}+v)$-minor obstruction for vertex $4$-splits of
$K_6 \setminus e$ and $K_6$ under standard Lean axioms (Section 3, `\label{lem3.14}` and
`\label{lem3.15}` of Wei–Xu–Yang–Zhang, `arXiv:2310.12283`):

1. **`lem3_14_isMinor_k33PlusV_of_isFourSplit_k6MinusEdge`**: every $4$-split
   of `k6MinusEdge` ($K_6 \setminus e$) contains `k33PlusV` as a minor.
2. **`lem3_15_isMinor_k33PlusV_of_isFourSplit_completeGraph_fin6`**: every
   $4$-split of `completeGraph (Fin 6)` ($K_6$) contains `k33PlusV` as a minor.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

open scoped Papers.arxiv_2310_12283

/-! ### $4$-Splits of $K_6 \setminus e$ and $K_6$ (Lemmas 3.14 & 3.15) -/

private def k6Swap01Iso : k6MinusEdge ≃g k6MinusEdge where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' {u v} := by revert u v; decide

private def k6SwapHighIso (a b : Fin 6) (ha : 2 ≤ a.val) (hb : 2 ≤ b.val) :
    k6MinusEdge ≃g k6MinusEdge where
  toEquiv := Equiv.swap a b
  map_rel_iff' {u v} := by revert a b ha hb u v; decide

private lemma isMinor_k33PlusV_k6MinusEdge_split_zero :
    IsMinor k33PlusV
      (k6MinusEdge.fourSplit 0
        (↑({2, 3, 4} : Finset (Fin 6))) (↑({2, 3, 5} : Finset (Fin 6)))) := by
  let x : ∀ (i : Fin 6), i ≠ 0 → {z : Fin 6 // z ≠ 0} ⊕ Bool := fun i hi ↦ .inl ⟨i, hi⟩
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({z : Fin 6 // z ≠ 0} ⊕ Bool)
    | none => {x 1 (by decide)} | some (.inl 0) => {x 4 (by decide)}
    | some (.inl 1) => {x 2 (by decide)} | some (.inl 2) => {.inr true}
    | some (.inr 0) => {x 5 (by decide)} | some (.inr 1) => {x 3 (by decide)}
    | some (.inr 2) => {.inr false}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma isMinor_k33PlusV_k6MinusEdge_split_two_a :
    IsMinor k33PlusV
      (k6MinusEdge.fourSplit 2
        (↑({0, 1, 3} : Finset (Fin 6))) (↑({0, 4, 5} : Finset (Fin 6)))) := by
  let x : ∀ (i : Fin 6), i ≠ 2 → {z : Fin 6 // z ≠ 2} ⊕ Bool := fun i hi ↦ .inl ⟨i, hi⟩
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({z : Fin 6 // z ≠ 2} ⊕ Bool)
    | none => {x 3 (by decide)} | some (.inl 0) => {x 0 (by decide)}
    | some (.inl 1) => {x 1 (by decide)} | some (.inl 2) => {.inr true}
    | some (.inr 0) => {x 4 (by decide)} | some (.inr 1) => {x 5 (by decide)}
    | some (.inr 2) => {.inr false}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma isMinor_k33PlusV_k6MinusEdge_split_two_b :
    IsMinor k33PlusV
      (k6MinusEdge.fourSplit 2
        (↑({0, 1, 3} : Finset (Fin 6))) (↑({3, 4, 5} : Finset (Fin 6)))) := by
  let x : ∀ (i : Fin 6), i ≠ 2 → {z : Fin 6 // z ≠ 2} ⊕ Bool := fun i hi ↦ .inl ⟨i, hi⟩
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({z : Fin 6 // z ≠ 2} ⊕ Bool)
    | none => {x 3 (by decide)} | some (.inl 0) => {x 0 (by decide)}
    | some (.inl 1) => {x 1 (by decide)} | some (.inl 2) => {.inr true}
    | some (.inr 0) => {x 4 (by decide)} | some (.inr 1) => {x 5 (by decide)}
    | some (.inr 2) => {.inr false}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma isMinor_k33PlusV_k6MinusEdge_split_two_c :
    IsMinor k33PlusV
      (k6MinusEdge.fourSplit 2
        (↑({0, 3, 4} : Finset (Fin 6))) (↑({1, 3, 5} : Finset (Fin 6)))) := by
  let x : ∀ (i : Fin 6), i ≠ 2 → {z : Fin 6 // z ≠ 2} ⊕ Bool := fun i hi ↦ .inl ⟨i, hi⟩
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({z : Fin 6 // z ≠ 2} ⊕ Bool)
    | none => {x 0 (by decide)} | some (.inl 0) => {x 5 (by decide)}
    | some (.inl 1) => {.inr false} | some (.inl 2) => {x 1 (by decide)}
    | some (.inr 0) => {x 3 (by decide)} | some (.inr 1) => {x 4 (by decide)}
    | some (.inr 2) => {.inr true}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private def k6ZeroPerm (a b : Fin 6) : Equiv.Perm (Fin 6) :=
  Equiv.swap a 5 * Equiv.swap b 4

private def k6TwoPerm (b01 : Bool) (c d : Fin 6) : Equiv.Perm (Fin 6) :=
  (if b01 then Equiv.swap 0 1 else 1) * (Equiv.swap c 3 * Equiv.swap d 4)

private lemma finset_image_eq_of_inj_mapsTo {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {S : Finset α} {T : Finset β}
    (hcard : S.card = T.card) (hmaps : ∀ x ∈ S, f x ∈ T) :
    Finset.image f S = T :=
  Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps)
    (by rw [Finset.card_image_of_injective S hf, hcard])

private lemma k6ZeroPerm_witness (x y : Fin 6) (hx : 2 ≤ x.val) (hy : 2 ≤ y.val) (hxy : x ≠ y) :
    let a := Equiv.swap y 4 x
    2 ≤ a.val ∧ k6ZeroPerm a y 0 = 0 ∧ k6ZeroPerm a y 1 = 1 ∧
      k6ZeroPerm a y x = 5 ∧ k6ZeroPerm a y y = 4 := by
  revert x y hx hy hxy; decide

private lemma k6_zero_orbits (A₀ B₀ : Finset (Fin 6))
    (hA : A₀ ⊆ {2, 3, 4, 5}) (hB : B₀ ⊆ {2, 3, 4, 5})
    (hAB : A₀ ∪ B₀ = {2, 3, 4, 5}) (hA3 : A₀.card = 3) (hB3 : B₀.card = 3) :
    ∃ a b : Fin 6, 2 ≤ a.val ∧ 2 ≤ b.val ∧ k6ZeroPerm a b 0 = 0 ∧
      Finset.image (k6ZeroPerm a b) A₀ = {2, 3, 4} ∧
      Finset.image (k6ZeroPerm a b) B₀ = {2, 3, 5} := by
  let N : Finset (Fin 6) := {2, 3, 4, 5}
  have hAN : A₀ ⊆ N := hA
  have hBN : B₀ ⊆ N := hB
  have hABN : A₀ ∪ B₀ = N := hAB
  have hN4 : N.card = 4 := by decide
  have hx_pos : 0 < (N \ A₀).card := by
    have := Finset.card_sdiff_add_card_eq_card hAN; rw [hN4] at this; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hx_pos
  have hy_pos : 0 < (N \ B₀).card := by
    have := Finset.card_sdiff_add_card_eq_card hBN; rw [hN4] at this; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hy_pos
  rw [Finset.mem_sdiff] at hx hy
  have hxy : x ≠ y := by
    intro h; subst h
    rcases Finset.mem_union.mp (hABN ▸ hx.1) with h | h <;> [exact hx.2 h; exact hy.2 h]
  have hge2 : ∀ u : Fin 6, u ∈ N → 2 ≤ u.val := by decide
  have hx2 : 2 ≤ x.val := hge2 x hx.1
  have hy2 : 2 ≤ y.val := hge2 y hy.1
  obtain ⟨ha2, hσ0, hσ1, hσx, hσy⟩ := k6ZeroPerm_witness x y hx2 hy2 hxy
  let a := Equiv.swap y 4 x
  let σ := k6ZeroPerm a y
  have hnot01 : ∀ u : Fin 6, u ∈ N → σ u ≠ 0 ∧ σ u ≠ 1 := fun u hu ↦ by
    have hu2 := hge2 u hu
    have hu01 : u ≠ 0 ∧ u ≠ 1 := by revert u hu2; decide
    exact ⟨fun h ↦ hu01.1 (σ.injective (h.trans hσ0.symm)),
      fun h ↦ hu01.2 (σ.injective (h.trans hσ1.symm))⟩
  have hmem234 : ∀ w : Fin 6, w ≠ 0 → w ≠ 1 → w ≠ 5 → w ∈ ({2, 3, 4} : Finset (Fin 6)) := by
    decide
  have hmem235 : ∀ w : Fin 6, w ≠ 0 → w ≠ 1 → w ≠ 4 → w ∈ ({2, 3, 5} : Finset (Fin 6)) := by
    decide
  refine ⟨a, y, ha2, hy2, hσ0,
    finset_image_eq_of_inj_mapsTo σ.injective (hA3.trans (by decide)) fun u hu ↦ ?_,
    finset_image_eq_of_inj_mapsTo σ.injective (hB3.trans (by decide)) fun u hu ↦ ?_⟩
  · have h01 := hnot01 u (hA hu)
    have hux : u ≠ x := fun h ↦ hx.2 (h ▸ hu)
    exact hmem234 (σ u) h01.1 h01.2 fun h ↦ hux (σ.injective (h.trans hσx.symm))
  · have h01 := hnot01 u (hB hu)
    have huy : u ≠ y := fun h ↦ hy.2 (h ▸ hu)
    exact hmem235 (σ u) h01.1 h01.2 fun h ↦ huy (σ.injective (h.trans hσy.symm))

private lemma k6TwoPerm_case1 (b01 : Bool) (z u : Fin 6) (hz : 3 ≤ z.val) :
    k6TwoPerm b01 z 4 2 = 2 ∧
    k6TwoPerm b01 z 4 z = 3 ∧
    (k6TwoPerm b01 z 4 0 = 0 ∨ k6TwoPerm b01 z 4 0 = 1) ∧
    (k6TwoPerm b01 z 4 1 = 0 ∨ k6TwoPerm b01 z 4 1 = 1) ∧
    k6TwoPerm true z 4 1 = 0 ∧
    k6TwoPerm false z 4 0 = 0 ∧
    (3 ≤ u.val → 3 ≤ (k6TwoPerm b01 z 4 u).val) := by
  revert b01 z u hz; decide

private lemma k6TwoPerm_case2 (z x' : Fin 6) (hz : 3 ≤ z.val) (hx' : 3 ≤ x'.val) (hzx : z ≠ x') :
    let c := Equiv.swap x' 4 z
    3 ≤ c.val ∧ k6TwoPerm false c x' 0 = 0 ∧ k6TwoPerm false c x' 1 = 1 ∧
      k6TwoPerm false c x' 2 = 2 ∧ k6TwoPerm false c x' z = 3 ∧
      k6TwoPerm false c x' x' = 4 := by
  revert z x' hz hx' hzx; decide

private lemma k6_two_orbits (A₀ B₀ : Finset (Fin 6))
    (hA : A₀ ⊆ {0, 1, 3, 4, 5}) (hB : B₀ ⊆ {0, 1, 3, 4, 5})
    (hAB : A₀ ∪ B₀ = {0, 1, 3, 4, 5}) (hA3 : A₀.card = 3) (hB3 : B₀.card = 3) :
    ∃ (sw b01 : Bool) (c d : Fin 6), 3 ≤ c.val ∧ 3 ≤ d.val ∧ k6TwoPerm b01 c d 2 = 2 ∧
      ((Finset.image (k6TwoPerm b01 c d) (if sw then B₀ else A₀) = {0, 1, 3} ∧
          Finset.image (k6TwoPerm b01 c d) (if sw then A₀ else B₀) = {0, 4, 5}) ∨
       (Finset.image (k6TwoPerm b01 c d) (if sw then B₀ else A₀) = {0, 1, 3} ∧
          Finset.image (k6TwoPerm b01 c d) (if sw then A₀ else B₀) = {3, 4, 5}) ∨
       (Finset.image (k6TwoPerm b01 c d) (if sw then B₀ else A₀) = {0, 3, 4} ∧
          Finset.image (k6TwoPerm b01 c d) (if sw then A₀ else B₀) = {1, 3, 5})) := by
  let N : Finset (Fin 6) := {0, 1, 3, 4, 5}
  have hN5 : N.card = 5 := by decide
  have hmemN : ∀ u : Fin 6, u ∈ N → u = 0 ∨ u = 1 ∨ 3 ≤ u.val := by decide
  have h345 : ∀ w : Fin 6, 3 ≤ w.val → w ∈ ({3, 4, 5} : Finset (Fin 6)) := by decide
  have h045 : ∀ w : Fin 6, 3 ≤ w.val → w ≠ 3 → w ∈ ({0, 4, 5} : Finset (Fin 6)) := by decide
  have h135 : ∀ w : Fin 6, w ≠ 0 → w ≠ 2 → w ≠ 4 → w ∈ ({1, 3, 5} : Finset (Fin 6)) := by decide
  have hT_props : ∀ u : Fin 6, u ∈ ({3, 4, 5} : Finset (Fin 6)) →
      u ≠ 0 ∧ u ≠ 1 ∧ 3 ≤ u.val ∧ u ∈ N := by decide
  have hcases_pair : ∀ (X Y : Finset (Fin 6)),
      X ⊆ N → Y ⊆ N → X ∪ Y = N → X.card = 3 → Y.card = 3 → 0 ∈ X → 1 ∈ X →
      ∃ (b01 : Bool) (c d : Fin 6), 3 ≤ c.val ∧ 3 ≤ d.val ∧ k6TwoPerm b01 c d 2 = 2 ∧
        ((Finset.image (k6TwoPerm b01 c d) X = {0, 1, 3} ∧
            Finset.image (k6TwoPerm b01 c d) Y = {0, 4, 5}) ∨
         (Finset.image (k6TwoPerm b01 c d) X = {0, 1, 3} ∧
            Finset.image (k6TwoPerm b01 c d) Y = {3, 4, 5})) := by
    intro X Y hXN hYN hXY hX3 hY3 h0X h1X
    have h01X : ({0, 1} : Finset (Fin 6)) ⊆ X := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hsdiff1 : (X \ {0, 1}).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card h01X
      have h2 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
      rw [hX3, h2] at this; omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff1
    have hz_mem : z ∈ X \ {0, 1} := hz_eq ▸ Finset.mem_singleton_self z
    have hzX : z ∈ X := (Finset.mem_sdiff.mp hz_mem).1
    have hz01 : z ≠ 0 ∧ z ≠ 1 := by
      have h := (Finset.mem_sdiff.mp hz_mem).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
    have hz3 : 3 ≤ z.val := (hmemN z (hXN hzX)).resolve_left hz01.1 |>.resolve_left hz01.2
    have hX_mem : ∀ u ∈ X, u = 0 ∨ u = 1 ∨ u = z := fun u hu ↦ by
      by_cases hu01 : u ∈ ({0, 1} : Finset (Fin 6))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu01; tauto
      · right; right; exact Finset.mem_singleton.mp (hz_eq ▸ Finset.mem_sdiff.mpr ⟨hu, hu01⟩)
    have hX_img : ∀ (b01 : Bool),
        Finset.image (k6TwoPerm b01 z 4) X = {0, 1, 3} := fun b01 ↦ by
      obtain ⟨_, hσz, hσ0, hσ1, _, _, _⟩ := k6TwoPerm_case1 b01 z 0 hz3
      refine finset_image_eq_of_inj_mapsTo (k6TwoPerm b01 z 4).injective
        (hX3.trans (by decide)) fun u hu ↦ ?_
      rcases hX_mem u hu with rfl | rfl | rfl
      · rcases hσ0 with h | h <;> rw [h] <;> decide
      · rcases hσ1 with h | h <;> rw [h] <;> decide
      · rw [hσz]; decide
    by_cases h01Y : 0 ∈ Y ∨ 1 ∈ Y
    · let b01 : Bool := if 0 ∈ Y then false else true
      let σ := k6TwoPerm b01 z 4
      obtain ⟨hσ2, hσz, _, _, hσ_t, hσ_f, _⟩ := k6TwoPerm_case1 b01 z 0 hz3
      refine ⟨b01, z, 4, hz3, by decide, hσ2, Or.inl ⟨hX_img b01, ?_⟩⟩
      let w : Fin 6 := if 0 ∈ Y then 0 else 1
      have hwY : w ∈ Y := by by_cases h0Y : 0 ∈ Y <;> simp [w, h0Y, h01Y.resolve_left]
      have hσw : σ w = 0 := by by_cases h0Y : 0 ∈ Y <;> simp [σ, b01, w, h0Y, hσ_f, hσ_t]
      let R := N \ {0, 1, z}
      have hsubN : ({0, 1, z} : Finset (Fin 6)) ⊆ N := fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> [decide; decide; exact hXN hzX]
      have hcard3 : ({0, 1, z} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hz01.1.symm]), Finset.card_pair hz01.2.symm]
      have hR2 : R.card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card hsubN
        dsimp only [R]; rw [hcard3, show N.card = 5 from hN5] at this; omega
      have hRY : R ⊆ Y := fun u hu ↦ by
        obtain ⟨huN, hu01z⟩ := Finset.mem_sdiff.mp hu
        rcases Finset.mem_union.mp (hXY ▸ huN) with huX | huY
        · exfalso; apply hu01z
          rcases hX_mem u huX with rfl | rfl | rfl <;> simp
        · exact huY
      have hwR : w ∉ R := by
        intro hw; have h := (Finset.mem_sdiff.mp hw).2
        by_cases h0Y : 0 ∈ Y <;> simp [w, h0Y] at h
      have hYwR : Y = insert w R := by
        refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hwY, hRY⟩) ?_).symm
        rw [Finset.card_insert_of_notMem hwR, hR2, hY3]
      refine finset_image_eq_of_inj_mapsTo σ.injective (hY3.trans (by decide)) fun u hu ↦ ?_
      rcases Finset.mem_insert.mp (hYwR ▸ hu) with rfl | huR
      · rw [hσw]; decide
      · obtain ⟨huN, hu01z⟩ := Finset.mem_sdiff.mp huR
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu01z
        have hu3 : 3 ≤ u.val :=
          (hmemN u huN).resolve_left hu01z.1 |>.resolve_left hu01z.2.1
        have hσu3 : 3 ≤ (σ u).val := (k6TwoPerm_case1 b01 z u hz3).2.2.2.2.2.2 hu3
        have hσu_ne : σ u ≠ 3 := fun h ↦ hu01z.2.2 (σ.injective (h.trans hσz.symm))
        exact h045 (σ u) hσu3 hσu_ne
    · obtain ⟨hσ2, _, _, _, _, _, _⟩ := k6TwoPerm_case1 false z 0 hz3
      refine ⟨false, z, 4, hz3, by decide, hσ2, Or.inr ⟨hX_img false, ?_⟩⟩
      refine finset_image_eq_of_inj_mapsTo (k6TwoPerm false z 4).injective
        (hY3.trans (by decide)) fun u hu ↦ ?_
      have hu0 : u ≠ 0 := fun h ↦ h01Y (Or.inl (h ▸ hu))
      have hu1 : u ≠ 1 := fun h ↦ h01Y (Or.inr (h ▸ hu))
      have hu3 : 3 ≤ u.val := (hmemN u (hYN hu)).resolve_left hu0 |>.resolve_left hu1
      exact h345 _ ((k6TwoPerm_case1 false z u hz3).2.2.2.2.2.2 hu3)
  have hsplit_pair : ∀ (X Y : Finset (Fin 6)),
      X ⊆ N → Y ⊆ N → X ∪ Y = N → X.card = 3 → Y.card = 3 →
      0 ∈ X → 1 ∉ X → 1 ∈ Y → 0 ∉ Y →
      ∃ (c d : Fin 6), 3 ≤ c.val ∧ 3 ≤ d.val ∧ k6TwoPerm false c d 2 = 2 ∧
        Finset.image (k6TwoPerm false c d) X = {0, 3, 4} ∧
        Finset.image (k6TwoPerm false c d) Y = {1, 3, 5} := by
    intro X Y hXN hYN hXY hX3 hY3 h0X h1X h1Y h0Y
    have hT3 : ({3, 4, 5} : Finset (Fin 6)).card = 3 := by decide
    have hXT : X.erase 0 ⊆ {3, 4, 5} := fun u hu ↦ by
      obtain ⟨hu0, huX⟩ := Finset.mem_erase.mp hu
      have hu1 : u ≠ 1 := fun h ↦ h1X (h ▸ huX)
      exact h345 u ((hmemN u (hXN huX)).resolve_left hu0 |>.resolve_left hu1)
    have hYT : Y.erase 1 ⊆ {3, 4, 5} := fun u hu ↦ by
      obtain ⟨hu1, huY⟩ := Finset.mem_erase.mp hu
      have hu0 : u ≠ 0 := fun h ↦ h0Y (h ▸ huY)
      exact h345 u ((hmemN u (hYN huY)).resolve_left hu0 |>.resolve_left hu1)
    have hXc2 : (X.erase 0).card = 2 := by rw [Finset.card_erase_of_mem h0X, hX3]
    have hYc2 : (Y.erase 1).card = 2 := by rw [Finset.card_erase_of_mem h1Y, hY3]
    have hXYT : (X.erase 0) ∪ (Y.erase 1) = {3, 4, 5} := by
      refine Finset.Subset.antisymm (Finset.union_subset hXT hYT) fun u huT ↦ ?_
      have hp := hT_props u huT
      rcases Finset.mem_union.mp (hXY ▸ hp.2.2.2) with huX | huY
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hp.1, huX⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hp.2.1, huY⟩)
    have hx'_pos : 0 < (({3, 4, 5} : Finset (Fin 6)) \ Y.erase 1).card := by
      have := Finset.card_sdiff_add_card_eq_card hYT; rw [hT3, hYc2] at this; omega
    obtain ⟨x', hx'_mem⟩ := Finset.card_pos.mp hx'_pos
    obtain ⟨hx'T, hx'Ye⟩ := Finset.mem_sdiff.mp hx'_mem
    have hx'p := hT_props x' hx'T
    have hx'Y : x' ∉ Y := fun h ↦ hx'Ye (Finset.mem_erase.mpr ⟨hx'p.2.1, h⟩)
    have hx'X : x' ∈ X := (Finset.mem_union.mp (hXY ▸ hx'p.2.2.2)).resolve_right hx'Y
    have hx'Xe : x' ∈ X.erase 0 := Finset.mem_erase.mpr ⟨hx'p.1, hx'X⟩
    have hx'3 : 3 ≤ x'.val := hx'p.2.2.1
    have hz_pos : 0 < ((X.erase 0) ∩ (Y.erase 1)).card := by
      have := Finset.card_union_add_card_inter (X.erase 0) (Y.erase 1)
      rw [hXYT, hT3, hXc2, hYc2] at this; omega
    obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hz_pos
    obtain ⟨hzXe, hzYe⟩ := Finset.mem_inter.mp hz_mem
    have hz3 : 3 ≤ z.val := (hT_props z (hXT hzXe)).2.2.1
    have hzY : z ∈ Y := (Finset.mem_erase.mp hzYe).2
    have hzx : z ≠ x' := fun h ↦ hx'Y (h ▸ hzY)
    have hXe_eq : X.erase 0 = {z, x'} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
        ⟨hzXe, Finset.singleton_subset_iff.mpr hx'Xe⟩) ?_).symm
      rw [Finset.card_pair hzx, hXc2]
    let c := Equiv.swap x' 4 z
    let σ := k6TwoPerm false c x'
    obtain ⟨hc3, hσ0, _, hσ2, hσz, hσx'⟩ := k6TwoPerm_case2 z x' hz3 hx'3 hzx
    refine ⟨c, x', hc3, hx'3, hσ2,
      finset_image_eq_of_inj_mapsTo σ.injective (hX3.trans (by decide)) fun u hu ↦ ?_,
      finset_image_eq_of_inj_mapsTo σ.injective (hY3.trans (by decide)) fun u hu ↦ ?_⟩
    · by_cases hu0 : u = 0
      · subst hu0; rw [hσ0]; decide
      · have huXe : u ∈ ({z, x'} : Finset (Fin 6)) := hXe_eq ▸ Finset.mem_erase.mpr ⟨hu0, hu⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at huXe
        rcases huXe with rfl | rfl <;> [rw [hσz]; rw [hσx']] <;> decide
    · have hu0 : u ≠ 0 := fun h ↦ h0Y (h ▸ hu)
      have hu2 : u ≠ 2 := fun h ↦ by have h2 := hYN hu; subst h; simp [N] at h2
      have hux' : u ≠ x' := fun h ↦ hx'Y (h ▸ hu)
      exact h135 (σ u) (fun h ↦ hu0 (σ.injective (h.trans hσ0.symm)))
        (fun h ↦ hu2 (σ.injective (h.trans hσ2.symm)))
        (fun h ↦ hux' (σ.injective (h.trans hσx'.symm)))
  by_cases hA01 : 0 ∈ A₀ ∧ 1 ∈ A₀
  · obtain ⟨b01, c, d, hc3, hd3, hσ2, horb⟩ :=
      hcases_pair A₀ B₀ hA hB hAB hA3 hB3 hA01.1 hA01.2
    exact ⟨false, b01, c, d, hc3, hd3, hσ2, horb.elim Or.inl (fun h ↦ Or.inr (Or.inl h))⟩
  · by_cases hB01 : 0 ∈ B₀ ∧ 1 ∈ B₀
    · obtain ⟨b01, c, d, hc3, hd3, hσ2, horb⟩ :=
        hcases_pair B₀ A₀ hB hA (Finset.union_comm A₀ B₀ ▸ hAB) hB3 hA3 hB01.1 hB01.2
      exact ⟨true, b01, c, d, hc3, hd3, hσ2, horb.elim Or.inl (fun h ↦ Or.inr (Or.inl h))⟩
    · have h0N : (0 : Fin 6) ∈ A₀ ∪ B₀ := hAB ▸ by decide
      have h1N : (1 : Fin 6) ∈ A₀ ∪ B₀ := hAB ▸ by decide
      by_cases h0A : 0 ∈ A₀
      · have h1A : 1 ∉ A₀ := fun h ↦ hA01 ⟨h0A, h⟩
        have h1B : 1 ∈ B₀ := (Finset.mem_union.mp h1N).resolve_left h1A
        have h0B : 0 ∉ B₀ := fun h ↦ hB01 ⟨h, h1B⟩
        obtain ⟨c, d, hc3, hd3, hσ2, himg⟩ :=
          hsplit_pair A₀ B₀ hA hB hAB hA3 hB3 h0A h1A h1B h0B
        exact ⟨false, false, c, d, hc3, hd3, hσ2, Or.inr (Or.inr himg)⟩
      · have h0B : 0 ∈ B₀ := (Finset.mem_union.mp h0N).resolve_left h0A
        have h1B : 1 ∉ B₀ := fun h ↦ hB01 ⟨h0B, h⟩
        have h1A : 1 ∈ A₀ := (Finset.mem_union.mp h1N).resolve_right h1B
        obtain ⟨c, d, hc3, hd3, hσ2, himg⟩ :=
          hsplit_pair B₀ A₀ hB hA (Finset.union_comm A₀ B₀ ▸ hAB) hB3 hA3 h0B h1B h1A h0A
        exact ⟨true, false, c, d, hc3, hd3, hσ2, Or.inr (Or.inr himg)⟩

/-- Every $4$-split of `k6MinusEdge` ($K_6 \setminus e$) contains `k33PlusV` as a minor. -/
theorem lem3_14_isMinor_k33PlusV_of_isFourSplit_k6MinusEdge
    {V : Type*} {G : SimpleGraph V} (h : k6MinusEdge.IsFourSplit G) :
    IsMinor k33PlusV G := by
  classical
  rw [isFourSplit_iff] at h
  obtain ⟨v, hv⟩ := h
  have hred02 : ∃ v₀ : Fin 6, (v₀ = 0 ∨ v₀ = 2) ∧ k6MinusEdge.IsFourSplitAt v₀ G := by
    fin_cases v
    · exact ⟨0, Or.inl rfl, hv⟩
    · refine ⟨0, Or.inl rfl, ?_⟩
      have h' := (Iso.isFourSplitAt_iff k6Swap01Iso (Iso.refl : G ≃g G) 1).mp hv
      rwa [show k6Swap01Iso 1 = 0 from rfl] at h'
    · exact ⟨2, Or.inr rfl, hv⟩
    · refine ⟨2, Or.inr rfl, ?_⟩
      have h' := (Iso.isFourSplitAt_iff (k6SwapHighIso 3 2 (by decide) (by decide))
        (Iso.refl : G ≃g G) 3).mp hv
      rwa [show k6SwapHighIso 3 2 (by decide) (by decide) 3 = 2 from rfl] at h'
    · refine ⟨2, Or.inr rfl, ?_⟩
      have h' := (Iso.isFourSplitAt_iff (k6SwapHighIso 4 2 (by decide) (by decide))
        (Iso.refl : G ≃g G) 4).mp hv
      rwa [show k6SwapHighIso 4 2 (by decide) (by decide) 4 = 2 from rfl] at h'
    · refine ⟨2, Or.inr rfl, ?_⟩
      have h' := (Iso.isFourSplitAt_iff (k6SwapHighIso 5 2 (by decide) (by decide))
        (Iso.refl : G ≃g G) 5).mp hv
      rwa [show k6SwapHighIso 5 2 (by decide) (by decide) 5 = 2 from rfl] at h'
  obtain ⟨v₀, hv₀, hsplit⟩ := hred02
  rw [isFourSplitAt_iff] at hsplit
  obtain ⟨A, B, hA, hB, hAB, hA3, hB3, ⟨isoG⟩⟩ := hsplit
  have hN_le : (k6MinusEdge.neighborSet v₀).ncard ≤ 6 :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
  obtain ⟨A₀, B₀, hA₀A, hB₀B, hA₀B₀, hA₀3, hB₀3⟩ :=
    exists_min_three_split hA hB hAB hN_le hA3 hB3
  let A₀f := A₀.toFinset
  let B₀f := B₀.toFinset
  have hcoeA : (↑A₀f : Set (Fin 6)) = A₀ := Set.coe_toFinset A₀
  have hcoeB : (↑B₀f : Set (Fin 6)) = B₀ := Set.coe_toFinset B₀
  have hAf : A₀f ⊆ k6MinusEdge.neighborFinset v₀ := fun x hx ↦
    (k6MinusEdge.mem_neighborFinset _ _).mpr (hA (hA₀A (Set.mem_toFinset.mp hx)))
  have hBf : B₀f ⊆ k6MinusEdge.neighborFinset v₀ := fun x hx ↦
    (k6MinusEdge.mem_neighborFinset _ _).mpr (hB (hB₀B (Set.mem_toFinset.mp hx)))
  have hABf : A₀f ∪ B₀f = k6MinusEdge.neighborFinset v₀ := by
    ext x; simp only [Finset.mem_union, Set.mem_toFinset, A₀f, B₀f, mem_neighborFinset]
    exact Set.ext_iff.mp hA₀B₀ x
  have hAf3 : A₀f.card = 3 := by simpa [A₀f, Set.ncard_eq_toFinset_card'] using hA₀3
  have hBf3 : B₀f.card = 3 := by simpa [B₀f, Set.ncard_eq_toFinset_card'] using hB₀3
  have hmin₀ : IsMinor k33PlusV (k6MinusEdge.fourSplit v₀ ↑A₀f ↑B₀f) := by
    rcases hv₀ with rfl | rfl
    · have hN0 : k6MinusEdge.neighborFinset 0 = {2, 3, 4, 5} := by decide
      rw [hN0] at hAf hBf hABf
      obtain ⟨a, b, ha2, hb2, hσ0, himgA, himgB⟩ :=
        k6_zero_orbits A₀f B₀f hAf hBf hABf hAf3 hBf3
      let aut : k6MinusEdge ≃g k6MinusEdge :=
        (k6SwapHighIso b 4 hb2 (by decide)).trans (k6SwapHighIso a 5 ha2 (by decide))
      have haut_eq : ∀ w : Fin 6, aut w = k6ZeroPerm a b w := fun _ ↦ rfl
      have haut_img : ∀ S : Finset (Fin 6),
          aut '' (↑S : Set (Fin 6)) = ↑(Finset.image (k6ZeroPerm a b) S) :=
        fun S ↦ by ext; simp [haut_eq]
      refine (Iso.isMinor_congr_right (Iso.fourSplitIso aut 0 ↑A₀f ↑B₀f)).mpr ?_
      rw [haut_eq 0, hσ0, haut_img, haut_img, himgA, himgB]
      exact isMinor_k33PlusV_k6MinusEdge_split_zero
    · have hN2 : k6MinusEdge.neighborFinset 2 = {0, 1, 3, 4, 5} := by decide
      rw [hN2] at hAf hBf hABf
      obtain ⟨sw, b01, c, d, hc3, hd3, hσ2, horb⟩ :=
        k6_two_orbits A₀f B₀f hAf hBf hABf hAf3 hBf3
      let aut01 : k6MinusEdge ≃g k6MinusEdge := if b01 then k6Swap01Iso else Iso.refl
      let autc := k6SwapHighIso c 3 (by omega) (by decide)
      let autd := k6SwapHighIso d 4 (by omega) (by decide)
      let aut : k6MinusEdge ≃g k6MinusEdge := autd.trans (autc.trans aut01)
      have haut_eq : ∀ w : Fin 6, aut w = k6TwoPerm b01 c d w := fun _ ↦ by cases b01 <;> rfl
      have haut_img : ∀ S : Finset (Fin 6),
          aut '' (↑S : Set (Fin 6)) = ↑(Finset.image (k6TwoPerm b01 c d) S) :=
        fun S ↦ by ext; simp [haut_eq]
      let Xf := if sw then B₀f else A₀f
      let Yf := if sw then A₀f else B₀f
      have hmin_XY : IsMinor k33PlusV (k6MinusEdge.fourSplit 2 ↑Xf ↑Yf) := by
        refine (Iso.isMinor_congr_right (Iso.fourSplitIso aut 2 ↑Xf ↑Yf)).mpr ?_
        rw [haut_eq 2, hσ2, haut_img Xf, haut_img Yf]
        rcases horb with ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩
        · rw [hX, hY]; exact isMinor_k33PlusV_k6MinusEdge_split_two_a
        · rw [hX, hY]; exact isMinor_k33PlusV_k6MinusEdge_split_two_b
        · rw [hX, hY]; exact isMinor_k33PlusV_k6MinusEdge_split_two_c
      cases sw with
      | false => exact hmin_XY
      | true => exact (Iso.isMinor_congr_right (k6MinusEdge.fourSplitSwapIso 2 _ _)).mpr hmin_XY
  rw [hcoeA, hcoeB] at hmin₀
  exact (Iso.isMinor_congr_right isoG).mpr
    (hmin₀.trans (IsMinor.of_le (fourSplit_mono hA₀A hB₀B)))

/-- Every $4$-split of `completeGraph (Fin 6)` ($K_6$) contains `k33PlusV` as a minor. -/
theorem lem3_15_isMinor_k33PlusV_of_isFourSplit_completeGraph_fin6
    {V : Type*} {G : SimpleGraph V} (h : (completeGraph (Fin 6)).IsFourSplit G) :
    IsMinor k33PlusV G := by
  rw [isFourSplit_iff] at h
  obtain ⟨v, hv⟩ := h
  rw [isFourSplitAt_iff] at hv
  obtain ⟨A, B, hA, hB, hAB, hA3, hB3, ⟨isoG⟩⟩ := hv
  obtain ⟨x, y, hxy, hxv, hyv⟩ : ∃ x y : Fin 6, x ≠ y ∧ x ≠ v ∧ y ≠ v := by
    fin_cases v
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  let H := (completeGraph (Fin 6)).deleteEdges {s(x, y)}
  have hN_eq : H.neighborSet v = (completeGraph (Fin 6)).neighborSet v := by
    ext w
    simp only [H, mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    exact ⟨fun hw ↦ hw.1, fun hw ↦ ⟨hw, fun h ↦ hxv h.1.symm, fun h ↦ hyv h.1.symm⟩⟩
  have hsplit_H : H.IsFourSplit (H.fourSplit v A B) :=
    isFourSplit_iff.mpr ⟨v, isFourSplitAt_iff.mpr
      ⟨A, B, hN_eq ▸ hA, hN_eq ▸ hB, hN_eq ▸ hAB, hA3, hB3, ⟨Iso.refl⟩⟩⟩
  have hsplit_k6m : k6MinusEdge.IsFourSplit (H.fourSplit v A B) :=
    (Iso.isFourSplit_iff (k6DeletePairIso hxy) (Iso.refl : H.fourSplit v A B ≃g _)).mp hsplit_H
  have hmin_H := lem3_14_isMinor_k33PlusV_of_isFourSplit_k6MinusEdge hsplit_k6m
  have hle : H.fourSplit v A B ≤ (completeGraph (Fin 6)).fourSplit v A B :=
    fourSplit_mono_graph (deleteEdges_le _) v A B
  exact (Iso.isMinor_congr_right isoG).mpr (hmin_H.trans (IsMinor.of_le hle))

end Papers.arxiv_2310_12283
