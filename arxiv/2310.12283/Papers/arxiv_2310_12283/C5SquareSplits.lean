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

public import PaperLib.Combinatorics.GraphMinor.FourConnectedChain
public import Papers.arxiv_2310_12283.ExceptionalGraphs

/-!
# Exact Classification of Single $4$-Splits of $C_5^2$

This module classifies all single vertex $4$-splits of $C_5^2 \cong K_5$ under standard Lean
axioms (Lemma 2.1 of Wei, Xu, Yang, and Zhang, `arXiv:2310.12283`):

1. **`lem2_1_isFourSplit_cyclePowerFive_iff`**: a simple graph $G$ is a single $4$-split of
   `cyclePowerGraph 5 2` if and only if $G$ is isomorphic to `completeGraph (Fin 6)`,
   `k6MinusEdge`, or `doubleWheel 4`.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

private def fin5SuccEmb (v : Fin 5) : {x : Fin 5 // x ≠ v} ≃ Fin 4 where
  toFun x := ⟨if x.1.val < v.val then x.1.val else x.1.val - 1, by
    have := x.1.isLt; have := v.isLt; have hne : x.1.val ≠ v.val := fun h ↦ x.2 (Fin.ext h)
    split_ifs <;> omega⟩
  invFun i := ⟨⟨if i.val < v.val then i.val else i.val + 1, by
    have := i.isLt; have := v.isLt; split_ifs <;> omega⟩, by
    intro h; have hv := congrArg Fin.val h; simp at hv; split_ifs at hv <;> omega⟩
  left_inv x := by
    ext; dsimp only; have hne : x.1.val ≠ v.val := fun h ↦ x.2 (Fin.ext h)
    split_ifs <;> omega
  right_inv i := by ext; dsimp only; split_ifs <;> omega

private def fin5FourSplitEmb (v : Fin 5) : ({x : Fin 5 // x ≠ v} ⊕ Bool) ≃ Fin 6 :=
  let boolFin2 : Bool ≃ Fin 2 :=
    { toFun := fun b ↦ if b then 1 else 0
      invFun := fun i ↦ decide (i.val = 1)
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  (Equiv.sumCongr (fin5SuccEmb v) boolFin2).trans
    { toFun := fun x ↦ match x with
        | .inl i => ⟨i.val, by omega⟩
        | .inr j => ⟨4 + j.val, by omega⟩
      invFun := fun k ↦ if h : k.val < 4 then .inl ⟨k.val, h⟩
        else .inr ⟨k.val - 4, by have := k.isLt; omega⟩
      left_inv := fun x ↦ by
        rcases x with i | j
        · simp
        · have hj : ¬ 4 + j.val < 4 := by omega
          simp [hj]
      right_inv := fun k ↦ by fin_cases k <;> rfl }

private def fin6ToFin4 (u : Fin 6) : Fin 4 := ⟨u.val % 4, Nat.mod_lt _ (by decide)⟩

private def fin6SplitModel (S₁ S₂ : Finset (Fin 4)) : SimpleGraph (Fin 6) where
  Adj u w := u ≠ w ∧ ¬ ((u.val < 4 ∧ w = 4 ∧ fin6ToFin4 u ∉ S₁) ∨
    (w.val < 4 ∧ u = 4 ∧ fin6ToFin4 w ∉ S₁) ∨
    (u.val < 4 ∧ w = 5 ∧ fin6ToFin4 u ∉ S₂) ∨
    (w.val < 4 ∧ u = 5 ∧ fin6ToFin4 w ∉ S₂))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦ h (by
    rcases h' with h1 | h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inr (Or.inl h1)))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma fin6SplitModel_adj {S₁ S₂ : Finset (Fin 4)} {u w : Fin 6} :
    (fin6SplitModel S₁ S₂).Adj u w ↔
      u ≠ w ∧ ¬ ((u.val < 4 ∧ w = 4 ∧ fin6ToFin4 u ∉ S₁) ∨
        (w.val < 4 ∧ u = 4 ∧ fin6ToFin4 w ∉ S₁) ∨
        (u.val < 4 ∧ w = 5 ∧ fin6ToFin4 u ∉ S₂) ∨
        (w.val < 4 ∧ u = 5 ∧ fin6ToFin4 w ∉ S₂)) := Iff.rfl

private lemma fin6SplitModel_cases (S₁ S₂ : Finset (Fin 4)) (hS1 : 3 ≤ S₁.card)
    (hS2 : 3 ≤ S₂.card) (hS12 : S₁ ∪ S₂ = Finset.univ) :
    (∃ f : Fin 6 → Fin 6, Function.Bijective f ∧
      ∀ u w : Fin 6, (fin6SplitModel S₁ S₂).Adj u w ↔ (completeGraph (Fin 6)).Adj (f u) (f w)) ∨
    (∃ f : Fin 6 → Fin 6, Function.Bijective f ∧
      ∀ u w : Fin 6, (fin6SplitModel S₁ S₂).Adj u w ↔ k6MinusEdge.Adj (f u) (f w)) ∨
    (∃ f : Fin 6 → Fin 4 ⊕ Bool, Function.Bijective f ∧
      ∀ u w : Fin 6, (fin6SplitModel S₁ S₂).Adj u w ↔ (doubleWheel 4).Adj (f u) (f w)) := by
  have hcard4 : ∀ S : Finset (Fin 4), 3 ≤ S.card →
      S = Finset.univ ∨ ∃ a : Fin 4, S = Finset.univ.erase a := fun S hS ↦ by
    have hle : S.card ≤ 4 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 4)
    by_cases h4 : S.card = 4
    · exact Or.inl (Finset.eq_univ_of_card S (by simp [h4]))
    · have hsdiff : (Finset.univ \ S).card = 1 := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        rw [Finset.card_univ, Fintype.card_fin] at h; omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsdiff
      refine Or.inr ⟨a, ?_⟩
      ext x; have hx := Finset.ext_iff.mp ha x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hS hxa ↦ (hx.mpr hxa) hS, fun hxa ↦ by_contra fun hS ↦ hxa (hx.mp hS)⟩
  have hcond_erase : ∀ (a : Fin 4) (k : Fin 6) (u w : Fin 6),
      (u.val < 4 ∧ w = k ∧ fin6ToFin4 u ∉ Finset.univ.erase a) ↔
        (u = ⟨a.val, Nat.lt_trans a.isLt (by decide)⟩ ∧ w = k) := by
    intro a k u w
    refine ⟨fun ⟨hu, hw, hna⟩ ↦ ⟨?_, hw⟩, fun ⟨hu, hw⟩ ↦ ?_⟩
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not, Fin.ext_iff,
        fin6ToFin4] at hna
      rw [Nat.mod_eq_of_lt hu] at hna
      exact Fin.ext hna
    · subst hu hw
      refine ⟨a.isLt, rfl, ?_⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not, Fin.ext_iff, fin6ToFin4]
      exact Nat.mod_eq_of_lt a.isLt
  rcases hcard4 S₁ hS1 with rfl | ⟨a, rfl⟩ <;> rcases hcard4 S₂ hS2 with rfl | ⟨b, rfl⟩
  · exact Or.inl ⟨id, Function.bijective_id, fun u w ↦ by simp [fin6SplitModel_adj]⟩
  · have hb6_ne : (⟨b.val, Nat.lt_trans b.isLt (by decide)⟩ : Fin 6) ≠ 5 := fun h ↦ by
      have hval := congrArg Fin.val h; have hb := b.isLt; simp at hval; omega
    let iso := k6DeletePairIso hb6_ne
    refine Or.inr (Or.inl ⟨iso, iso.bijective, fun u w ↦ ?_⟩)
    rw [iso.map_rel_iff]
    simp only [fin6SplitModel_adj, deleteEdges_adj, completeGraph_eq_top, top_adj,
      Set.mem_singleton_iff, Sym2.eq_iff, not_or, Finset.mem_univ, not_true_eq_false, and_false,
      false_or]
    rw [hcond_erase b 5 u w, hcond_erase b 5 w u]
    tauto
  · have ha6_ne : (⟨a.val, Nat.lt_trans a.isLt (by decide)⟩ : Fin 6) ≠ 4 := fun h ↦ by
      have hval := congrArg Fin.val h; have ha := a.isLt; simp at hval; omega
    let iso := k6DeletePairIso ha6_ne
    refine Or.inr (Or.inl ⟨iso, iso.bijective, fun u w ↦ ?_⟩)
    rw [iso.map_rel_iff]
    simp only [fin6SplitModel_adj, deleteEdges_adj, completeGraph_eq_top, top_adj,
      Set.mem_singleton_iff, Sym2.eq_iff, not_or, Finset.mem_univ, not_true_eq_false, and_false,
      or_false]
    rw [hcond_erase a 4 u w, hcond_erase a 4 w u]
    tauto
  · have hab : a ≠ b := by
      rintro rfl; have ha := Finset.eq_univ_iff_forall.mp hS12 a; simp at ha
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 a
    have hτb0 : τ b ≠ 0 := fun h ↦ hab (by
      have h1 := congrArg τ h; simp [τ] at h1; exact h1.symm)
    let π : Fin 4 ≃ Fin 4 := (Equiv.swap (1 : Fin 4) (τ b)).trans τ
    have hπ0 : π 0 = a := by
      simp only [π, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) hτb0.symm]
      simp [τ]
    have hπ1 : π 1 = b := by simp [π, τ]
    let dw4ToPair : (Fin 4 ⊕ Bool) ≃ (Fin 4 ⊕ Fin 2) :=
      { toFun := fun
          | .inl 0 => .inl 0 | .inl 1 => .inl 1 | .inl 2 => .inr 0
          | .inl 3 => .inr 1 | .inr false => .inl 2 | .inr true => .inl 3
        invFun := fun
          | .inl 0 => .inl 0 | .inl 1 => .inl 1 | .inl 2 => .inr false
          | .inl 3 => .inr true | .inr 0 => .inl 2 | .inr 1 => .inl 3
        left_inv := fun x ↦ by rcases x with i | c <;> [fin_cases i; cases c] <;> rfl
        right_inv := fun y ↦ by rcases y with i | j <;> [fin_cases i; fin_cases j] <;> rfl }
    let pairToFin6 : (Fin 4 ⊕ Fin 2) ≃ Fin 6 :=
      { toFun := fun | .inl i => ⟨i.val, by omega⟩ | .inr j => ⟨4 + j.val, by omega⟩
        invFun := fun k ↦ if hk : k.val < 4 then .inl ⟨k.val, hk⟩
          else .inr ⟨k.val - 4, by have := k.isLt; omega⟩
        left_inv := fun y ↦ by rcases y with i | j <;> [fin_cases i; fin_cases j] <;> rfl
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    let e : (Fin 4 ⊕ Bool) ≃ Fin 6 :=
      dw4ToPair.trans ((Equiv.sumCongr π (Equiv.refl (Fin 2))).trans pairToFin6)
    have he0 : e (.inl 0) = ⟨a.val, Nat.lt_trans a.isLt (by decide)⟩ := by
      change pairToFin6 (.inl (π 0)) = _
      rw [hπ0]; rfl
    have he1 : e (.inl 1) = ⟨b.val, Nat.lt_trans b.isLt (by decide)⟩ := by
      change pairToFin6 (.inl (π 1)) = _
      rw [hπ1]; rfl
    have he2 : e (.inl 2) = 4 := rfl
    have he3 : e (.inl 3) = 5 := rfl
    have hdw4 : ∀ x y : Fin 4 ⊕ Bool, (doubleWheel 4).Adj x y ↔
        x ≠ y ∧ ¬ ((x = .inl 0 ∧ y = .inl 2) ∨ (y = .inl 0 ∧ x = .inl 2) ∨
          (x = .inl 1 ∧ y = .inl 3) ∨ (y = .inl 1 ∧ x = .inl 3)) := by
      intro x y
      rcases x with i | c <;> rcases y with j | d
      · rw [doubleWheel_adj_inl_inl, cycleGraph_adj]
        fin_cases i <;> fin_cases j <;> decide
      · simp
      · simp
      · cases c <;> cases d <;> simp
    have hadj_e : ∀ x y : Fin 4 ⊕ Bool,
        (fin6SplitModel (Finset.univ.erase a) (Finset.univ.erase b)).Adj (e x) (e y) ↔
          (doubleWheel 4).Adj x y := fun x y ↦ by
      rw [fin6SplitModel_adj, hcond_erase a 4 (e x) (e y), hcond_erase a 4 (e y) (e x),
        hcond_erase b 5 (e x) (e y), hcond_erase b 5 (e y) (e x),
        ← he0, ← he1, ← he2, ← he3, e.injective.ne_iff, e.injective.eq_iff, e.injective.eq_iff,
        e.injective.eq_iff, e.injective.eq_iff, e.injective.eq_iff, e.injective.eq_iff,
        e.injective.eq_iff, e.injective.eq_iff, hdw4]
    refine Or.inr (Or.inr ⟨e.symm, e.symm.bijective, fun u w ↦ ?_⟩)
    have h := hadj_e (e.symm u) (e.symm w)
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

private lemma completeGraph_fin5_fourSplit_cases {A B : Set (Fin 5)} {v : Fin 5}
    (hA : A ⊆ (completeGraph (Fin 5)).neighborSet v)
    (hB : B ⊆ (completeGraph (Fin 5)).neighborSet v)
    (hAB : A ∪ B = (completeGraph (Fin 5)).neighborSet v)
    (hA3 : 3 ≤ A.ncard) (hB3 : 3 ≤ B.ncard) :
    Nonempty ((completeGraph (Fin 5)).fourSplit v A B ≃g completeGraph (Fin 6)) ∨
      Nonempty ((completeGraph (Fin 5)).fourSplit v A B ≃g k6MinusEdge) ∨
        Nonempty ((completeGraph (Fin 5)).fourSplit v A B ≃g doubleWheel 4) := by
  classical
  let e : Fin 6 ≃ ({x : Fin 5 // x ≠ v} ⊕ Bool) := (fin5FourSplitEmb v).symm
  let A' : Finset (Fin 4) := Finset.univ.filter fun i ↦ ((fin5SuccEmb v).symm i).1 ∈ A
  let B' : Finset (Fin 4) := Finset.univ.filter fun i ↦ ((fin5SuccEmb v).symm i).1 ∈ B
  let G₀ : SimpleGraph (Fin 6) := ((completeGraph (Fin 5)).fourSplit v A B).comap e
  have hiso₀ : (completeGraph (Fin 5)).fourSplit v A B ≃g G₀ :=
    { toEquiv := e.symm
      map_rel_iff' := fun {u w} ↦ by simp only [G₀, comap_adj, Equiv.apply_symm_apply] }
  have he_lt : ∀ (k : Fin 6) (hk : k.val < 4),
      e k = .inl ((fin5SuccEmb v).symm ⟨k.val, hk⟩) := fun k hk ↦ by
    apply (fin5FourSplitEmb v).symm_apply_eq.mpr
    dsimp [fin5FourSplitEmb]; simp
  have he4 : e 4 = .inr false := (fin5FourSplitEmb v).symm_apply_eq.mpr rfl
  have he5 : e 5 = .inr true := (fin5FourSplitEmb v).symm_apply_eq.mpr rfl
  have hto4_eq : ∀ (x : Fin 6) (hx : x.val < 4), fin6ToFin4 x = ⟨x.val, hx⟩ := fun x hx ↦
    Fin.ext (Nat.mod_eq_of_lt hx)
  have hG₀_adj : ∀ u w : Fin 6, G₀.Adj u w ↔ (fin6SplitModel A' B').Adj u w := fun u w ↦ by
    change ((completeGraph (Fin 5)).fourSplit v A B).Adj (e u) (e w) ↔ _
    rw [fin6SplitModel_adj]
    have hcases : ∀ x : Fin 6, x.val < 4 ∨ x = 4 ∨ x = 5 := fun x ↦ by
      fin_cases x <;> decide
    have hA'_iff : ∀ (x : Fin 6) (hx : x.val < 4),
        ((fin5SuccEmb v).symm ⟨x.val, hx⟩).1 ∈ A ↔ fin6ToFin4 x ∈ A' := fun x hx ↦ by
      rw [hto4_eq x hx]; simp [A']
    have hB'_iff : ∀ (x : Fin 6) (hx : x.val < 4),
        ((fin5SuccEmb v).symm ⟨x.val, hx⟩).1 ∈ B ↔ fin6ToFin4 x ∈ B' := fun x hx ↦ by
      rw [hto4_eq x hx]; simp [B']
    have hsucc_ne : ∀ (x y : Fin 6) (hx : x.val < 4) (hy : y.val < 4),
        ((fin5SuccEmb v).symm ⟨x.val, hx⟩).1 ≠ ((fin5SuccEmb v).symm ⟨y.val, hy⟩).1 ↔
          x ≠ y := fun x y hx hy ↦ by
      rw [ne_eq, ← Subtype.ext_iff, (fin5SuccEmb v).symm.injective.eq_iff, Fin.ext_iff]
      dsimp only
      rw [← Fin.ext_iff]
    have h4lt : ¬ (4 : Fin 6).val < 4 := by decide
    have h5lt : ¬ (5 : Fin 6).val < 4 := by decide
    have h45 : (4 : Fin 6) ≠ 5 := by decide
    rcases hcases u with hu | rfl | rfl <;> rcases hcases w with hw | rfl | rfl
    · rw [he_lt u hu, he_lt w hw, fourSplit_adj_inl_inl, completeGraph_eq_top, top_adj,
        hsucc_ne u w hu hw]
      have hw4 : w ≠ 4 := fun h ↦ h4lt (h ▸ hw)
      have hu4 : u ≠ 4 := fun h ↦ h4lt (h ▸ hu)
      have hw5 : w ≠ 5 := fun h ↦ h5lt (h ▸ hw)
      have hu5 : u ≠ 5 := fun h ↦ h5lt (h ▸ hu)
      tauto
    · rw [he_lt u hu, he4, fourSplit_adj_inl_inr_false, hA'_iff u hu]
      have hu4 : u ≠ 4 := fun h ↦ h4lt (h ▸ hu)
      tauto
    · rw [he_lt u hu, he5, fourSplit_adj_inl_inr_true, hB'_iff u hu]
      have hu5 : u ≠ 5 := fun h ↦ h5lt (h ▸ hu)
      tauto
    · rw [he4, he_lt w hw, fourSplit_adj_inr_false_inl, hA'_iff w hw]
      have hw4 : w ≠ 4 := fun h ↦ h4lt (h ▸ hw)
      tauto
    · rw [he4, fourSplit_adj_inr_inr]; tauto
    · rw [he4, he5, fourSplit_adj_inr_inr]; tauto
    · rw [he5, he_lt w hw, fourSplit_adj_inr_true_inl, hB'_iff w hw]
      have hw5 : w ≠ 5 := fun h ↦ h5lt (h ▸ hw)
      tauto
    · rw [he5, he4, fourSplit_adj_inr_inr]; tauto
    · rw [he5, fourSplit_adj_inr_inr]; tauto
  have hA'_card : 3 ≤ A'.card := by
    have hsub : A.toFinset ⊆ A'.image (fun i ↦ ((fin5SuccEmb v).symm i).1) := fun x hx ↦ by
      have hxA := Set.mem_toFinset.mp hx
      have hxv : x ≠ v := ((completeGraph (Fin 5)).ne_of_adj (hA hxA)).symm
      refine Finset.mem_image.mpr ⟨fin5SuccEmb v ⟨x, hxv⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using hxA⟩, by simp⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [← Set.ncard_coe_finset A.toFinset, Set.coe_toFinset] at hle
    exact hA3.trans hle
  have hB'_card : 3 ≤ B'.card := by
    have hsub : B.toFinset ⊆ B'.image (fun i ↦ ((fin5SuccEmb v).symm i).1) := fun x hx ↦ by
      have hxB := Set.mem_toFinset.mp hx
      have hxv : x ≠ v := ((completeGraph (Fin 5)).ne_of_adj (hB hxB)).symm
      refine Finset.mem_image.mpr ⟨fin5SuccEmb v ⟨x, hxv⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using hxB⟩, by simp⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [← Set.ncard_coe_finset B.toFinset, Set.coe_toFinset] at hle
    exact hB3.trans hle
  have hAB' : A' ∪ B' = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ by
    have hmem : ((fin5SuccEmb v).symm i).1 ∈ (completeGraph (Fin 5)).neighborSet v :=
      ((fin5SuccEmb v).symm i).2.symm
    rw [← hAB, Set.mem_union] at hmem
    rcases hmem with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hG₀_eq : G₀ ≃g fin6SplitModel A' B' :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {u w} ↦ (hG₀_adj u w).symm }
  rcases fin6SplitModel_cases A' B' hA'_card hB'_card hAB' with
      ⟨f, hf, h⟩ | ⟨f, hf, h⟩ | ⟨f, hf, h⟩
  · exact Or.inl ⟨hiso₀.trans (hG₀_eq.trans ⟨Equiv.ofBijective f hf, fun {u w} ↦ (h u w).symm⟩)⟩
  · exact Or.inr (Or.inl
      ⟨hiso₀.trans (hG₀_eq.trans ⟨Equiv.ofBijective f hf, fun {u w} ↦ (h u w).symm⟩)⟩)
  · exact Or.inr (Or.inr
      ⟨hiso₀.trans (hG₀_eq.trans ⟨Equiv.ofBijective f hf, fun {u w} ↦ (h u w).symm⟩)⟩)

/-- **Lemma 2.1**: the $4$-splits of $C_5^2$ are precisely $K_6$, $K_6 \setminus e$, and $DW_4$. -/
theorem lem2_1_isFourSplit_cyclePowerFive_iff {V : Type*} {G : SimpleGraph V} :
    (cyclePowerGraph 5 2).IsFourSplit G ↔
      Nonempty (G ≃g completeGraph (Fin 6)) ∨
        Nonempty (G ≃g k6MinusEdge) ∨ Nonempty (G ≃g doubleWheel 4) := by
  rw [(Iso.isFourSplit_iff cyclePowerFiveIso (Iso.refl : G ≃g G)), isFourSplit_iff]
  simp only [isFourSplitAt_iff]
  refine ⟨fun ⟨v, A, B, hA, hB, hAB, hA3, hB3, ⟨iso⟩⟩ ↦ ?_, ?_⟩
  · rcases completeGraph_fin5_fourSplit_cases hA hB hAB hA3 hB3 with h1 | h2 | h3
    · obtain ⟨e⟩ := h1; exact Or.inl ⟨iso.trans e⟩
    · obtain ⟨e⟩ := h2; exact Or.inr (Or.inl ⟨iso.trans e⟩)
    · obtain ⟨e⟩ := h3; exact Or.inr (Or.inr ⟨iso.trans e⟩)
  · have hn1234 : ({1, 2, 3, 4} : Set (Fin 5)) ⊆ (completeGraph (Fin 5)).neighborSet 0 := by
      simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro x (rfl | rfl | rfl | rfl) <;> decide
    have hn234 : ({2, 3, 4} : Set (Fin 5)) ⊆ (completeGraph (Fin 5)).neighborSet 0 := by
      simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro x (rfl | rfl | rfl) <;> decide
    have hn123 : ({1, 2, 3} : Set (Fin 5)) ⊆ (completeGraph (Fin 5)).neighborSet 0 := by
      simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro x (rfl | rfl | rfl) <;> decide
    have hc1234 : 3 ≤ ({1, 2, 3, 4} : Set (Fin 5)).ncard := by
      rw [show ({1, 2, 3, 4} : Set (Fin 5)) = ↑({1, 2, 3, 4} : Finset (Fin 5)) by simp,
        Set.ncard_coe_finset]
      decide
    have hc234 : 3 ≤ ({2, 3, 4} : Set (Fin 5)).ncard := by
      rw [show ({2, 3, 4} : Set (Fin 5)) = ↑({2, 3, 4} : Finset (Fin 5)) by simp,
        Set.ncard_coe_finset]
      decide
    have hc123 : 3 ≤ ({1, 2, 3} : Set (Fin 5)).ncard := by
      rw [show ({1, 2, 3} : Set (Fin 5)) = ↑({1, 2, 3} : Finset (Fin 5)) by simp,
        Set.ncard_coe_finset]
      decide
    rintro (h1 | h2 | h3)
    · obtain ⟨e⟩ := h1
      refine ⟨0, {1, 2, 3, 4}, {1, 2, 3, 4}, hn1234, hn1234, Set.union_self _ |>.trans
        (by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_neighborSet,
            completeGraph_eq_top, top_adj, ne_eq]
          fin_cases x <;> decide),
        hc1234, hc1234, ⟨?_⟩⟩
      let p : Fin 6 ≃ ({x : Fin 5 // x ≠ 0} ⊕ Bool) :=
        { toFun := fun
            | 0 => .inr false | 1 => .inr true | 2 => .inl ⟨1, by decide⟩
            | 3 => .inl ⟨2, by decide⟩ | 4 => .inl ⟨3, by decide⟩ | 5 => .inl ⟨4, by decide⟩
          invFun := fun
            | .inr false => 0 | .inr true => 1
            | .inl ⟨x, hx⟩ => ⟨x.val + 1, by have := x.isLt; omega⟩
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun u ↦ by
            rcases u with ⟨x, hx⟩ | (_ | _)
            · fin_cases x <;> first | exact absurd rfl hx | rfl
            · rfl
            · rfl }
      refine e.trans { toEquiv := p, map_rel_iff' := fun {u w} ↦ ?_ }
      fin_cases u <;> fin_cases w <;> simp [p]
    · obtain ⟨e⟩ := h2
      refine ⟨0, {1, 2, 3, 4}, {2, 3, 4}, hn1234, hn234, by
        ext x
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, mem_neighborSet,
          completeGraph_eq_top, top_adj, ne_eq]
        fin_cases x <;> decide, hc1234, hc234, ⟨?_⟩⟩
      let p : Fin 6 ≃ ({x : Fin 5 // x ≠ 0} ⊕ Bool) :=
        { toFun := fun
            | 0 => .inl ⟨1, by decide⟩ | 1 => .inr true | 2 => .inl ⟨2, by decide⟩
            | 3 => .inl ⟨3, by decide⟩ | 4 => .inl ⟨4, by decide⟩ | 5 => .inr false
          invFun := fun
            | .inr true => 1 | .inr false => 5 | .inl ⟨1, _⟩ => 0
            | .inl ⟨2, _⟩ => 2 | .inl ⟨3, _⟩ => 3 | .inl ⟨4, _⟩ => 4 | .inl ⟨0, h⟩ => (h rfl).elim
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun u ↦ by
            rcases u with ⟨x, hx⟩ | (_ | _)
            · fin_cases x <;> first | exact absurd rfl hx | rfl
            · rfl
            · rfl }
      refine e.trans { toEquiv := p, map_rel_iff' := fun {u w} ↦ ?_ }
      fin_cases u <;> fin_cases w <;> simp [p]
    · obtain ⟨e⟩ := h3
      refine ⟨0, {1, 2, 3}, {2, 3, 4}, hn123, hn234, by
        ext x
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, mem_neighborSet,
          completeGraph_eq_top, top_adj, ne_eq]
        fin_cases x <;> decide, hc123, hc234, ⟨?_⟩⟩
      let p : (Fin 4 ⊕ Bool) ≃ ({x : Fin 5 // x ≠ 0} ⊕ Bool) :=
        { toFun := fun
            | .inl 0 => .inl ⟨1, by decide⟩ | .inl 1 => .inl ⟨4, by decide⟩
            | .inl 2 => .inr true | .inl 3 => .inr false
            | .inr false => .inl ⟨2, by decide⟩ | .inr true => .inl ⟨3, by decide⟩
          invFun := fun
            | .inr true => .inl 2 | .inr false => .inl 3
            | .inl ⟨1, _⟩ => .inl 0 | .inl ⟨4, _⟩ => .inl 1
            | .inl ⟨2, _⟩ => .inr false | .inl ⟨3, _⟩ => .inr true
            | .inl ⟨0, h⟩ => (h rfl).elim
          left_inv := fun i ↦ by rcases i with x | (_ | _) <;> [fin_cases x <;> rfl; rfl; rfl]
          right_inv := fun u ↦ by
            rcases u with ⟨x, hx⟩ | (_ | _)
            · fin_cases x <;> first | exact absurd rfl hx | rfl
            · rfl
            · rfl }
      refine e.trans { toEquiv := p, map_rel_iff' := fun {u w} ↦ ?_ }
      rcases u with x | (_ | _) <;> rcases w with y | (_ | _)
      · fin_cases x <;> fin_cases y <;>
          simp only [p, Equiv.coe_fn_mk, fourSplit_adj_inl_inl, fourSplit_adj_inl_inr_false,
            fourSplit_adj_inl_inr_true, fourSplit_adj_inr_false_inl, fourSplit_adj_inr_true_inl,
            fourSplit_adj_inr_inr, doubleWheel_adj_inl_inl, Set.mem_insert_iff,
            Set.mem_singleton_iff] <;>
          decide
      · fin_cases x <;> simp [p]
      · fin_cases x <;> simp [p]
      · fin_cases y <;> simp [p]
      · simp [p]
      · simp [p]
      · fin_cases y <;> simp [p]
      · simp [p]
      · simp [p]

end Papers.arxiv_2310_12283
