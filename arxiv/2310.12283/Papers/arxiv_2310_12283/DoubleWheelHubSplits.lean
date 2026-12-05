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

public import Papers.arxiv_2310_12283.DoubleWheelRimSplits

/-!
# Hub Splits and $(K_{3,3}+v)$-Minor-Free $4$-Splits of Double Wheels

This module formalizes the hub-vertex $4$-split exclusions and the full $(K_{3,3}+v)$-minor-free
$4$-split characterization on double wheels $DW_n$ (`n ≥ 5`) under standard Lean axioms (Section 3,
`\label{lem3.10}` and `\label{lem3.11}` of Wei–Xu–Yang–Zhang, `arXiv:2310.12283`):

1. **Hub splits on $DW_5$
(`lem3_10_isMinor_k33PlusV_of_isFourSplitAt_doubleWheel_five_deg_six`)**: every $4$-split of a
degree-$6$ hub vertex in `doubleWheel 5` contains
   `k33PlusV` as a minor.
2. **Hub splits on $DW_n$ for `n ≥ 6`
(`lem3_11_isMinor_k33PlusV_of_isFourSplitAt_doubleWheel_hub`)**: every $4$-split of a hub vertex
in `doubleWheel n` contracts onto $DW_5$
   and hence contains `k33PlusV` as a minor.
3. **Full characterization (`isFourSplit_doubleWheel_not_isMinor_k33PlusV_iff`)**: for `n ≥ 5`, a
   $4$-split of `doubleWheel n` is $(K_{3,3}+v)$-minor-free if and only if it is isomorphic to
   `doubleWheel (n + 1)`.
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

open scoped Papers.arxiv_2310_12283

/-! ### Hub Splits of Double Wheels (Lemmas 3.10 & 3.11) -/

private lemma isMinor_k33PlusV_dw5_hub_orbit1 :
    IsMinor k33PlusV
      ((doubleWheel 5).fourSplit (.inr true)
        (↑({.inl 0, .inl 1, .inl 2} : Finset (Fin 5 ⊕ Bool)))
        (↑({.inl 3, .inl 4, .inr false} : Finset (Fin 5 ⊕ Bool)))) := by
  let r : Fin 5 → {x : Fin 5 ⊕ Bool // x ≠ .inr true} ⊕ Bool := fun i ↦ .inl ⟨.inl i, by simp⟩
  let h₀ : {x : Fin 5 ⊕ Bool // x ≠ .inr true} ⊕ Bool := .inl ⟨.inr false, by simp⟩
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 5 ⊕ Bool // x ≠ .inr true} ⊕ Bool)
    | none => {r 1} | some (.inl 0) => {r 0} | some (.inl 1) => {r 2}
    | some (.inl 2) => {.inr true} | some (.inr 0) => {h₀} | some (.inr 1) => {.inr false}
    | some (.inr 2) => {r 3, r 4}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma isMinor_k33PlusV_dw5_hub_orbit2 :
    IsMinor k33PlusV
      ((doubleWheel 5).fourSplit (.inr true)
        (↑({.inl 0, .inl 1, .inl 3} : Finset (Fin 5 ⊕ Bool)))
        (↑({.inl 2, .inl 4, .inr false} : Finset (Fin 5 ⊕ Bool)))) := by
  let r : Fin 5 → {x : Fin 5 ⊕ Bool // x ≠ .inr true} ⊕ Bool := fun i ↦ .inl ⟨.inl i, by simp⟩
  let h₀ : {x : Fin 5 ⊕ Bool // x ≠ .inr true} ⊕ Bool := .inl ⟨.inr false, by simp⟩
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 5 ⊕ Bool // x ≠ .inr true} ⊕ Bool)
    | none => {r 1, r 2} | some (.inl 0) => {r 0} | some (.inl 1) => {r 3}
    | some (.inl 2) => {.inr true} | some (.inr 0) => {h₀} | some (.inr 1) => {.inr false}
    | some (.inr 2) => {r 4}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma fin5_card_three_rot (S : Finset (Fin 5)) (hS : S.card = 3) :
    ∃ k : Fin 5,
      Finset.image (fun x ↦ x - k) S = {0, 1, 2} ∨
        Finset.image (fun x ↦ x - k) S = {0, 1, 3} := by
  revert S hS; decide

private lemma isMinor_k33PlusV_of_fourSplit_dw5_inr_true {A B : Set (Fin 5 ⊕ Bool)}
    (hA : A ⊆ (doubleWheel 5).neighborSet (.inr true))
    (hB : B ⊆ (doubleWheel 5).neighborSet (.inr true))
    (hAB : A ∪ B = (doubleWheel 5).neighborSet (.inr true))
    (hA3 : 3 ≤ A.ncard) (hB3 : 3 ≤ B.ncard) :
    IsMinor k33PlusV ((doubleWheel 5).fourSplit (.inr true) A B) := by
  have hN6 : ((doubleWheel 5).neighborSet (.inr true)).ncard = 6 :=
    ncard_neighborSet_doubleWheel_inr 5 true
  obtain ⟨A₀, B₀, hA₀A, hB₀B, hA₀B₀, hA₀3, hB₀3⟩ :=
    exists_min_three_split hA hB hAB hN6.le hA3 hB3
  let N := (doubleWheel 5).neighborSet (.inr true)
  have hdisj : Disjoint A₀ B₀ := by
    have hunion := Set.ncard_union_add_ncard_inter A₀ B₀ (Set.toFinite _) (Set.toFinite _)
    rw [hA₀B₀, hN6, hA₀3, hB₀3] at hunion
    exact Set.disjoint_iff_inter_eq_empty.mpr ((Set.ncard_eq_zero (Set.toFinite _)).mp (by omega))
  have hno_hub : ∀ (X Y : Set (Fin 5 ⊕ Bool)),
      X ⊆ N → Y ⊆ N → X ∪ Y = N → X.ncard = 3 → Disjoint X Y → Sum.inr false ∉ X →
      IsMinor k33PlusV ((doubleWheel 5).fourSplit (.inr true) X Y) := by
    intro X Y hXN hYN hXY hX3 hdisjXY hnotX
    classical
    let S : Finset (Fin 5) := (Sum.inl ⁻¹' X).toFinset
    have hX_eq : X = Sum.inl '' (↑S : Set (Fin 5)) := by
      ext w; rcases w with i | (_ | _)
      · simp [S]
      · simp [hnotX]
      · refine ⟨fun hw ↦ ?_, by simp⟩; have hnr := hXN hw; simp [N] at hnr
    have hS3 : S.card = 3 := by
      rwa [hX_eq, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset] at hX3
    obtain ⟨k, hk⟩ := fin5_card_three_rot S hS3
    let rot := doubleWheelRotIso k
    have hrot_X : rot '' X = Sum.inl '' ↑(Finset.image (fun x ↦ x - k) S) := by
      rw [hX_eq, ← Set.image_comp]; ext w
      rcases w with i | b <;> simp [rot, doubleWheelRotIso_apply]
    have hY_eq : Y = N \ X := by
      ext w; refine ⟨fun hwY ↦ ⟨hYN hwY, Set.disjoint_right.mp hdisjXY hwY⟩, fun ⟨hwN, hwX⟩ ↦ ?_⟩
      rcases hXY ▸ hwN with h1 | h2 <;> [exact (hwX h1).elim; exact h2]
    have hrot_N : rot '' N = N := by
      ext w; rcases w with i | (_ | _)
      · simp only [Set.mem_image, N, mem_neighborSet, doubleWheel_adj_inr_inl, rot,
          doubleWheelRotIso_apply]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨.inl (i + k), by simp, by simp⟩⟩
      · simp [N, rot, doubleWheelRotIso_apply]
      · simp [N, rot, doubleWheelRotIso_apply]
    have hrot_Y : rot '' Y = N \ (rot '' X) := by
      rw [hY_eq, Set.image_sdiff rot.injective, hrot_N]
    refine (Iso.isMinor_congr_right (rot.fourSplitIso (.inr true) X Y)).mpr ?_
    rw [show rot (.inr true) = .inr true by simp [rot], hrot_Y]
    rcases hk with hk1 | hk2
    · rw [hrot_X, hk1]
      have hX1 : (Sum.inl '' (↑({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) :
          Set (Fin 5 ⊕ Bool)) = ↑({.inl 0, .inl 1, .inl 2} : Finset (Fin 5 ⊕ Bool)) := by
        ext w; rcases w with i | b <;> [fin_cases i; cases b] <;> simp
      have hY1 : N \ ↑({.inl 0, .inl 1, .inl 2} : Finset (Fin 5 ⊕ Bool)) =
          ↑({.inl 3, .inl 4, .inr false} : Finset (Fin 5 ⊕ Bool)) := by
        ext w; rcases w with i | b <;> [fin_cases i; cases b] <;> simp [N]
      rw [hX1, hY1]; exact isMinor_k33PlusV_dw5_hub_orbit1
    · rw [hrot_X, hk2]
      have hX2 : (Sum.inl '' (↑({0, 1, 3} : Finset (Fin 5)) : Set (Fin 5)) :
          Set (Fin 5 ⊕ Bool)) = ↑({.inl 0, .inl 1, .inl 3} : Finset (Fin 5 ⊕ Bool)) := by
        ext w; rcases w with i | b <;> [fin_cases i; cases b] <;> simp
      have hY2 : N \ ↑({.inl 0, .inl 1, .inl 3} : Finset (Fin 5 ⊕ Bool)) =
          ↑({.inl 2, .inl 4, .inr false} : Finset (Fin 5 ⊕ Bool)) := by
        ext w; rcases w with i | b <;> [fin_cases i; cases b] <;> simp [N]
      rw [hX2, hY2]; exact isMinor_k33PlusV_dw5_hub_orbit2
  have hmin₀ : IsMinor k33PlusV ((doubleWheel 5).fourSplit (.inr true) A₀ B₀) := by
    by_cases hhubA : Sum.inr false ∈ A₀
    · exact (Iso.isMinor_congr_right ((doubleWheel 5).fourSplitSwapIso (.inr true) A₀ B₀)).mpr
        (hno_hub B₀ A₀ (hB₀B.trans hB) (hA₀A.trans hA) (Set.union_comm A₀ B₀ ▸ hA₀B₀)
          hB₀3 hdisj.symm (Set.disjoint_left.mp hdisj hhubA))
    · exact hno_hub A₀ B₀ (hA₀A.trans hA) (hB₀B.trans hB) hA₀B₀ hA₀3 hdisj hhubA
  exact hmin₀.trans (IsMinor.of_le (fourSplit_mono hA₀A hB₀B))

/-- Every $4$-split of a degree-$6$ vertex in `doubleWheel 5` contains `k33PlusV` as a minor. -/
theorem lem3_10_isMinor_k33PlusV_of_isFourSplitAt_doubleWheel_five_deg_six
    {V : Type*} {G : SimpleGraph V} {v : Fin 5 ⊕ Bool}
    (hdeg : ((doubleWheel 5).neighborSet v).ncard = 6)
    (hsplit : (doubleWheel 5).IsFourSplitAt v G) :
    IsMinor k33PlusV G := by
  obtain ⟨b, rfl⟩ := eq_inr_of_ncard_neighborSet_doubleWheel_eq_succ (by decide) hdeg
  have hsplit_true : (doubleWheel 5).IsFourSplitAt (.inr true) G := by
    cases b with
    | true => exact hsplit
    | false =>
      simpa [doubleWheelHubSwapIso_apply] using
        (Iso.isFourSplitAt_iff (doubleWheelHubSwapIso 5) (Iso.refl : G ≃g G) (.inr false)).mp
          hsplit
  rw [isFourSplitAt_iff] at hsplit_true
  obtain ⟨A, B, hA, hB, hAB, hA3, hB3, ⟨isoG⟩⟩ := hsplit_true
  exact (Iso.isMinor_congr_right isoG).mpr
    (isMinor_k33PlusV_of_fourSplit_dw5_inr_true hA hB hAB hA3 hB3)

private def rimCollapse (m : ℕ) (hm : 5 ≤ m) (i : Fin (m + 1)) : Fin m :=
  if i.val = 0 then ⟨0, by omega⟩ else ⟨i.val - 1, by omega⟩

private lemma isMinor_doubleWheel_hub_contract_zero_one {m : ℕ} (hm : 5 ≤ m)
    {A B : Set (Fin (m + 1) ⊕ Bool)}
    (hA : A ⊆ (doubleWheel (m + 1)).neighborSet (.inr true))
    (hB : B ⊆ (doubleWheel (m + 1)).neighborSet (.inr true)) :
    IsMinor
      ((doubleWheel m).fourSplit (.inr true)
        (Sum.map (rimCollapse m hm) (@id Bool) '' A)
        (Sum.map (rimCollapse m hm) (@id Bool) '' B))
      ((doubleWheel (m + 1)).fourSplit (.inr true) A B) := by
  let col := rimCollapse m hm
  let g : Fin (m + 1) ⊕ Bool → Fin m ⊕ Bool := Sum.map col id
  let H₂ := (doubleWheel (m + 1)).fourSplit (.inr true) A B
  let φ : ({x : Fin (m + 1) ⊕ Bool // x ≠ .inr true} ⊕ Bool) →
      ({y : Fin m ⊕ Bool // y ≠ .inr true} ⊕ Bool)
    | .inl ⟨.inl i, _⟩ => .inl ⟨.inl (col i), by simp⟩
    | .inl ⟨.inr false, _⟩ => .inl ⟨.inr false, by simp⟩
    | .inl ⟨.inr true, hx⟩ => (hx rfl).elim
    | .inr b => .inr b
  let sec : ({y : Fin m ⊕ Bool // y ≠ .inr true} ⊕ Bool) →
      ({x : Fin (m + 1) ⊕ Bool // x ≠ .inr true} ⊕ Bool)
    | .inl ⟨.inl j, _⟩ => .inl ⟨.inl ⟨j.val + 1, by omega⟩, by simp⟩
    | .inl ⟨.inr false, _⟩ => .inl ⟨.inr false, by simp⟩
    | .inl ⟨.inr true, hy⟩ => (hy rfl).elim
    | .inr b => .inr b
  have hφ_sec : ∀ u, φ (sec u) = u := by
    rintro (⟨j | (_ | _), hy⟩ | b)
    · simp only [sec, φ, col, rimCollapse, show j.val + 1 ≠ 0 by omega, ↓reduceIte]
      exact congrArg Sum.inl (Subtype.ext (congrArg Sum.inl (Fin.ext (by simp))))
    · rfl
    · exact (hy rfl).elim
    · rfl
  refine isMinor_of_surjective_fibers φ sec hφ_sec ?_ ?_
  · intro u
    by_cases hu0 : u = .inl ⟨.inl ⟨0, by omega⟩, by simp⟩
    · subst hu0
      let x₀ : {x : Fin (m + 1) ⊕ Bool // x ≠ .inr true} ⊕ Bool :=
        .inl ⟨.inl ⟨0, by omega⟩, by simp⟩
      let x₁ : {x : Fin (m + 1) ⊕ Bool // x ≠ .inr true} ⊕ Bool :=
        .inl ⟨.inl ⟨1, by omega⟩, by simp⟩
      have hx₀ : x₀ ∈ φ ⁻¹' {.inl ⟨.inl ⟨0, by omega⟩, by simp⟩} := by
        simp [φ, col, rimCollapse, x₀]
      have hx₁ : x₁ ∈ φ ⁻¹' {.inl ⟨.inl ⟨0, by omega⟩, by simp⟩} := by
        simp [φ, col, rimCollapse, x₁]
      have hpair : ∀ w ∈ φ ⁻¹' {.inl ⟨.inl ⟨0, by omega⟩, by simp⟩}, w = x₀ ∨ w = x₁ := by
        rintro (⟨i | (_ | _), hx⟩ | b) hw
        · have hci : col i = ⟨0, by omega⟩ :=
            Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj hw))
          dsimp only [col, rimCollapse] at hci
          by_cases hi0 : i.val = 0
          · left; exact congrArg Sum.inl (Subtype.ext (congrArg Sum.inl (Fin.ext hi0)))
          · simp only [hi0, ↓reduceIte, Fin.ext_iff] at hci
            right
            exact congrArg Sum.inl (Subtype.ext (congrArg Sum.inl (Fin.ext (by simp; omega))))
        · simp [φ] at hw
        · exact (hx rfl).elim
        · simp [φ] at hw
      have hadj01 : (H₂.induce (φ ⁻¹' {.inl ⟨.inl ⟨0, by omega⟩, by simp⟩})).Adj
          ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩ :=
        fourSplit_adj_inl_inl.mpr (doubleWheel_adj_inl_inl.mpr
          (cycleGraph_adj_succ_of_lt (m + 1) 0 (by omega) (by omega)))
      rw [connected_iff]
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨x₀, hx₀⟩⟩⟩
      rcases hpair a ha with rfl | rfl <;> rcases hpair b hb with rfl | rfl
      · exact Reachable.refl _
      · exact hadj01.reachable
      · exact hadj01.symm.reachable
      · exact Reachable.refl _
    · have hsing : φ ⁻¹' {u} = {sec u} := by
        ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun hwu ↦ ?_, fun h ↦ h ▸ hφ_sec u⟩
        subst hwu; rcases w with ⟨i | (_ | _), hx⟩ | b
        · have hci : (col i).val ≠ 0 := fun h0 ↦ hu0 <| by
            apply congrArg Sum.inl; apply Subtype.ext; exact congrArg Sum.inl (Fin.ext h0)
          have hi0 : i.val ≠ 0 := fun h0 ↦ hci (by simp [col, rimCollapse, h0])
          simp only [φ, sec, col, rimCollapse, hi0, ↓reduceIte]
          exact congrArg Sum.inl (Subtype.ext (congrArg Sum.inl (Fin.ext (by simp; omega))))
        · rfl
        · exact (hx rfl).elim
        · rfl
      rw [hsing]; exact singleton_induce_connected H₂ _
  · have hadj_cyc : ∀ j₁ j₂ : Fin m, (cycleGraph m).Adj j₁ j₂ →
        ∃ i₁ i₂ : Fin (m + 1), col i₁ = j₁ ∧ col i₂ = j₂ ∧ (cycleGraph (m + 1)).Adj i₁ i₂ := by
      have aux : ∀ j₁ j₂ : Fin m, (j₁ - j₂).val = 1 →
          ∃ i₁ i₂ : Fin (m + 1), col i₁ = j₁ ∧ col i₂ = j₂ ∧ (cycleGraph (m + 1)).Adj i₁ i₂ := by
        intro j₁ j₂ hsub1
        by_cases hj2 : j₂.val = m - 1
        · have hj1 : j₁ = ⟨0, by omega⟩ := by
            ext; simp only; rw [Fin.sub_def] at hsub1; simp only [hj2] at hsub1
            have := j₁.isLt
            by_cases hlt : m - (m - 1) + j₁.val < m
            · rw [Nat.mod_eq_of_lt hlt] at hsub1; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsub1; omega
          refine ⟨⟨0, by omega⟩, ⟨m, by omega⟩, by simp [col, rimCollapse, hj1], ?_,
            cycleGraph_adj_zero_pred (m + 1) (by omega)⟩
          ext; simp [col, rimCollapse, hj2, show m ≠ 0 by omega]
        · have hj1 : j₁.val = j₂.val + 1 :=
            (fin_sub_val_eq_one_iff (by omega) (by simp [hj2])).mp hsub1
          have := j₁.isLt; have := j₂.isLt
          refine ⟨⟨j₂.val + 2, by omega⟩, ⟨j₂.val + 1, by omega⟩, ?_, ?_,
            (cycleGraph_adj_succ_of_lt (m + 1) (j₂.val + 1) (by omega) (by omega)).symm⟩
          · ext; simp [col, rimCollapse, hj1]
          · ext; simp [col, rimCollapse]
      intro j₁ j₂ h12
      rcases cycleGraph_adj'.mp h12 with h1 | h2
      · exact aux j₁ j₂ h1
      · obtain ⟨i₂, i₁, hc₂, hc₁, hadj⟩ := aux j₂ j₁ h2
        exact ⟨i₁, i₂, hc₁, hc₂, hadj.symm⟩
    have hlift_mem : ∀ (S : Set (Fin (m + 1) ⊕ Bool))
        (hS : S ⊆ (doubleWheel (m + 1)).neighborSet (.inr true))
        (y : {y : Fin m ⊕ Bool // y ≠ .inr true}), y.1 ∈ g '' S →
        ∃ w ∈ S, ∃ hw : w ≠ .inr true, φ (.inl ⟨w, hw⟩) = .inl y := by
      intro S hS y ⟨w, hwS, hgw⟩
      have hw_ne : w ≠ .inr true := ((doubleWheel (m + 1)).ne_of_adj (hS hwS)).symm
      refine ⟨w, hwS, hw_ne, ?_⟩
      rcases w with i | (_ | _)
      · exact congrArg Sum.inl (Subtype.ext hgw)
      · exact congrArg Sum.inl (Subtype.ext hgw)
      · exact (hw_ne rfl).elim
    intro u v huv
    rcases u with y₁ | (_ | _) <;> rcases v with y₂ | (_ | _)
    · rw [fourSplit_adj_inl_inl] at huv
      rcases y₁ with ⟨j₁ | (_ | _), hy₁⟩ <;> rcases y₂ with ⟨j₂ | (_ | _), hy₂⟩
      · obtain ⟨i₁, i₂, hc₁, hc₂, hadj⟩ := hadj_cyc j₁ j₂ (doubleWheel_adj_inl_inl.mp huv)
        exact ⟨.inl ⟨.inl i₁, by simp⟩, by simp [φ, hc₁], .inl ⟨.inl i₂, by simp⟩,
          by simp [φ, hc₂], fourSplit_adj_inl_inl.mpr (doubleWheel_adj_inl_inl.mpr hadj)⟩
      · exact ⟨sec _, hφ_sec _, .inl ⟨.inr false, by simp⟩, rfl,
          fourSplit_adj_inl_inl.mpr (doubleWheel_adj_inl_inr.mpr trivial)⟩
      · exact (hy₂ rfl).elim
      · exact ⟨.inl ⟨.inr false, by simp⟩, rfl, sec _, hφ_sec _,
          fourSplit_adj_inl_inl.mpr (doubleWheel_adj_inr_inl.mpr trivial)⟩
      · simp at huv
      · exact (hy₂ rfl).elim
      · exact (hy₁ rfl).elim
      · exact (hy₁ rfl).elim
      · exact (hy₁ rfl).elim
    · obtain ⟨w, hwA, hw_ne, hφw⟩ := hlift_mem A hA y₁ (fourSplit_adj_inl_inr_false.mp huv)
      exact ⟨.inl ⟨w, hw_ne⟩, hφw, .inr false, rfl, fourSplit_adj_inl_inr_false.mpr hwA⟩
    · obtain ⟨w, hwB, hw_ne, hφw⟩ := hlift_mem B hB y₁ (fourSplit_adj_inl_inr_true.mp huv)
      exact ⟨.inl ⟨w, hw_ne⟩, hφw, .inr true, rfl, fourSplit_adj_inl_inr_true.mpr hwB⟩
    · obtain ⟨w, hwA, hw_ne, hφw⟩ := hlift_mem A hA y₂ (fourSplit_adj_inr_false_inl.mp huv)
      exact ⟨.inr false, rfl, .inl ⟨w, hw_ne⟩, hφw, fourSplit_adj_inr_false_inl.mpr hwA⟩
    · simp at huv
    · exact ⟨.inr false, rfl, .inr true, rfl, by simp⟩
    · obtain ⟨w, hwB, hw_ne, hφw⟩ := hlift_mem B hB y₂ (fourSplit_adj_inr_true_inl.mp huv)
      exact ⟨.inr true, rfl, .inl ⟨w, hw_ne⟩, hφw, fourSplit_adj_inr_true_inl.mpr hwB⟩
    · exact ⟨.inr true, rfl, .inr false, rfl, by simp⟩
    · simp at huv

private lemma ncard_image_rimCollapse_bounds {m : ℕ} (hm : 5 ≤ m)
    (S : Set (Fin (m + 1) ⊕ Bool)) :
    S.ncard - 1 ≤ (Sum.map (rimCollapse m hm) (@id Bool) '' S).ncard ∧
      (Sum.inl ⟨0, by omega⟩ ∉ S →
        (Sum.map (rimCollapse m hm) (@id Bool) '' S).ncard = S.ncard) := by
  let g : Fin (m + 1) ⊕ Bool → Fin m ⊕ Bool := Sum.map (rimCollapse m hm) id
  have hinj : Set.InjOn g {w : Fin (m + 1) ⊕ Bool | w ≠ .inl ⟨0, by omega⟩} := by
    rintro (i₁ | b₁) h₁ (i₂ | b₂) h₂ heq
    · have hi₁ : i₁.val ≠ 0 := fun h ↦ h₁ (congrArg Sum.inl (Fin.ext h))
      have hi₂ : i₂.val ≠ 0 := fun h ↦ h₂ (congrArg Sum.inl (Fin.ext h))
      simp only [g, Sum.map_inl, Sum.inl.injEq, rimCollapse, hi₁, hi₂, ↓reduceIte,
        Fin.ext_iff] at heq
      exact congrArg Sum.inl (Fin.ext (by omega))
    · simp [g] at heq
    · simp [g] at heq
    · simpa [g] using heq
  refine ⟨?_, fun h0 ↦ by
    have hsub0 : S ⊆ {w : Fin (m + 1) ⊕ Bool | w ≠ .inl ⟨0, by omega⟩} :=
      fun _ hw h ↦ h0 (h ▸ hw)
    exact (hinj.mono hsub0).ncard_image⟩
  have hsub : g '' (S \ {.inl ⟨0, by omega⟩}) ⊆ g '' S := Set.image_mono Set.sdiff_subset
  have hle1 : (S \ {.inl ⟨0, by omega⟩}).ncard ≤ (g '' S).ncard := by
    rw [← (hinj.mono fun _ (h : _ ∈ S \ _) ↦ h.2).ncard_image]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle2 : S.ncard ≤ (S \ {.inl ⟨0, by omega⟩}).ncard + 1 := by
    have hins : S ⊆ insert (.inl ⟨0, by omega⟩) (S \ {.inl ⟨0, by omega⟩}) :=
      fun w hw ↦ by by_cases h : w = .inl ⟨0, by omega⟩ <;> [exact Or.inl h; exact Or.inr ⟨hw, h⟩]
    exact (Set.ncard_le_ncard hins (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  dsimp only [g] at hle1; omega

private lemma isMinor_k33PlusV_of_fourSplit_doubleWheel_inr_true :
    ∀ {n : ℕ} (_ : 5 ≤ n) {A B : Set (Fin n ⊕ Bool)},
      A ⊆ (doubleWheel n).neighborSet (.inr true) →
      B ⊆ (doubleWheel n).neighborSet (.inr true) →
      A ∪ B = (doubleWheel n).neighborSet (.inr true) →
      3 ≤ A.ncard → 3 ≤ B.ncard →
      IsMinor k33PlusV ((doubleWheel n).fourSplit (.inr true) A B)
  | n, hn, A, B, hA, hB, hAB, hA3, hB3 => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction d with
    | zero => exact isMinor_k33PlusV_of_fourSplit_dw5_inr_true hA hB hAB hA3 hB3
    | succ d ih =>
      let m := d + 5
      have hm : 5 ≤ m := by omega
      have : NeZero (m + 1) := ⟨by omega⟩
      have hN_card : ((doubleWheel (m + 1)).neighborSet (.inr true)).ncard = m + 2 :=
        ncard_neighborSet_doubleWheel_inr (m + 1) true
      have hsum7 : 7 ≤ A.ncard + B.ncard := by
        have hunion := Set.ncard_union_le A B
        rw [hAB, hN_card] at hunion; omega
      have hstep_rot : ∀ (X Y : Set (Fin (m + 1) ⊕ Bool)),
          X ⊆ (doubleWheel (m + 1)).neighborSet (.inr true) →
          Y ⊆ (doubleWheel (m + 1)).neighborSet (.inr true) →
          X ∪ Y = (doubleWheel (m + 1)).neighborSet (.inr true) →
          3 ≤ X.ncard → 4 ≤ Y.ncard →
          IsMinor k33PlusV ((doubleWheel (m + 1)).fourSplit (.inr true) X Y) := by
        intro X Y hX hY hXY hX3 hY4
        have hex_k : ∃ k : Fin (m + 1), X.ncard = 3 → Sum.inl k ∉ X := by
          by_cases hXeq3 : X.ncard = 3
          · by_contra! hall
            have hsub : Set.range (Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Bool) ⊆ X := by
              rintro _ ⟨k, rfl⟩; exact (hall k).2
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
              Fintype.card_fin] at hle
            omega
          · exact ⟨⟨0, by omega⟩, fun h ↦ (hXeq3 h).elim⟩
        obtain ⟨k, hk⟩ := hex_k
        let rot := doubleWheelRotIso k
        have hrot_hub : rot (.inr true) = .inr true := by simp [rot]
        let Xr := rot '' X
        let Yr := rot '' Y
        have hrot_N : rot '' (doubleWheel (m + 1)).neighborSet (.inr true) =
            (doubleWheel (m + 1)).neighborSet (.inr true) := by
          ext w; refine ⟨fun ⟨z, hz, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
          · rw [← hw, mem_neighborSet, ← hrot_hub]; exact rot.map_rel_iff.mpr hz
          · refine ⟨rot.symm w, ?_, rot.apply_symm_apply w⟩
            rw [mem_neighborSet, ← rot.symm_apply_eq.mpr hrot_hub.symm]
            exact rot.symm.map_rel_iff.mpr hw
        have hXr : Xr ⊆ (doubleWheel (m + 1)).neighborSet (.inr true) :=
          hrot_N ▸ Set.image_mono hX
        have hYr : Yr ⊆ (doubleWheel (m + 1)).neighborSet (.inr true) :=
          hrot_N ▸ Set.image_mono hY
        have hXYr : Xr ∪ Yr = (doubleWheel (m + 1)).neighborSet (.inr true) := by
          rw [← Set.image_union, hXY, hrot_N]
        have hXr_card : Xr.ncard = X.ncard := Set.ncard_image_of_injective X rot.injective
        have hYr_card : Yr.ncard = Y.ncard := Set.ncard_image_of_injective Y rot.injective
        let g : Fin (m + 1) ⊕ Bool → Fin m ⊕ Bool := Sum.map (rimCollapse m hm) id
        have hNm_eq : g '' (doubleWheel (m + 1)).neighborSet (.inr true) =
            (doubleWheel m).neighborSet (.inr true) := by
          ext w; rcases w with j | (_ | _)
          · simp only [mem_neighborSet, doubleWheel_adj_inr_inl, iff_true]
            exact ⟨.inl ⟨j.val + 1, by omega⟩, doubleWheel_adj_inr_inl.mpr trivial,
              by simp [g, rimCollapse]⟩
          · exact iff_of_true ⟨.inr false, by simp, rfl⟩ (by simp)
          · refine iff_of_false ?_ (by simp)
            rintro ⟨i | (_ | _), hz, hgz⟩ <;> [simp [g] at hgz; simp [g] at hgz; simp at hz]
        have hX'_card : 3 ≤ (g '' Xr).ncard := by
          have hbnd := ncard_image_rimCollapse_bounds hm Xr
          by_cases hXeq3 : X.ncard = 3
          · have hnot0 : Sum.inl ⟨0, by omega⟩ ∉ Xr := by
              rintro ⟨z, hzX, hrz⟩
              have hzk : z = .inl k := rot.injective <| by
                have hkk : rot (.inl k) = .inl ⟨0, by omega⟩ := by
                  rw [doubleWheelRotIso_apply, Sum.map_inl, sub_self]
                  exact congrArg Sum.inl (Fin.ext (by simp))
                exact hrz.trans hkk.symm
              exact hk hXeq3 (hzk ▸ hzX)
            dsimp only [g]; rw [hbnd.2 hnot0, hXr_card, hXeq3]
          · dsimp only [g]; omega
        have hY'_card : 3 ≤ (g '' Yr).ncard := by
          have hbnd := (ncard_image_rimCollapse_bounds hm Yr).1; dsimp only [g]; omega
        have hmin_m := ih (by omega) (g '' Xr) (g '' Yr)
          (show g '' Xr ⊆ (doubleWheel m).neighborSet (.inr true) from
            hNm_eq ▸ Set.image_mono hXr)
          (show g '' Yr ⊆ (doubleWheel m).neighborSet (.inr true) from
            hNm_eq ▸ Set.image_mono hYr)
          (by rw [← Set.image_union, hXYr, hNm_eq]) hX'_card hY'_card
        have hmin_Xr := hmin_m.trans (isMinor_doubleWheel_hub_contract_zero_one hm hXr hYr)
        refine (Iso.isMinor_congr_right (rot.fourSplitIso (.inr true) X Y)).mpr ?_
        rw [hrot_hub]; exact hmin_Xr
      by_cases hB4 : 4 ≤ B.ncard
      · exact hstep_rot A B hA hB hAB hA3 hB4
      · exact (Iso.isMinor_congr_right
          ((doubleWheel (m + 1)).fourSplitSwapIso (.inr true) A B)).mpr
            (hstep_rot B A hB hA (Set.union_comm A B ▸ hAB) hB3 (by omega))

private lemma isMinor_k33PlusV_of_isFourSplitAt_doubleWheel_inr {n : ℕ} (hn : 5 ≤ n)
    {V : Type*} {G : SimpleGraph V} (b : Bool)
    (hsplit : (doubleWheel n).IsFourSplitAt (.inr b) G) : IsMinor k33PlusV G := by
  have hsplit_true : (doubleWheel n).IsFourSplitAt (.inr true) G := by
    cases b with
    | true => exact hsplit
    | false =>
      simpa [doubleWheelHubSwapIso_apply] using
        (Iso.isFourSplitAt_iff (doubleWheelHubSwapIso n) (Iso.refl : G ≃g G) (.inr false)).mp
          hsplit
  rw [isFourSplitAt_iff] at hsplit_true
  obtain ⟨A, B, hA, hB, hAB, hA3, hB3, ⟨isoG⟩⟩ := hsplit_true
  exact (Iso.isMinor_congr_right isoG).mpr
    (isMinor_k33PlusV_of_fourSplit_doubleWheel_inr_true hn hA hB hAB hA3 hB3)

/-- For every `n ≥ 6`, every $4$-split of a hub vertex (degree `n + 1`) in `doubleWheel n`
contains `k33PlusV` as a minor. -/
theorem lem3_11_isMinor_k33PlusV_of_isFourSplitAt_doubleWheel_hub {n : ℕ} (hn : 6 ≤ n)
    {V : Type*} {G : SimpleGraph V} {v : Fin n ⊕ Bool}
    (hdeg : ((doubleWheel n).neighborSet v).ncard = n + 1)
    (hsplit : (doubleWheel n).IsFourSplitAt v G) :
    IsMinor k33PlusV G := by
  obtain ⟨b, rfl⟩ := eq_inr_of_ncard_neighborSet_doubleWheel_eq_succ (by omega) hdeg
  exact isMinor_k33PlusV_of_isFourSplitAt_doubleWheel_inr (by omega) b hsplit

/-- For every `n ≥ 5`, a $4$-split of `doubleWheel n` is $(K_{3,3}+v)$-minor-free if and only if
it is isomorphic to `doubleWheel (n + 1)`. -/
theorem isFourSplit_doubleWheel_not_isMinor_k33PlusV_iff {n : ℕ} (hn : 5 ≤ n)
    {V : Type*} {G : SimpleGraph V} :
    ((doubleWheel n).IsFourSplit G ∧ ¬ IsMinor k33PlusV G) ↔
      Nonempty (G ≃g doubleWheel (n + 1)) := by
  rw [isFourSplit_iff]
  refine ⟨fun ⟨⟨v, hv⟩, hnotmin⟩ ↦ ?_, fun ⟨eG⟩ ↦ ?_⟩
  · rcases v with i | b
    · exact (isFourSplitAt_doubleWheel_deg_four_iff_of_four_le (by omega)
        (ncard_neighborSet_doubleWheel_inl (by omega) i)).mp ⟨hv, hnotmin⟩
    · exact (hnotmin (isMinor_k33PlusV_of_isFourSplitAt_doubleWheel_inr hn b hv)).elim
  · have hdeg : ((doubleWheel n).neighborSet (.inl ⟨0, by omega⟩)).ncard = 4 :=
      ncard_neighborSet_doubleWheel_inl (by omega) ⟨0, by omega⟩
    obtain ⟨hsplitAt, hnotmin⟩ :=
      (isFourSplitAt_doubleWheel_deg_four_iff_of_four_le (by omega) hdeg).mpr ⟨eG⟩
    exact ⟨⟨.inl ⟨0, by omega⟩, hsplitAt⟩, hnotmin⟩

end Papers.arxiv_2310_12283
