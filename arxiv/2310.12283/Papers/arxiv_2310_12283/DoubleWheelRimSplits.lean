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
# Degree-$4$ Rim Splits of Double Wheels

This module characterizes $(K_{3,3}+v)$-minor-free $4$-splits of degree-$4$ rim vertices in double
wheels $DW_n$ (`n ≥ 4`) under standard Lean axioms (Section 3, and `\label{lem3.13}` of
Wei–Xu–Yang–Zhang, `arXiv:2310.12283`):

1. **General degree-$4$ rim-split characterization
   (`isFourSplitAt_doubleWheel_deg_four_iff_of_four_le`)**: for `n ≥ 4` and a degree-$4$ vertex
   `v` of `doubleWheel n`, a $4$-split at `v` is $(K_{3,3}+v)$-minor-free if and only if it is
   isomorphic to `doubleWheel (n + 1)`.
2. **Named cases**:
   - `n = 4` (`lem3_16_isFourSplitAt_doubleWheel_four_deg_four_iff`),
   - `n = 5` (`lem3_12_isFourSplitAt_doubleWheel_five_deg_four_iff`),
   - `n ≥ 6` (`lem3_13_isFourSplitAt_doubleWheel_deg_four_iff`).
-/

public section

namespace Papers.arxiv_2310_12283

open SimpleGraph

open scoped Papers.arxiv_2310_12283

/-! ### Degree-$4$ Rim Splits of Double Wheels (Lemmas 3.16, 3.12 & 3.13) -/

private def dwRimStdA (n : ℕ) (hn : 4 ≤ n) : Set (Fin n ⊕ Bool) :=
  {.inl ⟨1, by omega⟩, .inr false, .inr true}

private def dwRimStdB (n : ℕ) (hn : 4 ≤ n) : Set (Fin n ⊕ Bool) :=
  {.inl ⟨n - 1, by omega⟩, .inr false, .inr true}

private def dwRimToNext (n : ℕ) (hn : 4 ≤ n) :
    ({x : Fin n ⊕ Bool // x ≠ .inl ⟨0, by omega⟩} ⊕ Bool) → (Fin (n + 1) ⊕ Bool)
  | .inr true => .inl ⟨0, by omega⟩
  | .inr false => .inl ⟨1, by omega⟩
  | .inl ⟨.inl i, _⟩ => .inl ⟨i.val + 1, by omega⟩
  | .inl ⟨.inr b, _⟩ => .inr b

private def dwRimFromNext (n : ℕ) (hn : 4 ≤ n) :
    (Fin (n + 1) ⊕ Bool) → ({x : Fin n ⊕ Bool // x ≠ .inl ⟨0, by omega⟩} ⊕ Bool)
  | .inl j =>
    if hj0 : j.val = 0 then .inr true
    else if hj1 : j.val = 1 then .inr false
    else .inl ⟨.inl ⟨j.val - 1, by omega⟩, fun h ↦ by
      have hv := congrArg Fin.val (Sum.inl.inj h); dsimp only at hv; omega⟩
  | .inr b => .inl ⟨.inr b, by simp⟩

private def doubleWheelRimSplitIso {n : ℕ} (hn : 4 ≤ n) :
    (doubleWheel n).fourSplit (.inl ⟨0, by omega⟩) (dwRimStdA n hn) (dwRimStdB n hn) ≃g
      doubleWheel (n + 1) where
  toFun := dwRimToNext n hn
  invFun := dwRimFromNext n hn
  left_inv u := by
    rcases u with ⟨i | b, hx⟩ | (_ | _)
    · have hi0 : i.val ≠ 0 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
      have h1 : i.val + 1 ≠ 0 := by omega
      have h2 : i.val + 1 ≠ 1 := by omega
      simp only [dwRimToNext, dwRimFromNext, h1, h2, ↓reduceDIte]
      exact congrArg Sum.inl (Subtype.ext (congrArg Sum.inl (Fin.ext (by simp))))
    · rfl
    · simp [dwRimToNext, dwRimFromNext]
    · simp [dwRimToNext, dwRimFromNext]
  right_inv w := by
    rcases w with j | b
    · dsimp only [dwRimFromNext]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceDIte, dwRimToNext]; exact congrArg Sum.inl (Fin.ext hj0.symm)
      · by_cases hj1 : j.val = 1
        · simp only [hj1, ↓reduceDIte, dwRimToNext]; exact congrArg Sum.inl (Fin.ext hj1.symm)
        · simp only [hj0, hj1, ↓reduceDIte, dwRimToNext]
          exact congrArg Sum.inl (Fin.ext (by simp; omega))
    · rfl
  map_rel_iff' {u w} := by
    change (doubleWheel (n + 1)).Adj (dwRimToNext n hn u) (dwRimToNext n hn w) ↔
      ((doubleWheel n).fourSplit (.inl ⟨0, by omega⟩) (dwRimStdA n hn) (dwRimStdB n hn)).Adj u w
    have hadj_shift : ∀ (i j : Fin n), i.val ≠ 0 → j.val ≠ 0 →
        ((cycleGraph (n + 1)).Adj ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ↔
          (cycleGraph n).Adj i j) := fun i j hi0 hj0 ↦ by
      rw [cycleGraph_adj', cycleGraph_adj', fin_sub_val_eq_one_iff (by omega) (by simp),
        fin_sub_val_eq_one_iff (by omega) (by simp),
        fin_sub_val_eq_one_iff (by omega) (by simp [hi0]),
        fin_sub_val_eq_one_iff (by omega) (by simp [hj0])]
      simp only; omega
    have hadj_one : ∀ (i : Fin n), i.val ≠ 0 →
        ((cycleGraph (n + 1)).Adj ⟨i.val + 1, by omega⟩ ⟨1, by omega⟩ ↔ i.val = 1) :=
      fun i hi0 ↦ by
        have := i.isLt; rw [cycleGraph_adj']
        have h1 : (⟨i.val + 1, by omega⟩ - ⟨1, by omega⟩ : Fin (n + 1)).val = 1 ↔ i.val = 1 := by
          rw [fin_sub_val_eq_one_iff (by omega) (by simp)]; simp only; omega
        have h2 : (⟨1, by omega⟩ - ⟨i.val + 1, by omega⟩ : Fin (n + 1)).val ≠ 1 := by
          rw [Fin.sub_def]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact ⟨fun h ↦ h.elim h1.mp (fun h' ↦ (h2 h').elim), fun h ↦ Or.inl (h1.mpr h)⟩
    have hadj_zero : ∀ (i : Fin n), i.val ≠ 0 →
        ((cycleGraph (n + 1)).Adj ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ ↔ i.val = n - 1) :=
      fun i hi0 ↦ by
        have := i.isLt; rw [cycleGraph_adj']
        have h1 : (⟨i.val + 1, by omega⟩ - ⟨0, by omega⟩ : Fin (n + 1)).val ≠ 1 := by
          rw [ne_eq, fin_sub_val_eq_one_iff (by omega) (by simp)]; simp only; omega
        have h2 : (⟨0, by omega⟩ - ⟨i.val + 1, by omega⟩ : Fin (n + 1)).val = 1 ↔
            i.val = n - 1 := by
          rw [Fin.sub_def]; simp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact ⟨fun h ↦ h.elim (fun h' ↦ (h1 h').elim) h2.mp, fun h ↦ Or.inr (h2.mpr h)⟩
    rcases u with ⟨i | b₁, hx⟩ | (_ | _) <;> rcases w with ⟨j | b₂, hy⟩ | (_ | _)
    · simp only [dwRimToNext, doubleWheel_adj_inl_inl, fourSplit_adj_inl_inl]
      exact hadj_shift i j (fun h ↦ hx (congrArg Sum.inl (Fin.ext h)))
        (fun h ↦ hy (congrArg Sum.inl (Fin.ext h)))
    · simp [dwRimToNext]
    · have hi0 : i.val ≠ 0 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
      simp only [dwRimToNext, doubleWheel_adj_inl_inl, fourSplit_adj_inl_inr_false,
        hadj_one i hi0, dwRimStdA, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq,
        Fin.ext_iff, reduceCtorEq, or_false]
    · have hi0 : i.val ≠ 0 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
      simp only [dwRimToNext, doubleWheel_adj_inl_inl, fourSplit_adj_inl_inr_true,
        hadj_zero i hi0, dwRimStdB, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq,
        Fin.ext_iff, reduceCtorEq, or_false]
    · simp [dwRimToNext]
    · simp [dwRimToNext]
    · simp [dwRimToNext, dwRimStdA]
    · simp [dwRimToNext, dwRimStdB]
    · have hj0 : j.val ≠ 0 := fun h ↦ hy (congrArg Sum.inl (Fin.ext h))
      simp only [dwRimToNext, doubleWheel_adj_inl_inl, fourSplit_adj_inr_false_inl]
      rw [adj_comm, hadj_one j hj0]; simp [dwRimStdA, Fin.ext_iff]
    · simp [dwRimToNext, dwRimStdA]
    · simp [dwRimToNext]
    · simp only [dwRimToNext, doubleWheel_adj_inl_inl, fourSplit_adj_inr_inr]
      exact iff_of_true (cycleGraph_adj_succ_of_lt (n + 1) 0 (by omega) (by omega)).symm
        (by decide)
    · have hj0 : j.val ≠ 0 := fun h ↦ hy (congrArg Sum.inl (Fin.ext h))
      simp only [dwRimToNext, doubleWheel_adj_inl_inl, fourSplit_adj_inr_true_inl]
      rw [adj_comm, hadj_zero j hj0]; simp [dwRimStdB, Fin.ext_iff]
    · simp [dwRimToNext, dwRimStdB]
    · simp only [dwRimToNext, doubleWheel_adj_inl_inl, fourSplit_adj_inr_inr]
      exact iff_of_true (cycleGraph_adj_succ_of_lt (n + 1) 0 (by omega) (by omega)) (by decide)
    · simp [dwRimToNext]

private lemma isMinor_k33PlusV_dw4_rim_bad1 :
    IsMinor k33PlusV
      ((doubleWheel 4).fourSplit (.inl 0)
        (↑({.inl 1, .inl 3, .inr true} : Finset (Fin 4 ⊕ Bool)))
        (↑({.inl 1, .inl 3, .inr false} : Finset (Fin 4 ⊕ Bool)))) := by
  let r : ∀ i : Fin 4, i ≠ 0 → {x : Fin 4 ⊕ Bool // x ≠ .inl 0} ⊕ Bool :=
    fun i hi ↦ .inl ⟨.inl i, by simpa using hi⟩
  let h : Bool → {x : Fin 4 ⊕ Bool // x ≠ .inl 0} ⊕ Bool := fun b ↦ .inl ⟨.inr b, by simp⟩
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 4 ⊕ Bool // x ≠ .inl 0} ⊕ Bool)
    | none => {.inr true} | some (.inl 0) => {h false} | some (.inl 1) => {.inr false}
    | some (.inl 2) => {r 2 (by decide)} | some (.inr 0) => {r 1 (by decide)}
    | some (.inr 1) => {r 3 (by decide)} | some (.inr 2) => {h true}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private lemma isMinor_k33PlusV_dw4_rim_bad2 :
    IsMinor k33PlusV
      ((doubleWheel 4).fourSplit (.inl 0)
        (↑({.inl 1, .inr false, .inr true} : Finset (Fin 4 ⊕ Bool)))
        (↑({.inl 1, .inl 3, .inr false} : Finset (Fin 4 ⊕ Bool)))) := by
  let r : ∀ i : Fin 4, i ≠ 0 → {x : Fin 4 ⊕ Bool // x ≠ .inl 0} ⊕ Bool :=
    fun i hi ↦ .inl ⟨.inl i, by simpa using hi⟩
  let h : Bool → {x : Fin 4 ⊕ Bool // x ≠ .inl 0} ⊕ Bool := fun b ↦ .inl ⟨.inr b, by simp⟩
  let B : Option (Fin 3 ⊕ Fin 3) → Finset ({x : Fin 4 ⊕ Bool // x ≠ .inl 0} ⊕ Bool)
    | none => {r 2 (by decide)} | some (.inl 0) => {r 1 (by decide)}
    | some (.inl 1) => {r 3 (by decide)} | some (.inl 2) => {.inr false}
    | some (.inr 0) => {h false} | some (.inr 1) => {h true} | some (.inr 2) => {.inr true}
  exact isMinor_k33PlusV_of_branchMap B (by decide) (by decide) (by decide) (by decide)

private def liftDw4Idx (n : ℕ) (hn : 4 ≤ n) : Fin 4 → Fin n
  | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨2, by omega⟩ | 3 => ⟨n - 1, by omega⟩

private def liftDw4Nbr (n : ℕ) (hn : 4 ≤ n) : Fin 4 ⊕ Bool → Fin n ⊕ Bool :=
  Sum.map (liftDw4Idx n hn) id

private lemma isMinor_dw4_fourSplit_of_four_le {n : ℕ} (hn : 4 ≤ n)
    (A₄ B₄ : Set (Fin 4 ⊕ Bool)) :
    IsMinor ((doubleWheel 4).fourSplit (.inl 0) A₄ B₄)
      ((doubleWheel n).fourSplit (.inl ⟨0, by omega⟩)
        (liftDw4Nbr n hn '' A₄) (liftDw4Nbr n hn '' B₄)) := by
  let v₀ : Fin n ⊕ Bool := .inl ⟨0, by omega⟩
  let Hn := (doubleWheel n).fourSplit v₀ (liftDw4Nbr n hn '' A₄) (liftDw4Nbr n hn '' B₄)
  let col : Fin n → Fin 4 := fun x ↦
    if x.val = 0 then 0 else if x.val = 1 then 1 else if x.val = n - 1 then 3 else 2
  let φ : ({x : Fin n ⊕ Bool // x ≠ v₀} ⊕ Bool) → ({y : Fin 4 ⊕ Bool // y ≠ .inl 0} ⊕ Bool)
    | .inl ⟨.inl x, hx⟩ =>
      .inl ⟨.inl (col x), by
        have hx0 : x.val ≠ 0 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
        dsimp only [col]; split_ifs with h0 <;> [exact (hx0 h0).elim; decide; decide; decide]⟩
    | .inl ⟨.inr b, _⟩ => .inl ⟨.inr b, by simp⟩
    | .inr b => .inr b
  let sec : ({y : Fin 4 ⊕ Bool // y ≠ .inl 0} ⊕ Bool) → ({x : Fin n ⊕ Bool // x ≠ v₀} ⊕ Bool)
    | .inl ⟨.inl j, hy⟩ =>
      .inl ⟨.inl (liftDw4Idx n hn j), by
        match j with
        | 0 => exact (hy rfl).elim
        | 1 | 2 => simp [v₀, liftDw4Idx, Fin.ext_iff]
        | 3 => simp [v₀, liftDw4Idx, Fin.ext_iff]; omega⟩
    | .inl ⟨.inr b, _⟩ => .inl ⟨.inr b, by simp [v₀]⟩
    | .inr b => .inr b
  have hφ_sec : ∀ u, φ (sec u) = u := by
    rintro (⟨j | b, hy⟩ | b)
    · match j with
      | 0 => exact (hy rfl).elim
      | 1 | 2 | 3 =>
        apply congrArg Sum.inl; apply Subtype.ext; apply congrArg Sum.inl
        simp only [liftDw4Idx, col]; split_ifs <;> first | rfl | contradiction | omega
    · rfl
    · rfl
  let g : Fin n → {x : Fin n ⊕ Bool // x ≠ v₀} ⊕ Bool := fun i ↦
    if hi : i.val = 0 then .inr false
    else .inl ⟨.inl i, fun h ↦ hi (congrArg Fin.val (Sum.inl.inj h))⟩
  have hM2 : φ ⁻¹' {.inl ⟨.inl 2, by simp⟩} = g '' {i : Fin n | 2 ≤ i.val ∧ i.val ≤ n - 2} := by
    ext w; constructor
    · rintro hwu; rcases w with ⟨x | b, hx⟩ | b
      · have := x.isLt
        have hx0 : x.val ≠ 0 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
        have hc2 : col x = 2 := Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj hwu))
        refine ⟨x, ?_, by simp [g, hx0]⟩
        simp only [Set.mem_ofPred_eq]
        simp only [col] at hc2
        split_ifs at hc2 <;> omega
      · simp [φ] at hwu
      · simp [φ] at hwu
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      have hx0 : x.val ≠ 0 := by omega
      simp only [Set.mem_preimage, Set.mem_singleton_iff, g, hx0, ↓reduceDIte, φ]
      apply congrArg Sum.inl; apply Subtype.ext; apply congrArg Sum.inl
      simp only [col]; split_ifs <;> first | rfl | contradiction | omega
  have hsing_eq : ∀ u, u ≠ .inl ⟨.inl 2, by simp⟩ → φ ⁻¹' {u} = {sec u} := by
    intro u hu2; ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hwu ↦ ?_, fun h ↦ h ▸ hφ_sec u⟩
    subst hwu; rcases w with ⟨x | b, hx⟩ | b
    · have hx0 : x.val ≠ 0 := fun h ↦ hx (congrArg Sum.inl (Fin.ext h))
      dsimp only [φ, sec, col] at hu2 ⊢
      split_ifs at hu2 ⊢ with h0 h1 hn1
      · exact (hx0 h0).elim
      · exact congrArg Sum.inl
          (Subtype.ext (congrArg Sum.inl (Fin.ext (by simp [liftDw4Idx, h1]))))
      · exact congrArg Sum.inl
          (Subtype.ext (congrArg Sum.inl (Fin.ext (by simp [liftDw4Idx, hn1]))))
      · exact (hu2 (congrArg Sum.inl (Subtype.ext rfl))).elim
    · rfl
    · rfl
  refine isMinor_of_surjective_fibers φ sec hφ_sec ?_ ?_
  · intro u
    by_cases hu2 : u = .inl ⟨.inl 2, by simp⟩
    · subst hu2; rw [hM2]
      let S := g '' {i : Fin n | 2 ≤ i.val ∧ i.val ≤ n - 2}
      have hmem : ∀ (k : ℕ) (hk : k < n), 2 ≤ k → k ≤ n - 2 → g ⟨k, hk⟩ ∈ S :=
        fun k hk h1 h2 ↦ ⟨⟨k, hk⟩, ⟨h1, h2⟩, rfl⟩
      have haS : g ⟨2, by omega⟩ ∈ S := hmem 2 (by omega) le_rfl (by omega)
      have hreach : ∀ (d : ℕ) (hd : 2 + d ≤ n - 2),
          (Hn.induce S).Reachable ⟨g ⟨2, by omega⟩, haS⟩
            ⟨g ⟨2 + d, by omega⟩, hmem (2 + d) (by omega) (by omega) hd⟩ := by
        intro d; induction d with
        | zero => intro _; exact Reachable.refl _
        | succ d ih =>
          intro hd
          have hk0 : 2 + d ≠ 0 := by omega
          have hk10 : 2 + (d + 1) ≠ 0 := by omega
          have hadj : (Hn.induce S).Adj
              ⟨g ⟨2 + d, by omega⟩, hmem (2 + d) (by omega) (by omega) (by omega)⟩
              ⟨g ⟨2 + (d + 1), by omega⟩, hmem (2 + (d + 1)) (by omega) (by omega) hd⟩ := by
            simp only [induce_adj, Hn, g, hk0, hk10, ↓reduceDIte,
              fourSplit_adj_inl_inl, doubleWheel_adj_inl_inl]
            simpa [Nat.add_assoc] using
              cycleGraph_adj_succ_of_lt n (2 + d) (by omega) (by omega)
          exact (ih (by omega)).trans hadj.reachable
      rw [connected_iff]
      refine ⟨fun a b ↦ ?_, ⟨⟨g ⟨2, by omega⟩, haS⟩⟩⟩
      have hto : ∀ z : S, (Hn.induce S).Reachable ⟨g ⟨2, by omega⟩, haS⟩ z := by
        rintro ⟨_, ⟨i, ⟨hi2, hin⟩, rfl⟩⟩
        have heq : (⟨g i, ⟨i, ⟨hi2, hin⟩, rfl⟩⟩ : S) =
            ⟨g ⟨2 + (i.val - 2), by omega⟩,
              hmem (2 + (i.val - 2)) (by omega) (by omega) (by omega)⟩ :=
          Subtype.ext (congrArg g (Fin.ext (by simp; omega)))
        rw [heq]; exact hreach (i.val - 2) (by omega)
      exact (hto a).symm.trans (hto b)
    · rw [hsing_eq u hu2]; exact singleton_induce_connected Hn _
  · let x_n2 : {x : Fin n ⊕ Bool // x ≠ v₀} ⊕ Bool := .inl ⟨.inl ⟨n - 2, by omega⟩,
      fun h ↦ by have := congrArg Fin.val (Sum.inl.inj h); simp at this; omega⟩
    have hp_n2 : φ x_n2 = .inl ⟨.inl 2, by simp⟩ := by
      dsimp only [φ, x_n2]; apply congrArg Sum.inl; apply Subtype.ext; apply congrArg Sum.inl
      simp only [col]; split_ifs <;> first | rfl | omega
    intro u v huv
    rcases u with x | b₁ <;> rcases v with y | b₂
    · rcases x with ⟨i | b₁, hu⟩ <;> rcases y with ⟨j | b₂, hv⟩
      · rw [fourSplit_adj_inl_inl, doubleWheel_adj_inl_inl] at huv
        fin_cases i <;> fin_cases j <;> first
          | exact (hu rfl).elim
          | exact (hv rfl).elim
          | (exfalso; revert huv; decide)
          | exact ⟨sec _, hφ_sec _, sec _, hφ_sec _, fourSplit_adj_inl_inl.mpr
              (doubleWheel_adj_inl_inl.mpr (cycleGraph_adj_succ_of_lt n 1 (by omega) (by omega)))⟩
          | exact ⟨sec _, hφ_sec _, sec _, hφ_sec _, fourSplit_adj_inl_inl.mpr
              (doubleWheel_adj_inl_inl.mpr
                (cycleGraph_adj_succ_of_lt n 1 (by omega) (by omega)).symm)⟩
          | (refine ⟨x_n2, hp_n2, sec _, hφ_sec _,
               fourSplit_adj_inl_inl.mpr (doubleWheel_adj_inl_inl.mpr ?_)⟩
             simpa [liftDw4Idx, show n - 2 + 1 = n - 1 by omega] using
               cycleGraph_adj_succ_of_lt n (n - 2) (by omega) (by omega))
          | (refine ⟨sec _, hφ_sec _, x_n2, hp_n2,
               fourSplit_adj_inl_inl.mpr (doubleWheel_adj_inl_inl.mpr ?_)⟩
             simpa [liftDw4Idx, show n - 2 + 1 = n - 1 by omega] using
               (cycleGraph_adj_succ_of_lt n (n - 2) (by omega) (by omega)).symm)
      · exact ⟨sec _, hφ_sec _, .inl ⟨.inr b₂, by simp⟩, rfl,
          fourSplit_adj_inl_inl.mpr (doubleWheel_adj_inl_inr.mpr trivial)⟩
      · exact ⟨.inl ⟨.inr b₁, by simp⟩, rfl, sec _, hφ_sec _,
          fourSplit_adj_inl_inl.mpr (doubleWheel_adj_inr_inl.mpr trivial)⟩
      · exact ⟨sec _, hφ_sec _, sec _, hφ_sec _, fourSplit_adj_inl_inl.mpr
          (doubleWheel_adj_inr_inr.mpr
            (doubleWheel_adj_inr_inr.mp (fourSplit_adj_inl_inl.mp huv)))⟩
    · rcases x with ⟨i | b₁, hu⟩ <;> cases b₂
      · exact ⟨sec _, hφ_sec _, .inr false, rfl,
          fourSplit_adj_inl_inr_false.mpr ⟨.inl i, fourSplit_adj_inl_inr_false.mp huv, rfl⟩⟩
      · exact ⟨sec _, hφ_sec _, .inr true, rfl,
          fourSplit_adj_inl_inr_true.mpr ⟨.inl i, fourSplit_adj_inl_inr_true.mp huv, rfl⟩⟩
      · exact ⟨sec _, hφ_sec _, .inr false, rfl,
          fourSplit_adj_inl_inr_false.mpr ⟨.inr b₁, fourSplit_adj_inl_inr_false.mp huv, rfl⟩⟩
      · exact ⟨sec _, hφ_sec _, .inr true, rfl,
          fourSplit_adj_inl_inr_true.mpr ⟨.inr b₁, fourSplit_adj_inl_inr_true.mp huv, rfl⟩⟩
    · cases b₁ <;> rcases y with ⟨j | b₂, hv⟩
      · exact ⟨.inr false, rfl, sec _, hφ_sec _,
          fourSplit_adj_inr_false_inl.mpr ⟨.inl j, fourSplit_adj_inr_false_inl.mp huv, rfl⟩⟩
      · exact ⟨.inr false, rfl, sec _, hφ_sec _,
          fourSplit_adj_inr_false_inl.mpr ⟨.inr b₂, fourSplit_adj_inr_false_inl.mp huv, rfl⟩⟩
      · exact ⟨.inr true, rfl, sec _, hφ_sec _,
          fourSplit_adj_inr_true_inl.mpr ⟨.inl j, fourSplit_adj_inr_true_inl.mp huv, rfl⟩⟩
      · exact ⟨.inr true, rfl, sec _, hφ_sec _,
          fourSplit_adj_inr_true_inl.mpr ⟨.inr b₂, fourSplit_adj_inr_true_inl.mp huv, rfl⟩⟩
    · exact ⟨.inr b₁, rfl, .inr b₂, rfl, fourSplit_adj_inr_inr.mpr (fourSplit_adj_inr_inr.mp huv)⟩

private def dw4RimSym (refl hub : Bool) : Fin 4 ⊕ Bool → Fin 4 ⊕ Bool :=
  Sum.map (if refl then Neg.neg else id) (if hub then Bool.not else id)

private def dw4ReflIso : doubleWheel 4 ≃g doubleWheel 4 where
  toFun := Sum.map Neg.neg id
  invFun := Sum.map Neg.neg id
  left_inv u := by rcases u with i | b <;> simp
  right_inv u := by rcases u with i | b <;> simp
  map_rel_iff' {u w} := by revert u w; decide

private lemma dw4ReflIso_apply (u : Fin 4 ⊕ Bool) :
    dw4ReflIso u = Sum.map Neg.neg id u := rfl

private lemma dw4_rim_minimal_orbits :
    ∀ A₄ ∈ ({.inl 1, .inl 3, .inr false, .inr true} : Finset (Fin 4 ⊕ Bool)).powersetCard 3,
    ∀ B₄ ∈ ({.inl 1, .inl 3, .inr false, .inr true} : Finset (Fin 4 ⊕ Bool)).powersetCard 3,
    A₄ ∪ B₄ = {.inl 1, .inl 3, .inr false, .inr true} →
    (A₄ = {.inl 1, .inr false, .inr true} ∧ B₄ = {.inl 3, .inr false, .inr true}) ∨
    (B₄ = {.inl 1, .inr false, .inr true} ∧ A₄ = {.inl 3, .inr false, .inr true}) ∨
    ∃ (sw refl hub : Bool),
      (Finset.image (dw4RimSym refl hub) (if sw then B₄ else A₄) =
          {.inl 1, .inl 3, .inr true} ∧
        Finset.image (dw4RimSym refl hub) (if sw then A₄ else B₄) =
          {.inl 1, .inl 3, .inr false}) ∨
      (Finset.image (dw4RimSym refl hub) (if sw then B₄ else A₄) =
          {.inl 1, .inr false, .inr true} ∧
        Finset.image (dw4RimSym refl hub) (if sw then A₄ else B₄) =
          {.inl 1, .inl 3, .inr false}) := by decide

private lemma neighborSet_doubleWheel_inl_zero {n : ℕ} (hn : 4 ≤ n) :
    (doubleWheel n).neighborSet (.inl ⟨0, by omega⟩) =
      {.inl ⟨1, by omega⟩, .inl ⟨n - 1, by omega⟩, .inr false, .inr true} := by
  ext w; rcases w with j | (_ | _)
  · simp only [mem_neighborSet, doubleWheel_adj_inl_inl, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hcyc : (cycleGraph (m + 4)).neighborSet ⟨0, by omega⟩ =
        {⟨0, by omega⟩ - 1, ⟨0, by omega⟩ + 1} := cycleGraph_neighborSet
    change j ∈ (cycleGraph (m + 4)).neighborSet ⟨0, by omega⟩ ↔ _
    rw [hcyc, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hm1 : (⟨0, by omega⟩ - 1 : Fin (m + 4)) = ⟨m + 4 - 1, by omega⟩ := by
      ext; rw [Fin.sub_def]; simp
    have hp1 : (⟨0, by omega⟩ + 1 : Fin (m + 4)) = ⟨1, by omega⟩ := by ext; simp
    rw [hm1, hp1, or_comm]
  · simp
  · simp

/-- For `n ≥ 4`, a $4$-split of a degree-$4$ vertex in `doubleWheel n` is
$(K_{3,3}+v)$-minor-free if and only if it is isomorphic to `doubleWheel (n + 1)`. -/
theorem isFourSplitAt_doubleWheel_deg_four_iff_of_four_le {n : ℕ} (hn : 4 ≤ n)
    {V : Type*} {G : SimpleGraph V} {v : Fin n ⊕ Bool}
    (hdeg : ((doubleWheel n).neighborSet v).ncard = 4) :
    ((doubleWheel n).IsFourSplitAt v G ∧ ¬ IsMinor k33PlusV G) ↔
      Nonempty (G ≃g doubleWheel (n + 1)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i, rfl⟩ := eq_inl_of_ncard_neighborSet_doubleWheel_eq_four hn hdeg
  let v₀ : Fin n ⊕ Bool := .inl ⟨0, by omega⟩
  let rot := doubleWheelRotIso i
  have hrot_v : rot (.inl i) = v₀ := by
    rw [doubleWheelRotIso_apply, Sum.map_inl, sub_self]
    exact congrArg Sum.inl (Fin.ext (by simp))
  have hN₀ : (doubleWheel n).neighborSet v₀ =
      {.inl ⟨1, by omega⟩, .inl ⟨n - 1, by omega⟩, .inr false, .inr true} :=
    neighborSet_doubleWheel_inl_zero hn
  refine ⟨fun ⟨hsplit, hnotmin⟩ ↦ ?_, fun ⟨eG⟩ ↦ ?_⟩
  · have hsplit₀ : (doubleWheel n).IsFourSplitAt v₀ G := by
      have h' := (Iso.isFourSplitAt_iff rot (Iso.refl : G ≃g G) (.inl i)).mp hsplit
      rwa [hrot_v] at h'
    rw [isFourSplitAt_iff] at hsplit₀
    obtain ⟨A, B, hA, hB, hAB, hA3, hB3, ⟨isoG⟩⟩ := hsplit₀
    have hN₀_card : ((doubleWheel n).neighborSet v₀).ncard = 4 :=
      ncard_neighborSet_doubleWheel_inl (by omega) ⟨0, by omega⟩
    obtain ⟨A₀, B₀, hA₀A, hB₀B, hA₀B₀, hA₀3, hB₀3⟩ :=
      exists_min_three_split hA hB hAB (by omega) hA3 hB3
    let N₄f : Finset (Fin 4 ⊕ Bool) := {.inl 1, .inl 3, .inr false, .inr true}
    have hlift_inj : Set.InjOn (liftDw4Nbr n hn) (↑N₄f : Set (Fin 4 ⊕ Bool)) := by
      rintro (j₁ | b₁) h₁ (j₂ | b₂) h₂ heq
      · fin_cases j₁ <;> fin_cases j₂ <;>
          simp only [N₄f, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
            reduceCtorEq, or_false, liftDw4Nbr, Sum.map_inl, liftDw4Idx,
            Fin.ext_iff] at h₁ h₂ heq <;>
          first | rfl | contradiction | (exfalso; omega)
      · simp [liftDw4Nbr] at heq
      · simp [liftDw4Nbr] at heq
      · simpa [liftDw4Nbr] using heq
    have hlift_N₄ : liftDw4Nbr n hn '' (↑N₄f : Set (Fin 4 ⊕ Bool)) =
        (doubleWheel n).neighborSet v₀ := by
      rw [hN₀]; simp [N₄f, Set.image_insert_eq, liftDw4Nbr, liftDw4Idx]
    let A₄f : Finset (Fin 4 ⊕ Bool) := N₄f.filter (fun w ↦ liftDw4Nbr n hn w ∈ A₀)
    let B₄f : Finset (Fin 4 ⊕ Bool) := N₄f.filter (fun w ↦ liftDw4Nbr n hn w ∈ B₀)
    have hpull : ∀ (S : Set (Fin n ⊕ Bool)), S ⊆ (doubleWheel n).neighborSet v₀ → S.ncard = 3 →
        liftDw4Nbr n hn '' ↑(N₄f.filter (fun w ↦ liftDw4Nbr n hn w ∈ S)) = S ∧
          (N₄f.filter (fun w ↦ liftDw4Nbr n hn w ∈ S)).card = 3 := fun S hSN hS3 ↦ by
      have himg : liftDw4Nbr n hn '' ↑(N₄f.filter (fun w ↦ liftDw4Nbr n hn w ∈ S)) = S := by
        ext z; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter]
        refine ⟨fun ⟨w, ⟨_, hwS⟩, hwz⟩ ↦ hwz ▸ hwS, fun hzS ↦ ?_⟩
        obtain ⟨w, hwN, hwz⟩ :=
          (hlift_N₄ ▸ hSN hzS : z ∈ liftDw4Nbr n hn '' (↑N₄f : Set (Fin 4 ⊕ Bool)))
        exact ⟨w, ⟨hwN, hwz.symm ▸ hzS⟩, hwz⟩
      have hcard : (N₄f.filter (fun w ↦ liftDw4Nbr n hn w ∈ S)).card = 3 := by
        have hsub : ↑(N₄f.filter (fun w ↦ liftDw4Nbr n hn w ∈ S)) ⊆
            (↑N₄f : Set (Fin 4 ⊕ Bool)) :=
          Finset.coe_subset.mpr (Finset.filter_subset (fun w ↦ liftDw4Nbr n hn w ∈ S) N₄f)
        have h1 := (hlift_inj.mono hsub).ncard_image
        rw [himg, Set.ncard_coe_finset] at h1; omega
      exact ⟨himg, hcard⟩
    obtain ⟨himg_A₄, hA₄_card⟩ := hpull A₀ (hA₀A.trans hA) hA₀3
    obtain ⟨himg_B₄, hB₄_card⟩ := hpull B₀ (hB₀B.trans hB) hB₀3
    have hAB₄ : A₄f ∪ B₄f = N₄f := by
      refine Finset.Subset.antisymm
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) fun w hw ↦ ?_
      rcases (hA₀B₀.symm ▸ hlift_N₄ ▸ ⟨w, hw, rfl⟩ : liftDw4Nbr n hn w ∈ A₀ ∪ B₀) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h2⟩)
    have hhandle_std : ∀ (A' B' : Set (Fin n ⊕ Bool)),
        A' ⊆ (doubleWheel n).neighborSet v₀ → B' ⊆ (doubleWheel n).neighborSet v₀ →
        dwRimStdA n hn ⊆ A' → dwRimStdB n hn ⊆ B' →
        Nonempty (G ≃g (doubleWheel n).fourSplit v₀ A' B') →
        Nonempty (G ≃g doubleWheel (n + 1)) :=
      fun A' B' hA' hB' hsubA' hsubB' ⟨eG'⟩ ↦ by
        by_cases hmin_eq : A' ⊆ dwRimStdA n hn ∧ B' ⊆ dwRimStdB n hn
        · rw [Set.Subset.antisymm hmin_eq.1 hsubA', Set.Subset.antisymm hmin_eq.2 hsubB'] at eG'
          exact ⟨eG'.trans (doubleWheelRimSplitIso hn)⟩
        · exfalso
          obtain ⟨H, hH_le, hH_add⟩ :=
            exists_isEdgeAddition_le_fourSplit hsubA' hsubB' hA' hB' hmin_eq
          have hH_dw : IsEdgeAddition (doubleWheel (n + 1)) H :=
            (Iso.isEdgeAddition_congr (doubleWheelRimSplitIso hn) (Iso.refl : H ≃g H)).mp hH_add
          have hminH : IsMinor k33PlusV H := by
            by_cases hn4 : n = 4
            · subst hn4; exact lem3_8_isMinor_k33PlusV_of_edgeAddition_doubleWheel_five hH_dw
            · exact lem3_9_isMinor_k33PlusV_of_edgeAddition_doubleWheel (by omega) hH_dw
          exact hnotmin ((Iso.isMinor_congr_right eG').mpr (hminH.trans (IsMinor.of_le hH_le)))
    rcases dw4_rim_minimal_orbits A₄f
        (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hA₄_card⟩) B₄f
        (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hB₄_card⟩) hAB₄ with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨sw, refl, hub, horb⟩
    · have hA₀_std : A₀ = dwRimStdA n hn := by
        dsimp only [A₄f] at h1; rw [← himg_A₄, h1]
        simp [Set.image_insert_eq, liftDw4Nbr, liftDw4Idx, dwRimStdA]
      have hB₀_std : B₀ = dwRimStdB n hn := by
        dsimp only [B₄f] at h2; rw [← himg_B₄, h2]
        simp [Set.image_insert_eq, liftDw4Nbr, liftDw4Idx, dwRimStdB]
      exact hhandle_std A B hA hB (hA₀_std ▸ hA₀A) (hB₀_std ▸ hB₀B) ⟨isoG⟩
    · have hB₀_std : B₀ = dwRimStdA n hn := by
        dsimp only [B₄f] at h1; rw [← himg_B₄, h1]
        simp [Set.image_insert_eq, liftDw4Nbr, liftDw4Idx, dwRimStdA]
      have hA₀_std : A₀ = dwRimStdB n hn := by
        dsimp only [A₄f] at h2; rw [← himg_A₄, h2]
        simp [Set.image_insert_eq, liftDw4Nbr, liftDw4Idx, dwRimStdB]
      exact hhandle_std B A hB hA (hB₀_std ▸ hB₀B) (hA₀_std ▸ hA₀A)
        ⟨isoG.trans ((doubleWheel n).fourSplitSwapIso v₀ A B)⟩
    · exfalso
      let Xf := if sw then B₄f else A₄f
      let Yf := if sw then A₄f else B₄f
      let g : doubleWheel 4 ≃g doubleWheel 4 :=
        (if refl then dw4ReflIso else Iso.refl).trans
          (if hub then doubleWheelHubSwapIso 4 else Iso.refl)
      have hg_eq : ∀ w : Fin 4 ⊕ Bool, g w = dw4RimSym refl hub w := by
        intro w; cases refl <;> cases hub <;> rcases w with j | b <;>
          simp [g, dw4RimSym, dw4ReflIso_apply, doubleWheelHubSwapIso_apply]
      have hg0 : g (.inl 0) = .inl 0 := by rw [hg_eq]; cases refl <;> simp [dw4RimSym]
      have hg_img : ∀ S : Finset (Fin 4 ⊕ Bool),
          g '' (↑S : Set (Fin 4 ⊕ Bool)) = ↑(Finset.image (dw4RimSym refl hub) S) :=
        fun S ↦ by ext; simp [hg_eq]
      have hmin_XY : IsMinor k33PlusV ((doubleWheel 4).fourSplit (.inl 0) ↑Xf ↑Yf) := by
        refine (Iso.isMinor_congr_right (Iso.fourSplitIso g (.inl 0) ↑Xf ↑Yf)).mpr ?_
        rw [hg0, hg_img Xf, hg_img Yf]
        rcases horb with ⟨hX, hY⟩ | ⟨hX, hY⟩
        · rw [hX, hY]; exact isMinor_k33PlusV_dw4_rim_bad1
        · rw [hX, hY]; exact isMinor_k33PlusV_dw4_rim_bad2
      have hmin_dw4 : IsMinor k33PlusV ((doubleWheel 4).fourSplit (.inl 0) ↑A₄f ↑B₄f) := by
        cases sw with
        | false => exact hmin_XY
        | true =>
          exact (Iso.isMinor_congr_right
            ((doubleWheel 4).fourSplitSwapIso (.inl 0) ↑A₄f ↑B₄f)).mpr hmin_XY
      have hmin_n : IsMinor k33PlusV ((doubleWheel n).fourSplit v₀ A₀ B₀) := by
        rw [← himg_A₄, ← himg_B₄]
        exact hmin_dw4.trans (isMinor_dw4_fourSplit_of_four_le hn ↑A₄f ↑B₄f)
      exact hnotmin <| (Iso.isMinor_congr_right isoG).mpr
        (hmin_n.trans (IsMinor.of_le (fourSplit_mono hA₀A hB₀B)))
  · refine ⟨?_, fun hmin ↦ not_isMinor_k33PlusV_doubleWheel (n + 1)
      ((Iso.isMinor_congr_right eG).mp hmin)⟩
    have hA_sub : dwRimStdA n hn ⊆ (doubleWheel n).neighborSet v₀ := by
      rw [hN₀]; rintro z (rfl | rfl | rfl) <;> simp
    have hB_sub : dwRimStdB n hn ⊆ (doubleWheel n).neighborSet v₀ := by
      rw [hN₀]; rintro z (rfl | rfl | rfl) <;> simp
    have hAB_eq : dwRimStdA n hn ∪ dwRimStdB n hn = (doubleWheel n).neighborSet v₀ := by
      refine Set.Subset.antisymm (Set.union_subset hA_sub hB_sub) ?_
      rw [hN₀]; rintro z (rfl | rfl | rfl | rfl) <;>
        [exact Or.inl (by simp [dwRimStdA]); exact Or.inr (by simp [dwRimStdB]);
         exact Or.inl (by simp [dwRimStdA]); exact Or.inl (by simp [dwRimStdA])]
    have hA3 : 3 ≤ (dwRimStdA n hn).ncard := by
      dsimp only [dwRimStdA]; rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
    have hB3 : 3 ≤ (dwRimStdB n hn).ncard := by
      dsimp only [dwRimStdB]; rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
    have hsplit₀ : (doubleWheel n).IsFourSplitAt v₀ G :=
      isFourSplitAt_iff.mpr ⟨dwRimStdA n hn, dwRimStdB n hn, hA_sub, hB_sub, hAB_eq, hA3, hB3,
        ⟨eG.trans (doubleWheelRimSplitIso hn).symm⟩⟩
    have h' := (Iso.isFourSplitAt_iff rot.symm (Iso.refl : G ≃g G) v₀).mp hsplit₀
    rwa [rot.symm_apply_eq.mpr hrot_v.symm] at h'

/-- A $4$-split of a degree-$4$ vertex in `doubleWheel 4` is $(K_{3,3}+v)$-minor-free if and only
if it is isomorphic to `doubleWheel 5`. -/
theorem lem3_16_isFourSplitAt_doubleWheel_four_deg_four_iff
    {V : Type*} {G : SimpleGraph V} {v : Fin 4 ⊕ Bool}
    (hdeg : ((doubleWheel 4).neighborSet v).ncard = 4) :
    ((doubleWheel 4).IsFourSplitAt v G ∧ ¬ IsMinor k33PlusV G) ↔
      Nonempty (G ≃g doubleWheel 5) :=
  isFourSplitAt_doubleWheel_deg_four_iff_of_four_le (by decide) hdeg

/-- A $4$-split of a degree-$4$ vertex in `doubleWheel 5` is $(K_{3,3}+v)$-minor-free if and only
if it is isomorphic to `doubleWheel 6`. -/
theorem lem3_12_isFourSplitAt_doubleWheel_five_deg_four_iff
    {V : Type*} {G : SimpleGraph V} {v : Fin 5 ⊕ Bool}
    (hdeg : ((doubleWheel 5).neighborSet v).ncard = 4) :
    ((doubleWheel 5).IsFourSplitAt v G ∧ ¬ IsMinor k33PlusV G) ↔
      Nonempty (G ≃g doubleWheel 6) :=
  isFourSplitAt_doubleWheel_deg_four_iff_of_four_le (by decide) hdeg

/-- For every `n ≥ 6`, a $4$-split of a degree-$4$ vertex in `doubleWheel n` is
$(K_{3,3}+v)$-minor-free if and only if it is isomorphic to `doubleWheel (n + 1)`. -/
theorem lem3_13_isFourSplitAt_doubleWheel_deg_four_iff {n : ℕ} (hn : 6 ≤ n)
    {V : Type*} {G : SimpleGraph V} {v : Fin n ⊕ Bool}
    (hdeg : ((doubleWheel n).neighborSet v).ncard = 4) :
    ((doubleWheel n).IsFourSplitAt v G ∧ ¬ IsMinor k33PlusV G) ↔
      Nonempty (G ≃g doubleWheel (n + 1)) :=
  isFourSplitAt_doubleWheel_deg_four_iff_of_four_le (by omega) hdeg

end Papers.arxiv_2310_12283
