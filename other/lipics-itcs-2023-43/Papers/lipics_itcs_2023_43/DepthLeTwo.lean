module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Dobrokhotova-Maikova, Alexander
   Kozachinskiy, and Vladimir Podolskii, "Constant-Depth Sorting Networks", lipics-itcs-2023-43,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_43.Access

/-!
# Sorting Networks of Depth at Most 2

This module formalizes Proposition 7 from Section 2 of "Constant-Depth Sorting Networks"
(Dobrokhotova-Maikova, Kozachinskiy, and Podolskii; LIPIcs ITCS 2023): any sorting network of
depth `1 ≤ d ≤ 2` on `n` wires has arity `n`, and this bound is trivially tight.

## Main results

* `arity_eq_of_sorts_depth_one`: any depth-1 sorting network on `n` wires has arity `n`.
* `arity_eq_of_sorts_depth_two`: any depth-2 sorting network on `n` wires has arity `n`.
* `arity_eq_of_sorts_depth_le_two`: **Proposition 7**, any sorting network of depth `1 ≤ d ≤ 2` on
  `n` wires has arity `n`.
* `exists_sorts_depth_le_two`: for `1 ≤ d ≤ 2`, there exists a depth-`d` sorting network of arity
  `n`.
-/

public section

namespace Papers.lipics_itcs_2023_43

/-- Every comparator layer on `n` wires has arity at most `n`. -/
theorem layerArity_le {n : ℕ} (P : ComparatorLayer n) : layerArity P ≤ n :=
  layerArity_le_iff.mpr fun I _ => (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)

/-- Every depth-`d` sorting network on `n` wires has arity at most `n`. -/
theorem SortingNetwork.arity_le {n d : ℕ} (N : SortingNetwork n d) : N.arity ≤ n :=
  SortingNetwork.arity_le_iff.mpr fun _ I _ =>
    (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)

/-- The indiscrete comparator layer placing all `n` wires into a single comparator. -/
def indiscreteLayer (n : ℕ) : ComparatorLayer n :=
  if hn : n = 0 then
    { parts := ∅
      supIndep := by simp
      sup_parts := by
        ext i
        exact Fin.elim0 (hn ▸ i)
      bot_notMem := by simp }
  else
    Finpartition.indiscrete
      (Finset.Nonempty.ne_empty ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩)

theorem layerArity_indiscreteLayer (n : ℕ) : layerArity (indiscreteLayer n) = n := by
  by_cases hn : n = 0
  · subst hn
    exact Nat.le_zero.mp (layerArity_le _)
  · apply le_antisymm (layerArity_le _)
    rw [le_layerArity_iff (Nat.pos_of_ne_zero hn)]
    refine ⟨Finset.univ, ?_, by simp⟩
    simp [indiscreteLayer, hn]

theorem applyLayer_indiscreteLayer_monotone {n : ℕ} {α : Type*} [LinearOrder α]
    (v : Fin n → α) : Monotone (applyLayer (indiscreteLayer n) v) := by
  by_cases hn : n = 0
  · subst hn
    intro i
    exact Fin.elim0 i
  · have hmem : Finset.univ ∈ (indiscreteLayer n).parts := by
      simp [indiscreteLayer, hn]
    have hm := applyLayer_monotoneOn (indiscreteLayer n) v hmem
    intro i₁ i₂ hle
    exact hm (Finset.mem_univ i₁) (Finset.mem_univ i₂) hle

theorem applyLayer_monotone_of_monotone {n : ℕ} {α : Type*} [LinearOrder α]
    (P : ComparatorLayer n) {v : Fin n → α} (hv : Monotone v) :
    Monotone (applyLayer P v) := by
  have heq : applyLayer P v = v := applyLayer_eq_self_of_monotoneOn fun _ _ => hv.monotoneOn _
  rwa [heq]

/-- **Proposition 7 (depth 1)**: Any sorting network of depth `1` on `n` wires has arity `n`. -/
theorem arity_eq_of_sorts_depth_one {n : ℕ} {N : SortingNetwork n 1} (hN : N.Sorts) :
    N.arity = n := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    exact Nat.le_zero.mp N.arity_le
  · have h1 := N.arity_pos Nat.one_pos Nat.one_pos
    have h2 := N.arity_le
    omega
  · apply le_antisymm N.arity_le
    by_contra hlt
    push Not at hlt
    rw [SortingNetwork.zero_one_principle] at hN
    set P := N.layers 0
    have hcard_lt : (P.part ⟨0, by omega⟩).card < n :=
      ((card_le_layerArity (P.part_mem.mpr (Finset.mem_univ _))).trans
        (N.layerArity_le_arity 0)).trans_lt hlt
    have hex : ∃ j : Fin n, j ∉ P.part ⟨0, by omega⟩ := by
      by_contra hnone
      push Not at hnone
      have huniv : Finset.univ ⊆ P.part ⟨0, by omega⟩ := fun j _ => hnone j
      have := Finset.card_le_card huniv
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j, hj⟩ := hex
    let x : Fin n → Bool := fun r => decide (r ≠ j)
    have hmono := hN x
    have h0_out : N.output x ⟨0, by omega⟩ = true := by
      rw [N.output_eq_evalAt]
      have ha : Fin.last 1 = (0 : Fin 1).succ := rfl
      rw [ha, N.evalAt_succ, Fin.castSucc_zero, N.evalAt_zero]
      rw [applyLayer_bool_eq_true_iff P x (P.part_mem.mpr (Finset.mem_univ _))
        (P.mem_part (Finset.mem_univ _))]
      have hemp : (P.part ⟨0, by omega⟩).filter (fun r => x r = false) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r hr
        have hrne : r ≠ j := fun heq => hj (heq ▸ hr)
        simp [x, hrne]
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    have hcount_f : (Finset.univ.filter fun r => N.output x r = false).card = 1 := by
      rw [N.output_eq_evalAt, N.evalAt_count_eq x (Fin.last 1) false]
      have hset : (Finset.univ.filter fun r => x r = false) = {j} := by
        ext r
        simp [x]
      rw [hset, Finset.card_singleton]
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hcount_f]; exact Nat.one_pos)
    rw [Finset.mem_filter] at hc
    have hc_ne : c ≠ ⟨0, by omega⟩ := by
      rintro rfl
      rw [h0_out] at hc
      exact absurd hc.2 (by decide)
    have hle0 : (⟨0, by omega⟩ : Fin n) ≤ c := Fin.mk_le_mk.mpr (Nat.zero_le c.val)
    have hmon := hmono hle0
    rw [h0_out, hc.2] at hmon
    exact absurd hmon (not_le_of_gt (by decide : (false : Bool) < true))

/-- **Proposition 7 (depth 2)**: Any sorting network of depth `2` on `n` wires has arity `n`. -/
theorem arity_eq_of_sorts_depth_two {n : ℕ} {N : SortingNetwork n 2} (hN : N.Sorts) :
    N.arity = n := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    exact Nat.le_zero.mp N.arity_le
  · have h1 := N.arity_pos Nat.one_pos (by decide : 0 < 2)
    have h2 := N.arity_le
    omega
  · apply le_antisymm N.arity_le
    by_contra hlt
    push Not at hlt
    set P₀ := N.layers 0
    let j₀ : Fin n := ⟨0, by omega⟩
    have hcard_lt : (P₀.part j₀).card < n :=
      ((card_le_layerArity (P₀.part_mem.mpr (Finset.mem_univ j₀))).trans
        (N.layerArity_le_arity 0)).trans_lt hlt
    have hex : ∃ j₁ : Fin n, j₁ ∉ P₀.part j₀ := by
      by_contra hnone
      push Not at hnone
      have huniv : Finset.univ ⊆ P₀.part j₀ := fun j _ => hnone j
      have := Finset.card_le_card huniv
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j₁, hj₁⟩ := hex
    have hj₀₁ : j₀ ≠ j₁ := fun h => hj₁ (h ▸ P₀.mem_part (Finset.mem_univ j₀))
    let U : Finset (Fin n) := Finset.univ \ ({j₀, j₁} : Finset (Fin n))
    have hU_card : U.card = n - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [hj₀₁]
    let u := U.equivFin.symm
    let x : Fin (n - 1) → (Fin n → Bool) := fun i r =>
      if hr : r ∈ U then decide ((U.equivFin ⟨r, hr⟩).val < i.val) else false
    have hx_gb : IsGrowingBranch x := by
      intro i hi
      have hiU : i < U.card := by omega
      let j : Fin n := (u ⟨i, hiU⟩).1
      have hjU : j ∈ U := (u ⟨i, hiU⟩).2
      have hij : (U.equivFin ⟨j, hjU⟩).val = i := by
        simp [j, u]
      refine ⟨j, ?_, ?_⟩
      · simp only [x, dite_eq_left_of_eq_true (eq_true hjU), hij]
        exact decide_eq_false (Nat.lt_irrefl i)
      · ext r
        by_cases hrj : r = j
        · subst hrj
          simp only [Function.update_self, x, dite_eq_left_of_eq_true (eq_true hjU), hij]
          exact decide_eq_true (show i < i + 1 by omega)
        · rw [Function.update_of_ne hrj]
          by_cases hrU : r ∈ U
          · simp only [x, dite_eq_left_of_eq_true (eq_true hrU)]
            have hne_val : (U.equivFin ⟨r, hrU⟩).val ≠ i := by
              intro heq
              have hinj : (⟨r, hrU⟩ : U) = u ⟨i, hiU⟩ := by
                apply U.equivFin.injective
                simp only [u, Equiv.apply_symm_apply]
                exact Fin.ext heq
              exact hrj (congrArg Subtype.val hinj)
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            omega
          · simp [x, hrU]
    have hj₀_notU : j₀ ∉ U := by simp [U]
    have hj₁_notU : j₁ ∉ U := by simp [U]
    have hacc : ∀ i : Fin (n - 1), ∃ c₁ c₂ : Fin n, c₁ ≠ c₂ ∧
        HasAccess N ⟨2 - 1, by omega⟩ c₁ (x i) ∧ HasAccess N ⟨2 - 1, by omega⟩ c₂ (x i) := by
      intro i
      have hx₀ : x i j₀ = false := by simp [x, hj₀_notU]
      have hx₁ : x i j₁ = false := by simp [x, hj₁_notU]
      have h0 : HasAccess N (0 : Fin 2).castSucc j₀ (x i) :=
        (hasAccess_zero_iff N j₀ (x i)).mpr hx₀
      have h1 : HasAccess N (0 : Fin 2).castSucc j₁ (x i) :=
        (hasAccess_zero_iff N j₁ (x i)).mpr hx₁
      obtain ⟨c₀, hc₀_part, hc₀_acc⟩ := hasAccess_after_layer_of_hasAccess N 0 h0
      obtain ⟨c₁, hc₁_part, hc₁_acc⟩ := hasAccess_after_layer_of_hasAccess N 0 h1
      have hc_ne : c₀ ≠ c₁ := by
        rintro rfl
        have hp₀ : P₀.part c₀ = P₀.part j₀ :=
          P₀.part_eq_of_mem (P₀.part_mem.mpr (Finset.mem_univ j₀)) hc₀_part
        have hp₁ : P₀.part c₀ = P₀.part j₁ :=
          P₀.part_eq_of_mem (P₀.part_mem.mpr (Finset.mem_univ j₁)) hc₁_part
        have hp₀₁ : P₀.part j₁ = P₀.part j₀ := hp₁.symm.trans hp₀
        have hj₁_in : j₁ ∈ P₀.part j₀ := by
          rw [← hp₀₁]
          exact P₀.mem_part (Finset.mem_univ j₁)
        exact hj₁ hj₁_in
      have ha1 : (0 : Fin 2).succ = ⟨2 - 1, by omega⟩ := rfl
      rw [ha1] at hc₀_acc hc₁_acc
      exact ⟨c₀, c₁, hc_ne, hc₀_acc, hc₁_acc⟩
    have hn_le := lastLayerArity_ge_of_growingBranch (hd := (by decide : 1 ≤ 2))
      (hk := (by omega : 2 ≤ n)) hN hx_gb hacc
    have harity_ge : n ≤ N.arity := hn_le.trans (N.layerArity_le_arity ⟨1, by decide⟩)
    omega

/-- **Proposition 7**: Any sorting network with `n` inputs and depth `1 ≤ d ≤ 2` has arity `n`. -/
theorem arity_eq_of_sorts_depth_le_two {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {N : SortingNetwork n d} (hN : N.Sorts) : N.arity = n := by
  have hd_cases : d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl
  · exact arity_eq_of_sorts_depth_one hN
  · exact arity_eq_of_sorts_depth_two hN

/-- Tightness of Proposition 7: for every `n` and `1 ≤ d ≤ 2`, there exists a sorting network of
depth `d` on `n` wires with arity `n`. -/
theorem exists_sorts_depth_le_two (n d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    ∃ N : SortingNetwork n d, N.Sorts ∧ N.arity = n := by
  refine ⟨{ layers := fun _ => indiscreteLayer n }, ?_, ?_⟩
  · rw [SortingNetwork.zero_one_principle]
    intro b
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl
    · rw [SortingNetwork.output_eq_evalAt]
      have ha : Fin.last 1 = (0 : Fin 1).succ := rfl
      rw [ha, SortingNetwork.evalAt_succ, Fin.castSucc_zero, SortingNetwork.evalAt_zero]
      exact applyLayer_indiscreteLayer_monotone b
    · rw [SortingNetwork.output_eq_evalAt]
      have ha2 : Fin.last 2 = (1 : Fin 2).succ := rfl
      have ha1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
      rw [ha2, SortingNetwork.evalAt_succ, ha1, SortingNetwork.evalAt_succ,
        Fin.castSucc_zero, SortingNetwork.evalAt_zero]
      exact applyLayer_monotone_of_monotone (indiscreteLayer n)
        (applyLayer_indiscreteLayer_monotone b)
  · apply le_antisymm (SortingNetwork.arity_le _)
    let N₀ : SortingNetwork n d := { layers := fun _ => indiscreteLayer n }
    have hn_le : layerArity (indiscreteLayer n) ≤ N₀.arity :=
      N₀.layerArity_le_arity ⟨0, hd1⟩
    rwa [layerArity_indiscreteLayer] at hn_le

end Papers.lipics_itcs_2023_43
