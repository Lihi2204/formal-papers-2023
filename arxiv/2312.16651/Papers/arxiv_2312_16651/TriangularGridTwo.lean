module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16651.TriangularGridOdd

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card

/-!
# Triangular Directed Grids $T(n, m)$: Sharp 2-Row Bounds and Small-Grid Evaluations

This module formalizes the sharp 2-row lower bound and small even-row grid evaluations from
Section 1.1 of `arXiv:2312.16651v1` (*The kernel-subdivision number of a digraph*, by Teresa I.
Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy), proved under standard Lean
axioms:

1. **Sharp 2-row lower bound**: $\lfloor (2n + 2) / 5 \rfloor \le \kappa(T(n, 2))$ for every
   $n > 1$, via column-wise potential telescoping.
2. **Exact small 2-row evaluations**: $\kappa(T(3, 2)) = 1$, $\kappa(T(5, 2)) = 2$,
   $\kappa(T(6, 2)) = 2$, and $\kappa(T(7, 2)) = 3$.
3. **4-row small-grid results**: exact evaluation $\kappa(T(2, 4)) = 1$ and the upper bound
   $\kappa(T(7, 4)) \le 3 < 4$.

## Main declarations

- `Papers.arxiv_2312_16651.le_kernelSubdivisionNumber_triangularGrid_two`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_triangularGrid_two_examples`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_triangularGrid_two_four`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_triangularGrid_seven_four_le_three`

## Source correspondence

- Section 1.1, Triangular grids (lines 639–717):
  `le_kernelSubdivisionNumber_triangularGrid_two`,
  `kernelSubdivisionNumber_triangularGrid_two_examples`,
  `kernelSubdivisionNumber_triangularGrid_two_four`,
  `kernelSubdivisionNumber_triangularGrid_seven_four_le_three`.

## Formalization notes

1. **Triangular grids (lines 639–641, 701–707)**: $\kappa(T(3, 2)) = 1$, $\kappa(T(6, 2)) = 2$,
   $\kappa(T(7, 2)) = 3$, $\kappa(T(2, 4)) = 1$, and $\kappa(T(7, 4)) \le 3 < 4$.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

private lemma kernelSubdivisionCost_coe_finset {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) :
    kernelSubdivisionCost D (S : Set V) =
      ((S ×ˢ S).filter fun e ↦ D.Adj e.1 e.2).card +
        (Finset.univ.filter fun u ↦ u ∉ S ∧ ∀ s ∈ S, ¬ D.Adj u s).card := by
  rw [kernelSubdivisionCost_def]; congr 1 <;> rw [← Set.ncard_coe_finset] <;> congr 1
  · ext ⟨u, v⟩; simp [and_assoc]
  · ext u; simp [D.mem_closedInNeighborSet_iff]

private lemma sum_comp_le_ncard_of_injective {α β : Type*} [Finite α] [Fintype β]
    {P : α → Prop} [DecidablePred P] {g : β → α} (hg : Function.Injective g) :
    (∑ b : β, if P (g b) then 1 else 0) ≤ {a : α | P a}.ncard := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hset : {a : α | P a} = ↑(Finset.univ.filter P) := by ext a; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_filter,
    ← Finset.sum_image (f := fun a ↦ if P a then 1 else 0) (fun _ _ _ _ h ↦ hg h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma bool_and_le_ite {a b : Bool} {P : Prop} [Decidable P]
    (h : a = true → b = true → P) : (if a && b then 1 else 0) ≤ (if P then 1 else 0) := by
  cases a <;> cases b <;> simp_all

private lemma bool_true_le_ite {a : Bool} {P : Prop} [Decidable P] (h : a = true → P) :
    (if a then 1 else 0) ≤ (if P then 1 else 0) := by cases a <;> simp_all

private def gridTwoValid : Bool → Bool → Bool → Bool → Bool
  | false, false, true, true => true | true, false, false, false => true
  | false, true, true, false => true | true, true, false, false => true
  | false, false, false, true => true | false, true, false, false => true
  | _, _, _, _ => false

private def gridTwoPot : Bool → Bool → Bool → Bool → ℕ
  | false, false, true, true => 4 | true, false, false, false => 2
  | false, true, true, false => 5 | true, true, false, false => 1
  | false, false, false, true => 3 | _, _, _, _ => 0

private def gridTwoColDelta (mp0 mp1 up0 up1 mc0 mc1 : Bool) : ℕ :=
  (if mc0 && mc1 then 1 else 0) + (if mp0 && mc0 then 1 else 0) +
  (if mp1 && mc1 then 1 else 0) + (if mc0 && mp1 then 1 else 0) +
  (if up0 && !mc0 then 1 else 0) + (if up1 && !mc1 then 1 else 0)

private lemma gridTwoPot_base :
    ∀ m0 m1 : Bool, gridTwoValid m0 m1 (!m0) (!m0 && !m1) = true ∧
      2 ≤ 5 * (if m0 && m1 then 1 else 0) + gridTwoPot m0 m1 (!m0) (!m0 && !m1) := by decide

private lemma gridTwoPot_step :
    ∀ mp0 mp1 up0 up1 mc0 mc1 : Bool, gridTwoValid mp0 mp1 up0 up1 = true →
      gridTwoValid mc0 mc1 (!mc0 && !mp1) (!mc0 && !mc1) = true ∧
      gridTwoPot mp0 mp1 up0 up1 + 2 ≤
        5 * gridTwoColDelta mp0 mp1 up0 up1 mc0 mc1 +
          gridTwoPot mc0 mc1 (!mc0 && !mp1) (!mc0 && !mc1) := by decide

private lemma gridTwoPot_end :
    ∀ m0 m1 u0 u1 : Bool, gridTwoValid m0 m1 u0 u1 = true →
      gridTwoPot m0 m1 u0 u1 ≤ 5 * ((if u0 then 1 else 0) + (if u1 then 1 else 0)) + 2 := by
  decide

private def gridTwoArcCode (k : Fin 4) : ℕ :=
  match k.1 with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1

private lemma gridTwoArcCode_inj : Function.Injective gridTwoArcCode := by decide

/-- For every `n > 1`, $\lfloor (2n + 2) / 5 \rfloor \le \kappa(T(n, 2))$. -/
theorem le_kernelSubdivisionNumber_triangularGrid_two {n : ℕ} (hn : 1 < n) :
    (2 * n + 2) / 5 ≤ kernelSubdivisionNumber (triangularGrid n 2) := by
  classical
  obtain ⟨S, _, hcost⟩ := exists_sinkSet_subset_cost_eq_kernelSubdivisionNumber (triangularGrid n 2)
  rw [← hcost, kernelSubdivisionCost_def]
  let P_arc (e : (Fin 2 × Fin n) × (Fin 2 × Fin n)) : Prop :=
    e.1 ∈ S ∧ e.2 ∈ S ∧ (triangularGrid n 2).Adj e.1 e.2
  let P_unabs (u : Fin 2 × Fin n) : Prop := u ∉ (triangularGrid n 2).closedInNeighborSet S
  change (2 * n + 2) / 5 ≤ {a | P_arc a}.ncard + {a | P_unabs a}.ncard
  let cFin (j : ℕ) : Fin n := ⟨if j < n then j else 0, by split_ifs with h <;> omega⟩
  have hcFin : ∀ {j : ℕ}, j < n → (cFin j).1 = j :=
    fun {j} hj ↦ by simp only [cFin, hj, ↓reduceIte]
  let w0 (j : ℕ) : Fin 2 × Fin n := (0, cFin j)
  let w1 (j : ℕ) : Fin 2 × Fin n := (1, cFin j)
  let m0 (j : ℕ) : Bool := decide (w0 j ∈ S)
  let m1 (j : ℕ) : Bool := decide (w1 j ∈ S)
  let u0 : ℕ → Bool | 0 => !m0 0 | j + 1 => !m0 (j + 1) && !m1 j
  let u1 (j : ℕ) : Bool := !m0 j && !m1 j
  let g_arc : Unit ⊕ (Fin (n - 1) × Fin 4) → (Fin 2 × Fin n) × (Fin 2 × Fin n)
    | .inl () => (w1 0, w0 0)
    | .inr (j, k) =>
        match k.1 with
        | 0 => (w1 (j.1 + 1), w0 (j.1 + 1)) | 1 => (w0 j.1, w0 (j.1 + 1))
        | 2 => (w1 j.1, w1 (j.1 + 1))       | _ => (w0 (j.1 + 1), w1 j.1)
  let inv_arc2 (e : (Fin 2 × Fin n) × (Fin 2 × Fin n)) : ℕ × ℕ :=
    (if e.1.2.1 ≤ e.2.2.1 then e.2.2.1 else e.1.2.1, 2 * e.1.1.1 + e.2.1.1)
  have hinv_arc2 : ∀ x, inv_arc2 (g_arc x) =
      match x with | .inl () => (0, 2) | .inr (j, k) => (j.1 + 1, gridTwoArcCode k) := by
    rintro (⟨⟩ | ⟨⟨j, hj⟩, ⟨_ | _ | _ | _ | k, hk⟩⟩) <;> try omega
    · simp only [inv_arc2, g_arc, w0, w1, hcFin (by omega : 0 < n), Fin.val_zero, Fin.val_one]
      split_ifs <;> exact Prod.ext (by omega) (by omega)
    all_goals
      simp only [inv_arc2, g_arc, w0, w1, hcFin (by omega : j < n),
        hcFin (by omega : j + 1 < n), Fin.val_zero, Fin.val_one, gridTwoArcCode]
      split_ifs <;> exact Prod.ext (by omega) (by omega)
  have hg_arc_inj : Function.Injective g_arc := by
    intro x y hxy; have hI := congrArg inv_arc2 hxy; rw [hinv_arc2 x, hinv_arc2 y] at hI
    rcases x with ⟨⟩ | ⟨j₁, k₁⟩ <;> rcases y with ⟨⟩ | ⟨j₂, k₂⟩ <;>
      dsimp at hI <;> simp only [Prod.mk.injEq] at hI
    · rfl
    · omega
    · omega
    · exact congrArg Sum.inr
        (Prod.ext (Fin.ext (Nat.succ.inj hI.1)) (gridTwoArcCode_inj hI.2))
  let g_unabs : Fin n × Fin 2 → Fin 2 × Fin n := fun (j, i) ↦ (i, j)
  have hg_unabs_inj : Function.Injective g_unabs := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have harc_sum := sum_comp_le_ncard_of_injective (P := P_arc) hg_arc_inj
  have hunabs_sum := sum_comp_le_ncard_of_injective (P := P_unabs) hg_unabs_inj
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit] at harc_sum
  have hout0 : ∀ (j : ℕ) (hj : j < n) (w : Fin 2 × Fin n),
      (triangularGrid n 2).Adj (w0 j) w →
        (j + 1 < n ∧ w = w0 (j + 1)) ∨ (0 < j ∧ w = w1 (j - 1)) := by
    intro j hj ⟨⟨wi, hwi⟩, ⟨wj, hwj⟩⟩ hadj
    simp only [triangularGrid_adj, Fin.ext_iff, w0, hcFin hj, Fin.val_zero] at hadj
    rcases hadj with ⟨hi, hj'⟩ | ⟨_, hi, hj'⟩ | ⟨_, hi, _⟩ | ⟨ho, _, _⟩ | ⟨_, hi, _⟩ <;>
      try omega
    · refine Or.inl ⟨by omega, Prod.ext ?_ ?_⟩
      · exact Fin.ext (by simp only [w0, Fin.val_zero]; omega)
      · exact Fin.ext (by dsimp [w0]; rw [hcFin (by omega)]; omega)
    · refine Or.inr ⟨by omega, Prod.ext ?_ ?_⟩
      · exact Fin.ext (by simp only [w1, Fin.val_one]; omega)
      · exact Fin.ext (by dsimp [w1]; rw [hcFin (by omega)]; omega)
  have hout1 : ∀ (j : ℕ) (hj : j < n) (w : Fin 2 × Fin n),
      (triangularGrid n 2).Adj (w1 j) w → (j + 1 < n ∧ w = w1 (j + 1)) ∨ w = w0 j := by
    intro j hj ⟨⟨wi, hwi⟩, ⟨wj, hwj⟩⟩ hadj
    simp only [triangularGrid_adj, Fin.ext_iff, w1, hcFin hj, Fin.val_one] at hadj
    rcases hadj with ⟨hi, hj'⟩ | ⟨he, _, _⟩ | ⟨_, hi, hj'⟩ | ⟨_, hi, _⟩ | ⟨_, hi, _⟩ <;>
      try omega
    · refine Or.inl ⟨by omega, Prod.ext ?_ ?_⟩
      · exact Fin.ext (by simp only [w1, Fin.val_one]; omega)
      · exact Fin.ext (by dsimp [w1]; rw [hcFin (by omega)]; omega)
    · refine Or.inr (Prod.ext ?_ ?_)
      · exact Fin.ext (by simp only [w0, Fin.val_zero]; omega)
      · exact Fin.ext (by dsimp [w0]; rw [hcFin hj]; omega)
  have hm0 : ∀ j : ℕ, m0 j = true ↔ w0 j ∈ S := fun _ ↦ decide_eq_true_iff
  have hm1 : ∀ j : ℕ, m1 j = true ↔ w1 j ∈ S := fun _ ↦ decide_eq_true_iff
  let colD (j : ℕ) : ℕ :=
    gridTwoColDelta (m0 j) (m1 j) (u0 j) (u1 j) (m0 (j + 1)) (m1 (j + 1))
  have hbase_arc := bool_and_le_ite (a := m0 0) (b := m1 0) (P := P_arc (g_arc (.inl PUnit.unit)))
    fun h1 h2 ↦ ⟨(hm1 _).mp h2, (hm0 _).mp h1,
      (triangularGrid_adj _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
  have hcol_step : ∀ j : Fin (n - 1),
      colD j.1 ≤ (∑ k : Fin 4, if P_arc (g_arc (.inr (j, k))) then 1 else 0) +
        (if P_unabs (w0 j.1) then 1 else 0) + (if P_unabs (w1 j.1) then 1 else 0) := by
    intro j
    have hj : j.1 < n := by have := j.2; omega
    have hcj : (cFin j.1).1 + 1 = (cFin (j.1 + 1)).1 := by
      rw [hcFin hj, hcFin (by have := j.2; omega)]
    rw [Fin.sum_univ_four]; dsimp only [colD]; rw [gridTwoColDelta]
    have ha0 := bool_and_le_ite (P := P_arc (g_arc (.inr (j, 0)))) fun h1 h2 ↦
      ⟨(hm1 _).mp h2, (hm0 _).mp h1,
        (triangularGrid_adj _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
    have ha1 := bool_and_le_ite (P := P_arc (g_arc (.inr (j, 1)))) fun h1 h2 ↦
      ⟨(hm0 _).mp h1, (hm0 _).mp h2, (triangularGrid_adj _ _).mpr (Or.inl ⟨rfl, hcj⟩)⟩
    have ha2 := bool_and_le_ite (P := P_arc (g_arc (.inr (j, 2)))) fun h1 h2 ↦
      ⟨(hm1 _).mp h1, (hm1 _).mp h2, (triangularGrid_adj _ _).mpr (Or.inl ⟨rfl, hcj⟩)⟩
    have ha3 := bool_and_le_ite (P := P_arc (g_arc (.inr (j, 3)))) fun h1 h2 ↦
      ⟨(hm0 _).mp h1, (hm1 _).mp h2,
        (triangularGrid_adj _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, hcj⟩))⟩
    have hu0_le := bool_and_le_ite (a := u0 j.1) (b := !m0 (j.1 + 1))
        (P := P_unabs (w0 j.1)) fun h1 h2 ↦ by
      rw [Bool.not_eq_true'] at h2
      have hnot_next : w0 (j.1 + 1) ∉ S := fun hm ↦ by
        rw [(hm0 _).mpr hm] at h2; exact Bool.noConfusion h2
      change w0 j.1 ∉ (triangularGrid n 2).closedInNeighborSet S
      rw [(triangularGrid n 2).mem_closedInNeighborSet_iff, not_or]
      rcases hjc : j.1 with _ | j'
      · simp only [hjc, u0, Bool.not_eq_true'] at h1
        refine ⟨fun hm ↦ ?_, fun ⟨w, hwS, hadj⟩ ↦ ?_⟩
        · rw [(hm0 _).mpr (by simpa [hjc] using hm)] at h1; exact Bool.noConfusion h1
        · rcases hout0 0 (by omega) w (by simpa [hjc] using hadj) with ⟨_, rfl⟩ | ⟨hpos, _⟩
          · exact hnot_next (by simpa [hjc] using hwS)
          · omega
      · simp only [hjc, u0, Bool.and_eq_true, Bool.not_eq_true'] at h1
        refine ⟨fun hm ↦ ?_, fun ⟨w, hwS, hadj⟩ ↦ ?_⟩
        · rw [(hm0 _).mpr (by simpa [hjc] using hm)] at h1; exact Bool.noConfusion h1.1
        · rcases hout0 (j' + 1) (by omega) w (by simpa [hjc] using hadj) with
            ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hnot_next (by simpa [hjc] using hwS)
          · simp only [Nat.add_sub_cancel] at hwS
            rw [(hm1 _).mpr hwS] at h1; exact Bool.noConfusion h1.2
    have hu1_le := bool_and_le_ite (a := u1 j.1) (b := !m1 (j.1 + 1))
        (P := P_unabs (w1 j.1)) fun h1 h2 ↦ by
      simp only [u1, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
      change w1 j.1 ∉ (triangularGrid n 2).closedInNeighborSet S
      rw [(triangularGrid n 2).mem_closedInNeighborSet_iff, not_or]
      refine ⟨fun hm ↦ by rw [(hm1 _).mpr hm] at h1; exact Bool.noConfusion h1.2,
        fun ⟨w, hwS, hadj⟩ ↦ ?_⟩
      rcases hout1 j.1 hj w hadj with ⟨_, rfl⟩ | rfl
      · rw [(hm1 _).mpr hwS] at h2; exact Bool.noConfusion h2
      · rw [(hm0 _).mpr hwS] at h1; exact Bool.noConfusion h1.1
    omega
  have hu0_last := bool_true_le_ite (a := u0 (n - 1)) (P := P_unabs (w0 (n - 1))) fun h ↦ by
    change w0 (n - 1) ∉ (triangularGrid n 2).closedInNeighborSet S
    rw [(triangularGrid n 2).mem_closedInNeighborSet_iff, not_or]
    rcases hnc : n - 1 with _ | j'; · omega
    simp only [hnc, u0, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨fun hm ↦ by rw [(hm0 _).mpr hm] at h; exact Bool.noConfusion h.1,
      fun ⟨w, hwS, hadj⟩ ↦ ?_⟩
    rcases hout0 (j' + 1) (by omega) w hadj with ⟨hj1, _⟩ | ⟨_, rfl⟩; · omega
    simp only [Nat.add_sub_cancel] at hwS; rw [(hm1 _).mpr hwS] at h; exact Bool.noConfusion h.2
  have hu1_last := bool_true_le_ite (a := u1 (n - 1)) (P := P_unabs (w1 (n - 1))) fun h ↦ by
    simp only [u1, Bool.and_eq_true, Bool.not_eq_true'] at h
    change w1 (n - 1) ∉ (triangularGrid n 2).closedInNeighborSet S
    rw [(triangularGrid n 2).mem_closedInNeighborSet_iff, not_or]
    refine ⟨fun hm ↦ by rw [(hm1 _).mpr hm] at h; exact Bool.noConfusion h.2,
      fun ⟨w, hwS, hadj⟩ ↦ ?_⟩
    rcases hout1 (n - 1) (by omega) w hadj with ⟨hj1, _⟩ | rfl; · omega
    rw [(hm0 _).mpr hwS] at h; exact Bool.noConfusion h.1
  have htel : ∀ r : ℕ, gridTwoValid (m0 r) (m1 r) (u0 r) (u1 r) = true ∧
      2 * (r + 1) ≤ 5 * ((if m0 0 && m1 0 then 1 else 0) + ∑ j ∈ Finset.range r, colD j) +
        gridTwoPot (m0 r) (m1 r) (u0 r) (u1 r) := fun r ↦ by
    induction r with
    | zero => simpa [u0, u1] using gridTwoPot_base (m0 0) (m1 0)
    | succ r ih =>
      obtain ⟨hv_next, hst⟩ := gridTwoPot_step (m0 r) (m1 r) (u0 r) (u1 r)
        (m0 (r + 1)) (m1 (r + 1)) ih.1
      have hcr : colD r =
        gridTwoColDelta (m0 r) (m1 r) (u0 r) (u1 r) (m0 (r + 1)) (m1 (r + 1)) := rfl
      have hu0r : u0 (r + 1) = (!m0 (r + 1) && !m1 r) := rfl
      have hu1r : u1 (r + 1) = (!m0 (r + 1) && !m1 (r + 1)) := rfl
      have ihr := ih.2; rw [Finset.sum_range_succ, hcr, hu0r, hu1r]; exact ⟨hv_next, by omega⟩
  obtain ⟨hval_last, htel_last⟩ := htel (n - 1)
  rw [← Fin.sum_univ_eq_sum_range] at htel_last
  have hend_pot := gridTwoPot_end (m0 (n - 1)) (m1 (n - 1)) (u0 (n - 1)) (u1 (n - 1)) hval_last
  have hsplit_unabs : (∑ p : Fin n × Fin 2, if P_unabs (g_unabs p) then 1 else 0) =
      (∑ j : Fin (n - 1), ((if P_unabs (w0 j.1) then 1 else 0) +
        (if P_unabs (w1 j.1) then 1 else 0))) +
      ((if P_unabs (w0 (n - 1)) then 1 else 0) + (if P_unabs (w1 (n - 1)) then 1 else 0)) := by
    rw [Fintype.sum_prod_type]
    have h2 : ∀ j : Fin n, (∑ i : Fin 2, if P_unabs (g_unabs (j, i)) then 1 else 0) =
        (if P_unabs (w0 j.1) then 1 else 0) + (if P_unabs (w1 j.1) then 1 else 0) := by
      intro ⟨j, hj⟩; rw [Fin.sum_univ_two]
      have hc : cFin j = ⟨j, hj⟩ := Fin.ext (hcFin hj)
      simp only [g_unabs, w0, w1, hc]
    simp_rw [h2]; rcases n with _ | m'; · omega
    rw [Fin.sum_univ_castSucc]; simp [Fin.castSucc, Fin.last]
  have hstep_sum_le : (∑ j : Fin (n - 1), colD j.1) ≤
      (∑ p : Fin (n - 1) × Fin 4, if P_arc (g_arc (.inr p)) then 1 else 0) +
      (∑ j : Fin (n - 1), ((if P_unabs (w0 j.1) then 1 else 0) +
        (if P_unabs (w1 j.1) then 1 else 0))) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by have := hcol_step j; omega
  omega

/-- Exact kernel-subdivision numbers for $T(3, 2)$, $T(5, 2)$, $T(6, 2)$, and $T(7, 2)$, each
strictly smaller than $\lceil n / 2 \rceil$. -/
theorem kernelSubdivisionNumber_triangularGrid_two_examples :
    kernelSubdivisionNumber (triangularGrid 3 2) = 1 ∧
      kernelSubdivisionNumber (triangularGrid 5 2) = 2 ∧
      kernelSubdivisionNumber (triangularGrid 6 2) = 2 ∧
      kernelSubdivisionNumber (triangularGrid 7 2) = 3 := by
  refine ⟨le_antisymm
      (kernelSubdivisionNumber_triangularGrid_four_mul_add_two_le 0 (n := 3) (by omega))
      (le_kernelSubdivisionNumber_triangularGrid_two (n := 3) (by omega)),
    le_antisymm
      (kernelSubdivisionNumber_triangularGrid_four_mul_add_two_le 0 (n := 5) (by omega))
      (le_kernelSubdivisionNumber_triangularGrid_two (n := 5) (by omega)),
    le_antisymm ?_ (le_kernelSubdivisionNumber_triangularGrid_two (n := 6) (by omega)),
    le_antisymm
      (kernelSubdivisionNumber_triangularGrid_four_mul_add_two_le 0 (n := 7) (by omega))
      (le_kernelSubdivisionNumber_triangularGrid_two (n := 7) (by omega))⟩
  let S6 : Finset (Fin 2 × Fin 6) := {(0, 0), (0, 2), (0, 5), (1, 2), (1, 4)}
  have hsink :
      {v : Fin 2 × Fin 6 | (triangularGrid 6 2).IsSink v} ⊆ (S6 : Set (Fin 2 × Fin 6)) := by
    rw [sinkSet_triangularGrid_eq_empty (by omega) (by omega)]; exact Set.empty_subset _
  exact (kernelSubdivisionNumber_le_cost hsink).trans_eq
    (by rw [kernelSubdivisionCost_coe_finset]; decide)

/-- Exact evaluation $\kappa(T(2, 4)) = 1$. -/
theorem kernelSubdivisionNumber_triangularGrid_two_four :
    kernelSubdivisionNumber (triangularGrid 2 4) = 1 := by
  refine le_antisymm
    (kernelSubdivisionNumber_triangularGrid_four_mul_le (k := 1) le_rfl (by omega)) ?_
  by_contra hlt
  obtain ⟨K, hK⟩ := hasKernel_iff.mp (kernelSubdivisionNumber_eq_zero_iff.mp
    (by omega : kernelSubdivisionNumber (triangularGrid 2 4) = 0))
  obtain ⟨hind, habs⟩ := (triangularGrid 2 4).isKernelSet_iff_sdiff.mp hK
  have hind' := (triangularGrid 2 4).isIndepSet_iff.mp hind
  have habs' := (triangularGrid 2 4).isAbsorbingSet_iff.mp habs
  by_cases h10 : ((1, 0) : Fin 4 × Fin 2) ∈ K
  · have hn01 : ((0, 1) : Fin 4 × Fin 2) ∉ K := fun h ↦ hind' h h10 (by decide)
    have hn21 : ((2, 1) : Fin 4 × Fin 2) ∉ K := fun h ↦ hind' h h10 (by decide)
    obtain ⟨w, hwK, hadj⟩ := habs' _ (fun h ↦ hind' h10 h (by decide) : ((1, 1) : _) ∉ K)
    have hw : ∀ z : Fin 4 × Fin 2, (triangularGrid 2 4).Adj (1, 1) z → z = (0, 1) ∨ z = (2, 1) := by
      decide
    rcases hw w hadj with rfl | rfl <;> contradiction
  · have h01 : ((0, 1) : Fin 4 × Fin 2) ∈ K := by
      by_contra hn01; obtain ⟨w, hwK, hadj⟩ := habs' _ hn01
      have hw : ∀ z : Fin 4 × Fin 2, (triangularGrid 2 4).Adj (0, 1) z → z = (1, 0) := by decide
      exact h10 (hw w hadj ▸ hwK)
    have hn00 : ((0, 0) : Fin 4 × Fin 2) ∉ K := fun h ↦ hind' h h01 (by decide)
    have hn11 : ((1, 1) : Fin 4 × Fin 2) ∉ K := fun h ↦ hind' h h01 (by decide)
    have h20 : ((2, 0) : Fin 4 × Fin 2) ∈ K := by
      obtain ⟨w, hwK, hadj⟩ := habs' _ h10
      have hw : ∀ z : Fin 4 × Fin 2, (triangularGrid 2 4).Adj (1, 0) z →
          z = (1, 1) ∨ z = (0, 0) ∨ z = (2, 0) := by decide
      rcases hw w hadj with rfl | rfl | rfl
      · exact (hn11 hwK).elim
      · exact (hn00 hwK).elim
      · exact hwK
    have hn30 : ((3, 0) : Fin 4 × Fin 2) ∉ K := fun h ↦ hind' h h20 (by decide)
    obtain ⟨w, hwK, hadj⟩ := habs' _ (fun h ↦ hind' h20 h (by decide) : ((2, 1) : _) ∉ K)
    have hw : ∀ z : Fin 4 × Fin 2, (triangularGrid 2 4).Adj (2, 1) z → z = (1, 0) ∨ z = (3, 0) := by
      decide
    rcases hw w hadj with rfl | rfl <;> contradiction

/-- Upper bound $\kappa(T(7, 4)) \le 3 < \lceil 7 / 2 \rceil = 4$, witnessed by a 10-vertex
absorbent set spanning 3 internal arcs. -/
theorem kernelSubdivisionNumber_triangularGrid_seven_four_le_three :
    kernelSubdivisionNumber (triangularGrid 7 4) ≤ 3 := by
  let S : Finset (Fin 4 × Fin 7) :=
    {(0, 1), (0, 3), (0, 6), (1, 3), (1, 5), (2, 0), (2, 2), (3, 2), (3, 4), (3, 6)}
  have hsink :
      {v : Fin 4 × Fin 7 | (triangularGrid 7 4).IsSink v} ⊆ (S : Set (Fin 4 × Fin 7)) := by
    rw [sinkSet_triangularGrid_eq_empty (by omega) (by omega)]; exact Set.empty_subset _
  exact (kernelSubdivisionNumber_le_cost hsink).trans_eq
    (by rw [kernelSubdivisionCost_coe_finset]; decide)

/-- Every triangular directed grid `triangularGrid n m` is loopless. -/
theorem isLoopless_triangularGrid (n m : ℕ) : (triangularGrid n m).IsLoopless := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hadj
  simp only [triangularGrid_adj] at hadj
  omega

/-- Standing-hypothesis non-vacuity witness for triangular directed grids (`n > 1`, `m ≥ 3`). -/
theorem triangularGrid_nonempty_isLoopless :
    ∃ n m : ℕ, 1 < n ∧ 3 ≤ m ∧ Nonempty (Fin m × Fin n) ∧
      Finite (Fin m × Fin n) ∧ (triangularGrid n m).IsLoopless :=
  ⟨7, 4, by omega, by omega, ⟨(0, 0)⟩, inferInstance, isLoopless_triangularGrid 7 4⟩

/-- Case-2 refutation of Proposition `t24` (`main.tex:639–641`) for `m = 2`:
$\kappa(T(3, 2)) = 1 \ne \lceil 3 / 2 \rceil = 2$. -/
theorem not_forall_triangularGrid_two_eq_ceil_half :
    ¬ ∀ n : ℕ, 1 < n → kernelSubdivisionNumber (triangularGrid n 2) = (n + 1) / 2 := by
  intro hall
  have h3 := hall 3 (by omega)
  have he := kernelSubdivisionNumber_triangularGrid_two_examples.1
  omega

/-- Case-2 refutation of Proposition `t24` (`main.tex:639–641`) for `m = 4`:
$\kappa(T(7, 4)) \le 3 < \lceil 7 / 2 \rceil = 4$. -/
theorem not_forall_triangularGrid_four_eq_ceil_half :
    ¬ ∀ n : ℕ, 1 < n → kernelSubdivisionNumber (triangularGrid n 4) = (n + 1) / 2 := by
  intro hall
  have h7 := hall 7 (by omega)
  have hle := kernelSubdivisionNumber_triangularGrid_seven_four_le_three
  omega

/-- Case-2 refutation of the literal Proposition `t24` (`main.tex:639–641`) across both
`m = 2` and `m = 4`. -/
theorem not_forall_triangularGrid_two_four_eq_ceil_half :
    ¬ ∀ n m : ℕ, 1 < n → (m = 2 ∨ m = 4) →
      kernelSubdivisionNumber (triangularGrid n m) = (n + 1) / 2 :=
  fun hall ↦ not_forall_triangularGrid_two_eq_ceil_half fun n hn ↦ hall n 2 hn (Or.inl rfl)

/-- Case-2 refutation of the `m = 4k` branch of the main triangular-grid theorem
(`main.tex:701–707`), witnessed at `k = 1, n = 7` (`m = 4 ≥ 3, n = 7 > 1`). -/
theorem not_forall_triangularGrid_four_mul_eq :
    ¬ ∀ k n : ℕ, 1 ≤ k → 1 < n →
      kernelSubdivisionNumber (triangularGrid n (4 * k)) = k + (n + 1) / 2 := by
  intro hall
  have h := hall 1 7 le_rfl (by omega)
  change kernelSubdivisionNumber (triangularGrid 7 4) = 5 at h
  have hle := kernelSubdivisionNumber_triangularGrid_seven_four_le_three
  omega

/-- Case-2 refutation of the `m = 4k + 2` branch of the main triangular-grid theorem
(`main.tex:701–707`), witnessed at `k = 1, n = 3` (`m = 6 ≥ 3, n = 3 > 1`). -/
theorem not_forall_triangularGrid_four_mul_add_two_eq :
    ¬ ∀ k n : ℕ, 1 ≤ k → 1 < n →
      kernelSubdivisionNumber (triangularGrid n (4 * k + 2)) = k + (n + 1) / 2 := by
  intro hall
  have h := hall 1 3 le_rfl (by omega)
  have hle := kernelSubdivisionNumber_triangularGrid_four_mul_add_two_le 1 (n := 3) (by omega)
  omega

end Papers.arxiv_2312_16651
