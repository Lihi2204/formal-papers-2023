module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Kardoš, Edita Máčajová, Jean Paul
   Zerafa, "Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs", arXiv:2309.06944,
   https://arxiv.org/abs/2309.06944, DOI: https://doi.org/10.1007/s00493-024-00126-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06944.LaddersBasic

import Mathlib.Tactic.FinCases

/-!
# Quasi-Ladders (Claim 1, Part 2) and Surgery Classification

Proves Claim 1 (`HasCircuitHitting`) for quasi-ladders $QL_{2(m+2)}$ ($m \ge 2$), derives the
unified Claim 1 corollaries for `IsLadder`, `IsMobiusLadder`, and `IsQuasiLadder`, and establishes
the structural surgery classification used in Claim 3 of arXiv:2309.06944.

## Main declarations
- `hasCircuitHitting_quasiLadderGraph`
- `IsLadder.hasCircuitHitting`, `IsMobiusLadder.hasCircuitHitting`,
  `IsQuasiLadder.hasCircuitHitting`
- `isLadder_or_isMobiusLadder_or_isQuasiLadder_of_gridWithCap`,
  `isLadder_or_isMobiusLadder_or_isQuasiLadder_of_grid_plus_fourCycle`

## Source correspondence
In `Manuscript.tex`:
- Section 3 (Claim 1, lines 246–269): `hasCircuitHitting_quasiLadderGraph`,
  `IsLadder.hasCircuitHitting`, `IsMobiusLadder.hasCircuitHitting`,
  `IsQuasiLadder.hasCircuitHitting`.
- Section 3 (Claim 3 structural deduction, line 334):
  `isLadder_or_isMobiusLadder_or_isQuasiLadder_of_grid_plus_fourCycle`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Claim 1 for Quasi-Ladders and Family Corollaries -/

section QuasiLadders

private def quasiFlipRow (m : ℕ) : quasiLadderGraph m ≃g quasiLadderGraph m where
  toEquiv :=
    { toFun := Sum.map (fun (r, j) ↦ (1 - r, j)) (fun (r, c) ↦ (1 - r, c))
      invFun := Sum.map (fun (r, j) ↦ (1 - r, j)) (fun (r, c) ↦ (1 - r, c))
      left_inv := fun x ↦ by rcases x with ⟨r, _⟩ | ⟨r, _⟩ <;> fin_cases r <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨r, _⟩ | ⟨r, _⟩ <;> fin_cases r <;> rfl }
  map_rel_iff' := by
    rintro (⟨r₁, j₁⟩ | ⟨r₁, c₁⟩) (⟨r₂, j₂⟩ | ⟨r₂, c₂⟩) <;>
      fin_cases r₁ <;> fin_cases r₂ <;> simp

private def quasiFlipCol (m : ℕ) : quasiLadderGraph m ≃g quasiLadderGraph m where
  toEquiv :=
    { toFun := Sum.map (fun (r, j) ↦ (r, ⟨m - 1 - j.1, by omega⟩)) (fun (r, c) ↦ (r, 1 - c))
      invFun := Sum.map (fun (r, j) ↦ (r, ⟨m - 1 - j.1, by omega⟩)) (fun (r, c) ↦ (r, 1 - c))
      left_inv := fun x ↦ by
        rcases x with ⟨r, ⟨j, hj⟩⟩ | ⟨r, c⟩
        · exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · fin_cases c <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨r, ⟨j, hj⟩⟩ | ⟨r, c⟩
        · exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · fin_cases c <;> rfl }
  map_rel_iff' := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rintro (⟨r₁, j₁⟩ | ⟨r₁, c₁⟩) (⟨r₂, j₂⟩ | ⟨r₂, c₂⟩)
    · simp only [Equiv.coe_fn_mk, Sum.map_inl, quasiLadderGraph_adj, gridWithCap_adj_inl_inl,
        gridGraph_adj, Fin.ext_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by omega⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, by omega⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by omega⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, by omega⟩)⟩
    · fin_cases c₂ <;> dsimp <;>
        simp only [quasiLadderGraph_adj, gridWithCap_adj_inl_inr, h01, h01.symm, true_and,
          false_and, or_false, false_or]
      · exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · fin_cases c₁ <;> dsimp <;>
        simp only [quasiLadderGraph_adj, gridWithCap_adj_inr_inl, h01, h01.symm, true_and,
          false_and, or_false, false_or]
      · exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · fin_cases c₁ <;> fin_cases c₂ <;> simp

private lemma quasi_adj_rung {m : ℕ} (j : Fin m) :
    (quasiLadderGraph m).Adj (Sum.inl (0, j)) (Sum.inl (1, j)) :=
  Or.inl ⟨Fin.ne_of_val_ne (by simp), rfl⟩

private lemma quasi_adj_rail {m : ℕ} {r : Fin 2} {j₁ j₂ : Fin m} (h : j₁.1 + 1 = j₂.1) :
    (quasiLadderGraph m).Adj (Sum.inl (r, j₁)) (Sum.inl (r, j₂)) := Or.inr ⟨rfl, Or.inl h⟩

private lemma quasi_adj_att0 {m : ℕ} {r : Fin 2} {j : Fin m} (hj : j.1 = 0) :
    (quasiLadderGraph m).Adj (Sum.inl (r, j)) (Sum.inr (r, 0)) := ⟨rfl, Or.inl ⟨rfl, hj⟩⟩

private lemma quasi_adj_att1 {m : ℕ} {r : Fin 2} {j : Fin m} (hj : j.1 + 1 = m) :
    (quasiLadderGraph m).Adj (Sum.inl (r, j)) (Sum.inr (r, 1)) := ⟨rfl, Or.inr ⟨rfl, hj⟩⟩

private lemma quasi_adj_cap {m : ℕ} {r₁ r₂ c₁ c₂ : Fin 2} (h : c₁ ≠ c₂) :
    (quasiLadderGraph m).Adj (Sum.inr (r₁, c₁)) (Sum.inr (r₂, c₂)) := h

private lemma hasCircuitHittingAt_quasi_rungs_and_straight {m : ℕ} (hm : 2 ≤ m) :
    (∀ j : Fin m, HasCircuitHittingAt (quasiLadderGraph m) s(Sum.inl (0, j), Sum.inl (1, j))) ∧
      HasCircuitHittingAt (quasiLadderGraph m) s(Sum.inr (0, 0), Sum.inr (0, 1)) := by
  let f : Fin ((2 * m + 1) + 3) → (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) := fun t ↦
    if h1 : t.1 < m then Sum.inl (0, ⟨t.1, h1⟩)
    else if h2 : t.1 = m then Sum.inr (0, 1)
    else if h3 : t.1 = m + 1 then Sum.inr (1, 0)
    else if h4 : t.1 < 2 * m + 2 then Sum.inl (1, ⟨t.1 - (m + 2), by omega⟩)
    else if h5 : t.1 = 2 * m + 2 then Sum.inr (1, 1)
    else Sum.inr (0, 0)
  let g : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) → Fin ((2 * m + 1) + 3)
    | Sum.inl (r, j) => if r.1 = 0 then ⟨j.1, by omega⟩ else ⟨m + 2 + j.1, by omega⟩
    | Sum.inr (r, c) =>
      if r.1 = 0 then (if c.1 = 0 then ⟨2 * m + 3, by omega⟩ else ⟨m, by omega⟩)
      else (if c.1 = 0 then ⟨m + 1, by omega⟩ else ⟨2 * m + 2, by omega⟩)
  have hf1 : ∀ {t} (ht : t < (2 * m + 1) + 3) (h : t < m),
      f ⟨t, ht⟩ = Sum.inl (0, ⟨t, h⟩) := fun _ h ↦ dite_eq_left h
  have hf2 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = m →
      f ⟨t, ht⟩ = Sum.inr (0, 1) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf3 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = m + 1 →
      f ⟨t, ht⟩ = Sum.inr (1, 0) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf4 : ∀ {t} (ht : t < (2 * m + 1) + 3) (h1 : ¬ t < m) (h2 : t ≠ m) (h3 : t ≠ m + 1)
      (h4 : t < 2 * m + 2), f ⟨t, ht⟩ = Sum.inl (1, ⟨t - (m + 2), by omega⟩) := by
    intro _ _ h1 h2 h3 h4; dsimp only [f]
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
  have hf5 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m + 2 →
      f ⟨t, ht⟩ = Sum.inr (1, 1) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf6 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m + 3 →
      f ⟨t, ht⟩ = Sum.inr (0, 0) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hg0 : ∀ j : Fin m, g (Sum.inl (0, j)) = ⟨j.1, by omega⟩ := fun _ ↦ rfl
  have hg1 : ∀ j : Fin m, g (Sum.inl (1, j)) = ⟨m + 2 + j.1, by omega⟩ := fun _ ↦ rfl
  have hg00 : g (Sum.inr (0, 0)) = ⟨2 * m + 3, by omega⟩ := rfl
  have hg01 : g (Sum.inr (0, 1)) = ⟨m, by omega⟩ := rfl
  have hg10 : g (Sum.inr (1, 0)) = ⟨m + 1, by omega⟩ := rfl
  have hg11 : g (Sum.inr (1, 1)) = ⟨2 * m + 2, by omega⟩ := rfl
  let φ : Fin ((2 * m + 1) + 3) ≃ (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) :=
    { toFun := f, invFun := g
      left_inv := fun ⟨t, ht⟩ ↦ by
        by_cases h1 : t < m
        · rw [hf1 ht h1, hg0]
        · by_cases h2 : t = m
          · rw [hf2 ht h2, hg01]; exact Fin.ext h2.symm
          · by_cases h3 : t = m + 1
            · rw [hf3 ht h3, hg10]; exact Fin.ext h3.symm
            · by_cases h4 : t < 2 * m + 2
              · rw [hf4 ht h1 h2 h3 h4, hg1]; exact Fin.ext (by dsimp; omega)
              · by_cases h5 : t = 2 * m + 2
                · rw [hf5 ht h5, hg11]; exact Fin.ext h5.symm
                · have h6 : t = 2 * m + 3 := by omega
                  rw [hf6 ht h6, hg00]; exact Fin.ext h6.symm
      right_inv := fun x ↦ by
        rcases x with ⟨r, j⟩ | ⟨r, c⟩
        · fin_cases r <;> dsimp
          · rw [hg0, hf1 _ j.2]
          · rw [hg1, hf4 _ (by omega) (by omega) (by omega) (by omega)]
            exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · fin_cases r <;> fin_cases c <;> dsimp
          · rw [hg00, hf6 _ rfl]
          · rw [hg01, hf2 _ rfl]
          · rw [hg10, hf3 _ rfl]
          · rw [hg11, hf5 _ rfl] }
  have hadj : ∀ t : Fin ((2 * m + 1) + 3), (quasiLadderGraph m).Adj (φ t) (φ (t + 1)) :=
    forall_succ_adj_of_nat φ (fun t ht ↦ by
      change (quasiLadderGraph m).Adj (f ⟨t, by omega⟩) (f ⟨t + 1, ht⟩)
      by_cases h1 : t + 1 < m
      · rw [hf1 (t := t) _ (by omega), hf1 (t := t + 1) _ h1]; exact quasi_adj_rail rfl
      · by_cases h2 : t + 1 = m
        · rw [hf1 (t := t) _ (by omega), hf2 (t := t + 1) _ h2]
          exact quasi_adj_att1 (by dsimp; omega)
        · by_cases h3 : t = m
          · rw [hf2 (t := t) _ h3, hf3 (t := t + 1) _ (by omega)]; exact quasi_adj_cap (by decide)
          · by_cases h4 : t = m + 1
            · rw [hf3 (t := t) _ h4, hf4 (t := t + 1) _ (by omega) (by omega) (by omega) (by omega)]
              exact (quasi_adj_att0 (by dsimp; omega)).symm
            · by_cases h5 : t + 1 < 2 * m + 2
              · rw [hf4 (t := t) _ (by omega) h3 h4 (by omega),
                  hf4 (t := t + 1) _ (by omega) (by omega) (by omega) h5]
                exact quasi_adj_rail (by dsimp; omega)
              · by_cases h6 : t + 1 = 2 * m + 2
                · rw [hf4 (t := t) _ (by omega) h3 h4 (by omega), hf5 (t := t + 1) _ h6]
                  exact quasi_adj_att1 (by dsimp; omega)
                · have h7 : t = 2 * m + 2 := by omega
                  rw [hf5 (t := t) _ h7, hf6 (t := t + 1) _ (by omega)]
                  exact quasi_adj_cap (by decide))
      (by
        change (quasiLadderGraph m).Adj (f ⟨2 * m + 3, by omega⟩) (f ⟨0, by omega⟩)
        rw [hf6 _ rfl, hf1 _ (by omega)]
        exact (quasi_adj_att0 (r := 0) (j := ⟨0, by omega⟩) rfl).symm)
  have hcub := isCubic_quasiLadderGraph hm
  refine ⟨fun j ↦ hasCircuitHittingAt_of_hamiltonian_bij_four_cycle hcub φ hadj
      (a := Sum.inr (0, 0)) (b := Sum.inr (0, 1)) (c := Sum.inr (1, 0)) (d := Sum.inr (1, 1))
      (quasi_adj_rung j)
      (not_cyc_adj_of_lt φ (a := j.1) (b := m + 2 + j.1) rfl rfl (by omega) (Or.inl (by omega)))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (quasi_adj_cap (by decide)) (quasi_adj_cap (by decide)) (quasi_adj_cap (by decide))
      (quasi_adj_cap (by decide))
      (not_cyc_adj_of_gt φ (a := 2 * m + 3) (b := m) rfl rfl (by omega) (Or.inr (by omega)))
      (not_cyc_adj_of_lt φ (a := m + 1) (b := 2 * m + 2) rfl rfl (by omega) (Or.inl (by omega)))
      (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1)
      (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1),
    hasCircuitHittingAt_of_hamiltonian_bij_four_cycle hcub φ hadj
      (a := Sum.inl (0, ⟨0, by omega⟩)) (b := Sum.inl (1, ⟨0, by omega⟩))
      (c := Sum.inl (1, ⟨1, by omega⟩)) (d := Sum.inl (0, ⟨1, by omega⟩))
      (quasi_adj_cap (by decide))
      (not_cyc_adj_of_gt φ (a := 2 * m + 3) (b := m) rfl rfl (by omega) (Or.inr (by omega)))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (quasi_adj_rung _) (quasi_adj_rung _).symm (quasi_adj_rail rfl) (quasi_adj_rail rfl).symm
      (not_cyc_adj_of_lt φ (a := 0) (b := m + 2) rfl rfl (by omega) (Or.inl (by omega)))
      (not_cyc_adj_of_gt φ (a := m + 3) (b := 1) rfl rfl (by omega) (Or.inr (by omega)))
      (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1)
      (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1)⟩

private lemma hasCircuitHittingAt_quasi_diag {m : ℕ} (hm : 2 ≤ m) :
    HasCircuitHittingAt (quasiLadderGraph m) s(Sum.inr (0, 0), Sum.inr (1, 1)) := by
  let f : Fin ((2 * m + 1) + 3) → (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) := fun t ↦
    if h1 : t.1 < m - 1 then Sum.inl (0, ⟨t.1, by omega⟩)
    else if h2 : t.1 < 2 * m - 2 then Sum.inl (1, ⟨2 * m - 3 - t.1, by omega⟩)
    else if h3 : t.1 = 2 * m - 2 then Sum.inr (1, 0)
    else if h4 : t.1 = 2 * m - 1 then Sum.inr (1, 1)
    else if h5 : t.1 = 2 * m then Sum.inl (1, ⟨m - 1, by omega⟩)
    else if h6 : t.1 = 2 * m + 1 then Sum.inl (0, ⟨m - 1, by omega⟩)
    else if h7 : t.1 = 2 * m + 2 then Sum.inr (0, 1)
    else Sum.inr (0, 0)
  let g : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) → Fin ((2 * m + 1) + 3)
    | Sum.inl (r, j) =>
      if r.1 = 0 then (if h : j.1 + 1 < m then ⟨j.1, by omega⟩ else ⟨2 * m + 1, by omega⟩)
      else (if h : j.1 + 1 < m then ⟨2 * m - 3 - j.1, by omega⟩ else ⟨2 * m, by omega⟩)
    | Sum.inr (r, c) =>
      if r.1 = 0 then (if c.1 = 0 then ⟨2 * m + 3, by omega⟩ else ⟨2 * m + 2, by omega⟩)
      else (if c.1 = 0 then ⟨2 * m - 2, by omega⟩ else ⟨2 * m - 1, by omega⟩)
  have hf1 : ∀ {t} (ht : t < (2 * m + 1) + 3) (h : t < m - 1),
      f ⟨t, ht⟩ = Sum.inl (0, ⟨t, by omega⟩) := fun _ h ↦ dite_eq_left h
  have hf2 : ∀ {t} (ht : t < (2 * m + 1) + 3) (h1 : ¬ t < m - 1) (h2 : t < 2 * m - 2),
      f ⟨t, ht⟩ = Sum.inl (1, ⟨2 * m - 3 - t, by omega⟩) := by
    intro _ _ h1 h2; dsimp only [f]; rw [dite_eq_right h1, dite_eq_left h2]
  have hf3 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m - 2 →
      f ⟨t, ht⟩ = Sum.inr (1, 0) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf4 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m - 1 →
      f ⟨t, ht⟩ = Sum.inr (1, 1) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf5 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m →
      f ⟨t, ht⟩ = Sum.inl (1, ⟨m - 1, by omega⟩) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf6 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m + 1 →
      f ⟨t, ht⟩ = Sum.inl (0, ⟨m - 1, by omega⟩) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf7 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m + 2 →
      f ⟨t, ht⟩ = Sum.inr (0, 1) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf8 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m + 3 →
      f ⟨t, ht⟩ = Sum.inr (0, 0) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hg0_lt : ∀ {j : Fin m}, j.1 + 1 < m → g (Sum.inl (0, j)) = ⟨j.1, by omega⟩ :=
    fun h ↦ dite_eq_left h
  have hg0_ge : ∀ {j : Fin m}, ¬ j.1 + 1 < m → g (Sum.inl (0, j)) = ⟨2 * m + 1, by omega⟩ :=
    fun h ↦ dite_eq_right h
  have hg1_lt : ∀ {j : Fin m}, j.1 + 1 < m → g (Sum.inl (1, j)) = ⟨2 * m - 3 - j.1, by omega⟩ :=
    fun h ↦ dite_eq_left h
  have hg1_ge : ∀ {j : Fin m}, ¬ j.1 + 1 < m → g (Sum.inl (1, j)) = ⟨2 * m, by omega⟩ :=
    fun h ↦ dite_eq_right h
  have hg00 : g (Sum.inr (0, 0)) = ⟨2 * m + 3, by omega⟩ := rfl
  have hg01 : g (Sum.inr (0, 1)) = ⟨2 * m + 2, by omega⟩ := rfl
  have hg10 : g (Sum.inr (1, 0)) = ⟨2 * m - 2, by omega⟩ := rfl
  have hg11 : g (Sum.inr (1, 1)) = ⟨2 * m - 1, by omega⟩ := rfl
  let φ : Fin ((2 * m + 1) + 3) ≃ (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) :=
    { toFun := f, invFun := g
      left_inv := fun ⟨t, ht⟩ ↦ by
        by_cases h1 : t < m - 1
        · rw [hf1 ht h1, hg0_lt (by dsimp; omega)]
        · by_cases h2 : t < 2 * m - 2
          · rw [hf2 ht h1 h2, hg1_lt (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
          · by_cases h3 : t = 2 * m - 2
            · rw [hf3 ht h3, hg10]; exact Fin.ext h3.symm
            · by_cases h4 : t = 2 * m - 1
              · rw [hf4 ht h4, hg11]; exact Fin.ext h4.symm
              · by_cases h5 : t = 2 * m
                · rw [hf5 ht h5, hg1_ge (by dsimp; omega)]; exact Fin.ext h5.symm
                · by_cases h6 : t = 2 * m + 1
                  · rw [hf6 ht h6, hg0_ge (by dsimp; omega)]; exact Fin.ext h6.symm
                  · by_cases h7 : t = 2 * m + 2
                    · rw [hf7 ht h7, hg01]; exact Fin.ext h7.symm
                    · have h8 : t = 2 * m + 3 := by omega
                      rw [hf8 ht h8, hg00]; exact Fin.ext h8.symm
      right_inv := fun x ↦ by
        rcases x with ⟨r, j⟩ | ⟨r, c⟩
        · have hj := j.2
          fin_cases r <;> dsimp
          · by_cases hlt : j.1 + 1 < m
            · rw [hg0_lt hlt, hf1 (t := j.1) _ (by omega)]
            · rw [hg0_ge hlt, hf6 _ rfl]
              exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
          · by_cases hlt : j.1 + 1 < m
            · rw [hg1_lt hlt, hf2 (t := 2 * m - 3 - j.1) _ (by omega) (by omega)]
              exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
            · rw [hg1_ge hlt, hf5 _ rfl]
              exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · fin_cases r <;> fin_cases c <;> dsimp
          · rw [hg00, hf8 _ rfl]
          · rw [hg01, hf7 _ rfl]
          · rw [hg10, hf3 _ rfl]
          · rw [hg11, hf4 _ rfl] }
  have hadj : ∀ t : Fin ((2 * m + 1) + 3), (quasiLadderGraph m).Adj (φ t) (φ (t + 1)) :=
    forall_succ_adj_of_nat φ (fun t ht ↦ by
      change (quasiLadderGraph m).Adj (f ⟨t, by omega⟩) (f ⟨t + 1, ht⟩)
      by_cases h1 : t + 1 < m - 1
      · rw [hf1 (t := t) _ (by omega), hf1 (t := t + 1) _ h1]; exact quasi_adj_rail rfl
      · by_cases h2 : t + 1 = m - 1
        · rw [hf1 (t := t) _ (by omega), hf2 (t := t + 1) _ h1 (by omega)]
          have hjeq : (⟨t, by omega⟩ : Fin m) = ⟨2 * m - 3 - (t + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hjeq]; exact quasi_adj_rung _
        · by_cases h3 : t + 1 < 2 * m - 2
          · rw [hf2 (t := t) _ (by omega) (by omega), hf2 (t := t + 1) _ (by omega) h3]
            exact (quasi_adj_rail (by dsimp; omega)).symm
          · by_cases h4 : t + 1 = 2 * m - 2
            · rw [hf2 (t := t) _ (by omega) (by omega), hf3 (t := t + 1) _ h4]
              exact quasi_adj_att0 (by dsimp; omega)
            · by_cases h5 : t = 2 * m - 2
              · rw [hf3 (t := t) _ h5, hf4 (t := t + 1) _ (by omega)]
                exact quasi_adj_cap (by decide)
              · by_cases h6 : t = 2 * m - 1
                · rw [hf4 (t := t) _ h6, hf5 (t := t + 1) _ (by omega)]
                  exact (quasi_adj_att1 (by dsimp; omega)).symm
                · by_cases h7 : t = 2 * m
                  · rw [hf5 (t := t) _ h7, hf6 (t := t + 1) _ (by omega)]
                    exact (quasi_adj_rung _).symm
                  · by_cases h8 : t = 2 * m + 1
                    · rw [hf6 (t := t) _ h8, hf7 (t := t + 1) _ (by omega)]
                      exact quasi_adj_att1 (by dsimp; omega)
                    · have h9 : t = 2 * m + 2 := by omega
                      rw [hf7 (t := t) _ h9, hf8 (t := t + 1) _ (by omega)]
                      exact quasi_adj_cap (by decide))
      (by
        change (quasiLadderGraph m).Adj (f ⟨2 * m + 3, by omega⟩) (f ⟨0, by omega⟩)
        rw [hf8 _ rfl, hf1 _ (by omega)]
        exact (quasi_adj_att0 (r := 0) (j := ⟨0, by omega⟩) rfl).symm)
  have hφ_symm : ∀ x, φ.symm x = g x := fun _ ↦ rfl
  have h1 : (⟨m - 2, by omega⟩ : Fin m).1 + 1 < m := by dsimp; omega
  have h2 : ¬ (⟨m - 1, by omega⟩ : Fin m).1 + 1 < m := by dsimp; omega
  exact hasCircuitHittingAt_of_hamiltonian_bij_four_cycle (isCubic_quasiLadderGraph hm) φ hadj
    (a := Sum.inl (0, ⟨m - 2, by omega⟩)) (b := Sum.inl (0, ⟨m - 1, by omega⟩))
    (c := Sum.inl (1, ⟨m - 1, by omega⟩)) (d := Sum.inl (1, ⟨m - 2, by omega⟩))
    (quasi_adj_cap (by decide))
    (not_cyc_adj_of_gt φ (a := 2 * m + 3) (b := 2 * m - 1) rfl rfl (by omega) (Or.inr (by omega)))
    (by simp [Fin.ext_iff]; omega) (by simp) (by simp) (by simp) (by simp)
    (by simp [Fin.ext_iff]; omega)
    (quasi_adj_rail (by dsimp; omega)) (quasi_adj_rail (by dsimp; omega)).symm
    (quasi_adj_rung _) (quasi_adj_rung _).symm
    (not_cyc_adj_of_lt φ (a := m - 2) (b := 2 * m + 1)
      (by rw [hφ_symm, hg0_lt h1])
      (by rw [hφ_symm, hg0_ge h2]) (by omega) (Or.inl (by omega)))
    (not_cyc_adj_of_gt φ (a := 2 * m) (b := m - 1)
      (by rw [hφ_symm, hg1_ge h2])
      (by rw [hφ_symm, hg1_lt h1]; dsimp; omega) (by omega) (Or.inr (by omega)))
    (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1', _⟩ | ⟨h1', _⟩ <;> cases h1')
    (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1', _⟩ | ⟨h1', _⟩ <;> cases h1')

private lemma hasCircuitHittingAt_quasi_rail {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : k + 1 < m) :
    HasCircuitHittingAt (quasiLadderGraph m)
      s(Sum.inl (0, ⟨k, by omega⟩), Sum.inl (0, ⟨k + 1, hk⟩)) := by
  let f : Fin ((2 * m + 1) + 3) → (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) := fun t ↦
    if h1 : t.1 ≤ k then Sum.inl (0, ⟨t.1, by omega⟩)
    else if h2 : t.1 ≤ 2 * k + 1 then Sum.inl (1, ⟨2 * k + 1 - t.1, by omega⟩)
    else if h3 : t.1 = 2 * k + 2 then Sum.inr (1, 0)
    else if h4 : t.1 = 2 * k + 3 then Sum.inr (0, 1)
    else if h5 : t.1 ≤ m + k + 2 then Sum.inl (0, ⟨m + 2 * k + 3 - t.1, by omega⟩)
    else if h6 : t.1 ≤ 2 * m + 1 then Sum.inl (1, ⟨t.1 - (m + 2), by omega⟩)
    else if h7 : t.1 = 2 * m + 2 then Sum.inr (1, 1)
    else Sum.inr (0, 0)
  let g : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) → Fin ((2 * m + 1) + 3)
    | Sum.inl (r, j) =>
      if r.1 = 0 then (if h : j.1 ≤ k then ⟨j.1, by omega⟩ else ⟨m + 2 * k + 3 - j.1, by omega⟩)
      else (if h : j.1 ≤ k then ⟨2 * k + 1 - j.1, by omega⟩ else ⟨m + 2 + j.1, by omega⟩)
    | Sum.inr (r, c) =>
      if r.1 = 0 then (if c.1 = 0 then ⟨2 * m + 3, by omega⟩ else ⟨2 * k + 3, by omega⟩)
      else (if c.1 = 0 then ⟨2 * k + 2, by omega⟩ else ⟨2 * m + 2, by omega⟩)
  have hf1 : ∀ {t} (ht : t < (2 * m + 1) + 3) (h : t ≤ k),
      f ⟨t, ht⟩ = Sum.inl (0, ⟨t, by omega⟩) := fun _ h ↦ dite_eq_left h
  have hf2 : ∀ {t} (ht : t < (2 * m + 1) + 3) (h1 : ¬ t ≤ k) (h2 : t ≤ 2 * k + 1),
      f ⟨t, ht⟩ = Sum.inl (1, ⟨2 * k + 1 - t, by omega⟩) := by
    intro _ _ h1 h2; dsimp only [f]; rw [dite_eq_right h1, dite_eq_left h2]
  have hf3 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * k + 2 →
      f ⟨t, ht⟩ = Sum.inr (1, 0) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf4 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * k + 3 →
      f ⟨t, ht⟩ = Sum.inr (0, 1) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf5 : ∀ {t} (ht : t < (2 * m + 1) + 3) (h1 : ¬ t ≤ k) (h2 : ¬ t ≤ 2 * k + 1)
      (h3 : t ≠ 2 * k + 2) (h4 : t ≠ 2 * k + 3) (h5 : t ≤ m + k + 2),
      f ⟨t, ht⟩ = Sum.inl (0, ⟨m + 2 * k + 3 - t, by omega⟩) := by
    intro _ _ h1 h2 h3 h4 h5; dsimp only [f]
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_left h5]
  have hf6 : ∀ {t} (ht : t < (2 * m + 1) + 3) (h1 : ¬ t ≤ k) (h2 : ¬ t ≤ 2 * k + 1)
      (h3 : t ≠ 2 * k + 2) (h4 : t ≠ 2 * k + 3) (h5 : ¬ t ≤ m + k + 2) (h6 : t ≤ 2 * m + 1),
      f ⟨t, ht⟩ = Sum.inl (1, ⟨t - (m + 2), by omega⟩) := by
    intro _ _ h1 h2 h3 h4 h5 h6; dsimp only [f]
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
      dite_eq_right h5, dite_eq_left h6]
  have hf7 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m + 2 →
      f ⟨t, ht⟩ = Sum.inr (1, 1) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf8 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m + 3 →
      f ⟨t, ht⟩ = Sum.inr (0, 0) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hg0_le : ∀ {j : Fin m}, j.1 ≤ k → g (Sum.inl (0, j)) = ⟨j.1, by omega⟩ :=
    fun h ↦ dite_eq_left h
  have hg0_gt : ∀ {j : Fin m} (_ : ¬ j.1 ≤ k),
      g (Sum.inl (0, j)) = ⟨m + 2 * k + 3 - j.1, by have := j.2; omega⟩ :=
    fun h ↦ dite_eq_right h
  have hg1_le : ∀ {j : Fin m}, j.1 ≤ k → g (Sum.inl (1, j)) = ⟨2 * k + 1 - j.1, by omega⟩ :=
    fun h ↦ dite_eq_left h
  have hg1_gt : ∀ {j : Fin m} (_ : ¬ j.1 ≤ k),
      g (Sum.inl (1, j)) = ⟨m + 2 + j.1, by have := j.2; omega⟩ :=
    fun h ↦ dite_eq_right h
  have hg00 : g (Sum.inr (0, 0)) = ⟨2 * m + 3, by omega⟩ := rfl
  have hg01 : g (Sum.inr (0, 1)) = ⟨2 * k + 3, by omega⟩ := rfl
  have hg10 : g (Sum.inr (1, 0)) = ⟨2 * k + 2, by omega⟩ := rfl
  have hg11 : g (Sum.inr (1, 1)) = ⟨2 * m + 2, by omega⟩ := rfl
  let φ : Fin ((2 * m + 1) + 3) ≃ (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) :=
    { toFun := f, invFun := g
      left_inv := fun ⟨t, ht⟩ ↦ by
        by_cases h1 : t ≤ k
        · rw [hf1 ht h1, hg0_le h1]
        · by_cases h2 : t ≤ 2 * k + 1
          · rw [hf2 ht h1 h2, hg1_le (by dsimp; omega)]; exact Fin.ext (by dsimp; omega)
          · by_cases h3 : t = 2 * k + 2
            · rw [hf3 ht h3, hg10]; exact Fin.ext h3.symm
            · by_cases h4 : t = 2 * k + 3
              · rw [hf4 ht h4, hg01]; exact Fin.ext h4.symm
              · by_cases h5 : t ≤ m + k + 2
                · rw [hf5 ht h1 h2 h3 h4 h5, hg0_gt (by dsimp; omega)]
                  exact Fin.ext (by dsimp; omega)
                · by_cases h6 : t ≤ 2 * m + 1
                  · rw [hf6 ht h1 h2 h3 h4 h5 h6, hg1_gt (by dsimp; omega)]
                    exact Fin.ext (by dsimp; omega)
                  · by_cases h7 : t = 2 * m + 2
                    · rw [hf7 ht h7, hg11]; exact Fin.ext h7.symm
                    · have h8 : t = 2 * m + 3 := by omega
                      rw [hf8 ht h8, hg00]; exact Fin.ext h8.symm
      right_inv := fun x ↦ by
        rcases x with ⟨r, j⟩ | ⟨r, c⟩
        · have hj := j.2
          fin_cases r <;> dsimp
          · by_cases hle : j.1 ≤ k
            · rw [hg0_le hle, hf1 (t := j.1) _ hle]
            · rw [hg0_gt hle, hf5 (t := m + 2 * k + 3 - j.1) _
                (by omega) (by omega) (by omega) (by omega) (by omega)]
              exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
          · by_cases hle : j.1 ≤ k
            · rw [hg1_le hle, hf2 (t := 2 * k + 1 - j.1) _ (by omega) (by omega)]
              exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
            · rw [hg1_gt hle, hf6 (t := m + 2 + j.1) _
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
              exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · fin_cases r <;> fin_cases c <;> dsimp
          · rw [hg00, hf8 _ rfl]
          · rw [hg01, hf4 _ rfl]
          · rw [hg10, hf3 _ rfl]
          · rw [hg11, hf7 _ rfl] }
  have hadj : ∀ t : Fin ((2 * m + 1) + 3), (quasiLadderGraph m).Adj (φ t) (φ (t + 1)) :=
    forall_succ_adj_of_nat φ (fun t ht ↦ by
      change (quasiLadderGraph m).Adj (f ⟨t, by omega⟩) (f ⟨t + 1, ht⟩)
      by_cases h1 : t + 1 ≤ k
      · rw [hf1 (t := t) _ (by omega), hf1 (t := t + 1) _ h1]; exact quasi_adj_rail rfl
      · by_cases h2 : t = k
        · rw [hf1 (t := t) _ (by omega), hf2 (t := t + 1) _ (by omega) (by omega)]
          have hjeq : (⟨t, by omega⟩ : Fin m) = ⟨2 * k + 1 - (t + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hjeq]; exact quasi_adj_rung _
        · by_cases h3 : t + 1 ≤ 2 * k + 1
          · rw [hf2 (t := t) _ (by omega) (by omega), hf2 (t := t + 1) _ (by omega) h3]
            exact (quasi_adj_rail (by dsimp; omega)).symm
          · by_cases h4 : t = 2 * k + 1
            · rw [hf2 (t := t) _ (by omega) (by omega), hf3 (t := t + 1) _ (by omega)]
              exact quasi_adj_att0 (by dsimp; omega)
            · by_cases h5 : t = 2 * k + 2
              · rw [hf3 (t := t) _ h5, hf4 (t := t + 1) _ (by omega)]
                exact quasi_adj_cap (by decide)
              · by_cases h6 : t = 2 * k + 3
                · rw [hf4 (t := t) _ h6,
                    hf5 (t := t + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega)]
                  exact (quasi_adj_att1 (by dsimp; omega)).symm
                · by_cases h7 : t + 1 ≤ m + k + 2
                  · rw [hf5 (t := t) _ (by omega) (by omega) h5 h6 (by omega),
                      hf5 (t := t + 1) _ (by omega) (by omega) (by omega) (by omega) h7]
                    exact (quasi_adj_rail (by dsimp; omega)).symm
                  · by_cases h8 : t = m + k + 2
                    · rw [hf5 (t := t) _ (by omega) (by omega) h5 h6 (by omega),
                        hf6 (t := t + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega)
                          (by omega)]
                      have hjeq : (⟨m + 2 * k + 3 - t, by omega⟩ : Fin m) =
                          ⟨t + 1 - (m + 2), by omega⟩ := Fin.ext (by dsimp; omega)
                      rw [hjeq]; exact quasi_adj_rung _
                    · by_cases h9 : t + 1 ≤ 2 * m + 1
                      · rw [hf6 (t := t) _ (by omega) (by omega) h5 h6 (by omega) (by omega),
                          hf6 (t := t + 1) _ (by omega) (by omega) (by omega) (by omega)
                            (by omega) h9]
                        exact quasi_adj_rail (by dsimp; omega)
                      · by_cases h10 : t = 2 * m + 1
                        · rw [hf6 (t := t) _ (by omega) (by omega) h5 h6 (by omega) (by omega),
                            hf7 (t := t + 1) _ (by omega)]
                          exact quasi_adj_att1 (by dsimp; omega)
                        · have h11 : t = 2 * m + 2 := by omega
                          rw [hf7 (t := t) _ h11, hf8 (t := t + 1) _ (by omega)]
                          exact quasi_adj_cap (by decide))
      (by
        change (quasiLadderGraph m).Adj (f ⟨2 * m + 3, by omega⟩) (f ⟨0, by omega⟩)
        rw [hf8 _ rfl, hf1 _ (by omega)]
        exact (quasi_adj_att0 (r := 0) (j := ⟨0, by omega⟩) rfl).symm)
  have hφ_symm : ∀ x, φ.symm x = g x := fun _ ↦ rfl
  have hle1 : (⟨k, by omega⟩ : Fin m).1 ≤ k := le_rfl
  have hgt1 : ¬ (⟨k + 1, hk⟩ : Fin m).1 ≤ k := Nat.not_succ_le_self k
  exact hasCircuitHittingAt_of_hamiltonian_bij_four_cycle (isCubic_quasiLadderGraph hm) φ hadj
    (a := Sum.inr (0, 0)) (b := Sum.inr (0, 1)) (c := Sum.inr (1, 0)) (d := Sum.inr (1, 1))
    (quasi_adj_rail rfl)
    (not_cyc_adj_of_lt φ (a := k) (b := m + k + 2)
      (by rw [hφ_symm, hg0_le hle1])
      (by rw [hφ_symm, hg0_gt hgt1]; dsimp; omega) (by omega) (Or.inl (by omega)))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (quasi_adj_cap (by decide)) (quasi_adj_cap (by decide)) (quasi_adj_cap (by decide))
    (quasi_adj_cap (by decide))
    (not_cyc_adj_of_gt φ (a := 2 * m + 3) (b := 2 * k + 3) rfl rfl (by omega) (Or.inr (by omega)))
    (not_cyc_adj_of_lt φ (a := 2 * k + 2) (b := 2 * m + 2) rfl rfl (by omega) (Or.inl (by omega)))
    (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1)
    (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1)

private lemma hasCircuitHittingAt_quasi_attach {m : ℕ} (hm : 2 ≤ m) :
    HasCircuitHittingAt (quasiLadderGraph m) s(Sum.inl (0, ⟨0, by omega⟩), Sum.inr (0, 0)) := by
  let f : Fin ((2 * m + 1) + 3) → (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) := fun t ↦
    if h1 : t.1 < 2 * m then
      Sum.inl (⟨if (t.1 / 2) % 2 = 1 then t.1 % 2 else 1 - t.1 % 2, by split_ifs <;> omega⟩,
        ⟨t.1 / 2, by omega⟩)
    else if h2 : t.1 = 2 * m then Sum.inr (if m % 2 = 0 then (1, 1) else (0, 1))
    else if h3 : t.1 = 2 * m + 1 then Sum.inr (0, 0)
    else if h4 : t.1 = 2 * m + 2 then Sum.inr (if m % 2 = 0 then (0, 1) else (1, 1))
    else Sum.inr (1, 0)
  let g : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) → Fin ((2 * m + 1) + 3)
    | Sum.inl (r, j) =>
      ⟨2 * j.1 + (if j.1 % 2 = 1 then r.1 else 1 - r.1), by split_ifs <;> omega⟩
    | Sum.inr (r, c) =>
      if r.1 = 0 then (if c.1 = 0 then ⟨2 * m + 1, by omega⟩
        else ⟨if m % 2 = 0 then 2 * m + 2 else 2 * m, by split_ifs <;> omega⟩)
      else (if c.1 = 0 then ⟨2 * m + 3, by omega⟩
        else ⟨if m % 2 = 0 then 2 * m else 2 * m + 2, by split_ifs <;> omega⟩)
  have hf1 : ∀ {t} (ht : t < (2 * m + 1) + 3) (h : t < 2 * m),
      f ⟨t, ht⟩ = Sum.inl
        (⟨if (t / 2) % 2 = 1 then t % 2 else 1 - t % 2, by split_ifs <;> omega⟩,
          ⟨t / 2, by omega⟩) := fun _ h ↦ dite_eq_left h
  have hf2 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m →
      f ⟨t, ht⟩ = Sum.inr (if m % 2 = 0 then (1, 1) else (0, 1)) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf3 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m + 1 →
      f ⟨t, ht⟩ = Sum.inr (0, 0) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf4 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m + 2 →
      f ⟨t, ht⟩ = Sum.inr (if m % 2 = 0 then (0, 1) else (1, 1)) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  have hf5 : ∀ {t} (ht : t < (2 * m + 1) + 3), t = 2 * m + 3 →
      f ⟨t, ht⟩ = Sum.inr (1, 0) := by
    rintro t ht rfl; dsimp only [f]; split_ifs <;> first | rfl | omega
  let φ : Fin ((2 * m + 1) + 3) ≃ (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) :=
    { toFun := f, invFun := g
      left_inv := fun ⟨t, ht⟩ ↦ Fin.ext (by
        by_cases h1 : t < 2 * m
        · rw [hf1 ht h1]; dsimp [g]; split_ifs <;> omega
        · by_cases h2 : t = 2 * m
          · rw [hf2 ht h2]; dsimp [g]; by_cases hm2 : m % 2 = 0 <;> simp [hm2, h2.symm]
          · by_cases h3 : t = 2 * m + 1
            · rw [hf3 ht h3]; dsimp [g]; omega
            · by_cases h4 : t = 2 * m + 2
              · rw [hf4 ht h4]; dsimp [g]; by_cases hm2 : m % 2 = 0 <;> simp [hm2, h4.symm]
              · have h5 : t = 2 * m + 3 := by omega
                rw [hf5 ht h5]; dsimp [g]; omega)
      right_inv := fun x ↦ by
        rcases x with ⟨r, ⟨j, hj⟩⟩ | ⟨r, c⟩
        · dsimp [g]
          have hlt : 2 * j + (if j % 2 = 1 then r.1 else 1 - r.1) < 2 * m := by
            split_ifs <;> omega
          rw [hf1 _ hlt]
          refine congrArg Sum.inl (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
            (dsimp; split_ifs <;> omega)
        · fin_cases r <;> fin_cases c <;> dsimp
          · dsimp [g]; rw [hf3 _ rfl]
          · by_cases hm2 : m % 2 = 0
            · dsimp [g]; simp only [hm2, ↓reduceIte]; rw [hf4 _ rfl]; simp [hm2]
            · dsimp [g]; simp only [hm2, ↓reduceIte]; rw [hf2 _ rfl]; simp [hm2]
          · dsimp [g]; rw [hf5 _ rfl]
          · by_cases hm2 : m % 2 = 0
            · dsimp [g]; simp only [hm2, ↓reduceIte]; rw [hf2 _ rfl]; simp [hm2]
            · dsimp [g]; simp only [hm2, ↓reduceIte]; rw [hf4 _ rfl]; simp [hm2] }
  have hadj : ∀ t : Fin ((2 * m + 1) + 3), (quasiLadderGraph m).Adj (φ t) (φ (t + 1)) :=
    forall_succ_adj_of_nat φ (fun t ht ↦ by
      change (quasiLadderGraph m).Adj (f ⟨t, by omega⟩) (f ⟨t + 1, ht⟩)
      by_cases h1 : t + 1 < 2 * m
      · rw [hf1 _ (by omega), hf1 _ h1]
        by_cases hp : t % 2 = 0
        · exact Or.inl ⟨Fin.ne_of_val_ne (by dsimp; split_ifs <;> omega), Fin.ext (by dsimp; omega)⟩
        · exact Or.inr ⟨Fin.ext (by dsimp; split_ifs <;> omega), Or.inl (by dsimp; omega)⟩
      · by_cases h2 : t + 1 = 2 * m
        · rw [hf1 (t := t) _ (by omega), hf2 (t := t + 1) _ h2]
          have ht2 : t / 2 < m := by omega
          by_cases hm2 : m % 2 = 0
          · simp only [hm2, show (t / 2) % 2 = 1 by omega, ↓reduceIte]
            rw [show (⟨t % 2, _⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega)]
            exact quasi_adj_att1 (m := m) (j := ⟨t / 2, ht2⟩) (by dsimp; omega)
          · simp only [hm2, show ¬ (t / 2) % 2 = 1 by omega, ↓reduceIte]
            rw [show (⟨1 - t % 2, _⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega)]
            exact quasi_adj_att1 (m := m) (j := ⟨t / 2, ht2⟩) (by dsimp; omega)
        · by_cases h3 : t = 2 * m
          · rw [hf2 _ h3, hf3 _ (by omega)]
            by_cases hm2 : m % 2 = 0 <;> simp [hm2]
          · by_cases h4 : t = 2 * m + 1
            · rw [hf3 _ h4, hf4 _ (by omega)]
              by_cases hm2 : m % 2 = 0 <;> simp [hm2]
            · have h5 : t = 2 * m + 2 := by omega
              rw [hf4 _ h5, hf5 _ (by omega)]
              by_cases hm2 : m % 2 = 0 <;> simp [hm2])
      (by
        change (quasiLadderGraph m).Adj (f ⟨2 * m + 3, by omega⟩) (f ⟨0, by omega⟩)
        rw [hf5 _ rfl, hf1 _ (by omega)]
        exact (quasi_adj_att0 (r := 1) (j := ⟨0, by omega⟩) rfl).symm)
  have hcub := isCubic_quasiLadderGraph hm
  obtain ⟨C, M₁, hM₁, hC_eq, _, hM₁_mem⟩ := isPerfectMatchingSet_of_hamiltonian_bij hcub φ hadj
  have he₁ : s(Sum.inl (0, ⟨0, by omega⟩), Sum.inr (0, 0)) ∈ M₁ :=
    (hM₁_mem _ _).mpr ⟨quasi_adj_att0 rfl,
      not_cyc_adj_of_lt φ (a := 1) (b := 2 * m + 1) rfl rfl (by omega) (Or.inl (by omega))⟩
  let partner : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2) → (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2)
    | Sum.inl (r, j) => if j.1 = 0 then Sum.inr (r, 0)
        else if j.1 + 1 = m then Sum.inr (r, 1) else Sum.inl (1 - r, j)
    | Sum.inr (r, c) => if c = 0 then Sum.inl (r, ⟨0, by omega⟩) else Sum.inl (r, ⟨m - 1, by omega⟩)
  let M₂ : Set (Sym2 ((Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2))) := {e | ∃ v, e = s(v, partner v)}
  have hM₂ : IsPerfectMatchingSet (quasiLadderGraph m) M₂ :=
    isPerfectMatchingSet_of_invol partner
      (fun v ↦ by
        rcases v with ⟨r, j⟩ | ⟨r, c⟩
        · dsimp [partner]; split_ifs with h0 hm1
          · exact quasi_adj_att0 h0
          · exact quasi_adj_att1 hm1
          · fin_cases r <;> exact Or.inl ⟨Fin.ne_of_val_ne (by simp), rfl⟩
        · fin_cases c
          · exact (quasi_adj_att0 rfl).symm
          · exact (quasi_adj_att1 (by dsimp; omega)).symm)
      (fun v ↦ by
        rcases v with ⟨r, j⟩ | ⟨r, c⟩
        · dsimp [partner]; split_ifs with h0 hm1
          · exact congrArg Sum.inl (Prod.ext rfl (Fin.ext h0.symm))
          · exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
          · simp only [h0, hm1, ↓reduceIte]; fin_cases r <;> rfl
        · fin_cases c <;> simp [partner, show m - 1 ≠ 0 by omega, show m - 1 + 1 = m by omega])
  have he₂ : s(Sum.inl (0, ⟨0, by omega⟩), Sum.inr (0, 0)) ∈ M₂ :=
    ⟨Sum.inl (0, ⟨0, by omega⟩), rfl⟩
  have hne : M₁ ≠ M₂ := fun heq ↦ by
    have hmem : s(Sum.inl (1, ⟨0, by omega⟩), Sum.inr (1, 0)) ∈ M₁ :=
      heq ▸ ⟨Sum.inl (1, ⟨0, by omega⟩), rfl⟩
    have hcyc : (cycleGraph ((2 * m + 1) + 3)).Adj (φ.symm (Sum.inl (1, ⟨0, by omega⟩)))
        (φ.symm (Sum.inr (1, 0))) := by
      rw [show φ.symm (Sum.inl (1, ⟨0, by omega⟩)) = 0 from Fin.ext rfl,
        show φ.symm (Sum.inr (1, 0)) = ⟨2 * m + 3, by omega⟩ from Fin.ext rfl]
      exact cycleGraph_adj.mpr (Or.inl fin_sub_eq_one_wrap)
    exact ((hM₁_mem _ _).mp hmem).2 hcyc
  exact hcub.hasCircuitHittingAt_of_hamiltonian_compl_and_second_pm
    M₁ M₂ hM₁ he₁ C hC_eq hM₂ he₂ hne

/-- **Claim 1 (Quasi-ladders)**: every quasi-ladder graph $QL_{2(m+2)}$ ($m \ge 2$) satisfies
`HasCircuitHitting`. -/
theorem hasCircuitHitting_quasiLadderGraph {m : ℕ} (hm : 2 ≤ m) :
    HasCircuitHitting (quasiLadderGraph m) := by
  have hatt : ∀ r c : Fin 2, HasCircuitHittingAt (quasiLadderGraph m)
      s(Sum.inl (r, if c = 0 then ⟨0, by omega⟩ else ⟨m - 1, by omega⟩), Sum.inr (r, c)) := by
    intro r c; fin_cases c
    · fin_cases r
      · exact hasCircuitHittingAt_quasi_attach hm
      · simpa [Sym2.map_mk, quasiFlipRow] using
          ((iso_hasCircuitHittingAt_iff (quasiFlipRow m))).mp (hasCircuitHittingAt_quasi_attach hm)
    · have hcol := ((iso_hasCircuitHittingAt_iff (quasiFlipCol m))).mp
        (hasCircuitHittingAt_quasi_attach hm)
      fin_cases r
      · simpa [Sym2.map_mk, quasiFlipCol] using hcol
      · simpa [Sym2.map_mk, quasiFlipCol, quasiFlipRow] using
          ((iso_hasCircuitHittingAt_iff (quasiFlipRow m))).mp hcol
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases x with ⟨r₁, ⟨j₁, hj₁⟩⟩ | ⟨r₁, c₁⟩ <;> rcases y with ⟨r₂, ⟨j₂, hj₂⟩⟩ | ⟨r₂, c₂⟩
    · rcases he with ⟨hr, hjeq⟩ | ⟨hr, h | h⟩
      · fin_cases r₁ <;> fin_cases r₂
        · exact absurd rfl hr
        · have hj12 : j₁ = j₂ := congrArg Fin.val hjeq; subst hj12
          exact (hasCircuitHittingAt_quasi_rungs_and_straight hm).1 ⟨j₁, hj₁⟩
        · have hj12 : j₁ = j₂ := congrArg Fin.val hjeq; subst hj12; rw [Sym2.eq_swap]
          exact (hasCircuitHittingAt_quasi_rungs_and_straight hm).1 ⟨j₁, hj₁⟩
        · exact absurd rfl hr
      · dsimp at hr h; subst hr
        have hj₂eq : (⟨j₂, hj₂⟩ : Fin m) = ⟨j₁ + 1, by omega⟩ := Fin.ext h.symm
        rw [hj₂eq]; fin_cases r₁
        · exact hasCircuitHittingAt_quasi_rail hm (k := j₁) (by omega)
        · simpa [Sym2.map_mk, quasiFlipRow] using
            ((iso_hasCircuitHittingAt_iff (quasiFlipRow m))).mp
            (hasCircuitHittingAt_quasi_rail hm (k := j₁) (by omega))
      · dsimp at hr h; subst hr; rw [Sym2.eq_swap]
        have hj₁eq : (⟨j₁, hj₁⟩ : Fin m) = ⟨j₂ + 1, by omega⟩ := Fin.ext h.symm
        rw [hj₁eq]; fin_cases r₁
        · exact hasCircuitHittingAt_quasi_rail hm (k := j₂) (by omega)
        · simpa [Sym2.map_mk, quasiFlipRow] using
            ((iso_hasCircuitHittingAt_iff (quasiFlipRow m))).mp
            (hasCircuitHittingAt_quasi_rail hm (k := j₂) (by omega))
    · rcases he with ⟨hr, ⟨hc, hj0⟩ | ⟨hc, hjm⟩⟩ <;> (dsimp at hr hc; subst hr; subst hc)
      · rw [show (⟨j₁, hj₁⟩ : Fin m) = ⟨0, by omega⟩ from Fin.ext hj0]; exact hatt r₁ 0
      · rw [show (⟨j₁, hj₁⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp at hjm ⊢; omega)]
        exact hatt r₁ 1
    · rw [Sym2.eq_swap]
      rcases he with ⟨hr, ⟨hc, hj0⟩ | ⟨hc, hjm⟩⟩ <;> (dsimp at hr hc; subst hr; subst hc)
      · rw [show (⟨j₂, hj₂⟩ : Fin m) = ⟨0, by omega⟩ from Fin.ext hj0]; exact hatt r₂ 0
      · rw [show (⟨j₂, hj₂⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp at hjm ⊢; omega)]
        exact hatt r₂ 1
    · have hc : c₁ ≠ c₂ := he
      have h01 : ∀ ra rb : Fin 2, HasCircuitHittingAt (quasiLadderGraph m)
          s(Sum.inr (ra, 0), Sum.inr (rb, 1)) := fun ra rb ↦ by
        fin_cases ra <;> fin_cases rb
        · exact (hasCircuitHittingAt_quasi_rungs_and_straight hm).2
        · exact hasCircuitHittingAt_quasi_diag hm
        · simpa [Sym2.map_mk, quasiFlipRow] using
            ((iso_hasCircuitHittingAt_iff (quasiFlipRow m))).mp (hasCircuitHittingAt_quasi_diag hm)
        · simpa [Sym2.map_mk, quasiFlipRow] using
            ((iso_hasCircuitHittingAt_iff (quasiFlipRow m))).mp
            (hasCircuitHittingAt_quasi_rungs_and_straight hm).2
      fin_cases c₁ <;> fin_cases c₂
      · exact absurd rfl hc
      · exact h01 r₁ r₂
      · rw [Sym2.eq_swap]; exact h01 r₂ r₁
      · exact absurd rfl hc

/-- Every ladder graph satisfies `HasCircuitHitting`. -/
theorem IsLadder.hasCircuitHitting {V : Type*} {G : SimpleGraph V} (hG : IsLadder G) :
    HasCircuitHitting G := by
  obtain ⟨_, hm, ⟨φ⟩⟩ :=
    hG; exact (iso_hasCircuitHitting_iff φ).mpr (hasCircuitHitting_ladderGraph hm)

/-- Every Möbius ladder graph satisfies `HasCircuitHitting`. -/
theorem IsMobiusLadder.hasCircuitHitting {V : Type*} {G : SimpleGraph V}
    (hG : IsMobiusLadder G) : HasCircuitHitting G := by
  obtain ⟨_, hm, ⟨φ⟩⟩ := hG
  exact (iso_hasCircuitHitting_iff φ).mpr (hasCircuitHitting_mobiusLadderGraph hm)

/-- Every quasi-ladder graph satisfies `HasCircuitHitting`. -/
theorem IsQuasiLadder.hasCircuitHitting {V : Type*} {G : SimpleGraph V} (hG : IsQuasiLadder G) :
    HasCircuitHitting G := by
  obtain ⟨_, hm, ⟨φ⟩⟩ := hG
  exact (iso_hasCircuitHitting_iff φ).mpr (hasCircuitHitting_quasiLadderGraph hm)

end QuasiLadders

/-! ### 2. Claim 3 Surgery Classification -/

section SurgeryClassification

private lemma cap_eq_ladderCap_or_mobiusCap_or_quasiCap (cap : SimpleGraph (Fin 2 × Fin 2))
    (hcap : ∀ p : Fin 2 × Fin 2, (cap.neighborSet p).encard = 2) :
    cap = ladderCap ∨ cap = mobiusCap ∨ cap = quasiCap := by
  classical
  have hsum : ∀ p : Fin 2 × Fin 2,
      (if cap.Adj p (0, 0) then 1 else 0) + (if cap.Adj p (0, 1) then 1 else 0) +
      ((if cap.Adj p (1, 0) then 1 else 0) + (if cap.Adj p (1, 1) then 1 else 0)) = 2 := fun p ↦ by
    have h := hcap p
    rw [show cap.neighborSet p = ((Finset.univ.filter (cap.Adj p) : Finset _) : Set _) by
      ext x; simp, Set.encard_coe_eq_coe_finsetCard] at h
    have h2 : (Finset.univ.filter (cap.Adj p)).card = 2 := by exact_mod_cast h
    rwa [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two] at h2
  have s00 := hsum (0, 0); have s01 := hsum (0, 1)
  have s10 := hsum (1, 0); have s11 := hsum (1, 1)
  have ir00 : ¬ cap.Adj (0, 0) (0, 0) := cap.loopless.irrefl _
  have ir01 : ¬ cap.Adj (0, 1) (0, 1) := cap.loopless.irrefl _
  have ir10 : ¬ cap.Adj (1, 0) (1, 0) := cap.loopless.irrefl _
  have ir11 : ¬ cap.Adj (1, 1) (1, 1) := cap.loopless.irrefl _
  rw [cap.adj_comm (0, 1) (0, 0)] at s01
  rw [cap.adj_comm (1, 0) (0, 0), cap.adj_comm (1, 0) (0, 1)] at s10
  rw [cap.adj_comm (1, 1) (0, 0), cap.adj_comm (1, 1) (0, 1), cap.adj_comm (1, 1) (1, 0)] at s11
  by_cases e01 : cap.Adj (0, 0) (0, 1) <;> by_cases e02 : cap.Adj (0, 0) (1, 0) <;>
    by_cases e03 : cap.Adj (0, 0) (1, 1)
  all_goals simp only [ir00, ir01, ir10, ir11, e01, e02, e03, ↓reduceIte] at s00 s01 s10 s11
  all_goals try omega
  · have e13 : cap.Adj (0, 1) (1, 1) := by by_contra h; simp [h] at s11; omega
    have e23 : cap.Adj (1, 0) (1, 1) := by by_contra h; simp [h] at s11; omega
    have e12 : ¬ cap.Adj (0, 1) (1, 0) := by intro h; simp [h, e13] at s01
    left; ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
      simp [cap.adj_comm, e01, e02, e03, e12, e13, e23]
  · have e12 : cap.Adj (0, 1) (1, 0) := by by_contra h; simp [h] at s10; omega
    have e23 : cap.Adj (1, 0) (1, 1) := by by_contra h; simp [h] at s10; omega
    have e13 : ¬ cap.Adj (0, 1) (1, 1) := by intro h; simp [h, e12] at s01
    right; right; ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
      simp [cap.adj_comm, e01, e02, e03, e12, e13, e23]
  · have e12 : cap.Adj (0, 1) (1, 0) := by by_contra h; simp [h] at s01; omega
    have e13 : cap.Adj (0, 1) (1, 1) := by by_contra h; simp [h] at s01; omega
    have e23 : ¬ cap.Adj (1, 0) (1, 1) := by intro h; simp [h, e12] at s10
    right; left; ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
      simp [cap.adj_comm, e01, e02, e03, e12, e13, e23]

/-- Every `gridWithCap m cap` ($m \ge 2$) whose cap on `Fin 2 × Fin 2` is 2-regular is a ladder,
a Möbius ladder, or a quasi-ladder. -/
theorem isLadder_or_isMobiusLadder_or_isQuasiLadder_of_gridWithCap
    {m : ℕ} (hm : 2 ≤ m) {cap : SimpleGraph (Fin 2 × Fin 2)}
    (hcap : ∀ p : Fin 2 × Fin 2, (cap.neighborSet p).encard = 2) :
    IsLadder (gridWithCap m cap) ∨ IsMobiusLadder (gridWithCap m cap) ∨
      IsQuasiLadder (gridWithCap m cap) := by
  rcases cap_eq_ladderCap_or_mobiusCap_or_quasiCap cap hcap with rfl | rfl | rfl
  · exact Or.inl ⟨m, hm, ⟨Iso.refl⟩⟩
  · exact Or.inr (Or.inl ⟨m, hm, ⟨Iso.refl⟩⟩)
  · exact Or.inr (Or.inr ⟨m, hm, ⟨Iso.refl⟩⟩)

/-- **Claim 3 surgery classification**: if a cubic graph `G` decomposes via `e` into a $2 \times m$
grid ($m \ge 2$) and four remaining vertices attached to the four corners `(r, 0)` and `(r, m - 1)`,
then `G` is a ladder, a Möbius ladder, or a quasi-ladder. -/
theorem isLadder_or_isMobiusLadder_or_isQuasiLadder_of_grid_plus_fourCycle
    {V : Type*} {G : SimpleGraph V} (hG : IsCubic G) {m : ℕ} (hm : 2 ≤ m)
    (e : V ≃ (Fin 2 × Fin m) ⊕ (Fin 2 × Fin 2))
    (hinl : ∀ p q : Fin 2 × Fin m,
      G.Adj (e.symm (Sum.inl p)) (e.symm (Sum.inl q)) ↔ (gridGraph m).Adj p q)
    (hattach0 : ∀ r : Fin 2,
      G.Adj (e.symm (Sum.inl (r, ⟨0, by omega⟩))) (e.symm (Sum.inr (r, 0))))
    (hattach1 : ∀ r : Fin 2,
      G.Adj (e.symm (Sum.inl (r, ⟨m - 1, by omega⟩))) (e.symm (Sum.inr (r, 1)))) :
    IsLadder G ∨ IsMobiusLadder G ∨ IsQuasiLadder G := by
  let cap : SimpleGraph (Fin 2 × Fin 2) :=
    { Adj := fun p q ↦ G.Adj (e.symm (Sum.inr p)) (e.symm (Sum.inr q))
      symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun p h ↦ G.loopless.irrefl _ h⟩ }
  have hrne : ∀ r : Fin 2, r ≠ 1 - r := fun r ↦ by fin_cases r <;> decide
  have hcross : ∀ (r : Fin 2) (j : Fin m) (q : Fin 2 × Fin 2),
      G.Adj (e.symm (Sum.inl (r, j))) (e.symm (Sum.inr q)) ↔
        r = q.1 ∧ ((q.2 = 0 ∧ j.1 = 0) ∨ (q.2 = 1 ∧ j.1 + 1 = m)) := fun r j ⟨r', c'⟩ ↦ by
    let v := e.symm (Sum.inl (r, j))
    have hG_ns := gridGraph_neighborSet_eq hm r j
    have himg_sub : (fun p ↦ e.symm (Sum.inl p)) '' (gridGraph m).neighborSet (r, j) ⊆
        G.neighborSet v := by
      rintro _ ⟨p, hp, rfl⟩; exact (hinl _ _).mpr hp
    have hinj : Function.Injective (fun p : Fin 2 × Fin m ↦ e.symm (Sum.inl p)) :=
      e.symm.injective.comp Sum.inl_injective
    have hnot_inl : ∀ q : Fin 2 × Fin 2,
        e.symm (Sum.inr q) ∉ (fun p ↦ e.symm (Sum.inl p)) ''
          (gridGraph m).neighborSet (r, j) := fun q ⟨p, _, hp⟩ ↦ by cases e.symm.injective hp
    by_cases hj0 : j.1 = 0
    · have hN : G.neighborSet v = insert (e.symm (Sum.inr (r, 0)))
          ((fun p ↦ e.symm (Sum.inl p)) '' (gridGraph m).neighborSet (r, j)) :=
        (Set.eq_of_subset_of_ncard_le (Set.insert_subset (by
            have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
            change G.Adj (e.symm (Sum.inl (r, j))) (e.symm (Sum.inr (r, 0)))
            rw [hj]; exact hattach0 r)
          himg_sub) (by
            rw [Set.ncard_insert_of_notMem (hnot_inl _), Set.ncard_image_of_injective _ hinj,
              hG_ns.1 hj0, Set.ncard_pair (fun h ↦ hrne r (congrArg Prod.fst h).symm),
              hG.ncard_neighborSet]) (hG.neighborSet_finite v)).symm
      rw [show G.Adj v (e.symm (Sum.inr (r', c'))) ↔
          e.symm (Sum.inr (r', c')) ∈ G.neighborSet v from Iff.rfl, hN, Set.mem_insert_iff,
        e.symm.injective.eq_iff, Sum.inr.injEq, Prod.mk.injEq]
      simp only [hnot_inl _, or_false]
      fin_cases c' <;> simp [hj0, show m ≠ 1 by omega, eq_comm]
    · by_cases hjm : j.1 + 1 = m
      · have hN : G.neighborSet v = insert (e.symm (Sum.inr (r, 1)))
            ((fun p ↦ e.symm (Sum.inl p)) '' (gridGraph m).neighborSet (r, j)) :=
          (Set.eq_of_subset_of_ncard_le (Set.insert_subset (by
              have hj : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              change G.Adj (e.symm (Sum.inl (r, j))) (e.symm (Sum.inr (r, 1)))
              rw [hj]; exact hattach1 r)
            himg_sub) (by
              rw [Set.ncard_insert_of_notMem (hnot_inl _), Set.ncard_image_of_injective _ hinj,
                hG_ns.2.1 hj0 hjm, Set.ncard_pair (fun h ↦ hrne r (congrArg Prod.fst h).symm),
                hG.ncard_neighborSet]) (hG.neighborSet_finite v)).symm
        rw [show G.Adj v (e.symm (Sum.inr (r', c'))) ↔
            e.symm (Sum.inr (r', c')) ∈ G.neighborSet v from Iff.rfl, hN, Set.mem_insert_iff,
          e.symm.injective.eq_iff, Sum.inr.injEq, Prod.mk.injEq]
        simp only [hnot_inl _, or_false]
        fin_cases c' <;> simp [hj0, hjm, eq_comm]
      · have hN : G.neighborSet v =
            (fun p ↦ e.symm (Sum.inl p)) '' (gridGraph m).neighborSet (r, j) := by
          refine (Set.eq_of_subset_of_ncard_le himg_sub ?_ (hG.neighborSet_finite v)).symm
          rw [Set.ncard_image_of_injective _ hinj, hG_ns.2.2 hj0 hjm, hG.ncard_neighborSet,
            Set.ncard_insert_of_notMem (by
              rintro (h | h) <;> exact hrne r (congrArg Prod.fst h).symm),
            Set.ncard_pair (fun h ↦ by
              have := congrArg (fun p : Fin 2 × Fin m ↦ p.2.1) h; dsimp at this; omega)]
        rw [show G.Adj v (e.symm (Sum.inr (r', c'))) ↔
            e.symm (Sum.inr (r', c')) ∈ G.neighborSet v from Iff.rfl, hN]
        simp [hnot_inl _, hj0, hjm]
  let φ : G ≃g gridWithCap m cap :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        rw [show G.Adj u v ↔ G.Adj (e.symm (e u)) (e.symm (e v)) by simp]
        rcases e u with ⟨r₁, j₁⟩ | q₁ <;> rcases e v with ⟨r₂, j₂⟩ | q₂
        · exact (hinl _ _).symm
        · exact (hcross r₁ j₁ q₂).symm
        · exact (hcross r₂ j₂ q₁).symm.trans (G.adj_comm _ _)
        · exact Iff.rfl }
  have hcub : IsCubic (gridWithCap m cap) := (iso_isCubic_iff φ).mp hG
  have hcap : ∀ p : Fin 2 × Fin 2, (cap.neighborSet p).encard = 2 := fun ⟨r, c⟩ ↦ by
    let j₀ : Fin m := if c = 0 then ⟨0, by omega⟩ else ⟨m - 1, by omega⟩
    have hN : (gridWithCap m cap).neighborSet (Sum.inr (r, c)) =
        insert (Sum.inl (r, j₀)) (Sum.inr '' cap.neighborSet (r, c)) := by
      ext x; rcases x with ⟨r', j'⟩ | q
      · simp only [mem_neighborSet, gridWithCap_adj_inr_inl, Set.mem_insert_iff, Set.mem_image,
          Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, or_false]
        fin_cases c
        · have hj₀ : j₀ = ⟨0, by omega⟩ := rfl
          rw [hj₀]
          refine and_congr_right fun _ ↦
            ⟨fun h ↦ Fin.ext (h.elim (fun ⟨_, h0⟩ ↦ h0) fun ⟨h0, _⟩ ↦ by cases h0),
             fun h ↦ Or.inl ⟨rfl, congrArg Fin.val h⟩⟩
        · have hj₀ : j₀ = ⟨m - 1, by omega⟩ := ite_eq_right_iff.mpr fun h ↦ by
            have := congrArg Fin.val h; contradiction
          rw [hj₀]
          refine and_congr_right fun _ ↦
            ⟨fun h ↦ Fin.ext (h.elim (fun ⟨h0, _⟩ ↦ by cases h0)
                fun ⟨_, hm1⟩ ↦ by change j'.1 = m - 1; omega),
             fun h ↦ Or.inr ⟨rfl, by have := congrArg Fin.val h; dsimp at this; omega⟩⟩
      · simp [mem_neighborSet]
    have hnc := hcub.ncard_neighborSet (Sum.inr (r, c))
    rw [hN, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_image_of_injective _ Sum.inr_injective] at hnc
    have hfin : (cap.neighborSet (r, c)).Finite := Set.toFinite _
    rw [← hfin.cast_ncard_eq]; norm_cast; omega
  rcases isLadder_or_isMobiusLadder_or_isQuasiLadder_of_gridWithCap hm hcap with h | h | h
  · exact Or.inl ((iso_isLadder_iff φ).mpr h)
  · exact Or.inr (Or.inl ((iso_isMobiusLadder_iff φ).mpr h))
  · exact Or.inr (Or.inr ((iso_isQuasiLadder_iff φ).mpr h))

end SurgeryClassification

end Papers.arxiv_2309_06944
