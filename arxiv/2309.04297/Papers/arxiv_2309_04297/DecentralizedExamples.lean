module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Vidal Alegría, Fredrik Rusek,
   "Trade-Offs in Decentralized Multi-Antenna Architectures: Sparse Combining Modules for WAX
   Decomposition", arXiv:2309.04297 (v1), https://arxiv.org/abs/2309.04297v1, DOI:
   https://doi.org/10.1109/TSP.2023.3302939. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Papers.arxiv_2309_04297.EuclideanConstruction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tree-Based Decentralized Filter Computation, Trade-Off Regimes, and Numerical Examples

This module formalizes Section V and Section VI of `arXiv:2309.04297v1` under standard Lean
axioms:

1. **Tree-based decentralized computation of panel filters (`Section V`, Figure 3, Table I)**:
   - Master panel-level decoupling equivalence
     `blockRowMatrix_mul_panelFaceSplit_fromBotPanelBlock_eq_zero_iff`.
   - Local-to-global tree assembly theorems `decentralized_assembly_A1`,
     `decentralized_assembly_A2`, and `decentralized_assembly_A3` (both for arbitrary invertible
     reference filter `W_0` broadcasting `W_0⁻¹ * H_0` as in Footnote 3, and for `W_0 = 1`).
   - Table I parameters (`table1N1_prop3/4/5`, `table1N2_prop3/4`, `table1N2_prop5_paper`,
     `table1N2_prop5_true`), CSI transfer and filter broadcast counts (`treeCsiTransfers`,
     `treeFilterBroadcasts`), panel conservation laws, and counterexample
     `erratum_table1_row3_passive_count` for Table I row 3 (`main.tex` line 543).
2. **Trade-off regimes, minimum CPU panel count `minTp`, and Examples 1 & 2 (`Section VI`)**:
   - Exact divisibility conditions attaining `achievableTradeoff`, `K / L` ratio intervals in
     `(1, 2)` and `(Q_1 + 1, Q_1 + 2]` (Figure 4), and optimality of `minTp`
     (`\eqref{eq:min_Tp}`).
   - Explicit `9 × 6` reduced combining matrices `ex1Atil1`, `ex1Atil2`, `ex1Atil3` (`\eqref{ex}`)
     and threshold bounds `L_1 ≥ 20`, `L_2 ≥ 16`, `L_3 ≥ 15` at `K = 40`.
   - Complete analysis of Example 2 (`M = 64, K = 10` at `L = 2` and `L = 4`) and counterexample
     `erratum_example2_bullet2` for `main.tex` line 609.

## Main declarations

* `blockRowMatrix_mul_panelFaceSplit_fromBotPanelBlock_eq_zero_iff`, `decentralized_assembly_A1`,
  `decentralized_assembly_A1_unit_ref`, `decentralized_assembly_A2`,
  `decentralized_assembly_A2_unit_ref`, `decentralized_assembly_A3`,
  `decentralized_assembly_A3_unit_ref`.
* `table1N1_prop3`, `table1N2_prop3`, `table1N1_prop4`, `table1N2_prop4`, `table1N1_prop5`,
  `table1N2_prop5_paper`, `table1N2_prop5_true`, `treeCsiTransfers`, `treeFilterBroadcasts`,
  `table1_prop3_panel_conservation`, `table1_prop4_panel_conservation`,
  `table1_prop5_true_panel_conservation`, `erratum_table1_row3_passive_count`.
* `prop3_bound_iff_achievableTradeoff_of_dvd`, `prop4_bound_iff_achievableTradeoff_of_dvd`,
  `prop5_bound_iff_achievableTradeoff_of_dvd`, `prop4_kl_ratio_mem_Ioo`, `prop5_kl_ratio_mem_Ioc`,
  `minTp`, `minTp_pos`, `minTp_le_iff_achievableTradeoff`, `waxTradeoffPanel_of_minTp_le`.
* `ex1AtilB1`, `ex1AtilB2`, `ex1AtilB3`, `ex1Atil1`, `ex1Atil2`, `ex1Atil3`,
  `example1_matrices_eq`, `example1_tradeoff_bounds`, `example2_bullet1`,
  `example2_bullet2_corrected`, `erratum_example2_bullet2`.

## Source correspondence

* `\label{section:decent}`,
  `\eqref{eq:New_Ab3_form}`:
  `blockRowMatrix_mul_panelFaceSplit_fromBotPanelBlock_eq_zero_iff`, `decentralized_assembly_A1`,
  `decentralized_assembly_A2`, `decentralized_assembly_A3`, `table1_prop3_panel_conservation`,
  `table1_prop4_panel_conservation`, `table1_prop5_true_panel_conservation`,
  `erratum_table1_row3_passive_count`.
* `\label{section:ex_dis}`, `\eqref{eq:min_Tp}`, `\eqref{ex}`:
  `prop3_bound_iff_achievableTradeoff_of_dvd`, `prop4_bound_iff_achievableTradeoff_of_dvd`,
  `prop5_bound_iff_achievableTradeoff_of_dvd`, `prop4_kl_ratio_mem_Ioo`, `prop5_kl_ratio_mem_Ioc`,
  `minTp`, `minTp_pos`, `minTp_le_iff_achievableTradeoff`, `example1_matrices_eq`,
  `example1_tradeoff_bounds`, `example2_bullet1`, `example2_bullet2_corrected`,
  `erratum_example2_bullet2`.

## Formalization Notes

* `main.tex` line 543 (`Section V, Table I`, row 3): lists `N_1 = J` processing panels and
  `N_2 = Q_2` passive panels per processing panel for the third sparse combining module. In each
  of the `J` decoupled group systems `\eqref{eq:New_Ab3_form}` (`main.tex` line 814), the
  processing panel communicates with `(Q_1 + 1) Q_2` passive panels (`Q_1 Q_2` from `Q_1` blocks
  of `I_Φ` plus `Q_2` from `-I_Φ`), giving `1 + J (1 + (Q_1 + 1) Q_2) = M_P`, whereas `N_2 = Q_2`
  accounts for only `1 + J (1 + Q_2) = M_P - Q_1 \Phi < M_P` panels
  (`erratum_table1_row3_passive_count`).
* `main.tex` line 609 (`Section VI, Example 2`, second bullet): for `M = 64, K = 10, L = 4`
  (`M_P = 16, T_{P,\min} = 10`), prints `T_P = T_{P,\min} + 1 = 25` (`T = 100`) for the first
  sparse module and `Q_1 = 2, Q_2 = 2` (`T = 96`) at `T_P = T_{P,\min}` for the third sparse
  module. In fact `T_{P,\min} + 1 = 11` (`\Phi = 5, Q_1 = 2, T = 44`), while at `T_P = 10`
  (`\Phi = 6`) one has `Q_1 = 1, J = 3, Q_2 = 2, L \ge 4`, and `T = 40`
  (`erratum_example2_bullet2`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_04297

open Matrix
open scoped Kronecker

/-! ### 1. Tree-based decentralized computation of panel filters (Section V) -/

section DecentralizedComputation

/-- Master panel-level decoupling equivalence: for any bottom block `AtilB : Matrix p₂ p₁ R`,
the global face-splitting equation
`blockRowMatrix V * panelFaceSplit (reducedNullMatrix (fromBotPanelBlock AtilB)) H = 0`
holds if and only if each row `r : p₂` satisfies the local panel balance equation
`∑ c : p₁, AtilB r c • (V (Sum.inl c) * panelBlock H (Sum.inl c)) =
  V (Sum.inr r) * panelBlock H (Sum.inr r)`. -/
theorem blockRowMatrix_mul_panelFaceSplit_fromBotPanelBlock_eq_zero_iff
    {p₁ p₂ l k R : Type*} [Fintype p₁] [Fintype p₂] [Fintype l]
    [DecidableEq p₁] [DecidableEq p₂] [CommRing R]
    (V : p₁ ⊕ p₂ → Matrix l l R) (AtilB : Matrix p₂ p₁ R)
    (H : Matrix ((p₁ ⊕ p₂) × l) k R) :
    blockRowMatrix V * panelFaceSplit (reducedNullMatrix (fromBotPanelBlock AtilB)) H = 0 ↔
      ∀ r : p₂, ∑ c : p₁, AtilB r c • (V (Sum.inl c) * panelBlock H (Sum.inl c)) =
        V (Sum.inr r) * panelBlock H (Sum.inr r) := by
  have hentry : ∀ (i : l) (r : p₂) (j : k),
      (blockRowMatrix V *
        panelFaceSplit (reducedNullMatrix (fromBotPanelBlock AtilB)) H) i (r, j) =
        (∑ c : p₁, AtilB r c • (V (Sum.inl c) * panelBlock H (Sum.inl c))) i j -
          (V (Sum.inr r) * panelBlock H (Sum.inr r)) i j := by
    intro i r j; rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
    have htop : (∑ c : p₁, ∑ i' : l,
        blockRowMatrix V i (Sum.inl c, i') *
          panelFaceSplit (reducedNullMatrix (fromBotPanelBlock AtilB)) H (Sum.inl c, i') (r, j)) =
        (∑ c : p₁, AtilB r c • (V (Sum.inl c) * panelBlock H (Sum.inl c))) i j := by
      rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [blockRowMatrix_apply, panelFaceSplit_apply, reducedNullMatrix_fromBotPanelBlock_inl,
        panelBlock_apply]; ring
    have hbot : (∑ r' : p₂, ∑ i' : l,
        blockRowMatrix V i (Sum.inr r', i') *
          panelFaceSplit (reducedNullMatrix (fromBotPanelBlock AtilB))
            H (Sum.inr r', i') (r, j)) =
        -(V (Sum.inr r) * panelBlock H (Sum.inr r)) i j := by
      rw [Finset.sum_eq_single r]
      · rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [blockRowMatrix_apply, panelFaceSplit_apply, reducedNullMatrix_apply_inr,
          Matrix.one_apply_eq, panelBlock_apply]; ring
      · intro r' _ hr'; refine Finset.sum_eq_zero fun i' _ ↦ ?_
        rw [panelFaceSplit_apply, reducedNullMatrix_apply_inr, Matrix.one_apply_ne hr', neg_zero,
          zero_mul, mul_zero]
      · simp
    rw [htop, hbot, sub_eq_add_neg]
  refine ⟨fun h r ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    have h0 : (blockRowMatrix V *
        panelFaceSplit (reducedNullMatrix (fromBotPanelBlock AtilB)) H) i (r, j) = 0 := by
      rw [h]; rfl
    rw [hentry] at h0; exact sub_eq_zero.mp h0
  · ext i ⟨r, j⟩; rw [hentry, h r, sub_self]; rfl

/-- Face-splitting row decoupling for `tildeA1` into `N_1 = Φ` independent equations sharing only
the reference panel `Sum.inl ⟨0, hTp⟩`. -/
theorem decentralized_faceSplit_A1_iff {l k R : Type*} [Fintype l] [CommRing R]
    {Tp Φ : ℕ} (hTp : 0 < Tp) (V : Fin Tp ⊕ Fin Φ → Matrix l l R)
    (H : Matrix ((Fin Tp ⊕ Fin Φ) × l) k R) :
    blockRowMatrix V * panelFaceSplit (reducedNullMatrix (tildeA1 R Tp Φ)) H = 0 ↔
      ∀ r : Fin Φ,
        V (Sum.inl ⟨0, hTp⟩) * panelBlock H (Sum.inl ⟨0, hTp⟩) +
          ∑ c : Fin Tp,
            (if 1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1
              then V (Sum.inl c) * panelBlock H (Sum.inl c) else 0) =
        V (Sum.inr r) * panelBlock H (Sum.inr r) := by
  rw [tildeA1_def, blockRowMatrix_mul_panelFaceSplit_fromBotPanelBlock_eq_zero_iff]
  refine forall_congr' fun r ↦ ?_
  have hsplit : ∀ c : Fin Tp,
      tildeAB1 R Tp Φ r c • (V (Sum.inl c) * panelBlock H (Sum.inl c)) =
        (if c = ⟨0, hTp⟩ then V (Sum.inl c) * panelBlock H (Sum.inl c) else 0) +
        (if 1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1
          then V (Sum.inl c) * panelBlock H (Sum.inl c) else 0) := by
    intro c; rw [tildeAB1_apply]
    by_cases hc0 : c.1 = 0
    · have hce : c = ⟨0, hTp⟩ := Fin.ext hc0
      have hnot : ¬ (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1) := by omega
      rw [ite_eq_left (Or.inl hc0), one_smul, ite_eq_left hce, ite_eq_right hnot, add_zero]
    · have hce : c ≠ ⟨0, hTp⟩ := fun h ↦ hc0 (congr_arg Fin.val h)
      by_cases hcond : 1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1
      · rw [ite_eq_left (Or.inr hcond), one_smul, ite_eq_right hce, ite_eq_left hcond, zero_add]
      · have hnot : ¬ (c.1 = 0 ∨
            (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1)) := by
          rintro (h | h); exacts [hc0 h, hcond h]
        rw [ite_eq_right hnot, zero_smul, ite_eq_right hce, ite_eq_right hcond, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Face-splitting row decoupling for `tildeA2` into `N_1 = Tp - 1` independent group systems
indexed by `g : Fin (Tp - 1)` sharing only the reference panel `Sum.inl ⟨0, _⟩`. -/
theorem decentralized_faceSplit_A2_iff {l k R : Type*} [Fintype l] [CommRing R]
    {Tp Φ : ℕ} (hTp : 1 < Tp) (α : ℕ → R) (V : Fin Tp ⊕ Fin Φ → Matrix l l R)
    (H : Matrix ((Fin Tp ⊕ Fin Φ) × l) k R) :
    blockRowMatrix V * panelFaceSplit (reducedNullMatrix (tildeA2 Tp Φ α)) H = 0 ↔
      ∀ (g : Fin (Tp - 1)) (r : Fin Φ), r.1 % (Tp - 1) = g.1 →
        α (r.1 / (Tp - 1)) • (V (Sum.inl ⟨0, by omega⟩) * panelBlock H (Sum.inl ⟨0, by omega⟩)) +
          V (Sum.inl ⟨g.1 + 1, by omega⟩) * panelBlock H (Sum.inl ⟨g.1 + 1, by omega⟩) =
        V (Sum.inr r) * panelBlock H (Sum.inr r) := by
  rw [tildeA2_def, blockRowMatrix_mul_panelFaceSplit_fromBotPanelBlock_eq_zero_iff]
  have hrow : ∀ r : Fin Φ,
      (∑ c : Fin Tp, tildeAB2 Tp Φ α r c • (V (Sum.inl c) * panelBlock H (Sum.inl c))) =
        α (r.1 / (Tp - 1)) • (V (Sum.inl ⟨0, by omega⟩) * panelBlock H (Sum.inl ⟨0, by omega⟩)) +
          V (Sum.inl ⟨r.1 % (Tp - 1) + 1, by
            have := Nat.mod_lt r.1 (by omega : 0 < Tp - 1); omega⟩) *
            panelBlock H (Sum.inl ⟨r.1 % (Tp - 1) + 1, by
              have := Nat.mod_lt r.1 (by omega : 0 < Tp - 1); omega⟩) := by
    intro r
    let c₀ : Fin Tp := ⟨0, by omega⟩
    let c₁ : Fin Tp := ⟨r.1 % (Tp - 1) + 1, by
      have := Nat.mod_lt r.1 (by omega : 0 < Tp - 1); omega⟩
    have hsplit : ∀ c : Fin Tp,
        tildeAB2 Tp Φ α r c • (V (Sum.inl c) * panelBlock H (Sum.inl c)) =
          (if c = c₀ then
            α (r.1 / (Tp - 1)) • (V (Sum.inl c) * panelBlock H (Sum.inl c)) else 0) +
          (if c = c₁ then V (Sum.inl c) * panelBlock H (Sum.inl c) else 0) := by
      intro c; rw [tildeAB2_apply]
      by_cases hc0 : c.1 = 0
      · have hcc0 : c = c₀ := Fin.ext hc0
        have hcc1 : c ≠ c₁ := fun h ↦ by
          have : c.1 = r.1 % (Tp - 1) + 1 := congr_arg Fin.val h; omega
        rw [ite_eq_left hc0, ite_eq_left hcc0, ite_eq_right hcc1, add_zero]
      · have hcc0 : c ≠ c₀ := fun h ↦ hc0 (congr_arg Fin.val h)
        rw [ite_eq_right hc0, ite_eq_right hcc0, zero_add]
        by_cases hmod : r.1 % (Tp - 1) = c.1 - 1
        · have hcc1 : c = c₁ := Fin.ext (by dsimp [c₁]; omega)
          rw [ite_eq_left hmod, ite_eq_left hcc1, one_smul]
        · have hcc1 : c ≠ c₁ := fun h ↦ hmod (by
            have : c.1 = r.1 % (Tp - 1) + 1 := congr_arg Fin.val h; omega)
          rw [ite_eq_right hmod, ite_eq_right hcc1, zero_smul]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
  refine ⟨fun h g r hrg ↦ ?_, fun h r ↦ ?_⟩
  · have hfin : (⟨r.1 % (Tp - 1) + 1, by
        have := Nat.mod_lt r.1 (by omega : 0 < Tp - 1); omega⟩ : Fin Tp) =
        ⟨g.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hr := h r; rw [hrow r, hfin] at hr; exact hr
  · rw [hrow r]; exact h ⟨r.1 % (Tp - 1), Nat.mod_lt r.1 (by omega)⟩ r rfl

/-- Face-splitting row decoupling for `tildeA3` into `N_1 = waxJ Tp Φ` independent group systems
indexed by `g : Fin (waxJ Tp Φ)` sharing only the reference panel `Sum.inl ⟨0, hTp⟩`. -/
theorem decentralized_faceSplit_A3_iff {l k R : Type*} [Fintype l] [CommRing R]
    {Tp Φ : ℕ} (hTp : 0 < Tp) (hJ : 0 < waxJ Tp Φ)
    (V : Fin Tp ⊕ Fin Φ → Matrix l l R) (H : Matrix ((Fin Tp ⊕ Fin Φ) × l) k R) :
    blockRowMatrix V * panelFaceSplit (reducedNullMatrix (tildeA3 R Tp Φ)) H = 0 ↔
      ∀ (g : Fin (waxJ Tp Φ)) (r : Fin Φ), r.1 % waxJ Tp Φ = g.1 →
        V (Sum.inl ⟨0, hTp⟩) * panelBlock H (Sum.inl ⟨0, hTp⟩) +
          V (Sum.inl ⟨g.1 + 1, by
            have := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp; omega⟩) *
            panelBlock H (Sum.inl ⟨g.1 + 1, by
              have := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp; omega⟩) +
          ∑ c : Fin Tp,
            (if 1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1
              then V (Sum.inl c) * panelBlock H (Sum.inl c) else 0) =
        V (Sum.inr r) * panelBlock H (Sum.inr r) := by
  have hsum_tp := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp
  rw [tildeA3_def, blockRowMatrix_mul_panelFaceSplit_fromBotPanelBlock_eq_zero_iff]
  have hrow : ∀ r : Fin Φ,
      (∑ c : Fin Tp, tildeAB3 R Tp Φ r c • (V (Sum.inl c) * panelBlock H (Sum.inl c))) =
        V (Sum.inl ⟨0, hTp⟩) * panelBlock H (Sum.inl ⟨0, hTp⟩) +
          V (Sum.inl ⟨r.1 % waxJ Tp Φ + 1, by have := Nat.mod_lt r.1 hJ; omega⟩) *
            panelBlock H (Sum.inl ⟨r.1 % waxJ Tp Φ + 1, by have := Nat.mod_lt r.1 hJ; omega⟩) +
          ∑ c : Fin Tp,
            (if 1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1
              then V (Sum.inl c) * panelBlock H (Sum.inl c) else 0) := by
    intro r
    let c₀ : Fin Tp := ⟨0, hTp⟩
    let c₁ : Fin Tp := ⟨r.1 % waxJ Tp Φ + 1, by have := Nat.mod_lt r.1 hJ; omega⟩
    have hsplit : ∀ c : Fin Tp,
        tildeAB3 R Tp Φ r c • (V (Sum.inl c) * panelBlock H (Sum.inl c)) =
          (if c = c₀ then V (Sum.inl c) * panelBlock H (Sum.inl c) else 0) +
          (if c = c₁ then V (Sum.inl c) * panelBlock H (Sum.inl c) else 0) +
          (if 1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1
            then V (Sum.inl c) * panelBlock H (Sum.inl c) else 0) := by
      intro c; rw [tildeAB3_apply]
      by_cases hc0 : c.1 = 0
      · have hcc0 : c = c₀ := Fin.ext hc0
        have hcc1 : c ≠ c₁ := fun h ↦ by
          have : c.1 = r.1 % waxJ Tp Φ + 1 := congr_arg Fin.val h; omega
        have hnot2 : ¬ (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1) := by omega
        rw [ite_eq_left (Or.inl hc0), one_smul, ite_eq_left hcc0, ite_eq_right hcc1,
          ite_eq_right hnot2, add_zero, add_zero]
      · have hcc0 : c ≠ c₀ := fun h ↦ hc0 (congr_arg Fin.val h)
        by_cases hcJ : c.1 < 1 + waxJ Tp Φ
        · have hc1 : 1 ≤ c.1 := by omega
          have hnot2 : ¬ (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1) := by omega
          by_cases hmod : r.1 % waxJ Tp Φ = c.1 - 1
          · have hcc1 : c = c₁ := Fin.ext (by dsimp [c₁]; omega)
            rw [ite_eq_left (Or.inr (Or.inl ⟨hc1, hcJ, hmod⟩)), one_smul, ite_eq_right hcc0,
              ite_eq_left hcc1, ite_eq_right hnot2, zero_add, add_zero]
          · have hcc1 : c ≠ c₁ := fun h ↦ hmod (by
              have : c.1 = r.1 % waxJ Tp Φ + 1 := congr_arg Fin.val h; omega)
            have hnot : ¬ (c.1 = 0 ∨
                (1 ≤ c.1 ∧ c.1 < 1 + waxJ Tp Φ ∧ r.1 % waxJ Tp Φ = c.1 - 1) ∨
                (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1)) := by
              rintro (h | ⟨_, _, hm⟩ | h2); exacts [hc0 h, hmod hm, hnot2 h2]
            rw [ite_eq_right hnot, zero_smul, ite_eq_right hcc0, ite_eq_right hcc1,
              ite_eq_right hnot2, add_zero, add_zero]
        · have hcc1 : c ≠ c₁ := fun h ↦ hcJ (by
            have h1 : c.1 = r.1 % waxJ Tp Φ + 1 := congr_arg Fin.val h
            have h2 := Nat.mod_lt r.1 hJ; omega)
          by_cases hcond2 : 1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1
          · rw [ite_eq_left (Or.inr (Or.inr hcond2)), one_smul, ite_eq_right hcc0,
              ite_eq_right hcc1, ite_eq_left hcond2, add_zero, zero_add]
          · have hnot : ¬ (c.1 = 0 ∨
                (1 ≤ c.1 ∧ c.1 < 1 + waxJ Tp Φ ∧ r.1 % waxJ Tp Φ = c.1 - 1) ∨
                (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1)) := by
              rintro (h | ⟨_, hlt, _⟩ | h2); exacts [hc0 h, hcJ hlt, hcond2 h2]
            rw [ite_eq_right hnot, zero_smul, ite_eq_right hcc0, ite_eq_right hcc1,
              ite_eq_right hcond2, add_zero, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
  refine ⟨fun h g r hrg ↦ ?_, fun h r ↦ ?_⟩
  · have hfin : (⟨r.1 % waxJ Tp Φ + 1, by have := Nat.mod_lt r.1 hJ; omega⟩ : Fin Tp) =
        ⟨g.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hr := h r; rw [hrow r, hfin] at hr; exact hr
  · rw [hrow r]; exact h ⟨r.1 % waxJ Tp Φ, Nat.mod_lt r.1 hJ⟩ r rfl

private lemma hasFullRankWAXDecomp_fromBotPanelBlock_iff_arbitrary_ref
    {l k R : Type*} [Fintype l] [DecidableEq l] [CommRing R] {Tp Φ : ℕ}
    (AtilB : Matrix (Fin Φ) (Fin Tp) R) (H : Matrix ((Fin Tp ⊕ Fin Φ) × l) k R)
    (m₀ : Fin Tp ⊕ Fin Φ) {W₀ : Matrix l l R} (hW₀ : IsUnit W₀) :
    HasFullRankWAXDecomp (fromBotPanelBlock AtilB ⊗ₖ (1 : Matrix l l R)) H ↔
      ∃ W : Fin Tp ⊕ Fin Φ → Matrix l l R,
        W m₀ = W₀ ∧ (∀ m, IsUnit (W m)) ∧
        blockRowMatrix (fun m ↦ (W m)⁻¹) *
          panelFaceSplit (reducedNullMatrix (fromBotPanelBlock AtilB)) H = 0 := by
  have hT : IsUnit (topPanelBlock (fromBotPanelBlock AtilB)) := by
    rw [topPanelBlock_fromBotPanelBlock]; exact isUnit_one
  refine ⟨fun h ↦ ?_, fun ⟨W, _, hW, h0⟩ ↦
    (hasFullRankWAXDecomp_kronecker_iff_faceSplit hT).mpr ⟨W, hW, h0⟩⟩
  obtain ⟨W, X, hWm₀, hW, hWAX⟩ := hasFullRankWAXDecomp_kronecker_arbitrary_panel h m₀ hW₀
  have hnull := (exists_isWAXDecomp_iff_waxNullMatrix_mul_eq_zero
    (isUnit_topBlock_kronecker_one hT) hW).mp ⟨X, hWAX⟩
  rw [waxNullMatrix_kronecker_one hT, ← blockRowMatrix_mul_panelFaceSplit_eq_zero_iff] at hnull
  exact ⟨W, hWm₀, hW, hnull⟩

/-- Local-to-global tree assembly for `combiningA1` with arbitrary invertible reference filter
`W₀` (where the reference panel broadcasts `W₀⁻¹ * panelBlock H (Sum.inl ⟨0, hTp⟩)`, Footnote 3).
-/
theorem decentralized_assembly_A1 {k R : Type*} [CommRing R] {Tp Φ L : ℕ} (hTp : 0 < Tp)
    (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) k R) {W₀ : Matrix (Fin L) (Fin L) R}
    (hW₀ : IsUnit W₀) :
    HasFullRankWAXDecomp (combiningA1 R Tp Φ L) H ↔
      ∃ W : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) R,
        W (Sum.inl ⟨0, hTp⟩) = W₀ ∧ (∀ m, IsUnit (W m)) ∧
        ∀ r : Fin Φ,
          W₀⁻¹ * panelBlock H (Sum.inl ⟨0, hTp⟩) +
            ∑ c : Fin Tp,
              (if 1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1
                then (W (Sum.inl c))⁻¹ * panelBlock H (Sum.inl c) else 0) =
          (W (Sum.inr r))⁻¹ * panelBlock H (Sum.inr r) := by
  rw [combiningA1_def, tildeA1_def,
    hasFullRankWAXDecomp_fromBotPanelBlock_iff_arbitrary_ref _ H (Sum.inl ⟨0, hTp⟩) hW₀]
  refine exists_congr fun W ↦ and_congr_right fun hWm₀ ↦ and_congr_right fun _ ↦ ?_
  rw [← tildeA1_def, decentralized_faceSplit_A1_iff hTp, hWm₀]

/-- Specialization of `decentralized_assembly_A1` to `W₀ = 1` (`W_0 = I_L`), where the reference
panel broadcasts `panelBlock H (Sum.inl ⟨0, hTp⟩)` directly. -/
theorem decentralized_assembly_A1_unit_ref {k R : Type*} [CommRing R] {Tp Φ L : ℕ} (hTp : 0 < Tp)
    (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) k R) :
    HasFullRankWAXDecomp (combiningA1 R Tp Φ L) H ↔
      ∃ W : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) R,
        W (Sum.inl ⟨0, hTp⟩) = 1 ∧ (∀ m, IsUnit (W m)) ∧
        ∀ r : Fin Φ,
          panelBlock H (Sum.inl ⟨0, hTp⟩) +
            ∑ c : Fin Tp,
              (if 1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1
                then (W (Sum.inl c))⁻¹ * panelBlock H (Sum.inl c) else 0) =
          (W (Sum.inr r))⁻¹ * panelBlock H (Sum.inr r) := by
  simpa using
    decentralized_assembly_A1 hTp H (isUnit_one : IsUnit (1 : Matrix (Fin L) (Fin L) R))

/-- Local-to-global tree assembly for `combiningA2` with arbitrary invertible reference filter
`W₀` broadcasting `W₀⁻¹ * panelBlock H (Sum.inl ⟨0, _⟩)` to the `N_1 = Tp - 1` processing panels.
-/
theorem decentralized_assembly_A2 {k R : Type*} [CommRing R] {Tp Φ L : ℕ} (hTp : 1 < Tp)
    (α : ℕ → R) (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) k R)
    {W₀ : Matrix (Fin L) (Fin L) R} (hW₀ : IsUnit W₀) :
    HasFullRankWAXDecomp (combiningA2 Tp Φ L α) H ↔
      ∃ W : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) R,
        W (Sum.inl ⟨0, by omega⟩) = W₀ ∧ (∀ m, IsUnit (W m)) ∧
        ∀ (g : Fin (Tp - 1)) (r : Fin Φ), r.1 % (Tp - 1) = g.1 →
          α (r.1 / (Tp - 1)) • (W₀⁻¹ * panelBlock H (Sum.inl ⟨0, by omega⟩)) +
            (W (Sum.inl ⟨g.1 + 1, by omega⟩))⁻¹ * panelBlock H (Sum.inl ⟨g.1 + 1, by omega⟩) =
          (W (Sum.inr r))⁻¹ * panelBlock H (Sum.inr r) := by
  rw [combiningA2_def, tildeA2_def,
    hasFullRankWAXDecomp_fromBotPanelBlock_iff_arbitrary_ref _ H (Sum.inl ⟨0, by omega⟩) hW₀]
  refine exists_congr fun W ↦ and_congr_right fun hWm₀ ↦ and_congr_right fun _ ↦ ?_
  rw [← tildeA2_def, decentralized_faceSplit_A2_iff hTp, hWm₀]

/-- Specialization of `decentralized_assembly_A2` to `W₀ = 1` (`W_0 = I_L`). -/
theorem decentralized_assembly_A2_unit_ref {k R : Type*} [CommRing R] {Tp Φ L : ℕ} (hTp : 1 < Tp)
    (α : ℕ → R) (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) k R) :
    HasFullRankWAXDecomp (combiningA2 Tp Φ L α) H ↔
      ∃ W : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) R,
        W (Sum.inl ⟨0, by omega⟩) = 1 ∧ (∀ m, IsUnit (W m)) ∧
        ∀ (g : Fin (Tp - 1)) (r : Fin Φ), r.1 % (Tp - 1) = g.1 →
          α (r.1 / (Tp - 1)) • panelBlock H (Sum.inl ⟨0, by omega⟩) +
            (W (Sum.inl ⟨g.1 + 1, by omega⟩))⁻¹ * panelBlock H (Sum.inl ⟨g.1 + 1, by omega⟩) =
          (W (Sum.inr r))⁻¹ * panelBlock H (Sum.inr r) := by
  simpa using
    decentralized_assembly_A2 hTp α H (isUnit_one : IsUnit (1 : Matrix (Fin L) (Fin L) R))

/-- Local-to-global tree assembly for `combiningA3` with arbitrary invertible reference filter
`W₀` broadcasting `W₀⁻¹ * panelBlock H (Sum.inl ⟨0, hTp⟩)` to the `N_1 = waxJ Tp Φ` processing
panels. -/
theorem decentralized_assembly_A3 {k R : Type*} [CommRing R] {Tp Φ L : ℕ} (hTp : 0 < Tp)
    (hJ : 0 < waxJ Tp Φ) (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) k R)
    {W₀ : Matrix (Fin L) (Fin L) R} (hW₀ : IsUnit W₀) :
    HasFullRankWAXDecomp (combiningA3 R Tp Φ L) H ↔
      ∃ W : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) R,
        W (Sum.inl ⟨0, hTp⟩) = W₀ ∧ (∀ m, IsUnit (W m)) ∧
        ∀ (g : Fin (waxJ Tp Φ)) (r : Fin Φ), r.1 % waxJ Tp Φ = g.1 →
          W₀⁻¹ * panelBlock H (Sum.inl ⟨0, hTp⟩) +
            (W (Sum.inl ⟨g.1 + 1, by
              have := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp; omega⟩))⁻¹ *
              panelBlock H (Sum.inl ⟨g.1 + 1, by
                have := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp; omega⟩) +
            ∑ c : Fin Tp,
              (if 1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1
                then (W (Sum.inl c))⁻¹ * panelBlock H (Sum.inl c) else 0) =
          (W (Sum.inr r))⁻¹ * panelBlock H (Sum.inr r) := by
  rw [combiningA3_def, tildeA3_def,
    hasFullRankWAXDecomp_fromBotPanelBlock_iff_arbitrary_ref _ H (Sum.inl ⟨0, hTp⟩) hW₀]
  refine exists_congr fun W ↦ and_congr_right fun hWm₀ ↦ and_congr_right fun _ ↦ ?_
  rw [← tildeA3_def, decentralized_faceSplit_A3_iff hTp hJ, hWm₀]

/-- Specialization of `decentralized_assembly_A3` to `W₀ = 1` (`W_0 = I_L`). -/
theorem decentralized_assembly_A3_unit_ref {k R : Type*} [CommRing R] {Tp Φ L : ℕ} (hTp : 0 < Tp)
    (hJ : 0 < waxJ Tp Φ) (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) k R) :
    HasFullRankWAXDecomp (combiningA3 R Tp Φ L) H ↔
      ∃ W : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) R,
        W (Sum.inl ⟨0, hTp⟩) = 1 ∧ (∀ m, IsUnit (W m)) ∧
        ∀ (g : Fin (waxJ Tp Φ)) (r : Fin Φ), r.1 % waxJ Tp Φ = g.1 →
          panelBlock H (Sum.inl ⟨0, hTp⟩) +
            (W (Sum.inl ⟨g.1 + 1, by
              have := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp; omega⟩))⁻¹ *
              panelBlock H (Sum.inl ⟨g.1 + 1, by
                have := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp; omega⟩) +
            ∑ c : Fin Tp,
              (if 1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1
                then (W (Sum.inl c))⁻¹ * panelBlock H (Sum.inl c) else 0) =
          (W (Sum.inr r))⁻¹ * panelBlock H (Sum.inr r) := by
  simpa using
    decentralized_assembly_A3 hTp hJ H (isUnit_one : IsUnit (1 : Matrix (Fin L) (Fin L) R))

/-- Number of processing panels `N_1 = Φ` in Table I for the first
sparse combining module. -/
def table1N1_prop3 (Φ : ℕ) : ℕ := Φ

/-- Definitional expansion of `table1N1_prop3`. -/
theorem table1N1_prop3_def (Φ : ℕ) : table1N1_prop3 Φ = Φ := by rfl

/-- Number of passive panels per processing panel `N_2 = Q_1` in Table I for the first sparse
combining module. -/
def table1N2_prop3 (Tp Φ : ℕ) : ℕ := waxQ1 Tp Φ

/-- Definitional expansion of `table1N2_prop3`. -/
theorem table1N2_prop3_def (Tp Φ : ℕ) : table1N2_prop3 Tp Φ = waxQ1 Tp Φ := by rfl

/-- Number of processing panels `N_1 = Tp - 1` in Table I for the second sparse module. -/
def table1N1_prop4 (Tp : ℕ) : ℕ := Tp - 1

/-- Definitional expansion of `table1N1_prop4`. -/
theorem table1N1_prop4_def (Tp : ℕ) : table1N1_prop4 Tp = Tp - 1 := by rfl

/-- Number of passive panels per processing panel `N_2 = Q_2` in Table I for the second sparse
combining module. -/
def table1N2_prop4 (Tp Φ : ℕ) : ℕ := waxQ2 Tp Φ

/-- Definitional expansion of `table1N2_prop4`. -/
theorem table1N2_prop4_def (Tp Φ : ℕ) : table1N2_prop4 Tp Φ = waxQ2 Tp Φ := by rfl

/-- Number of processing panels `N_1 = J` in Table I for the third sparse combining module. -/
def table1N1_prop5 (Tp Φ : ℕ) : ℕ := waxJ Tp Φ

/-- Definitional expansion of `table1N1_prop5`. -/
theorem table1N1_prop5_def (Tp Φ : ℕ) : table1N1_prop5 Tp Φ = waxJ Tp Φ := by rfl

/-- Passive panel count `N_2 = Q_2` printed in Table I row 3 (`main.tex` line 543) for the third
sparse combining module. -/
def table1N2_prop5_paper (Tp Φ : ℕ) : ℕ := waxQ2FromJ Tp Φ

/-- Definitional expansion of `table1N2_prop5_paper`. -/
theorem table1N2_prop5_paper_def (Tp Φ : ℕ) :
    table1N2_prop5_paper Tp Φ = waxQ2FromJ Tp Φ := by rfl

/-- True passive panel count `N_2 = (Q_1 + 1) * Q_2` per processing panel in the decoupled group
system `\eqref{eq:New_Ab3_form}` (`main.tex` line 814) for the third sparse combining module. -/
def table1N2_prop5_true (Tp Φ : ℕ) : ℕ := (waxQ1 Tp Φ + 1) * waxQ2FromJ Tp Φ

/-- Definitional expansion of `table1N2_prop5_true`. -/
theorem table1N2_prop5_true_def (Tp Φ : ℕ) :
    table1N2_prop5_true Tp Φ = (waxQ1 Tp Φ + 1) * waxQ2FromJ Tp Φ := by rfl

/-- Total `L × K` local-CSI matrix transfers `N_1 + N_1 * N_2 = N_1 * (1 + N_2)` (blue links in
Figure 3) for `N_1` processing panels and `N_2` passive panels per group. -/
def treeCsiTransfers (N₁ N₂ : ℕ) : ℕ := N₁ * (1 + N₂)

/-- Definitional expansion of `treeCsiTransfers`. -/
theorem treeCsiTransfers_def (N₁ N₂ : ℕ) : treeCsiTransfers N₁ N₂ = N₁ * (1 + N₂) := by rfl

/-- Total `L × L` computed-filter broadcasts `N_1 * N_2` (red links in Figure 3) from the `N_1`
processing panels to their `N_2` passive panels. -/
def treeFilterBroadcasts (N₁ N₂ : ℕ) : ℕ := N₁ * N₂

/-- Definitional expansion of `treeFilterBroadcasts`. -/
theorem treeFilterBroadcasts_def (N₁ N₂ : ℕ) : treeFilterBroadcasts N₁ N₂ = N₁ * N₂ := by rfl

/-- Panel conservation identity for Table I row 1: `1` reference panel, `waxJ Tp Φ` uncoupled top
panels, and `table1N1_prop3 Φ` groups of `1 + table1N2_prop3 Tp Φ` panels sum to `Tp + Φ = Mp`
(with `1 + N_1 * (1 + N_2) = Tp + Φ` in the exact regime `Φ ∣ Tp - 1`). -/
theorem table1_prop3_panel_conservation {Tp Φ : ℕ} (hTp : 0 < Tp) :
    1 + waxJ Tp Φ + table1N1_prop3 Φ * (1 + table1N2_prop3 Tp Φ) = Tp + Φ ∧
      (Φ ∣ Tp - 1 → 1 + table1N1_prop3 Φ * (1 + table1N2_prop3 Tp Φ) = Tp + Φ) := by
  rw [table1N1_prop3_def, table1N2_prop3_def]
  have h := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp
  refine ⟨by nlinarith, fun hdvd ↦ ?_⟩
  have hJ : waxJ Tp Φ = 0 := by rw [waxJ_eq_mod, Nat.mod_eq_zero_of_dvd hdvd]
  nlinarith

/-- Panel-accounting conservation law for Table I row 2: for `1 < Tp` and `0 < Φ`,
`Tp + Φ ≤ 1 + table1N1_prop4 Tp * (1 + table1N2_prop4 Tp Φ)`, with exact equality if and only if
`(Tp - 1) ∣ Φ` (no cropping in the last block). -/
theorem table1_prop4_panel_conservation {Tp Φ : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ) :
    Tp + Φ ≤ 1 + table1N1_prop4 Tp * (1 + table1N2_prop4 Tp Φ) ∧
      (1 + table1N1_prop4 Tp * (1 + table1N2_prop4 Tp Φ) = Tp + Φ ↔ Tp - 1 ∣ Φ) := by
  rw [table1N1_prop4_def, table1N2_prop4_def]
  have hTp1 : 1 + (Tp - 1) = Tp := by omega
  have hdec := waxQ2_sub_one_mul_add_waxPi hTp hPhi
  have hpi := waxPi_pos_and_le hTp hPhi
  have hq : 1 ≤ waxQ2 Tp Φ := waxQ2_pos hTp hPhi
  have hexp0 : (Tp - 1) * waxQ2 Tp Φ = (waxQ2 Tp Φ - 1) * (Tp - 1) + (Tp - 1) := by
    calc (Tp - 1) * waxQ2 Tp Φ = (waxQ2 Tp Φ - 1 + 1) * (Tp - 1) := by
          rw [Nat.sub_add_cancel hq, mul_comm]
      _ = (waxQ2 Tp Φ - 1) * (Tp - 1) + (Tp - 1) := by ring
  have hexp : (Tp - 1) * (1 + waxQ2 Tp Φ) = (Tp - 1) + (Tp - 1) * waxQ2 Tp Φ := by ring
  refine ⟨by linarith, ⟨fun heq ↦ ⟨waxQ2 Tp Φ, by linarith⟩, fun ⟨q, hq_eq⟩ ↦ ?_⟩⟩
  have hd : 0 < Tp - 1 := by omega
  have hdiv : waxQ2 Tp Φ = q := by
    rw [waxQ2_def]
    have h1 : Φ + (Tp - 1) - 1 = (Tp - 1) * q + (Tp - 1 - 1) := by omega
    rw [h1, Nat.mul_add_div hd, Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), add_zero]
  rw [hdiv, hq_eq]
  have hmul : (Tp - 1) * (1 + q) = (Tp - 1) + (Tp - 1) * q := by ring
  linarith

private lemma waxQ2FromJ_eq_of_mul {Tp Φ q : ℕ} (hJ : 0 < waxJ Tp Φ)
    (hq : Φ = waxJ Tp Φ * q) : waxQ2FromJ Tp Φ = q := by
  rw [waxQ2FromJ_def]
  have h1 : Φ + waxJ Tp Φ - 1 = waxJ Tp Φ * q + (waxJ Tp Φ - 1) := by omega
  rw [h1, Nat.mul_add_div hJ, Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), add_zero]

/-- Panel-accounting conservation law for the corrected Table I row 3 (`table1N2_prop5_true`): for
`0 < Tp`, `0 < waxJ Tp Φ`, and `0 < Φ`,
`Tp + Φ ≤ 1 + table1N1_prop5 Tp Φ * (1 + table1N2_prop5_true Tp Φ)`, with equality when
`waxJ Tp Φ ∣ Φ`. -/
theorem table1_prop5_true_panel_conservation {Tp Φ : ℕ} (hTp : 0 < Tp) (hJ : 0 < waxJ Tp Φ)
    (hPhi : 0 < Φ) :
    Tp + Φ ≤ 1 + table1N1_prop5 Tp Φ * (1 + table1N2_prop5_true Tp Φ) ∧
      (waxJ Tp Φ ∣ Φ → 1 + table1N1_prop5 Tp Φ * (1 + table1N2_prop5_true Tp Φ) = Tp + Φ) := by
  rw [table1N1_prop5_def, table1N2_prop5_true_def]
  have hsum := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp
  have hge : Φ ≤ waxJ Tp Φ * waxQ2FromJ Tp Φ := by
    rw [waxQ2FromJ_def, mul_comm]; have := Nat.lt_div_mul_add (a := Φ + waxJ Tp Φ - 1) hJ; omega
  refine ⟨by nlinarith, fun ⟨q, hq⟩ ↦ ?_⟩
  rw [waxQ2FromJ_eq_of_mul hJ hq]
  calc 1 + waxJ Tp Φ * (1 + (waxQ1 Tp Φ + 1) * q)
      = 1 + waxJ Tp Φ + waxQ1 Tp Φ * (waxJ Tp Φ * q) + waxJ Tp Φ * q := by ring
    _ = 1 + waxJ Tp Φ + waxQ1 Tp Φ * Φ + Φ :=
          congr_arg (fun x ↦ 1 + waxJ Tp Φ + waxQ1 Tp Φ * x + x) hq.symm
    _ = Tp + Φ := by linarith

/-- Counterexample and exact deficit formula for Table I row 3 (`main.tex` line 543):
1. Whenever `0 < Tp`, `0 < waxJ Tp Φ`, `waxJ Tp Φ ∣ Φ`, `0 < waxQ1 Tp Φ`, and `0 < Φ`, Table I's
   `table1N2_prop5_paper Tp Φ = Q_2` accounts for only
   `1 + J * (1 + Q_2) = (Tp + Φ) - Q_1 * Φ < Tp + Φ` panels, omitting `Q_1 * Φ > 0` panels.
2. Concretely, for `Mp = 11, Tp = 7, Φ = 4` (`Q_1 = 1, J = 2, Q_2 = 2`), in each decoupled group
   `g : Fin 2` of `reducedNullMatrix (tildeA3 ℂ 7 4)`, exactly `4 = table1N2_prop5_true 7 4`
   passive panels (distinct from the reference panel `Sum.inl 0` and processing panel
   `Sum.inl ⟨g.1 + 1, _⟩`) have nonzero coupling, strictly exceeding
   `table1N2_prop5_paper 7 4 = 2`. -/
theorem erratum_table1_row3_passive_count :
    (∀ {Tp Φ : ℕ}, 0 < Tp → 0 < waxJ Tp Φ → waxJ Tp Φ ∣ Φ → 0 < waxQ1 Tp Φ → 0 < Φ →
      1 + table1N1_prop5 Tp Φ * (1 + table1N2_prop5_true Tp Φ) = Tp + Φ ∧
        1 + table1N1_prop5 Tp Φ * (1 + table1N2_prop5_paper Tp Φ) + waxQ1 Tp Φ * Φ = Tp + Φ ∧
        1 + table1N1_prop5 Tp Φ * (1 + table1N2_prop5_paper Tp Φ) < Tp + Φ) ∧
      table1N1_prop5 7 4 = 2 ∧
      table1N2_prop5_paper 7 4 = 2 ∧
      table1N2_prop5_true 7 4 = 4 ∧
      ∀ g : Fin 2, ∃ S : Finset (Fin 7 ⊕ Fin 4), S.card = 4 ∧
        ∀ m : Fin 7 ⊕ Fin 4, m ∈ S ↔
          m ≠ Sum.inl 0 ∧ m ≠ Sum.inl (⟨g.1 + 1, by omega⟩ : Fin 7) ∧
            ∃ r : Fin 4, r.1 % 2 = g.1 ∧ reducedNullMatrix (tildeA3 ℂ 7 4) m r ≠ 0 := by
  refine ⟨fun {Tp Φ} hTp hJ hdvd hQ1 hPhi ↦ ?_, ?_, ?_, ?_, fun g ↦ ?_⟩
  · have hfull := (table1_prop5_true_panel_conservation hTp hJ hPhi).2 hdvd
    rw [table1N1_prop5_def, table1N2_prop5_true_def] at hfull
    rw [table1N1_prop5_def, table1N2_prop5_paper_def, table1N2_prop5_true_def]
    rcases hdvd with ⟨q, hq⟩
    have hQ2 := waxQ2FromJ_eq_of_mul hJ hq
    have hJmul : waxJ Tp Φ * waxQ2FromJ Tp Φ = Φ := by rw [hQ2]; exact hq.symm
    have hsum := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp
    have hpos : 0 < waxQ1 Tp Φ * Φ := Nat.mul_pos hQ1 hPhi
    have hpaper : 1 + waxJ Tp Φ * (1 + waxQ2FromJ Tp Φ) + waxQ1 Tp Φ * Φ = Tp + Φ := by
      have hexp : waxJ Tp Φ * (1 + waxQ2FromJ Tp Φ) =
          waxJ Tp Φ + waxJ Tp Φ * waxQ2FromJ Tp Φ := by ring
      linarith
    exact ⟨hfull, hpaper, by linarith⟩
  · rw [table1N1_prop5_def, waxJ_eq_mod]
  · rw [table1N2_prop5_paper_def, waxQ2FromJ_def, waxJ_eq_mod]
  · rw [table1N2_prop5_true_def, waxQ1_def, waxQ2FromJ_def, waxJ_eq_mod]
  · have hval : ∀ (m : Fin 7 ⊕ Fin 4) (r : Fin 4),
        reducedNullMatrix (tildeA3 ℂ 7 4) m r ≠ 0 ↔
          Sum.elim (fun m₁ ↦ decide (tildeAB3 ℕ 7 4 r m₁ = 1))
            (fun m₂ ↦ decide (m₂ = r)) m = true := fun m r ↦ by
      cases m with
      | inl m₁ =>
        rw [Sum.elim_inl, tildeA3_def, reducedNullMatrix_fromBotPanelBlock_inl, tildeAB3_apply,
          tildeAB3_apply]; split_ifs <;> simp
      | inr m₂ =>
        rw [Sum.elim_inr, reducedNullMatrix_apply_inr, Matrix.one_apply]
        by_cases hmr : m₂ = r <;> simp [hmr]
    let S : Finset (Fin 7 ⊕ Fin 4) := Finset.univ.filter fun m ↦
      m ≠ Sum.inl 0 ∧ m ≠ Sum.inl (⟨g.1 + 1, by omega⟩ : Fin 7) ∧
        ∃ r : Fin 4, r.1 % 2 = g.1 ∧
          Sum.elim (fun m₁ ↦ decide (tildeAB3 ℕ 7 4 r m₁ = 1))
            (fun m₂ ↦ decide (m₂ = r)) m = true
    have hcard : ∀ g' : Fin 2,
        (Finset.univ.filter fun m : Fin 7 ⊕ Fin 4 ↦
          m ≠ Sum.inl 0 ∧ m ≠ Sum.inl (⟨g'.1 + 1, by omega⟩ : Fin 7) ∧
            ∃ r : Fin 4, r.1 % 2 = g'.1 ∧
              Sum.elim (fun m₁ ↦ decide (tildeAB3 ℕ 7 4 r m₁ = 1))
                (fun m₂ ↦ decide (m₂ = r)) m = true).card = 4 := fun g' ↦ by
      simp only [tildeAB3_apply, waxJ_eq_mod]; fin_cases g' <;> decide
    refine ⟨S, hcard g, fun m ↦ ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hval]

end DecentralizedComputation

/-! ### 2. Achievable K/L ratios, minimum CPU panel count, and numerical examples (Section VI) -/

section ExamplesAndDiscussion

/-- When `0 < Φ` and `Φ ∣ Tp - 1`, the first sparse combining trade-off bound
`K / (1 + Q_1) ≤ L` coincides with `achievableTradeoff (Tp + Φ) Tp K L`. -/
theorem prop3_bound_iff_achievableTradeoff_of_dvd {Tp Φ K L : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (hdvd : Φ ∣ Tp - 1) :
    (K : ℝ) / (1 + (waxQ1 Tp Φ : ℝ)) ≤ L ↔ achievableTradeoff (Tp + Φ) Tp K L := by
  rw [achievableTradeoff_def, waxQ1_def]
  have hq : ((Tp - 1) / Φ) * Φ = Tp - 1 := Nat.div_mul_cancel hdvd
  have hPhir : (Φ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPhi.ne'
  have hdiv : (((Tp - 1) / Φ : ℕ) : ℝ) = ((Tp : ℝ) - 1) / Φ := by
    rw [eq_div_iff hPhir]
    have h1 : (((Tp - 1) / Φ : ℕ) : ℝ) * Φ = ((Tp - 1 : ℕ) : ℝ) := by exact_mod_cast hq
    rw [h1, Nat.cast_sub hTp, Nat.cast_one]
  have hden : 1 + (((Tp - 1) / Φ : ℕ) : ℝ) = (((Tp + Φ : ℕ) : ℝ) - 1) / Φ := by
    rw [hdiv, one_add_div hPhir]; push_cast; ring
  have hsub : ((Tp + Φ : ℕ) : ℝ) - Tp = Φ := by push_cast; ring
  rw [hden, hsub, div_div_eq_mul_div]

/-- When `1 < Tp` and `Tp - 1 ∣ Φ`, the second sparse combining trade-off bound
`K / (1 + 1 / Q_2) ≤ L` coincides with `achievableTradeoff (Tp + Φ) Tp K L`. -/
theorem prop4_bound_iff_achievableTradeoff_of_dvd {Tp Φ K L : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ)
    (hdvd : Tp - 1 ∣ Φ) :
    (K : ℝ) / (1 + 1 / (waxQ2 Tp Φ : ℝ)) ≤ L ↔ achievableTradeoff (Tp + Φ) Tp K L := by
  rw [achievableTradeoff_def]; rcases hdvd with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_contra h0; have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq; omega
  have hQ2 : waxQ2 Tp Φ = q := by
    rw [waxQ2_def]; have hd : 0 < Tp - 1 := by omega
    have h1 : Φ + (Tp - 1) - 1 = (Tp - 1) * q + (Tp - 1 - 1) := by omega
    rw [h1, Nat.mul_add_div hd, Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), add_zero]
  rw [hQ2]
  have hPhir : (Φ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPhi.ne'
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have h1 : 1 / (q : ℝ) = ((Tp : ℝ) - 1) / Φ := by
    rw [div_eq_div_iff hqr hPhir, one_mul, hq]; push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ Tp), Nat.cast_one]
  have hden : 1 + 1 / (q : ℝ) = (((Tp + Φ : ℕ) : ℝ) - 1) / Φ := by
    rw [h1, one_add_div hPhir]; push_cast; ring
  have hsub : ((Tp + Φ : ℕ) : ℝ) - Tp = Φ := by push_cast; ring
  rw [hden, hsub, div_div_eq_mul_div]

/-- When `0 < Tp`, `0 < waxJ Tp Φ`, and `waxJ Tp Φ ∣ Φ`, the third sparse module trade-off bound
`K / (1 + Q_1 + 1 / Q_2) ≤ L` coincides with `achievableTradeoff (Tp + Φ) Tp K L`. -/
theorem prop5_bound_iff_achievableTradeoff_of_dvd {Tp Φ K L : ℕ} (hTp : 0 < Tp)
    (hJ : 0 < waxJ Tp Φ) (hPhi : 0 < Φ) (hdvd : waxJ Tp Φ ∣ Φ) :
    (K : ℝ) / (1 + (waxQ1 Tp Φ : ℝ) + 1 / (waxQ2FromJ Tp Φ : ℝ)) ≤ L ↔
      achievableTradeoff (Tp + Φ) Tp K L := by
  rw [achievableTradeoff_def]; rcases hdvd with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_contra h0; have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq; omega
  rw [waxQ2FromJ_eq_of_mul hJ hq]
  have hPhir : (Φ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPhi.ne'
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hsum := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp
  have h1 : (waxQ1 Tp Φ : ℝ) + 1 / (q : ℝ) = ((Tp : ℝ) - 1) / Φ := by
    rw [add_div' _ _ _ hqr, div_eq_div_iff hqr hPhir]
    have hnat : (waxQ1 Tp Φ * q + 1) * Φ = (Tp - 1) * q := by
      calc (waxQ1 Tp Φ * q + 1) * Φ
          = (waxQ1 Tp Φ * q + 1) * (waxJ Tp Φ * q) := congr_arg ((waxQ1 Tp Φ * q + 1) * ·) hq
        _ = (waxQ1 Tp Φ * (waxJ Tp Φ * q) + waxJ Tp Φ) * q := by ring
        _ = (waxQ1 Tp Φ * Φ + waxJ Tp Φ) * q :=
              congr_arg (fun x ↦ (waxQ1 Tp Φ * x + waxJ Tp Φ) * q) hq.symm
        _ = (Tp - 1) * q := by congr 1; omega
    have hcast : (((waxQ1 Tp Φ * q + 1) * Φ : ℕ) : ℝ) = (((Tp - 1) * q : ℕ) : ℝ) :=
      congr_arg Nat.cast hnat
    push_cast at hcast; rw [Nat.cast_sub hTp, Nat.cast_one] at hcast; linarith
  have hden : 1 + (waxQ1 Tp Φ : ℝ) + 1 / (q : ℝ) = (((Tp + Φ : ℕ) : ℝ) - 1) / Φ := by
    rw [add_assoc, h1, one_add_div hPhir]; push_cast; ring
  have hsub : ((Tp + Φ : ℕ) : ℝ) - Tp = Φ := by push_cast; ring
  rw [hden, hsub, div_div_eq_mul_div]

/-- In the regime `Tp < Mp / 2 + 1` (`Q_2 ≥ 2`), the achievable `K / L` ratio `1 + 1 / Q_2` of the
second sparse combining module lies strictly in `(1, 2)`. -/
theorem prop4_kl_ratio_mem_Ioo {Q₂ : ℕ} (hQ₂ : 2 ≤ Q₂) :
    1 < (1 : ℝ) + 1 / (Q₂ : ℝ) ∧ (1 : ℝ) + 1 / (Q₂ : ℝ) < 2 := by
  have hpos : (0 : ℝ) < Q₂ := by positivity
  have hge : (2 : ℝ) ≤ Q₂ := by exact_mod_cast hQ₂
  have hdiv_pos : (0 : ℝ) < 1 / (Q₂ : ℝ) := by positivity
  have hdiv : 1 / (Q₂ : ℝ) < 1 := by rw [div_lt_iff₀ hpos]; linarith
  exact ⟨by linarith, by linarith⟩

/-- For `Q_2 ≥ 1`, the achievable `K / L` ratio `1 + Q_1 + 1 / Q_2` of the third sparse combining
module lies in the shifted interval `(Q_1 + 1, Q_1 + 2]`. -/
theorem prop5_kl_ratio_mem_Ioc {Q₁ Q₂ : ℕ} (hQ₂ : 1 ≤ Q₂) :
    (Q₁ : ℝ) + 1 < 1 + (Q₁ : ℝ) + 1 / (Q₂ : ℝ) ∧
      1 + (Q₁ : ℝ) + 1 / (Q₂ : ℝ) ≤ (Q₁ : ℝ) + 2 := by
  have hpos : (0 : ℝ) < Q₂ := by positivity
  have hge : (1 : ℝ) ≤ Q₂ := by exact_mod_cast hQ₂
  have hdiv_pos : (0 : ℝ) < 1 / (Q₂ : ℝ) := by positivity
  have hdiv_le : 1 / (Q₂ : ℝ) ≤ 1 := by rw [div_le_iff₀ hpos]; linarith
  exact ⟨by linarith, by linarith⟩

/-- Minimum integer CPU panel count `T_{P,min} = ⌈Mp - (Mp * L - L) / K⌉` achieving
`achievableTradeoff Mp Tp K L` (`\eqref{eq:min_Tp}` with `M = Mp * L`). -/
noncomputable def minTp (Mp K L : ℕ) : ℕ := ⌈(Mp : ℝ) - ((Mp : ℝ) * L - L) / K⌉₊

/-- Definitional expansion of `minTp`. -/
theorem minTp_def (Mp K L : ℕ) :
    minTp Mp K L = ⌈(Mp : ℝ) - ((Mp : ℝ) * L - L) / K⌉₊ := by rfl

/-- When `M = Mp * L`, `minTp Mp K L` matches `⌈Mp - (M - L) / K⌉` in `\eqref{eq:min_Tp}`. -/
theorem minTp_eq_of_mul {Mp M K L : ℕ} (hM : M = Mp * L) :
    minTp Mp K L = ⌈(Mp : ℝ) - ((M : ℝ) - L) / K⌉₊ := by rw [minTp_def, hM]; push_cast; rfl

/-- When `1 ≤ Mp`, `L ≤ K`, and `0 < K`, the argument `(Mp : ℝ) - ((Mp : ℝ) * L - L) / K` of
`minTp Mp K L` is at least `1`, so `1 ≤ minTp Mp K L` (with no clamping at `0`). -/
theorem minTp_pos {Mp K L : ℕ} (hMp : 1 ≤ Mp) (hLK : L ≤ K) (hK : 0 < K) :
    1 ≤ (Mp : ℝ) - ((Mp : ℝ) * L - L) / K ∧ 1 ≤ minTp Mp K L := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hMpr : (0 : ℝ) ≤ (Mp : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Mp := by exact_mod_cast hMp
    linarith
  have hLKr : (L : ℝ) ≤ K := by exact_mod_cast hLK
  have hdiv : ((Mp : ℝ) * L - L) / K ≤ (Mp : ℝ) - 1 := by
    rw [div_le_iff₀ hKr]
    have hML : (Mp : ℝ) * L - L = ((Mp : ℝ) - 1) * L := by ring
    rw [hML]; exact mul_le_mul_of_nonneg_left hLKr hMpr
  have h1 : 1 ≤ (Mp : ℝ) - ((Mp : ℝ) * L - L) / K := by linarith
  refine ⟨h1, ?_⟩
  rw [minTp_def]
  exact_mod_cast h1.trans (Nat.le_ceil _)

/-- When `1 < Mp` and `0 < K`, an integer panel count `Tp` satisfies `minTp Mp K L ≤ Tp` if and
only if `achievableTradeoff Mp Tp K L` holds. -/
theorem minTp_le_iff_achievableTradeoff {Mp K L Tp : ℕ} (hMp : 1 < Mp) (hK : 0 < K) :
    minTp Mp K L ≤ Tp ↔ achievableTradeoff Mp Tp K L := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hMpr : (0 : ℝ) < (Mp : ℝ) - 1 := by
    have : (1 : ℝ) < Mp := by exact_mod_cast hMp
    linarith
  have hML : (Mp : ℝ) * L - L = ((Mp : ℝ) - 1) * L := by ring
  rw [minTp_def, Nat.ceil_le, achievableTradeoff_def, div_le_iff₀ hMpr, hML]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (Mp : ℝ) - Tp ≤ ((Mp : ℝ) - 1) * L / K := by linarith
    have h2 := (le_div_iff₀ hKr).mp h1; linarith
  · have h1 : (Mp : ℝ) - Tp ≤ ((Mp : ℝ) - 1) * L / K := by rw [le_div_iff₀ hKr]; linarith
    linarith

/-- Any `Tp < Mp` with `minTp Mp K L ≤ Tp` (for `1 < Mp`, `0 < K`) strictly satisfies the
fundamental trade-off `waxTradeoffPanel Mp Tp K L`. -/
theorem waxTradeoffPanel_of_minTp_le {Mp K L Tp : ℕ} (hMp : 1 < Mp) (hTp : Tp < Mp)
    (hK : 0 < K) (hle : minTp Mp K L ≤ Tp) :
    waxTradeoffPanel Mp Tp K L :=
  achievableTradeoff_implies_waxTradeoffPanel hMp hTp hK
    ((minTp_le_iff_achievableTradeoff hMp hK).mp hle)

/-- Explicit `3 × 6` bottom panel block of `A_1` in `\eqref{ex}` (`Tp = 6, Mp = 9, Φ = 3`). -/
def ex1AtilB1 : Matrix (Fin 3) (Fin 6) ℂ :=
  Matrix.of ![![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1]]

/-- Explicit `3 × 6` bottom panel block of `A_2` in `\eqref{ex}` (`Tp = 6, Mp = 9, Φ = 3`). -/
def ex1AtilB2 : Matrix (Fin 3) (Fin 6) ℂ :=
  Matrix.of ![![1, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![1, 1, 0, 0, 0, 1]]

/-- Explicit `3 × 6` bottom panel block of `A_3` in `\eqref{ex}` (`Tp = 6, Mp = 9, Φ = 3`). -/
def ex1AtilB3 : Matrix (Fin 3) (Fin 6) ℂ :=
  Matrix.of ![![1, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![1, 1, 1, 0, 0, 1]]

/-- Explicit `9 × 6` reduced combining matrix `\widetilde{A}_1` in `\eqref{ex}`. -/
def ex1Atil1 : Matrix (Fin 6 ⊕ Fin 3) (Fin 6) ℂ := fromBotPanelBlock ex1AtilB1

/-- Explicit `9 × 6` reduced combining matrix `\widetilde{A}_2` in `\eqref{ex}`. -/
def ex1Atil2 : Matrix (Fin 6 ⊕ Fin 3) (Fin 6) ℂ := fromBotPanelBlock ex1AtilB2

/-- Explicit `9 × 6` reduced combining matrix `\widetilde{A}_3` in `\eqref{ex}`. -/
def ex1Atil3 : Matrix (Fin 6 ⊕ Fin 3) (Fin 6) ℂ := fromBotPanelBlock ex1AtilB3

/-- Verification that `ex1Atil1`, `ex1Atil2`, and `ex1Atil3` in `\eqref{ex}` match `tildeA1`,
`tildeA3`, and the block-swapping column/top-panel permutation `alg1ColSwap 6 3` of `tildeA4`
(Footnote 5), and that `alg1Tail 5 3` has `7` ones. -/
theorem example1_matrices_eq :
    ex1Atil1 = tildeA1 ℂ 6 3 ∧
      ex1Atil2 = tildeA3 ℂ 6 3 ∧
      ex1Atil3 = (tildeA4 6 3 (fun _ ↦ (1 : ℂ))).submatrix
        (Equiv.sumCongr (alg1ColSwap 6 3) (Equiv.refl (Fin 3))) (alg1ColSwap 6 3) ∧
      (∑ r : Fin 3, ∑ c : Fin 5, alg1Tail 5 3 r c) = 7 := by
  have hB1 : ex1AtilB1 = tildeAB1 ℂ 6 3 := by
    ext r c; rw [ex1AtilB1, Matrix.of_apply, tildeAB1_apply, waxJ_eq_mod]
    fin_cases r <;> fin_cases c <;> simp
  have hB2 : ex1AtilB2 = tildeAB3 ℂ 6 3 := by
    ext r c; rw [ex1AtilB2, Matrix.of_apply, tildeAB3_apply, waxJ_eq_mod]
    fin_cases r <;> fin_cases c <;> simp
  have hB3 : ex1AtilB3 = (tildeAB4 6 3 (fun _ ↦ (1 : ℂ))).submatrix id (alg1ColSwap 6 3) := by
    ext r c
    rw [ex1AtilB3, Matrix.of_apply, Matrix.submatrix_apply, id_eq, tildeAB4_apply,
      alg1ColSwap_val, waxJ_eq_mod, waxQ1_def]
    fin_cases r <;> fin_cases c <;> simp [alg1TailEntry_def]
  refine ⟨by rw [ex1Atil1, tildeA1_def, hB1], by rw [ex1Atil2, tildeA3_def, hB2], ?_,
    by rw [onesCount_alg1Tail_eq]; decide⟩
  ext m c; cases m with
  | inl m₁ =>
    simp only [ex1Atil3, fromBotPanelBlock_apply_inl, Matrix.submatrix_apply,
      Equiv.sumCongr_apply, Sum.map_inl, tildeA4_apply_inl, Matrix.one_apply,
      (alg1ColSwap 6 3).injective.eq_iff]
  | inr m₂ =>
    simpa [ex1Atil3, Matrix.submatrix_apply] using congr_fun (congr_fun hB3 m₂) c

/-- Complete parameter and threshold verification for Example 1 (`Tp = 6, Mp = 9, Φ = 3, K = 40`,
`main.tex` lines 591–597): `L_1 ≥ 20`, `L_2 ≥ 16`, and `L_3 ≥ 15` (matching `achievableTradeoff`).
-/
theorem example1_tradeoff_bounds (L : ℕ) :
    9 / 2 + 1 ≤ 6 ∧
      waxPhi 9 6 = 3 ∧
      waxQ1 6 3 = 1 ∧
      waxJ 6 3 = 2 ∧
      waxQ2FromJ 6 3 = 2 ∧
      waxQtot 6 3 = (5 : ℝ) / 3 ∧
      ((40 : ℝ) / (1 + (waxQ1 6 3 : ℝ)) ≤ L ↔ 20 ≤ L) ∧
      ((40 : ℝ) / (1 + (waxQ1 6 3 : ℝ) + 1 / (waxQ2FromJ 6 3 : ℝ)) ≤ L ↔ 16 ≤ L) ∧
      ((40 : ℝ) / (1 + waxQtot 6 3) ≤ L ↔ 15 ≤ L) ∧
      (achievableTradeoff 9 6 40 L ↔ 15 ≤ L) := by
  have hphi : waxPhi 9 6 = 3 := by rw [waxPhi_def]
  have hq1 : waxQ1 6 3 = 1 := by rw [waxQ1_def]
  have hj : waxJ 6 3 = 2 := by rw [waxJ_eq_mod]
  have hq2 : waxQ2FromJ 6 3 = 2 := by rw [waxQ2FromJ_def, hj]
  have hqtot : waxQtot 6 3 = (5 : ℝ) / 3 := by
    rw [waxQtot_eq_div (by decide) (by decide)]; norm_num
  have hL1 : (40 : ℝ) / (1 + (waxQ1 6 3 : ℝ)) ≤ L ↔ 20 ≤ L := by rw [hq1]; norm_num
  have hL2 : (40 : ℝ) / (1 + (waxQ1 6 3 : ℝ) + 1 / (waxQ2FromJ 6 3 : ℝ)) ≤ L ↔ 16 ≤ L := by
    rw [hq1, hq2]; norm_num
  have hL3 : (40 : ℝ) / (1 + waxQtot 6 3) ≤ L ↔ 15 ≤ L := by rw [hqtot]; norm_num
  have hach : achievableTradeoff 9 6 40 L ↔ 15 ≤ L := by rw [achievableTradeoff_def]; norm_num
  exact ⟨by decide, hphi, hq1, hj, hq2, hqtot, hL1, hL2, hL3, hach⟩

/-- Verification of Example 2, first bullet (`M = 64, K = 10, L = 2, Mp = 32`, `main.tex` line
608): `minTp 32 10 2 = 26` (`T = 52`), `waxQ1 26 6 = 4` achieves `L = 2` at `Tp = 26`, and
`Tp = 25` fails both `achievableTradeoff 32 25 10 2` and `waxTradeoffPanel 32 25 10 2`. -/
theorem example2_bullet1 :
    64 / 2 = 32 ∧
      minTp 32 10 2 = 26 ∧
      waxPhi 32 26 = 6 ∧
      waxQ1 26 6 = 4 ∧
      (10 : ℝ) / (1 + (waxQ1 26 6 : ℝ)) = 2 ∧
      waxJ 26 6 = 1 ∧
      waxQ2FromJ 26 6 = 6 ∧
      (10 : ℝ) / (1 + (waxQ1 26 6 : ℝ) + 1 / (waxQ2FromJ 26 6 : ℝ)) = 60 / 31 ∧
      (60 : ℝ) / 31 ≤ 2 ∧
      achievableTradeoff 32 26 10 2 ∧
      ¬ achievableTradeoff 32 25 10 2 ∧
      ¬ waxTradeoffPanel 32 25 10 2 ∧
      26 * 2 = 52 := by
  have hmin : minTp 32 10 2 = 26 := by
    rw [minTp_def]
    have hval : ((32 : ℕ) : ℝ) - (((32 : ℕ) : ℝ) * (2 : ℕ) - (2 : ℕ)) / (10 : ℕ) = 129 / 5 := by
      norm_num
    rw [hval]; exact (Nat.ceil_eq_iff (by decide : 26 ≠ 0)).mpr ⟨by norm_num, by norm_num⟩
  have hphi : waxPhi 32 26 = 6 := by rw [waxPhi_def]
  have hq1 : waxQ1 26 6 = 4 := by rw [waxQ1_def]
  have hj : waxJ 26 6 = 1 := by rw [waxJ_eq_mod]
  have hq2 : waxQ2FromJ 26 6 = 6 := by rw [waxQ2FromJ_def, hj]
  refine ⟨by decide, hmin, hphi, hq1, by rw [hq1]; norm_num, hj, hq2,
    by rw [hq1, hq2]; norm_num, by norm_num, by rw [achievableTradeoff_def]; norm_num,
    by rw [achievableTradeoff_def]; norm_num, by rw [waxTradeoffPanel_def]; norm_num, by decide⟩

/-- Corrected mathematical analysis of Example 2, second bullet (`M = 64, K = 10, L = 4, Mp = 16`,
`main.tex` line 609):
* `minTp 16 10 4 = 10` (`T = 40`), `¬ achievableTradeoff 16 9 10 4`, and
  `¬ waxTradeoffPanel 16 9 10 4`.
* At `Tp = 10` (`Φ = 6`), `waxQ1 10 6 = 1` gives `10 / (1 + Q_1) = 5 > 4` (first module fails),
  while `Tp = minTp 16 10 4 + 1 = 11` (`Φ = 5`) gives `waxQ1 11 5 = 2` and `10 / 3 ≤ 4`
  (`T = 44`).
* At `Tp = 10` (`Φ = 6`), the third module has `waxQ1 10 6 = 1`, `waxJ 10 6 = 3`, and
  `waxQ2FromJ 10 6 = 2`, achieving `10 / (1 + 1 + 1 / 2) = 4 ≤ 4` at `T = 40`. -/
theorem example2_bullet2_corrected :
    64 / 4 = 16 ∧
      minTp 16 10 4 = 10 ∧
      ¬ achievableTradeoff 16 9 10 4 ∧
      ¬ waxTradeoffPanel 16 9 10 4 ∧
      waxPhi 16 10 = 6 ∧
      waxQ1 10 6 = 1 ∧
      ¬ ((10 : ℝ) / (1 + (waxQ1 10 6 : ℝ)) ≤ 4) ∧
      minTp 16 10 4 + 1 = 11 ∧
      waxPhi 16 11 = 5 ∧
      waxQ1 11 5 = 2 ∧
      (10 : ℝ) / (1 + (waxQ1 11 5 : ℝ)) = 10 / 3 ∧
      (10 : ℝ) / 3 ≤ 4 ∧
      11 * 4 = 44 ∧
      waxJ 10 6 = 3 ∧
      waxQ2FromJ 10 6 = 2 ∧
      (10 : ℝ) / (1 + (waxQ1 10 6 : ℝ) + 1 / (waxQ2FromJ 10 6 : ℝ)) = 4 ∧
      10 * 4 = 40 := by
  have hmin : minTp 16 10 4 = 10 := by
    rw [minTp_def]
    have hval : ((16 : ℕ) : ℝ) - (((16 : ℕ) : ℝ) * (4 : ℕ) - (4 : ℕ)) / (10 : ℕ) = (10 : ℕ) := by
      norm_num
    rw [hval, Nat.ceil_natCast]
  have hphi10 : waxPhi 16 10 = 6 := by rw [waxPhi_def]
  have hq1_10 : waxQ1 10 6 = 1 := by rw [waxQ1_def]
  have hphi11 : waxPhi 16 11 = 5 := by rw [waxPhi_def]
  have hq1_11 : waxQ1 11 5 = 2 := by rw [waxQ1_def]
  have hj10 : waxJ 10 6 = 3 := by rw [waxJ_eq_mod]
  have hq2_10 : waxQ2FromJ 10 6 = 2 := by rw [waxQ2FromJ_def, hj10]
  refine ⟨by decide, hmin, by rw [achievableTradeoff_def]; norm_num,
    by rw [waxTradeoffPanel_def]; norm_num, hphi10, hq1_10, by rw [hq1_10]; norm_num, by omega,
    hphi11, hq1_11, by rw [hq1_11]; norm_num, by norm_num, by decide, hj10, hq2_10,
    by rw [hq1_10, hq2_10]; norm_num, by decide⟩

/-- Counterexample refuting the arithmetic values printed in Example 2, second bullet (`main.tex`
line 609) for `M = 64, K = 10, L = 4` (`Mp = 16, minTp 16 10 4 = 10`):
* `minTp 16 10 4 + 1 = 11 ≠ 25` (and `(minTp 16 10 4 + 1) * 4 = 44 ≠ 100`),
* at `Tp = 10` (`Φ = 6`), `waxQ1 10 6 = 1 ≠ 2` (and `10 / (1 + 2 + 1 / 2) = 20 / 7 ≠ 4`), and
* at `Tp = 10`, `minTp 16 10 4 * 4 = 40 ≠ 96`. -/
theorem erratum_example2_bullet2 :
    minTp 16 10 4 = 10 ∧
      minTp 16 10 4 + 1 = 11 ∧
      minTp 16 10 4 + 1 ≠ 25 ∧
      (minTp 16 10 4 + 1) * 4 = 44 ∧
      (minTp 16 10 4 + 1) * 4 ≠ 100 ∧
      waxQ1 10 (waxPhi 16 10) = 1 ∧
      waxQ1 10 (waxPhi 16 10) ≠ 2 ∧
      (10 : ℝ) / (1 + 2 + 1 / 2) ≠ 4 ∧
      minTp 16 10 4 * 4 = 40 ∧
      minTp 16 10 4 * 4 ≠ 96 := by
  rcases example2_bullet2_corrected with ⟨_, hmin, _, _, hphi, hq1, _⟩
  rw [hmin, hphi, hq1]
  refine ⟨rfl, rfl, by decide, rfl, by decide, rfl, by decide, by norm_num, rfl, by decide⟩

end ExamplesAndDiscussion

end Papers.arxiv_2309_04297
