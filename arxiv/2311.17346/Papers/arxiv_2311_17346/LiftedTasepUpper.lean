module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xusheng Zhang, Werner Krauth, "Diameters of
   symmetric and lifted simple exclusion models", arXiv:2311.17346 (v1),
   https://arxiv.org/abs/2311.17346, DOI: https://doi.org/10.1007/s10955-024-03312-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17346.LiftedTasepAncestor

/-!
# Lifted TASEP Diameter Upper Bound and Table 2 Verification

Formalization under standard Lean axioms of Theorem 2 (`\label{thm:LT}`,
`\label{equ:LiftedBound}`, `.tex:754-763`): strong connectivity of `liftedTasepDigraph N L`, the
four-stage distance and diameter upper bound `diam ≤ N * (2 * L - N) + 7 * L`, the universal
linear-in-`L` bound `diam ≤ N * (2 * L - N) + C * L` for all `0 < N < L`, the combined
two-sided diameter bounds for `2 ≤ N < L`, and verification of all 37 entries of Table 2
(`tab:DiameterLTASEP`).

## Main declarations

- `Papers.«arxiv-2311.17346».liftedTasep_edist_le`: four-stage upper bound
  `(liftedTasepDigraph N L).edist x y ≤ N * (2 * L - N) + 7 * L`.
- `Papers.«arxiv-2311.17346».liftedTasep_isStronglyConnected`: strong connectivity of
  `liftedTasepDigraph N L` for all `0 < N < L`.
- `Papers.«arxiv-2311.17346».liftedTasep_diam_le`,
  `Papers.«arxiv-2311.17346».liftedTasep_diam_upper_linear`: diameter upper bound
  `N * (2 * L - N) + O(L)` (`\label{thm:LT}`).
- `Papers.«arxiv-2311.17346».liftedTasep_diam_bounds`: two-sided diameter bounds
  `N * (L - N) + 2 * N - 3 ≤ diam ≤ N * (2 * L - N) + 7 * L` for `2 ≤ N < L`.
- `Papers.«arxiv-2311.17346».table2_liftedTasep_dist_AB_verification`: verification of all 37
  entries of Table 2 (`5 ≤ L ≤ 12`, `2 ≤ N < min L 7`).

## Source correspondence

- `LTASEPDiameterArxiv.tex`:
  - Section 2.2 (`\label{sec:Diameter}`), `\label{tab:DiameterLTASEP}` (`.tex:724-743`):
    `table2_liftedTasep_dist_AB_verification`.
  - Section 2.2, `\label{thm:LT}` and `\label{equ:LiftedBound}` (`.tex:754-763`):
    `liftedTasep_edist_le`, `liftedTasep_isStronglyConnected`, `liftedTasep_diam_le`,
    `liftedTasep_diam_upper_linear`, and `liftedTasep_diam_bounds`.
-/

@[expose] public section

open Finset Function Relation
open scoped BigOperators

namespace Papers.arxiv_2311_17346

private lemma natCast_enat_upper (N L : ℕ) :
    ((N * (2 * L - N) + 7 * L : ℕ) : ℕ∞) = N * (2 * L - N) + 7 * L := by
  rw [ENat.natCast_add, ENat.natCast_mul, ENat.natCast_sub, ENat.natCast_mul, ENat.natCast_mul]
  rfl

/-- For all `0 < N < L`, the extended directed distance between any two configurations in
`liftedTasepDigraph N L` is at most `N * (2 * L - N) + 7 * L`. -/
theorem liftedTasep_edist_le {N L : ℕ} (hN : 0 < N) (hNL : N < L)
    (x y : LiftedTasepConfig N L) :
    (liftedTasepDigraph N L).edist x y ≤ N * (2 * L - N) + 7 * L := by
  obtain ⟨e, he_not, _⟩ := exists_maxEmpty hNL y
  have hL : 0 < L := lt_trans hN hNL
  let s : Fin L := ⟨(L - 1 + L - e.val) % L, Nat.mod_lt _ hL⟩
  let x' := shiftLiftedTasep s x
  let y' := shiftLiftedTasep s y
  have hshift_e : shiftSite s e = ⟨L - 1, by omega⟩ := by
    ext
    change (e.val + (L - 1 + L - e.val) % L) % L = L - 1
    rw [Nat.add_mod e.val, Nat.mod_mod, ← Nat.add_mod]
    have heLt := e.isLt
    rw [show e.val + (L - 1 + L - e.val) = (L - 1) + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hlast_y' : (⟨L - 1, by omega⟩ : Fin L) ∉ y'.config.sites := by
    rw [← hshift_e]
    change shiftSite s e ∉ (shiftLiftedTasep s y).config.sites
    rw [mem_shiftLiftedTasep_sites_iff]
    exact he_not
  obtain ⟨C_y, hC_act, hC_ed, hC_last⟩ := exists_ancestor_backmost_active_aux hN hNL y'
  have hed1 : (liftedTasepDigraph N L).edist x' (configB' N L hN hNL.le) ≤
      ((N * (L - N) + 3 * L : ℕ) : ℕ∞) := by
    refine (edist_to_configB'_le hN hNL x').trans_eq ?_
    rw [ENat.natCast_add, ENat.natCast_mul, ENat.natCast_sub, ENat.natCast_mul]
    rfl
  have hed3 := edist_to_ancestor_le hN hNL C_y hC_act (hC_last hlast_y')
  have hmid : ∃ A₀ : LiftedTasepConfig N L,
      (liftedTasepDigraph N L).edist (configB' N L hN hNL.le) A₀ ≤ ((N ^ 2 + L : ℕ) : ℕ∞) ∧
      (liftedTasepDigraph N L).edist A₀ C_y ≤ ((N * (L - N) + L : ℕ) : ℕ∞) := by
    rcases Nat.eq_zero_or_pos (C_y.config.pos ⟨0, hN⟩).val with h0 | hpos
    · refine ⟨shiftLiftedTasep ⟨L - 1, by omega⟩ (configA N L hN hNL.le), ?_, hed3.2 h0⟩
      refine (edist_configB'_to_configA_shift_le hN hNL).trans_eq ?_
      rw [ENat.natCast_add, Nat.cast_pow]
    · refine ⟨configA N L hN hNL.le, ?_, hed3.1 hpos⟩
      have hle : ((N ^ 2 : ℕ) : ℕ∞) ≤ ((N ^ 2 + L : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
      exact (edist_configB'_to_configA_le hN hNL).trans_eq (Nat.cast_pow N 2).symm |>.trans hle
  obtain ⟨A₀, hed2, hed3'⟩ := hmid
  have hed_x'y' : (liftedTasepDigraph N L).edist x' y' ≤ N * (2 * L - N) + 7 * L := by
    rw [← natCast_enat_upper N L]
    calc (liftedTasepDigraph N L).edist x' y'
        ≤ (liftedTasepDigraph N L).edist x' (configB' N L hN hNL.le) +
            ((liftedTasepDigraph N L).edist (configB' N L hN hNL.le) A₀ +
              ((liftedTasepDigraph N L).edist A₀ C_y + (liftedTasepDigraph N L).edist C_y y')) :=
          (liftedTasepDigraph N L).edist_triangle _ _ _ |>.trans
            (add_le_add_right ((liftedTasepDigraph N L).edist_triangle _ _ _ |>.trans
              (add_le_add_right ((liftedTasepDigraph N L).edist_triangle _ _ _) _)) _)
      _ ≤ ((N * (L - N) + 3 * L : ℕ) : ℕ∞) + (((N ^ 2 + L : ℕ) : ℕ∞) +
            (((N * (L - N) + L : ℕ) : ℕ∞) + ((L - 1 : ℕ) : ℕ∞))) :=
          add_le_add hed1 (add_le_add hed2 (add_le_add hed3' hC_ed))
      _ ≤ ((N * (2 * L - N) + 7 * L : ℕ) : ℕ∞) := by
          norm_cast
          have h1 : N * N ≤ N * L := Nat.mul_le_mul_left N hNL.le
          simp only [sq, Nat.mul_sub_left_distrib, mul_left_comm N 2 L]
          zify [hNL.le, h1]
          omega
  exact (edist_le_shiftLiftedTasep s x y).trans hed_x'y'

/-- For all `0 < N < L`, the lifted TASEP transition digraph is strongly connected. -/
theorem liftedTasep_isStronglyConnected {N L : ℕ} (hN : 0 < N) (hNL : N < L) :
    (liftedTasepDigraph N L).IsStronglyConnected := by
  intro x y
  have hed : (liftedTasepDigraph N L).edist x y ≤ ((N * (2 * L - N) + 7 * L : ℕ) : ℕ∞) :=
    (liftedTasep_edist_le hN hNL x y).trans_eq (natCast_enat_upper N L).symm
  exact Digraph.edist_ne_top_iff_reflTransGen.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)

/-- For all `0 < N < L`, the diameter of the lifted TASEP transition digraph is at most
`N * (2 * L - N) + 7 * L`. -/
theorem liftedTasep_diam_le {N L : ℕ} (hN : 0 < N) (hNL : N < L) :
    (liftedTasepDigraph N L).diam ≤ N * (2 * L - N) + 7 * L := by
  have hsc := liftedTasep_isStronglyConnected hN hNL
  rw [hsc.diam_le_iff]
  intro x y
  rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]
  exact (liftedTasep_edist_le hN hNL x y).trans_eq (natCast_enat_upper N L).symm

/-- Existence of a universal linear-in-`L` additive constant `C` such that for all `0 < N < L`,
the lifted TASEP transition digraph is strongly connected and has diameter at most
`N * (2 * L - N) + C * L` (`thm:LT`). -/
theorem liftedTasep_diam_upper_linear :
    ∃ C : ℕ, ∀ {N L : ℕ}, 0 < N → N < L →
      (liftedTasepDigraph N L).IsStronglyConnected ∧
      (liftedTasepDigraph N L).diam ≤ N * (2 * L - N) + C * L :=
  ⟨7, fun hN hNL ↦ ⟨liftedTasep_isStronglyConnected hN hNL, liftedTasep_diam_le hN hNL⟩⟩

/-- Two-sided diameter bounds for the lifted TASEP with `2 ≤ N < L`, combining the exact
`configA`-to-`configB` distance lower bound with the four-stage upper bound. -/
theorem liftedTasep_diam_bounds {N L : ℕ} (hN : 2 ≤ N) (hNL : N < L) :
    N * (L - N) + 2 * N - 3 ≤ (liftedTasepDigraph N L).diam ∧
      (liftedTasepDigraph N L).diam ≤ N * (2 * L - N) + 7 * L := by
  have hsc := liftedTasep_isStronglyConnected (by omega : 0 < N) hNL
  have hlow : N * (L - N) + 2 * N - 3 ≤ (liftedTasepDigraph N L).diam := by
    rw [← liftedTasep_dist_configA_configB hN hNL]
    exact hsc.dist_le_diam _ _
  exact ⟨hlow, liftedTasep_diam_le (by omega : 0 < N) hNL⟩

private lemma table2_entry_of_formula {N L d : ℕ} (hN : 2 ≤ N) (hNL : N < L)
    (hd : N * (L - N) + 2 * N - 3 = d) :
    (liftedTasepDigraph N L).dist (configA N L (by omega) hNL.le)
        (configB N L hN hNL.le) = d ∧
      d ≤ (liftedTasepDigraph N L).diam ∧
      (liftedTasepDigraph N L).diam ≤ N * (2 * L - N) + 7 * L := by
  have hdist : (liftedTasepDigraph N L).dist (configA N L (by omega) hNL.le)
      (configB N L hN hNL.le) = d :=
    (liftedTasep_dist_configA_configB hN hNL).trans hd
  have hsc := liftedTasep_isStronglyConnected (by omega : 0 < N) hNL
  exact ⟨hdist, hdist ▸ hsc.dist_le_diam _ _, liftedTasep_diam_le (by omega : 0 < N) hNL⟩

/-- Verification of all 37 entries (`5 ≤ L ≤ 12`, `2 ≤ N < min L 7`) of Table 2 against the
exact `A`-to-`B` directed distance formula and the diameter bounds. -/
theorem table2_liftedTasep_dist_AB_verification :
    ((liftedTasepDigraph 2 5).dist (configA 2 5 (by decide) (by decide))
        (configB 2 5 (by decide) (by decide)) = 7 ∧ 7 ≤ (liftedTasepDigraph 2 5).diam ∧
      (liftedTasepDigraph 2 5).diam ≤ 2 * (2 * 5 - 2) + 7 * 5) ∧
    ((liftedTasepDigraph 3 5).dist (configA 3 5 (by decide) (by decide))
        (configB 3 5 (by decide) (by decide)) = 9 ∧ 9 ≤ (liftedTasepDigraph 3 5).diam ∧
      (liftedTasepDigraph 3 5).diam ≤ 3 * (2 * 5 - 3) + 7 * 5) ∧
    ((liftedTasepDigraph 4 5).dist (configA 4 5 (by decide) (by decide))
        (configB 4 5 (by decide) (by decide)) = 9 ∧ 9 ≤ (liftedTasepDigraph 4 5).diam ∧
      (liftedTasepDigraph 4 5).diam ≤ 4 * (2 * 5 - 4) + 7 * 5) ∧
    ((liftedTasepDigraph 2 6).dist (configA 2 6 (by decide) (by decide))
        (configB 2 6 (by decide) (by decide)) = 9 ∧ 9 ≤ (liftedTasepDigraph 2 6).diam ∧
      (liftedTasepDigraph 2 6).diam ≤ 2 * (2 * 6 - 2) + 7 * 6) ∧
    ((liftedTasepDigraph 3 6).dist (configA 3 6 (by decide) (by decide))
        (configB 3 6 (by decide) (by decide)) = 12 ∧ 12 ≤ (liftedTasepDigraph 3 6).diam ∧
      (liftedTasepDigraph 3 6).diam ≤ 3 * (2 * 6 - 3) + 7 * 6) ∧
    ((liftedTasepDigraph 4 6).dist (configA 4 6 (by decide) (by decide))
        (configB 4 6 (by decide) (by decide)) = 13 ∧ 13 ≤ (liftedTasepDigraph 4 6).diam ∧
      (liftedTasepDigraph 4 6).diam ≤ 4 * (2 * 6 - 4) + 7 * 6) ∧
    ((liftedTasepDigraph 5 6).dist (configA 5 6 (by decide) (by decide))
        (configB 5 6 (by decide) (by decide)) = 12 ∧ 12 ≤ (liftedTasepDigraph 5 6).diam ∧
      (liftedTasepDigraph 5 6).diam ≤ 5 * (2 * 6 - 5) + 7 * 6) ∧
    ((liftedTasepDigraph 2 7).dist (configA 2 7 (by decide) (by decide))
        (configB 2 7 (by decide) (by decide)) = 11 ∧ 11 ≤ (liftedTasepDigraph 2 7).diam ∧
      (liftedTasepDigraph 2 7).diam ≤ 2 * (2 * 7 - 2) + 7 * 7) ∧
    ((liftedTasepDigraph 3 7).dist (configA 3 7 (by decide) (by decide))
        (configB 3 7 (by decide) (by decide)) = 15 ∧ 15 ≤ (liftedTasepDigraph 3 7).diam ∧
      (liftedTasepDigraph 3 7).diam ≤ 3 * (2 * 7 - 3) + 7 * 7) ∧
    ((liftedTasepDigraph 4 7).dist (configA 4 7 (by decide) (by decide))
        (configB 4 7 (by decide) (by decide)) = 17 ∧ 17 ≤ (liftedTasepDigraph 4 7).diam ∧
      (liftedTasepDigraph 4 7).diam ≤ 4 * (2 * 7 - 4) + 7 * 7) ∧
    ((liftedTasepDigraph 5 7).dist (configA 5 7 (by decide) (by decide))
        (configB 5 7 (by decide) (by decide)) = 17 ∧ 17 ≤ (liftedTasepDigraph 5 7).diam ∧
      (liftedTasepDigraph 5 7).diam ≤ 5 * (2 * 7 - 5) + 7 * 7) ∧
    ((liftedTasepDigraph 6 7).dist (configA 6 7 (by decide) (by decide))
        (configB 6 7 (by decide) (by decide)) = 15 ∧ 15 ≤ (liftedTasepDigraph 6 7).diam ∧
      (liftedTasepDigraph 6 7).diam ≤ 6 * (2 * 7 - 6) + 7 * 7) ∧
    ((liftedTasepDigraph 2 8).dist (configA 2 8 (by decide) (by decide))
        (configB 2 8 (by decide) (by decide)) = 13 ∧ 13 ≤ (liftedTasepDigraph 2 8).diam ∧
      (liftedTasepDigraph 2 8).diam ≤ 2 * (2 * 8 - 2) + 7 * 8) ∧
    ((liftedTasepDigraph 3 8).dist (configA 3 8 (by decide) (by decide))
        (configB 3 8 (by decide) (by decide)) = 18 ∧ 18 ≤ (liftedTasepDigraph 3 8).diam ∧
      (liftedTasepDigraph 3 8).diam ≤ 3 * (2 * 8 - 3) + 7 * 8) ∧
    ((liftedTasepDigraph 4 8).dist (configA 4 8 (by decide) (by decide))
        (configB 4 8 (by decide) (by decide)) = 21 ∧ 21 ≤ (liftedTasepDigraph 4 8).diam ∧
      (liftedTasepDigraph 4 8).diam ≤ 4 * (2 * 8 - 4) + 7 * 8) ∧
    ((liftedTasepDigraph 5 8).dist (configA 5 8 (by decide) (by decide))
        (configB 5 8 (by decide) (by decide)) = 22 ∧ 22 ≤ (liftedTasepDigraph 5 8).diam ∧
      (liftedTasepDigraph 5 8).diam ≤ 5 * (2 * 8 - 5) + 7 * 8) ∧
    ((liftedTasepDigraph 6 8).dist (configA 6 8 (by decide) (by decide))
        (configB 6 8 (by decide) (by decide)) = 21 ∧ 21 ≤ (liftedTasepDigraph 6 8).diam ∧
      (liftedTasepDigraph 6 8).diam ≤ 6 * (2 * 8 - 6) + 7 * 8) ∧
    ((liftedTasepDigraph 2 9).dist (configA 2 9 (by decide) (by decide))
        (configB 2 9 (by decide) (by decide)) = 15 ∧ 15 ≤ (liftedTasepDigraph 2 9).diam ∧
      (liftedTasepDigraph 2 9).diam ≤ 2 * (2 * 9 - 2) + 7 * 9) ∧
    ((liftedTasepDigraph 3 9).dist (configA 3 9 (by decide) (by decide))
        (configB 3 9 (by decide) (by decide)) = 21 ∧ 21 ≤ (liftedTasepDigraph 3 9).diam ∧
      (liftedTasepDigraph 3 9).diam ≤ 3 * (2 * 9 - 3) + 7 * 9) ∧
    ((liftedTasepDigraph 4 9).dist (configA 4 9 (by decide) (by decide))
        (configB 4 9 (by decide) (by decide)) = 25 ∧ 25 ≤ (liftedTasepDigraph 4 9).diam ∧
      (liftedTasepDigraph 4 9).diam ≤ 4 * (2 * 9 - 4) + 7 * 9) ∧
    ((liftedTasepDigraph 5 9).dist (configA 5 9 (by decide) (by decide))
        (configB 5 9 (by decide) (by decide)) = 27 ∧ 27 ≤ (liftedTasepDigraph 5 9).diam ∧
      (liftedTasepDigraph 5 9).diam ≤ 5 * (2 * 9 - 5) + 7 * 9) ∧
    ((liftedTasepDigraph 6 9).dist (configA 6 9 (by decide) (by decide))
        (configB 6 9 (by decide) (by decide)) = 27 ∧ 27 ≤ (liftedTasepDigraph 6 9).diam ∧
      (liftedTasepDigraph 6 9).diam ≤ 6 * (2 * 9 - 6) + 7 * 9) ∧
    ((liftedTasepDigraph 2 10).dist (configA 2 10 (by decide) (by decide))
        (configB 2 10 (by decide) (by decide)) = 17 ∧ 17 ≤ (liftedTasepDigraph 2 10).diam ∧
      (liftedTasepDigraph 2 10).diam ≤ 2 * (2 * 10 - 2) + 7 * 10) ∧
    ((liftedTasepDigraph 3 10).dist (configA 3 10 (by decide) (by decide))
        (configB 3 10 (by decide) (by decide)) = 24 ∧ 24 ≤ (liftedTasepDigraph 3 10).diam ∧
      (liftedTasepDigraph 3 10).diam ≤ 3 * (2 * 10 - 3) + 7 * 10) ∧
    ((liftedTasepDigraph 4 10).dist (configA 4 10 (by decide) (by decide))
        (configB 4 10 (by decide) (by decide)) = 29 ∧ 29 ≤ (liftedTasepDigraph 4 10).diam ∧
      (liftedTasepDigraph 4 10).diam ≤ 4 * (2 * 10 - 4) + 7 * 10) ∧
    ((liftedTasepDigraph 5 10).dist (configA 5 10 (by decide) (by decide))
        (configB 5 10 (by decide) (by decide)) = 32 ∧ 32 ≤ (liftedTasepDigraph 5 10).diam ∧
      (liftedTasepDigraph 5 10).diam ≤ 5 * (2 * 10 - 5) + 7 * 10) ∧
    ((liftedTasepDigraph 6 10).dist (configA 6 10 (by decide) (by decide))
        (configB 6 10 (by decide) (by decide)) = 33 ∧ 33 ≤ (liftedTasepDigraph 6 10).diam ∧
      (liftedTasepDigraph 6 10).diam ≤ 6 * (2 * 10 - 6) + 7 * 10) ∧
    ((liftedTasepDigraph 2 11).dist (configA 2 11 (by decide) (by decide))
        (configB 2 11 (by decide) (by decide)) = 19 ∧ 19 ≤ (liftedTasepDigraph 2 11).diam ∧
      (liftedTasepDigraph 2 11).diam ≤ 2 * (2 * 11 - 2) + 7 * 11) ∧
    ((liftedTasepDigraph 3 11).dist (configA 3 11 (by decide) (by decide))
        (configB 3 11 (by decide) (by decide)) = 27 ∧ 27 ≤ (liftedTasepDigraph 3 11).diam ∧
      (liftedTasepDigraph 3 11).diam ≤ 3 * (2 * 11 - 3) + 7 * 11) ∧
    ((liftedTasepDigraph 4 11).dist (configA 4 11 (by decide) (by decide))
        (configB 4 11 (by decide) (by decide)) = 33 ∧ 33 ≤ (liftedTasepDigraph 4 11).diam ∧
      (liftedTasepDigraph 4 11).diam ≤ 4 * (2 * 11 - 4) + 7 * 11) ∧
    ((liftedTasepDigraph 5 11).dist (configA 5 11 (by decide) (by decide))
        (configB 5 11 (by decide) (by decide)) = 37 ∧ 37 ≤ (liftedTasepDigraph 5 11).diam ∧
      (liftedTasepDigraph 5 11).diam ≤ 5 * (2 * 11 - 5) + 7 * 11) ∧
    ((liftedTasepDigraph 6 11).dist (configA 6 11 (by decide) (by decide))
        (configB 6 11 (by decide) (by decide)) = 39 ∧ 39 ≤ (liftedTasepDigraph 6 11).diam ∧
      (liftedTasepDigraph 6 11).diam ≤ 6 * (2 * 11 - 6) + 7 * 11) ∧
    ((liftedTasepDigraph 2 12).dist (configA 2 12 (by decide) (by decide))
        (configB 2 12 (by decide) (by decide)) = 21 ∧ 21 ≤ (liftedTasepDigraph 2 12).diam ∧
      (liftedTasepDigraph 2 12).diam ≤ 2 * (2 * 12 - 2) + 7 * 12) ∧
    ((liftedTasepDigraph 3 12).dist (configA 3 12 (by decide) (by decide))
        (configB 3 12 (by decide) (by decide)) = 30 ∧ 30 ≤ (liftedTasepDigraph 3 12).diam ∧
      (liftedTasepDigraph 3 12).diam ≤ 3 * (2 * 12 - 3) + 7 * 12) ∧
    ((liftedTasepDigraph 4 12).dist (configA 4 12 (by decide) (by decide))
        (configB 4 12 (by decide) (by decide)) = 37 ∧ 37 ≤ (liftedTasepDigraph 4 12).diam ∧
      (liftedTasepDigraph 4 12).diam ≤ 4 * (2 * 12 - 4) + 7 * 12) ∧
    ((liftedTasepDigraph 5 12).dist (configA 5 12 (by decide) (by decide))
        (configB 5 12 (by decide) (by decide)) = 42 ∧ 42 ≤ (liftedTasepDigraph 5 12).diam ∧
      (liftedTasepDigraph 5 12).diam ≤ 5 * (2 * 12 - 5) + 7 * 12) ∧
    ((liftedTasepDigraph 6 12).dist (configA 6 12 (by decide) (by decide))
        (configB 6 12 (by decide) (by decide)) = 45 ∧ 45 ≤ (liftedTasepDigraph 6 12).diam ∧
      (liftedTasepDigraph 6 12).diam ≤ 6 * (2 * 12 - 6) + 7 * 12) := by
  iterate 36 refine ⟨table2_entry_of_formula (by decide) (by decide) rfl, ?_⟩
  exact table2_entry_of_formula (by decide) (by decide) rfl

end Papers.arxiv_2311_17346
