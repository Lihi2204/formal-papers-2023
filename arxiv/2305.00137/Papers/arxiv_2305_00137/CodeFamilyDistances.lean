module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.CodeFamilyMatrices
public import Papers.arxiv_2305_00137.CodeFamilyCode8
public import Papers.arxiv_2305_00137.MinimumDistance

import Mathlib.Tactic.FinCases

/-!
# Minimum-Distance Upper Bounds for Tables I and II (`arXiv:2305.00137v6`)

Formalization of the `Minimum Distances (<=)` rows in Tables I and II
(`SC_QLDPC_QuantumJournal.tex:1370-1630`, `graph/constructions.tex`) for all 14 2D-SC HGP codes
(`L₁ = L₂ = 10`, all-ones base matrices `A = B = 1_{3×n}` without circulant lifting), under
standard Lean axioms:

1. **General algebraic upper bounds**: `hgp_scMinDistance_le_of_pureZ` and
   `hgp_scMinDistance_le_of_pureX` bound `scMinDistance (hgpComponents m₁ m₂ A_comp B_comp) L₁ L₂`
   from dual cyclic kernel vectors `(u, v)` with nonzero `(0, 0)` overlap
   `(u j₁₀ * cyclicInv L₁ L₂ (v j₂₀)).coeff (0, 0) ≠ 0` on `Fin n → CyclicBiLaurent L₁ L₂`.
2. **Kernel-evaluable cyclic witnesses**: `hgp_allOnes_witness_scMinDistance_le` lifts list checks
   (`listInBounds`, `checkRowsEven`, `checkOddOverlap`) to `scMinDistance` bounds.
3. **All 14 Tables I & II codes**: instantiations of `table1_scHGP_params` and
   `table2_scHGP_params` with `0 < scMinDistance` and `scMinDistance ≤ d_i` for Table I
   (`10, 6, 12, 8, 6, 8, 20`, sharpening Code 7 to `≤ 16` as in Fig. 9,
   `SC_QLDPC_QuantumJournal.tex:1548-1553`) and Table II
   (`10, 10, 14, 10, 8, 6, 16`), bundled in `table1_min_distance_upper_bounds` and
   `table2_min_distance_upper_bounds`.
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators Matrix

/-! ### Section 1: Component Cyclic Matrices, Cyclic Weights, and HGP Block Lookups -/

section CyclicHelpers

/-- Cyclic polynomial matrix in `CyclicBiLaurent L₁ L₂` associated with binary 2D component
matrices `H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) (ZMod 2)`. -/
noncomputable def compCyclicMatrix (L₁ L₂ : ℕ) {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) (ZMod 2)) :
    Matrix (Fin r) (Fin n) (CyclicBiLaurent L₁ L₂) :=
  Matrix.of fun a b ↦ ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
    AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (H i j a b)

theorem compCyclicMatrix_def (L₁ L₂ : ℕ) {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) (ZMod 2)) :
    compCyclicMatrix L₁ L₂ H = Matrix.of fun a b ↦ ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
      AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (H i j a b) := by rfl

@[simp]
theorem compCyclicMatrix_apply (L₁ L₂ : ℕ) {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) (ZMod 2))
    (a : Fin r) (b : Fin n) :
    compCyclicMatrix L₁ L₂ H a b = ∑ i : Fin (m₁ + 1), ∑ j : Fin (m₂ + 1),
      AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (H i j a b) := by rfl

/-- Total number of nonzero `(i, j, k)` coefficients in `u : Fin n → CyclicBiLaurent L₁ L₂`. -/
noncomputable def cyclicVecWeight (L₁ L₂ : ℕ) {n : ℕ}
    (u : Fin n → CyclicBiLaurent L₁ L₂) : ℕ :=
  (Finset.univ.filter fun p : Fin L₁ × Fin L₂ × Fin n ↦
    (u p.2.2).coeff ((p.1 : ZMod L₁), (p.2.1 : ZMod L₂)) ≠ 0).card

theorem cyclicVecWeight_def (L₁ L₂ : ℕ) {n : ℕ} (u : Fin n → CyclicBiLaurent L₁ L₂) :
    cyclicVecWeight L₁ L₂ u = (Finset.univ.filter fun p : Fin L₁ × Fin L₂ × Fin n ↦
      (u p.2.2).coeff ((p.1 : ZMod L₁), (p.2.1 : ZMod L₂)) ≠ 0).card := by rfl

private theorem cyclic_coeff_zero {L₁ L₂ : ℕ} (p : ZMod L₁ × ZMod L₂) :
    (0 : CyclicBiLaurent L₁ L₂).coeff p = 0 := by simp

private theorem cyclic_coeff_add {L₁ L₂ : ℕ} (x y : CyclicBiLaurent L₁ L₂)
    (p : ZMod L₁ × ZMod L₂) : (x + y).coeff p = x.coeff p + y.coeff p := rfl

private theorem cyclic_single_zero {L₁ L₂ : ℕ} (p : ZMod L₁ × ZMod L₂) :
    (AddMonoidAlgebra.single p (0 : ZMod 2) : CyclicBiLaurent L₁ L₂) = 0 := by
  ext q; change (AddMonoidAlgebra.single p (0 : ZMod 2) : CyclicBiLaurent L₁ L₂).coeff q =
    (0 : CyclicBiLaurent L₁ L₂).coeff q
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_self, cyclic_coeff_zero]

private noncomputable def hgpPureZCharFunc (L₁ L₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ} (j₂₀ : Fin n₂)
    (u : Fin n₁ → CyclicBiLaurent L₁ L₂) : CyclicPauliMatrix L₁ L₂ 1 (r₁ * r₂ + n₁ * n₂) :=
  (0, Matrix.of fun _ b ↦ match (hgpColEquiv r₁ n₁ r₂ n₂).symm b with
    | Sum.inl (j₂, j₁) => if j₂ = j₂₀ then u j₁ else 0 | Sum.inr _ => 0)

private noncomputable def hgpPureXCharFunc (L₁ L₂ : ℕ) {r₁ n₁ r₂ n₂ : ℕ} (j₁₀ : Fin n₁)
    (v : Fin n₂ → CyclicBiLaurent L₁ L₂) : CyclicPauliMatrix L₁ L₂ 1 (r₁ * r₂ + n₁ * n₂) :=
  (Matrix.of fun _ b ↦ match (hgpColEquiv r₁ n₁ r₂ n₂).symm b with
    | Sum.inl (j₂, j₁) => if j₁ = j₁₀ then v j₂ else 0 | Sum.inr _ => 0, 0)

private theorem hgpPureZ_snd_inl {L₁ L₂ r₁ n₁ r₂ n₂ : ℕ} (j₂₀ : Fin n₂)
    (u : Fin n₁ → CyclicBiLaurent L₁ L₂) (j₂ : Fin n₂) (j₁ : Fin n₁) :
    (hgpPureZCharFunc L₁ L₂ (r₁ := r₁) (r₂ := r₂) j₂₀ u).2 0
      (hgpColEquiv r₁ n₁ r₂ n₂ (Sum.inl (j₂, j₁))) = if j₂ = j₂₀ then u j₁ else 0 := by
  change (match (hgpColEquiv r₁ n₁ r₂ n₂).symm (hgpColEquiv r₁ n₁ r₂ n₂ (Sum.inl (j₂, j₁))) with
    | Sum.inl (j₂', j₁') => if j₂' = j₂₀ then u j₁' else 0 | Sum.inr _ => 0) = _
  rw [Equiv.symm_apply_apply]

private theorem hgpPureZ_snd_inr {L₁ L₂ r₁ n₁ r₂ n₂ : ℕ} (j₂₀ : Fin n₂)
    (u : Fin n₁ → CyclicBiLaurent L₁ L₂) (q : Fin r₂ × Fin r₁) :
    (hgpPureZCharFunc L₁ L₂ (r₁ := r₁) (r₂ := r₂) j₂₀ u).2 0
      (hgpColEquiv r₁ n₁ r₂ n₂ (Sum.inr q)) = 0 := by
  change (match (hgpColEquiv r₁ n₁ r₂ n₂).symm (hgpColEquiv r₁ n₁ r₂ n₂ (Sum.inr q)) with
    | Sum.inl (j₂', j₁') => if j₂' = j₂₀ then u j₁' else 0 | Sum.inr _ => 0) = 0
  rw [Equiv.symm_apply_apply]

private theorem hgpPureX_fst_inl {L₁ L₂ r₁ n₁ r₂ n₂ : ℕ} (j₁₀ : Fin n₁)
    (v : Fin n₂ → CyclicBiLaurent L₁ L₂) (j₂ : Fin n₂) (j₁ : Fin n₁) :
    (hgpPureXCharFunc L₁ L₂ (r₁ := r₁) (r₂ := r₂) j₁₀ v).1 0
      (hgpColEquiv r₁ n₁ r₂ n₂ (Sum.inl (j₂, j₁))) = if j₁ = j₁₀ then v j₂ else 0 := by
  change (match (hgpColEquiv r₁ n₁ r₂ n₂).symm (hgpColEquiv r₁ n₁ r₂ n₂ (Sum.inl (j₂, j₁))) with
    | Sum.inl (j₂', j₁') => if j₁' = j₁₀ then v j₂' else 0 | Sum.inr _ => 0) = _
  rw [Equiv.symm_apply_apply]

private theorem hgpPureX_fst_inr {L₁ L₂ r₁ n₁ r₂ n₂ : ℕ} (j₁₀ : Fin n₁)
    (v : Fin n₂ → CyclicBiLaurent L₁ L₂) (q : Fin r₂ × Fin r₁) :
    (hgpPureXCharFunc L₁ L₂ (r₁ := r₁) (r₂ := r₂) j₁₀ v).1 0
      (hgpColEquiv r₁ n₁ r₂ n₂ (Sum.inr q)) = 0 := by
  change (match (hgpColEquiv r₁ n₁ r₂ n₂).symm (hgpColEquiv r₁ n₁ r₂ n₂ (Sum.inr q)) with
    | Sum.inl (j₂', j₁') => if j₁' = j₁₀ then v j₂' else 0 | Sum.inr _ => 0) = 0
  rw [Equiv.symm_apply_apply]

private theorem hgp_cyc_fst_inr {L₁ L₂ m₁ m₂ r₁ n₁ r₂ n₂ : ℕ}
    (A_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {a : Fin (r₁ * n₂ + r₂ * n₁)} {p : Fin r₂ × Fin n₁}
    (ha : (hgpRowEquiv r₁ n₁ r₂ n₂).symm a = Sum.inr p) (b : Fin (r₁ * r₂ + n₁ * n₂)) :
    (cyclicCharFunc L₁ L₂ (hgpComponents m₁ m₂ A_comp B_comp)).1 a b = 0 := by
  rw [cyclicCharFunc_fst_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hx : (hgpComponents m₁ m₂ A_comp B_comp i j a b).xBit = 0 := by
    rw [hgpComponents_apply, ha]; rcases (hgpColEquiv r₁ n₁ r₂ n₂).symm b with q | q
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      split_ifs <;> simp only [PauliSymbol.xBit_ofBits, PauliSymbol.xBit_I]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      split_ifs <;> simp only [PauliSymbol.xBit_ofBits, PauliSymbol.xBit_I]
  rw [hx, cyclic_single_zero]

private theorem hgp_cyc_fst_inl_inl {L₁ L₂ m₁ m₂ r₁ n₁ r₂ n₂ : ℕ}
    (A_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {a : Fin (r₁ * n₂ + r₂ * n₁)} {j₂ : Fin n₂} {i₁ : Fin r₁}
    (ha : (hgpRowEquiv r₁ n₁ r₂ n₂).symm a = Sum.inl (j₂, i₁))
    {b : Fin (r₁ * r₂ + n₁ * n₂)} {j₂' : Fin n₂} {j₁' : Fin n₁}
    (hb : (hgpColEquiv r₁ n₁ r₂ n₂).symm b = Sum.inl (j₂', j₁')) :
    (cyclicCharFunc L₁ L₂ (hgpComponents m₁ m₂ A_comp B_comp)).1 a b =
      if j₂ = j₂' then compCyclicMatrix L₁ L₂ A_comp i₁ j₁' else 0 := by
  rw [cyclicCharFunc_fst_apply]; by_cases hj : j₂ = j₂'
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), compCyclicMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hgpComponents_apply, ha, hb]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, hj, ↓reduceIte, PauliSymbol.xBit_ofBits]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hgpComponents_apply, ha, hb]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, hj, ↓reduceIte, PauliSymbol.xBit_I,
      cyclic_single_zero]

private theorem hgp_cyc_snd_inl {L₁ L₂ m₁ m₂ r₁ n₁ r₂ n₂ : ℕ}
    (A_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {a : Fin (r₁ * n₂ + r₂ * n₁)} {p : Fin n₂ × Fin r₁}
    (ha : (hgpRowEquiv r₁ n₁ r₂ n₂).symm a = Sum.inl p) (b : Fin (r₁ * r₂ + n₁ * n₂)) :
    (cyclicCharFunc L₁ L₂ (hgpComponents m₁ m₂ A_comp B_comp)).2 a b = 0 := by
  rw [cyclicCharFunc_snd_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hz : (hgpComponents m₁ m₂ A_comp B_comp i j a b).zBit = 0 := by
    rw [hgpComponents_apply, ha]; rcases (hgpColEquiv r₁ n₁ r₂ n₂).symm b with q | q
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      split_ifs <;> simp only [PauliSymbol.zBit_ofBits, PauliSymbol.zBit_I]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      split_ifs <;> simp only [PauliSymbol.zBit_ofBits, PauliSymbol.zBit_I]
  rw [hz, cyclic_single_zero]

private theorem hgp_cyc_snd_inr_inl {L₁ L₂ m₁ m₂ r₁ n₁ r₂ n₂ : ℕ}
    (A_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {a : Fin (r₁ * n₂ + r₂ * n₁)} {i₂ : Fin r₂} {j₁ : Fin n₁}
    (ha : (hgpRowEquiv r₁ n₁ r₂ n₂).symm a = Sum.inr (i₂, j₁))
    {b : Fin (r₁ * r₂ + n₁ * n₂)} {j₂' : Fin n₂} {j₁' : Fin n₁}
    (hb : (hgpColEquiv r₁ n₁ r₂ n₂).symm b = Sum.inl (j₂', j₁')) :
    (cyclicCharFunc L₁ L₂ (hgpComponents m₁ m₂ A_comp B_comp)).2 a b =
      if j₁ = j₁' then compCyclicMatrix L₁ L₂ B_comp i₂ j₂' else 0 := by
  rw [cyclicCharFunc_snd_apply]; by_cases hj : j₁ = j₁'
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), compCyclicMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hgpComponents_apply, ha, hb]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, hj, ↓reduceIte, PauliSymbol.zBit_ofBits]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hgpComponents_apply, ha, hb]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, hj, ↓reduceIte, PauliSymbol.zBit_I,
      cyclic_single_zero]

private theorem singleEmbed_cyclicPauliWeight {L₁ L₂ n N : ℕ} (g : Fin n → Fin N)
    (hg : Function.Injective g) (cUV : CyclicPauliMatrix L₁ L₂ 1 N)
    (u : Fin n → CyclicBiLaurent L₁ L₂)
    (hm : ∀ (i : Fin L₁) (j : Fin L₂) (b : Fin N),
      ((cUV.1 0 b).coeff ((i : ZMod L₁), (j : ZMod L₂)) ≠ 0 ∨
       (cUV.2 0 b).coeff ((i : ZMod L₁), (j : ZMod L₂)) ≠ 0) ↔
      ∃ k : Fin n, g k = b ∧ (u k).coeff ((i : ZMod L₁), (j : ZMod L₂)) ≠ 0) :
    cyclicPauliWeight cUV = cyclicVecWeight L₁ L₂ u := by
  rw [cyclicPauliWeight_def, cyclicVecWeight_def]; symm
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2.1, g p.2.2))
    (fun p hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hm p.1 p.2.1 (g p.2.2)).mpr ⟨p.2.2, rfl, (Finset.mem_filter.mp hp).2⟩⟩)
    (fun _ _ _ _ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h23⟩
      rcases Prod.mk.inj h23 with ⟨h2, h3⟩
      exact Prod.ext h1 (Prod.ext h2 (hg h3)))
    (fun q hq ↦ let ⟨k, hgk, hnz⟩ := (hm q.1 q.2.1 q.2.2).mp (Finset.mem_filter.mp hq).2
      ⟨(q.1, q.2.1, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩,
        Prod.ext rfl (Prod.ext rfl hgk)⟩)

end CyclicHelpers

/-! ### Section 2: General Dual-Pair Distance Upper Bounds for 2D-SC HGP Codes -/

section GeneralDualBounds

/-- Pure-Z upper bound for 2D-SC HGP codes: if `u ∈ ker(A(U,V))`, `v ∈ ker(B(U,V))`, and
`(u j₁₀ * cyclicInv L₁ L₂ (v j₂₀)).coeff (0, 0) ≠ 0`, then `e_{j₂₀} ⊗ u` witnesses
`scMinDistance ≤ cyclicVecWeight L₁ L₂ u`. -/
theorem hgp_scMinDistance_le_of_pureZ {L₁ L₂ m₁ m₂ r₁ n₁ r₂ n₂ : ℕ}
    (A_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (j₁₀ : Fin n₁) (j₂₀ : Fin n₂)
    (u : Fin n₁ → CyclicBiLaurent L₁ L₂) (v : Fin n₂ → CyclicBiLaurent L₁ L₂)
    (hu : ∀ i₁ : Fin r₁, ∑ j₁ : Fin n₁, compCyclicMatrix L₁ L₂ A_comp i₁ j₁ * u j₁ = 0)
    (hv : ∀ i₂ : Fin r₂, ∑ j₂ : Fin n₂, compCyclicMatrix L₁ L₂ B_comp i₂ j₂ * v j₂ = 0)
    (hov : (u j₁₀ * cyclicInv L₁ L₂ (v j₂₀)).coeff (0, 0) ≠ 0) :
    scMinDistance (hgpComponents m₁ m₂ A_comp B_comp) L₁ L₂ ≤ cyclicVecWeight L₁ L₂ u := by
  let H := hgpComponents m₁ m₂ A_comp B_comp; let F := cyclicCharFunc L₁ L₂ H
  let cUV := hgpPureZCharFunc L₁ L₂ (r₁ := r₁) (r₂ := r₂) j₂₀ u
  let eC := hgpColEquiv r₁ n₁ r₂ n₂; let eR := hgpRowEquiv r₁ n₁ r₂ n₂
  have hwt : cyclicPauliWeight cUV = cyclicVecWeight L₁ L₂ u := by
    refine singleEmbed_cyclicPauliWeight (fun k ↦ eC (Sum.inl (j₂₀, k)))
      (fun _ _ h ↦ congrArg Prod.snd (Sum.inl.inj (eC.injective h))) cUV u fun i j b ↦ ⟨?_, ?_⟩
    · rintro (hx | hz)
      · change ((0 : Matrix _ _ (CyclicBiLaurent L₁ L₂)) 0 b).coeff _ ≠ 0 at hx
        rw [Matrix.zero_apply, AddMonoidAlgebra.coeff_zero] at hx; exact absurd rfl hx
      · rcases hb : eC.symm b with ⟨j₂, j₁⟩ | q
        · have hbe : b = eC (Sum.inl (j₂, j₁)) := by rw [← hb, eC.apply_symm_apply]
          rw [hbe] at hz; dsimp only [cUV] at hz; rw [hgpPureZ_snd_inl] at hz
          by_cases hj : j₂ = j₂₀
          · subst hj; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hz; exact ⟨j₁, hbe.symm, hz⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, AddMonoidAlgebra.coeff_zero] at hz
            exact absurd rfl hz
        · have hbe : b = eC (Sum.inr q) := by rw [← hb, eC.apply_symm_apply]
          rw [hbe] at hz; dsimp only [cUV] at hz
          rw [hgpPureZ_snd_inr, AddMonoidAlgebra.coeff_zero] at hz; exact absurd rfl hz
    · rintro ⟨k, rfl, hnz⟩; refine Or.inr ?_; dsimp only [cUV]
      rwa [hgpPureZ_snd_inl, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [scMinDistance_def]; refine le_trans (Nat.sInf_le ⟨cUV, ?_, ?_, rfl⟩) (le_of_eq hwt)
  · rw [cyclicSymplectic_def, show cUV.1 = 0 from rfl, Matrix.transpose_zero, Matrix.mul_zero,
      add_zero]
    refine Matrix.ext fun a k ↦ ?_; obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [Matrix.mul_apply, Matrix.zero_apply]
    rcases ha : eR.symm a with ⟨j₂, i₁⟩ | ⟨i₂, j₁⟩
    · have hzr : ∑ q : Fin r₂ × Fin r₁, F.1 a (eC (Sum.inr q)) * cUV.2 0 (eC (Sum.inr q)) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by dsimp only [cUV]; rw [hgpPureZ_snd_inr, mul_zero]
      rw [← Fintype.sum_equiv eC (fun x ↦ F.1 a (eC x) * cUV.2 0 (eC x))
          (fun b ↦ F.1 a b * cUV.2ᵀ b 0) (fun _ ↦ rfl), Fintype.sum_sum_type, hzr,
        add_zero, Fintype.sum_prod_type]
      by_cases hj : j₂ = j₂₀
      · subst hj; rw [Finset.sum_eq_single j₂]
        · refine (Finset.sum_congr rfl fun j₁' _ ↦ ?_).trans (hu i₁)
          dsimp only [F, H, cUV]; rw [hgp_cyc_fst_inl_inl A_comp B_comp ha
            (Equiv.symm_apply_apply _ _), hgpPureZ_snd_inl,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro j₂' _ hj₂'; exact Finset.sum_eq_zero fun j₁' _ ↦ by
            dsimp only [F, H]; rw [hgp_cyc_fst_inl_inl A_comp B_comp ha
              (Equiv.symm_apply_apply _ _),
              ite_eq_right_iff.mpr fun h ↦ absurd h hj₂'.symm, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ j₂) hm
      · refine Finset.sum_eq_zero fun j₂' _ ↦ Finset.sum_eq_zero fun j₁' _ ↦ ?_
        dsimp only [F, H, cUV]; rw [hgp_cyc_fst_inl_inl A_comp B_comp ha
          (Equiv.symm_apply_apply _ _), hgpPureZ_snd_inl]
        by_cases h1 : j₂ = j₂'
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h1.trans h) hj), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
    · exact Finset.sum_eq_zero fun b _ ↦ by rw [hgp_cyc_fst_inr A_comp B_comp ha b, zero_mul]
  · intro sUV hc
    have hs2 : cUV.2 = sUV * F.invUV.2 := by
      have hs := congrArg Prod.snd hc; rwa [cyclicStabilizerAction_snd] at hs
    let lhs := ∑ j₂ : Fin n₂, cUV.2 0 (eC (Sum.inl (j₂, j₁₀))) * cyclicInv L₁ L₂ (v j₂)
    have hlhs1 : lhs = u j₁₀ * cyclicInv L₁ L₂ (v j₂₀) := by
      dsimp only [lhs]; rw [Finset.sum_eq_single j₂₀]
      · dsimp only [cUV]; rw [hgpPureZ_snd_inl, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro j₂ _ hj₂; dsimp only [cUV]
        rw [hgpPureZ_snd_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hj₂, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ j₂₀) hm
    have hlhs2 : lhs = 0 := by
      have hterm : ∀ j₂ : Fin n₂, cUV.2 0 (eC (Sum.inl (j₂, j₁₀))) =
          ∑ i₂ : Fin r₂, sUV 0 (eR (Sum.inr (i₂, j₁₀))) *
            cyclicInv L₁ L₂ (compCyclicMatrix L₁ L₂ B_comp i₂ j₂) := fun j₂ ↦ by
        rw [hs2, Matrix.mul_apply, ← Fintype.sum_equiv eR
          (fun x ↦ sUV 0 (eR x) * F.invUV.2 (eR x) (eC (Sum.inl (j₂, j₁₀))))
          (fun a ↦ sUV 0 a * F.invUV.2 a (eC (Sum.inl (j₂, j₁₀)))) (fun _ ↦ rfl),
          Fintype.sum_sum_type, Finset.sum_eq_zero (fun p _ ↦ by
            dsimp only [F, H]; rw [CyclicPauliMatrix.invUV_snd, Matrix.map_apply,
              hgp_cyc_snd_inl A_comp B_comp (Equiv.symm_apply_apply _ _), map_zero, mul_zero]),
          zero_add, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j₁₀]
        · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_; dsimp only [F, H]
          rw [CyclicPauliMatrix.invUV_snd, Matrix.map_apply, hgp_cyc_snd_inr_inl A_comp B_comp
            (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro j₁ _ hj₁; exact Finset.sum_eq_zero fun i₂ _ ↦ by
            dsimp only [F, H]; rw [CyclicPauliMatrix.invUV_snd, Matrix.map_apply,
              hgp_cyc_snd_inr_inl A_comp B_comp (Equiv.symm_apply_apply _ _)
                (Equiv.symm_apply_apply _ _),
              ite_eq_right_iff.mpr fun h ↦ absurd h hj₁, map_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ j₁₀) hm
      dsimp only [lhs]; simp_rw [hterm, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
      simp_rw [mul_assoc]; rw [← Finset.mul_sum]; simp_rw [← map_mul]
      rw [← map_sum, hv i₂, map_zero, mul_zero]
    rw [hlhs1.symm.trans hlhs2, AddMonoidAlgebra.coeff_zero] at hov; exact hov rfl

/-- Pure-X upper bound for 2D-SC HGP codes: under the same dual hypotheses on `(u, v)`,
`v ⊗ e_{j₁₀}` witnesses `scMinDistance ≤ cyclicVecWeight L₁ L₂ v`. -/
theorem hgp_scMinDistance_le_of_pureX {L₁ L₂ m₁ m₂ r₁ n₁ r₂ n₂ : ℕ}
    (A_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B_comp : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (j₁₀ : Fin n₁) (j₂₀ : Fin n₂)
    (u : Fin n₁ → CyclicBiLaurent L₁ L₂) (v : Fin n₂ → CyclicBiLaurent L₁ L₂)
    (hu : ∀ i₁ : Fin r₁, ∑ j₁ : Fin n₁, compCyclicMatrix L₁ L₂ A_comp i₁ j₁ * u j₁ = 0)
    (hv : ∀ i₂ : Fin r₂, ∑ j₂ : Fin n₂, compCyclicMatrix L₁ L₂ B_comp i₂ j₂ * v j₂ = 0)
    (hov : (u j₁₀ * cyclicInv L₁ L₂ (v j₂₀)).coeff (0, 0) ≠ 0) :
    scMinDistance (hgpComponents m₁ m₂ A_comp B_comp) L₁ L₂ ≤ cyclicVecWeight L₁ L₂ v := by
  let H := hgpComponents m₁ m₂ A_comp B_comp; let F := cyclicCharFunc L₁ L₂ H
  let dUV := hgpPureXCharFunc L₁ L₂ (r₁ := r₁) (r₂ := r₂) j₁₀ v
  let eC := hgpColEquiv r₁ n₁ r₂ n₂; let eR := hgpRowEquiv r₁ n₁ r₂ n₂
  have hwt : cyclicPauliWeight dUV = cyclicVecWeight L₁ L₂ v := by
    refine singleEmbed_cyclicPauliWeight (fun k ↦ eC (Sum.inl (k, j₁₀)))
      (fun _ _ h ↦ congrArg Prod.fst (Sum.inl.inj (eC.injective h))) dUV v fun i j b ↦ ⟨?_, ?_⟩
    · rintro (hx | hz)
      · rcases hb : eC.symm b with ⟨j₂, j₁⟩ | q
        · have hbe : b = eC (Sum.inl (j₂, j₁)) := by rw [← hb, eC.apply_symm_apply]
          rw [hbe] at hx; dsimp only [dUV] at hx; rw [hgpPureX_fst_inl] at hx
          by_cases hj : j₁ = j₁₀
          · subst hj; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hx; exact ⟨j₂, hbe.symm, hx⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, AddMonoidAlgebra.coeff_zero] at hx
            exact absurd rfl hx
        · have hbe : b = eC (Sum.inr q) := by rw [← hb, eC.apply_symm_apply]
          rw [hbe] at hx; dsimp only [dUV] at hx
          rw [hgpPureX_fst_inr, AddMonoidAlgebra.coeff_zero] at hx; exact absurd rfl hx
      · change ((0 : Matrix _ _ (CyclicBiLaurent L₁ L₂)) 0 b).coeff _ ≠ 0 at hz
        rw [Matrix.zero_apply, AddMonoidAlgebra.coeff_zero] at hz; exact absurd rfl hz
    · rintro ⟨k, rfl, hnz⟩; refine Or.inl ?_; dsimp only [dUV]
      rwa [hgpPureX_fst_inl, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [scMinDistance_def]; refine le_trans (Nat.sInf_le ⟨dUV, ?_, ?_, rfl⟩) (le_of_eq hwt)
  · rw [cyclicSymplectic_def, show dUV.2 = 0 from rfl, Matrix.transpose_zero, Matrix.mul_zero,
      zero_add]
    refine Matrix.ext fun a k ↦ ?_; obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [Matrix.mul_apply, Matrix.zero_apply]
    rcases ha : eR.symm a with ⟨j₂, i₁⟩ | ⟨i₂, j₁⟩
    · exact Finset.sum_eq_zero fun b _ ↦ by rw [hgp_cyc_snd_inl A_comp B_comp ha b, zero_mul]
    · have hzr : ∑ q : Fin r₂ × Fin r₁, F.2 a (eC (Sum.inr q)) * dUV.1 0 (eC (Sum.inr q)) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by dsimp only [dUV]; rw [hgpPureX_fst_inr, mul_zero]
      rw [← Fintype.sum_equiv eC (fun x ↦ F.2 a (eC x) * dUV.1 0 (eC x))
          (fun b ↦ F.2 a b * dUV.1ᵀ b 0) (fun _ ↦ rfl), Fintype.sum_sum_type, hzr,
        add_zero, Fintype.sum_prod_type, Finset.sum_comm]
      by_cases hj : j₁ = j₁₀
      · subst hj; rw [Finset.sum_eq_single j₁]
        · refine (Finset.sum_congr rfl fun j₂' _ ↦ ?_).trans (hv i₂)
          dsimp only [F, H, dUV]; rw [hgp_cyc_snd_inr_inl A_comp B_comp ha
            (Equiv.symm_apply_apply _ _), hgpPureX_fst_inl,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro j₁' _ hj₁'; exact Finset.sum_eq_zero fun j₂' _ ↦ by
            dsimp only [F, H]; rw [hgp_cyc_snd_inr_inl A_comp B_comp ha
              (Equiv.symm_apply_apply _ _),
              ite_eq_right_iff.mpr fun h ↦ absurd h hj₁'.symm, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ j₁) hm
      · refine Finset.sum_eq_zero fun j₁' _ ↦ Finset.sum_eq_zero fun j₂' _ ↦ ?_
        dsimp only [F, H, dUV]; rw [hgp_cyc_snd_inr_inl A_comp B_comp ha
          (Equiv.symm_apply_apply _ _), hgpPureX_fst_inl]
        by_cases h1 : j₁ = j₁'
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h1.trans h) hj), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
  · intro sUV hc
    have hs1 : dUV.1 = sUV * F.invUV.1 := by
      have hs := congrArg Prod.fst hc; rwa [cyclicStabilizerAction_fst] at hs
    let lhs := ∑ j₁ : Fin n₁, dUV.1 0 (eC (Sum.inl (j₂₀, j₁))) * cyclicInv L₁ L₂ (u j₁)
    have hlhs1 : lhs = v j₂₀ * cyclicInv L₁ L₂ (u j₁₀) := by
      dsimp only [lhs]; rw [Finset.sum_eq_single j₁₀]
      · dsimp only [dUV]; rw [hgpPureX_fst_inl, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro j₁ _ hj₁; dsimp only [dUV]
        rw [hgpPureX_fst_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hj₁, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ j₁₀) hm
    have hlhs2 : lhs = 0 := by
      have hterm : ∀ j₁ : Fin n₁, dUV.1 0 (eC (Sum.inl (j₂₀, j₁))) =
          ∑ i₁ : Fin r₁, sUV 0 (eR (Sum.inl (j₂₀, i₁))) *
            cyclicInv L₁ L₂ (compCyclicMatrix L₁ L₂ A_comp i₁ j₁) := fun j₁ ↦ by
        have hzr : ∑ q : Fin r₂ × Fin n₁,
            sUV 0 (eR (Sum.inr q)) * F.invUV.1 (eR (Sum.inr q)) (eC (Sum.inl (j₂₀, j₁))) = 0 :=
          Finset.sum_eq_zero fun q _ ↦ by
            dsimp only [F, H]; rw [CyclicPauliMatrix.invUV_fst, Matrix.map_apply,
              hgp_cyc_fst_inr A_comp B_comp (Equiv.symm_apply_apply _ _), map_zero, mul_zero]
        rw [hs1, Matrix.mul_apply, ← Fintype.sum_equiv eR
          (fun x ↦ sUV 0 (eR x) * F.invUV.1 (eR x) (eC (Sum.inl (j₂₀, j₁))))
          (fun a ↦ sUV 0 a * F.invUV.1 a (eC (Sum.inl (j₂₀, j₁)))) (fun _ ↦ rfl),
          Fintype.sum_sum_type, hzr, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single j₂₀]
        · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; dsimp only [F, H]
          rw [CyclicPauliMatrix.invUV_fst, Matrix.map_apply, hgp_cyc_fst_inl_inl A_comp B_comp
            (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro j₂ _ hj₂; exact Finset.sum_eq_zero fun i₁ _ ↦ by
            dsimp only [F, H]; rw [CyclicPauliMatrix.invUV_fst, Matrix.map_apply,
              hgp_cyc_fst_inl_inl A_comp B_comp (Equiv.symm_apply_apply _ _)
                (Equiv.symm_apply_apply _ _),
              ite_eq_right_iff.mpr fun h ↦ absurd h hj₂, map_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ j₂₀) hm
      dsimp only [lhs]; simp_rw [hterm, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
      simp_rw [mul_assoc]; rw [← Finset.mul_sum]; simp_rw [← map_mul]
      rw [← map_sum, hu i₁, map_zero, mul_zero]
    have hinv := congrArg (cyclicInv L₁ L₂) (hlhs1.symm.trans hlhs2)
    rw [map_mul, cyclicInv_cyclicInv, map_zero, mul_comm] at hinv
    rw [hinv, AddMonoidAlgebra.coeff_zero] at hov; exact hov rfl

end GeneralDualBounds

/-! ### Section 3: Kernel-Evaluable Modulo-10 Cyclic Witness Bridge -/

section ComputableBridge

/-- Check that every witness triple `(a, b, c)` satisfies `a < 10`, `b < 10`, and `c < n`. -/
@[expose] def listInBounds (n : ℕ) (xs : List (ℕ × ℕ × ℕ)) : Bool :=
  xs.all fun t ↦ decide (t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < n)

/-- Shift each witness `(a, b, c)` by the decoded partitioning entry `(M r c)` mod `(10, 10)`. -/
@[expose] def shiftedRowPairs (m₁ m₂ n : ℕ) (M : Matrix (Fin 3) (Fin n) ℕ) (r : Fin 3)
    (xs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  xs.map fun t ↦ if ht : t.2.2 < n then
    let e := M r ⟨t.2.2, ht⟩
    (((e / (m₂ + 1)) % (m₁ + 1) + t.1) % 10, (e % (m₂ + 1) + t.2.1) % 10)
  else (t.1 % 10, t.2.1 % 10)

/-- Check that every pair appearing in `l` has even multiplicity. -/
@[expose] def allEvenCount (l : List (ℕ × ℕ)) : Bool := l.all fun p ↦ l.count p % 2 == 0

/-- Check that a witness list lies in the `ZMod 2` kernel of all 3 decoded rows mod `(10, 10)`. -/
@[expose] def checkRowsEven (m₁ m₂ n : ℕ) (M : Matrix (Fin 3) (Fin n) ℕ)
    (xs : List (ℕ × ℕ × ℕ)) : Bool :=
  allEvenCount (shiftedRowPairs m₁ m₂ n M 0 xs) &&
  allEvenCount (shiftedRowPairs m₁ m₂ n M 1 xs) &&
  allEvenCount (shiftedRowPairs m₁ m₂ n M 2 xs)

/-- Multiplicity of coinciding `(a, b) mod (10, 10)` coordinates at columns `j₁` and `j₂`. -/
@[expose] def overlapCount (j₁ j₂ : ℕ) (us vs : List (ℕ × ℕ × ℕ)) : ℕ :=
  let uPairs := (us.filter fun t ↦ t.2.2 == j₁).map fun t ↦ (t.1 % 10, t.2.1 % 10)
  let vPairs := (vs.filter fun s ↦ s.2.2 == j₂).map fun s ↦ (s.1 % 10, s.2.1 % 10)
  (uPairs.map fun p ↦ vPairs.count p).sum

/-- Check that the `(0, 0)` overlap between `u j₁` and `cyclicInv 10 10 (v j₂)` is odd. -/
@[expose] def checkOddOverlap (j₁ j₂ : ℕ) (us vs : List (ℕ × ℕ × ℕ)) : Bool :=
  overlapCount j₁ j₂ us vs % 2 == 1

private noncomputable def cycVecOfList (L₁ L₂ n : ℕ) (xs : List (ℕ × ℕ × ℕ))
    (k : Fin n) : CyclicBiLaurent L₁ L₂ :=
  (xs.map fun t ↦ if t.2.2 = k.val then
    (AddMonoidAlgebra.single ((t.1 : ZMod L₁), (t.2.1 : ZMod L₂)) (1 : ZMod 2) :
      CyclicBiLaurent L₁ L₂) else 0).sum

private theorem zmod10_pair_cast_eq_iff {a b : ℕ} (ha : a < 10) (hb : b < 10)
    (p : ZMod 10 × ZMod 10) :
    ((a : ZMod 10), (b : ZMod 10)) = p ↔ (a, b) = (p.1.val, p.2.val) := by
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨by have := congrArg ZMod.val h1; rwa [ZMod.val_natCast_of_lt ha] at this,
       by have := congrArg ZMod.val h2; rwa [ZMod.val_natCast_of_lt hb] at this⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, ZMod.natCast_zmod_val], by rw [h2, ZMod.natCast_zmod_val]⟩⟩

private theorem mem_of_listInBounds {n : ℕ} {xs : List (ℕ × ℕ × ℕ)}
    (h : listInBounds n xs = true) {t : ℕ × ℕ × ℕ} (ht : t ∈ xs) :
    t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < n := by
  rw [listInBounds, List.all_eq_true] at h
  exact decide_eq_true_eq.mp (h t ht)

private theorem cycVecOfList_coeff_ne_zero {L₁ L₂ n : ℕ} (xs : List (ℕ × ℕ × ℕ))
    (k : Fin n) (p : ZMod L₁ × ZMod L₂) (h : (cycVecOfList L₁ L₂ n xs k).coeff p ≠ 0) :
    ∃ t ∈ xs, t.2.2 = k.val ∧ ((t.1 : ZMod L₁), (t.2.1 : ZMod L₂)) = p := by
  induction xs with
  | nil => simp [cycVecOfList, AddMonoidAlgebra.coeff_zero] at h
  | cons a ts ih =>
    simp only [cycVecOfList, List.map_cons, List.sum_cons] at h
    change (if a.2.2 = k.val then (AddMonoidAlgebra.single ((a.1 : ZMod L₁), (a.2.1 : ZMod L₂))
        (1 : ZMod 2) : CyclicBiLaurent L₁ L₂) else 0).coeff p +
      (cycVecOfList L₁ L₂ n ts k).coeff p ≠ 0 at h
    by_cases hk : a.2.2 = k.val
    · by_cases hp : ((a.1 : ZMod L₁), (a.2.1 : ZMod L₂)) = p
      · exact ⟨a, by simp, hk, hp⟩
      · have h0 : (if a.2.2 = k.val then (AddMonoidAlgebra.single ((a.1 : ZMod L₁),
            (a.2.1 : ZMod L₂)) (1 : ZMod 2) : CyclicBiLaurent L₁ L₂) else 0).coeff p = 0 := by
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        rw [h0, zero_add] at h
        rcases ih h with ⟨t, ht, htk, htp⟩; exact ⟨t, by simp [ht], htk, htp⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), cyclic_coeff_zero, zero_add] at h
      rcases ih h with ⟨t, ht, htk, htp⟩; exact ⟨t, by simp [ht], htk, htp⟩

private theorem cycVecOfList_weight_le {L₁ L₂ n : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hn : 0 < n)
    (xs : List (ℕ × ℕ × ℕ)) (hbd : ∀ t ∈ xs, t.1 < L₁ ∧ t.2.1 < L₂ ∧ t.2.2 < n) :
    cyclicVecWeight L₁ L₂ (cycVecOfList L₁ L₂ n xs) ≤ xs.length := by
  classical
  have : NeZero L₁ := ⟨by omega⟩; have : NeZero L₂ := ⟨by omega⟩
  let mkC : ℕ × ℕ × ℕ → Fin L₁ × Fin L₂ × Fin n := fun t ↦
    (⟨t.1 % L₁, Nat.mod_lt _ hL₁⟩, ⟨t.2.1 % L₂, Nat.mod_lt _ hL₂⟩, ⟨t.2.2 % n, Nat.mod_lt _ hn⟩)
  rw [cyclicVecWeight_def]; refine le_trans (Finset.card_le_card (t := (xs.map mkC).toFinset) ?_)
    ((List.toFinset_card_le _).trans_eq (List.length_map _))
  intro p hp; rw [Finset.mem_filter] at hp
  rcases cycVecOfList_coeff_ne_zero xs p.2.2 ((p.1 : ZMod L₁), (p.2.1 : ZMod L₂)) hp.2 with
    ⟨t, ht, htk, htp⟩
  rcases hbd t ht with ⟨ht1, ht2, ht3⟩
  rw [List.mem_toFinset, List.mem_map]; refine ⟨t, ht, ?_⟩
  have h1 : t.1 = p.1.val := by
    have hv := congrArg ZMod.val (congrArg Prod.fst htp)
    rwa [ZMod.val_natCast_of_lt ht1, ZMod.val_natCast_of_lt p.1.isLt] at hv
  have h2 : t.2.1 = p.2.1.val := by
    have hv := congrArg ZMod.val (congrArg Prod.snd htp)
    rwa [ZMod.val_natCast_of_lt ht2, ZMod.val_natCast_of_lt p.2.1.isLt] at hv
  exact Prod.ext (Fin.ext (by simp [mkC, h1, Nat.mod_eq_of_lt p.1.isLt]))
    (Prod.ext (Fin.ext (by simp [mkC, h2, Nat.mod_eq_of_lt p.2.1.isLt]))
      (Fin.ext (by simp [mkC, htk, Nat.mod_eq_of_lt p.2.2.isLt])))

private theorem compCyclicMatrix_allOnes_part {L₁ L₂ r n m₁ m₂ : ℕ}
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) (i : Fin r) (j : Fin n) :
    compCyclicMatrix L₁ L₂ (componentProtograph2D (allOnesMatrix r n) P) i j =
      AddMonoidAlgebra.single (((P i j).1 : ZMod L₁), ((P i j).2 : ZMod L₂)) (1 : ZMod 2) := by
  rw [compCyclicMatrix_apply, Finset.sum_eq_single (P i j).1]
  · rw [Finset.sum_eq_single (P i j).2]
    · simp only [componentProtograph2D_apply, Prod.mk.eta, ↓reduceIte, allOnesMatrix_apply]
    · intro v _ hv; rw [componentProtograph2D_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.snd h).symm hv), cyclic_single_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro u _ hu; refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [componentProtograph2D_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg Prod.fst h).symm hu), cyclic_single_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem cycVecOfList_cons (L₁ L₂ n : ℕ) (a : ℕ × ℕ × ℕ) (ts : List (ℕ × ℕ × ℕ))
    (k : Fin n) :
    cycVecOfList L₁ L₂ n (a :: ts) k =
      (if a.2.2 = k.val then (AddMonoidAlgebra.single ((a.1 : ZMod L₁), (a.2.1 : ZMod L₂))
        (1 : ZMod 2) : CyclicBiLaurent L₁ L₂) else 0) + cycVecOfList L₁ L₂ n ts k := rfl

private theorem shiftedRowPairs_cons (m₁ m₂ n : ℕ) (M : Matrix (Fin 3) (Fin n) ℕ) (r : Fin 3)
    (a : ℕ × ℕ × ℕ) (ts : List (ℕ × ℕ × ℕ)) (ha : a.2.2 < n) :
    shiftedRowPairs m₁ m₂ n M r (a :: ts) =
      (((M r ⟨a.2.2, ha⟩ / (m₂ + 1)) % (m₁ + 1) + a.1) % 10,
       (M r ⟨a.2.2, ha⟩ % (m₂ + 1) + a.2.1) % 10) :: shiftedRowPairs m₁ m₂ n M r ts := by
  rw [shiftedRowPairs, List.map_cons]; split_ifs; rfl

private theorem checkRowsEven_imp_ker {m₁ m₂ n : ℕ} (M : Matrix (Fin 3) (Fin n) ℕ)
    (xs : List (ℕ × ℕ × ℕ)) (hbd : listInBounds n xs = true)
    (hker : checkRowsEven m₁ m₂ n M xs = true) :
    let comp := componentProtograph2D (allOnesMatrix 3 n) (partOfIntMatrix m₁ m₂ M)
    ∀ i : Fin 3, ∑ j : Fin n, compCyclicMatrix 10 10 comp i j * cycVecOfList 10 10 n xs j = 0 := by
  intro comp i; simp only [compCyclicMatrix_allOnes_part, comp, partOfIntMatrix_apply]
  have hsum : ∀ (l : List (ℕ × ℕ × ℕ)) (_ : ∀ t ∈ l, t.2.2 < n),
      (∑ j : Fin n, AddMonoidAlgebra.single (((decodeEntry m₁ m₂ (M i j)).1 : ZMod 10),
        ((decodeEntry m₁ m₂ (M i j)).2 : ZMod 10)) (1 : ZMod 2) * cycVecOfList 10 10 n l j) =
      ((shiftedRowPairs m₁ m₂ n M i l).map fun p ↦ (AddMonoidAlgebra.single ((p.1 : ZMod 10),
        (p.2 : ZMod 10)) (1 : ZMod 2) : CyclicBiLaurent 10 10)).sum := fun l hl ↦ by
    induction l with
    | nil => simp [cycVecOfList, shiftedRowPairs]
    | cons t ts ih =>
      have ht := hl t (by simp)
      simp_rw [cycVecOfList_cons, mul_add]
      rw [Finset.sum_add_distrib, ih (fun s hs ↦ hl s (by simp [hs])),
        shiftedRowPairs_cons m₁ m₂ n M i t ts ht, List.map_cons, List.sum_cons]
      congr 1
      let j₀ : Fin n := ⟨t.2.2, ht⟩
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1; rw [Prod.mk_add_mk, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · simp only [j₀, decodeEntry_fst_val, ZMod.natCast_mod, Nat.cast_add]
        · simp only [j₀, decodeEntry_snd_val, ZMod.natCast_mod, Nat.cast_add]
      · intro j _ hj
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h.symm) hj), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
  rw [hsum xs (fun t ht ↦ (mem_of_listInBounds hbd ht).2.2)]
  have hev_all : allEvenCount (shiftedRowPairs m₁ m₂ n M i xs) = true := by
    rw [checkRowsEven, Bool.and_eq_true, Bool.and_eq_true] at hker
    fin_cases i <;> [exact hker.1.1; exact hker.1.2; exact hker.2]
  have hlt : ∀ r ∈ shiftedRowPairs m₁ m₂ n M i xs, r.1 < 10 ∧ r.2 < 10 := fun r hr ↦ by
    rw [shiftedRowPairs, List.mem_map] at hr; rcases hr with ⟨t, _, rfl⟩
    split_ifs <;> exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  have hcoeff : ∀ (l : List (ℕ × ℕ)) (_ : ∀ r ∈ l, r.1 < 10 ∧ r.2 < 10)
      (p : ZMod 10 × ZMod 10), ((l.map fun r ↦ (AddMonoidAlgebra.single ((r.1 : ZMod 10),
        (r.2 : ZMod 10)) (1 : ZMod 2) : CyclicBiLaurent 10 10)).sum).coeff p =
      ((l.count (p.1.val, p.2.val) : ℕ) : ZMod 2) := fun l hl p ↦ by
    induction l with
    | nil => simp [AddMonoidAlgebra.coeff_zero]
    | cons r rs ih =>
      have hr := hl r (by simp)
      simp only [List.map_cons, List.sum_cons, List.count_cons, cyclic_coeff_add]
      rw [ih (fun x hx ↦ hl x (by simp [hx])), AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases heq : r = (p.1.val, p.2.val)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((zmod10_pair_cast_eq_iff hr.1 hr.2 p).mpr heq) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (beq_iff_eq.mpr heq) h),
          Nat.cast_add, Nat.cast_one, add_comm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((zmod10_pair_cast_eq_iff hr.1 hr.2 p).mp h) heq),
          ite_eq_right_iff.mpr (fun h ↦ absurd (beq_iff_eq.mp h) heq), zero_add, add_zero]
  have hcnt0 : ∀ (l : List (ℕ × ℕ)) (a : ℕ × ℕ), a ∉ l → l.count a = 0 := fun l a ha ↦ by
    induction l with
    | nil => rfl
    | cons x ls ih =>
      rw [List.count_cons, ite_eq_right_iff.mpr (fun h ↦ absurd
        (by rw [beq_iff_eq.mp h]; exact List.mem_cons_self) ha), add_zero]
      exact ih fun hm ↦ ha (List.mem_cons_of_mem _ hm)
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun p ↦ ?_)
  change ((_ : CyclicBiLaurent 10 10)).coeff p = (0 : ZMod 2)
  rw [hcoeff _ hlt p, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  by_cases hm : (p.1.val, p.2.val) ∈ shiftedRowPairs m₁ m₂ n M i xs
  · rw [allEvenCount, List.all_eq_true] at hev_all
    exact beq_iff_eq.mp (hev_all _ hm)
  · rw [hcnt0 _ _ hm]

private theorem cycVecOfList_eq_filter_sum {n : ℕ} (xs : List (ℕ × ℕ × ℕ)) (k : Fin n) :
    cycVecOfList 10 10 n xs k =
      (((xs.filter fun t ↦ t.2.2 == k.val).map fun t : ℕ × ℕ × ℕ ↦
          ((t.1 % 10 : ℕ), (t.2.1 % 10 : ℕ))).map fun p : ℕ × ℕ ↦
        (AddMonoidAlgebra.single ((p.1 : ZMod 10), (p.2 : ZMod 10)) (1 : ZMod 2) :
          CyclicBiLaurent 10 10)).sum := by
  induction xs with
  | nil => rfl
  | cons a ts ih =>
    simp only [cycVecOfList, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hk : a.2.2 = k.val
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), List.filter_cons,
        ite_eq_left_iff.mpr (fun h ↦ absurd (beq_iff_eq.mpr hk) h),
        List.map_cons, List.map_cons, List.sum_cons, ih]
      congr 1; congr 1; dsimp only; rw [Prod.mk.injEq, ZMod.natCast_mod, ZMod.natCast_mod]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_add, List.filter_cons,
        ite_eq_right_iff.mpr (fun h ↦ absurd (beq_iff_eq.mp h) hk)]
      exact ih

private theorem overlap_coeff_zero (uPairs vPairs : List (ℕ × ℕ))
    (hu : ∀ p ∈ uPairs, p.1 < 10 ∧ p.2 < 10) (hv : ∀ q ∈ vPairs, q.1 < 10 ∧ q.2 < 10) :
    ((uPairs.map fun p ↦ (AddMonoidAlgebra.single ((p.1 : ZMod 10), (p.2 : ZMod 10)) (1 : ZMod 2) :
        CyclicBiLaurent 10 10)).sum *
      cyclicInv 10 10 ((vPairs.map fun q ↦ (AddMonoidAlgebra.single ((q.1 : ZMod 10),
        (q.2 : ZMod 10)) (1 : ZMod 2) : CyclicBiLaurent 10 10)).sum)).coeff (0, 0) =
      (((uPairs.map fun p ↦ vPairs.count p).sum : ℕ) : ZMod 2) := by
  have hinv : ∀ l : List (ℕ × ℕ), cyclicInv 10 10 ((l.map fun q ↦ (AddMonoidAlgebra.single
      ((q.1 : ZMod 10), (q.2 : ZMod 10)) (1 : ZMod 2) : CyclicBiLaurent 10 10)).sum) =
      (l.map fun q ↦ (AddMonoidAlgebra.single (-((q.1 : ZMod 10), (q.2 : ZMod 10))) (1 : ZMod 2) :
        CyclicBiLaurent 10 10)).sum := fun l ↦ by
    induction l with | nil => simp | cons a t ih => simp only [List.map_cons, List.sum_cons,
      map_add, cyclicInv_single, ih]
  rw [hinv]
  have hs : ∀ (p : ℕ × ℕ) (_ : p.1 < 10 ∧ p.2 < 10) (l : List (ℕ × ℕ))
      (_ : ∀ q ∈ l, q.1 < 10 ∧ q.2 < 10),
      ((AddMonoidAlgebra.single ((p.1 : ZMod 10), (p.2 : ZMod 10)) (1 : ZMod 2) :
          CyclicBiLaurent 10 10) * (l.map fun q ↦ (AddMonoidAlgebra.single (-((q.1 : ZMod 10),
            (q.2 : ZMod 10))) (1 : ZMod 2) : CyclicBiLaurent 10 10)).sum).coeff (0, 0) =
        ((l.count p : ℕ) : ZMod 2) := fun p hp l hl ↦ by
    induction l with
    | nil => simp [AddMonoidAlgebra.coeff_zero]
    | cons q qs ih =>
      have hq := hl q (by simp)
      simp only [List.map_cons, List.sum_cons, mul_add, List.count_cons, cyclic_coeff_add]
      rw [ih (fun x hx ↦ hl x (by simp [hx])), AddMonoidAlgebra.single_mul_single, mul_one,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      have hiff : ((p.1 : ZMod 10), (p.2 : ZMod 10)) + -((q.1 : ZMod 10), (q.2 : ZMod 10)) =
          (0, 0) ↔ q = p := by
        change _ = (0 : ZMod 10 × ZMod 10) ↔ _
        rw [add_neg_eq_zero, zmod10_pair_cast_eq_iff hp.1 hp.2, Prod.ext_iff,
          ZMod.val_natCast_of_lt hq.1, ZMod.val_natCast_of_lt hq.2]
        exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1.symm h2.symm,
          fun h ↦ ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩⟩
      by_cases hqp : q = p
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hqp) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (beq_iff_eq.mpr hqp) h),
          Nat.cast_add, Nat.cast_one, add_comm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hqp),
          ite_eq_right_iff.mpr (fun h ↦ absurd (beq_iff_eq.mp h) hqp), zero_add, add_zero]
  induction uPairs with
  | nil => simp [AddMonoidAlgebra.coeff_zero]
  | cons p ps ih =>
    have hp := hu p (by simp)
    simp only [List.map_cons, List.sum_cons, add_mul, Nat.cast_add, cyclic_coeff_add]
    rw [hs p hp vPairs hv, ih (fun x hx ↦ hu x (by simp [hx]))]

/-- Lift verified `checkRowsEven` and `checkOddOverlap` witness checks to `scMinDistance` upper
bounds `≤ us.length` and `≤ vs.length` for `L₁ = L₂ = 10` 2D-SC HGP codes on `allOnesMatrix`. -/
theorem hgp_allOnes_witness_scMinDistance_le {m₁ m₂ n₁ n₂ : ℕ}
    (MA : Matrix (Fin 3) (Fin n₁) ℕ) (MB : Matrix (Fin 3) (Fin n₂) ℕ)
    (PA : Matrix (Fin 3) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin 3) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hPA : PA = partOfIntMatrix m₁ m₂ MA) (hPB : PB = partOfIntMatrix m₁ m₂ MB)
    (j₁₀ : Fin n₁) (j₂₀ : Fin n₂) (us vs : List (ℕ × ℕ × ℕ))
    (hus_bd : listInBounds n₁ us = true) (hvs_bd : listInBounds n₂ vs = true)
    (hus_ker : checkRowsEven m₁ m₂ n₁ MA us = true)
    (hvs_ker : checkRowsEven m₁ m₂ n₂ MB vs = true)
    (hov : checkOddOverlap j₁₀.val j₂₀.val us vs = true) :
    let A_comp := componentProtograph2D (allOnesMatrix 3 n₁) PA
    let B_comp := componentProtograph2D (allOnesMatrix 3 n₂) PB
    scMinDistance (hgpComponents m₁ m₂ A_comp B_comp) 10 10 ≤ us.length ∧
    scMinDistance (hgpComponents m₁ m₂ A_comp B_comp) 10 10 ≤ vs.length := by
  subst hPA hPB; intro A_comp B_comp
  let u := cycVecOfList 10 10 n₁ us; let v := cycVecOfList 10 10 n₂ vs
  have hu := checkRowsEven_imp_ker MA us hus_bd hus_ker
  have hv := checkRowsEven_imp_ker MB vs hvs_bd hvs_ker
  have hmod10 : ∀ (l : List (ℕ × ℕ × ℕ)) (j : ℕ) (p : ℕ × ℕ),
      p ∈ (l.filter fun t ↦ t.2.2 == j).map (fun t : ℕ × ℕ × ℕ ↦
        ((t.1 % 10 : ℕ), (t.2.1 % 10 : ℕ))) →
      p.1 < 10 ∧ p.2 < 10 := fun l j p hp ↦ by
    rcases List.mem_map.mp hp with ⟨t, _, rfl⟩
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  have hov_nz : (u j₁₀ * cyclicInv 10 10 (v j₂₀)).coeff (0, 0) ≠ 0 := by
    dsimp only [u, v]
    rw [cycVecOfList_eq_filter_sum us j₁₀, cycVecOfList_eq_filter_sum vs j₂₀,
      overlap_coeff_zero _ _ (hmod10 us j₁₀.val) (hmod10 vs j₂₀.val)]
    change ((overlapCount j₁₀.val j₂₀.val us vs : ℕ) : ZMod 2) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    rw [checkOddOverlap, beq_iff_eq] at hov; omega
  exact ⟨(hgp_scMinDistance_le_of_pureZ A_comp B_comp j₁₀ j₂₀ u v hu hv hov_nz).trans
      (cycVecOfList_weight_le (by decide) (by decide) j₁₀.pos us
        fun t ht ↦ mem_of_listInBounds hus_bd ht),
    (hgp_scMinDistance_le_of_pureX A_comp B_comp j₁₀ j₂₀ u v hu hv hov_nz).trans
      (cycVecOfList_weight_le (by decide) (by decide) j₂₀.pos vs
        fun t ht ↦ mem_of_listInBounds hvs_bd ht)⟩

end ComputableBridge

/-! ### Section 4: Tables I and II Stabilizer Parameters and Distance Upper Bounds -/

section TableDistances

private theorem table1_code_bound {m₁ m₂ : ℕ} (hm₁ : m₁ < 10) (hm₂ : m₂ < 10)
    (MA MB : Matrix (Fin 3) (Fin 8) ℕ) (PA PB : Matrix (Fin 3) (Fin 8) (Fin (m₁ + 1) × Fin (m₂ +
      1)))
    (hPA : PA = partOfIntMatrix m₁ m₂ MA) (hPB : PB = partOfIntMatrix m₁ m₂ MB)
    (j₁₀ j₂₀ : Fin 8) (us vs : List (ℕ × ℕ × ℕ)) (d : ℕ)
    (hus_bd : listInBounds 8 us = true) (hvs_bd : listInBounds 8 vs = true)
    (hus_ker : checkRowsEven m₁ m₂ 8 MA us = true) (hvs_ker : checkRowsEven m₁ m₂ 8 MB vs = true)
    (hov : checkOddOverlap j₁₀.val j₂₀.val us vs = true) (hd : us.length ≤ d ∨ vs.length ≤ d) :
    let c := componentProtograph2D (allOnesMatrix 3 8); let H := hgpComponents m₁ m₂ (c PA) (c PB)
    let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 2500 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ d := by
  intro c H M
  have hp := table1_scHGP_params hm₁ hm₂ (c PA) (c PB)
  have hw := hgp_allOnes_witness_scMinDistance_le MA MB PA PB hPA hPB j₁₀ j₂₀ us vs
    hus_bd hvs_bd hus_ker hvs_ker hov
  exact ⟨hp.2.2.1, hp.2.2.2, (theorem3_min_distance_nonempty hm₁ hm₂ (by decide) H).2.2,
    hd.elim (fun h ↦ hw.1.trans h) (fun h ↦ hw.2.trans h)⟩

private theorem table2_code_bound {m₁ m₂ : ℕ} (hm₁ : m₁ < 10) (hm₂ : m₂ < 10)
    (MA MB : Matrix (Fin 3) (Fin 7) ℕ) (PA PB : Matrix (Fin 3) (Fin 7) (Fin (m₁ + 1) × Fin (m₂ +
      1)))
    (hPA : PA = partOfIntMatrix m₁ m₂ MA) (hPB : PB = partOfIntMatrix m₁ m₂ MB)
    (j₁₀ j₂₀ : Fin 7) (us vs : List (ℕ × ℕ × ℕ)) (d : ℕ)
    (hus_bd : listInBounds 7 us = true) (hvs_bd : listInBounds 7 vs = true)
    (hus_ker : checkRowsEven m₁ m₂ 7 MA us = true) (hvs_ker : checkRowsEven m₁ m₂ 7 MB vs = true)
    (hov : checkOddOverlap j₁₀.val j₂₀.val us vs = true) (hd : us.length ≤ d ∨ vs.length ≤ d) :
    let c := componentProtograph2D (allOnesMatrix 3 7); let H := hgpComponents m₁ m₂ (c PA) (c PB)
    let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 1600 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ d := by
  intro c H M
  have hp := table2_scHGP_params hm₁ hm₂ (c PA) (c PB)
  have hw := hgp_allOnes_witness_scMinDistance_le MA MB PA PB hPA hPB j₁₀ j₂₀ us vs
    hus_bd hvs_bd hus_ker hvs_ker hov
  exact ⟨hp.2.2.1, hp.2.2.2, (theorem3_min_distance_nonempty hm₁ hm₂ (by decide) H).2.2,
    hd.elim (fun h ↦ hw.1.trans h) (fun h ↦ hw.2.trans h)⟩

/-- Table I Code 1 (`3_8_uni_opt`): `[[7300, ≥ 2500, ≤ 10]]` (`m = (2, 2)`). -/
theorem code3_8_uni_opt_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 8)
    let H := hgpComponents 2 2 (c code3_8_uni_optPartA) (c code3_8_uni_optPartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 2 2 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 2500 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 10 :=
  table1_code_bound (by decide) (by decide) code3_8_uni_optIntA code3_8_uni_optIntB
    code3_8_uni_optPartA code3_8_uni_optPartB rfl rfl 0 1
    [(0,4,4),(0,4,5),(0,6,1),(1,4,1),(1,6,0),(1,6,6),(8,6,4),(9,4,4),(9,5,0),(9,5,6),(9,6,4),
     (9,6,5)]
    [(1,6,1),(1,6,2),(3,4,1),(3,4,2),(5,2,1),(5,2,2),(7,0,1),(7,0,2),(9,8,1),(9,8,2)]
    10 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))

/-- Table I Code 2 (`3_8_uni_ini`): `[[7300, ≥ 2500, ≤ 6]]` (`m = (2, 2)`). -/
theorem code3_8_uni_ini_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 8)
    let H := hgpComponents 2 2 (c code3_8_uni_iniPartA) (c code3_8_uni_iniPartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 2 2 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 2500 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 6 :=
  table1_code_bound (by decide) (by decide) code3_8_uni_iniIntA code3_8_uni_iniIntB
    code3_8_uni_iniPartA code3_8_uni_iniPartB rfl rfl 0 0
    [(0,0,1),(0,0,3),(0,0,4),(0,1,1),(0,1,4),(1,0,0)]
    [(0,0,1),(0,0,5),(0,1,5),(0,9,7),(1,0,0),(1,0,5),(1,1,0),(1,1,3),(1,1,5),(2,1,0)]
    6 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

/-- Table I Code 3 (`3_8_gd_opt`): `[[7300, ≥ 2500, ≤ 12]]` (`m = (2, 2)`). -/
theorem code3_8_gd_opt_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 8)
    let H := hgpComponents 2 2 (c code3_8_gd_optPartA) (c code3_8_gd_optPartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 2 2 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 2500 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 12 :=
  table1_code_bound (by decide) (by decide) code3_8_gd_optIntA code3_8_gd_optIntB
    code3_8_gd_optPartA code3_8_gd_optPartB rfl rfl 1 0
    [(0,8,3),(0,9,1),(1,6,5),(1,8,4),(2,7,4),(2,7,6),(9,0,1),(9,0,4),(9,0,6),(9,1,6),(9,8,3),
     (9,9,1),(9,9,3),(9,9,5)]
    [(1,7,5),(1,7,6),(1,8,6),(1,8,7),(2,6,1),(2,6,2),(2,7,7),(2,8,3),(9,7,3),(9,8,4),(9,9,0),
     (9,9,1)]
    12 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))

/-- Table I Code 4 (`3_8_gd_ini`): `[[7300, ≥ 2500, ≤ 8]]` (`m = (2, 2)`). -/
theorem code3_8_gd_ini_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 8)
    let H := hgpComponents 2 2 (c code3_8_gd_iniPartA) (c code3_8_gd_iniPartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 2 2 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 2500 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 8 :=
  table1_code_bound (by decide) (by decide) code3_8_gd_iniIntA code3_8_gd_iniIntB
    code3_8_gd_iniPartA code3_8_gd_iniPartB rfl rfl 2 0
    [(0,0,5),(0,2,7),(0,3,2),(1,0,4),(1,2,7),(1,3,2),(2,3,5),(3,3,4)]
    [(0,2,6),(0,4,0),(1,1,2),(1,1,6),(1,2,7),(1,3,0),(9,1,2),(9,2,7)]
    8 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

/-- Table I Code 5 (`3_8_gd_m1`): `[[7300, ≥ 2500, ≤ 6]]` (`m = (1, 1)`). -/
theorem code3_8_gd_m1_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 8)
    let H := hgpComponents 1 1 (c code3_8_gd_m1PartA) (c code3_8_gd_m1PartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 1 1 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 2500 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 6 :=
  table1_code_bound (by decide) (by decide) code3_8_gd_m1IntA code3_8_gd_m1IntB
    code3_8_gd_m1PartA code3_8_gd_m1PartB rfl rfl 0 1
    [(0,0,2),(0,0,3),(0,0,5),(0,0,7),(0,1,0),(0,1,6)]
    [(0,1,1),(0,1,2),(0,1,4),(0,1,5),(0,1,6),(0,1,7)]
    6 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

/-- Table I Code 6 (`3_8_gd_m12`): `[[7300, ≥ 2500, ≤ 8]]` (`m = (1, 2)`). -/
theorem code3_8_gd_m12_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 8)
    let H := hgpComponents 1 2 (c code3_8_gd_m12PartA) (c code3_8_gd_m12PartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 1 2 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 2500 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 8 :=
  table1_code_bound (by decide) (by decide) code3_8_gd_m12IntA code3_8_gd_m12IntB
    code3_8_gd_m12PartA code3_8_gd_m12PartB rfl rfl 1 0
    [(5,0,1),(5,0,5),(5,0,7),(5,1,6),(5,2,1),(5,2,3),(5,2,5),(6,0,3),(6,0,6),(6,1,4)]
    [(5,0,4),(5,0,6),(5,2,0),(5,2,3),(6,0,0),(6,0,3),(6,2,4),(6,2,6)]
    8 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))

/-- Table I Code 7 (`3_8_gd_m3`): `[[7300, ≥ 2500, ≤ 16]]` (sharpening Table I `≤ 20` as in
Fig. 9, `SC_QLDPC_QuantumJournal.tex:1548-1553`; `m = (3, 3)`). -/
theorem code3_8_gd_m3_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 8)
    let H := hgpComponents 3 3 (c code3_8_gd_m3PartA) (c code3_8_gd_m3PartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 3 3 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 2500 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 16 ∧ scMinDistance H 10 10 ≤ 20 :=
  let h := table1_code_bound (by decide) (by decide) code3_8_gd_m3IntA code3_8_gd_m3IntB
    code3_8_gd_m3PartA code3_8_gd_m3PartB rfl rfl 0 0
    [(0,5,0),(0,8,2),(0,8,3),(1,5,7),(1,8,6),(3,5,0),(3,5,7),(4,7,4),(5,5,0),(5,8,2),(5,8,3),
     (6,5,7),(6,8,6),(8,5,0),(8,5,7),(9,7,4)]
    [(0,9,7),(2,1,3),(2,1,4),(2,2,4),(2,2,6),(2,7,2),(2,7,3),(3,2,5),(3,5,0),(3,5,5),(3,6,1),
     (5,0,0),(5,1,5),(5,6,2),(5,7,5),(5,9,7),(7,9,6),(8,1,1)]
    16 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, Nat.le_trans h.2.2.2 (by decide)⟩

/-- Table II Code 1 (`3_7_uni_opt`): `[[5800, ≥ 1600, ≤ 10]]` (`m = (2, 2)`). -/
theorem code3_7_uni_opt_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 7)
    let H := hgpComponents 2 2 (c code3_7_uni_optPartA) (c code3_7_uni_optPartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 2 2 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 1600 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 10 :=
  table2_code_bound (by decide) (by decide) code3_7_uni_optIntA code3_7_uni_optIntB
    code3_7_uni_optPartA code3_7_uni_optPartB rfl rfl 0 0
    [(1,0,0),(1,0,3),(3,0,0),(3,0,3),(5,0,0),(5,0,3),(7,0,0),(7,0,3),(9,0,0),(9,0,3)]
    [(2,0,3),(2,1,1),(3,0,2),(3,0,4),(3,1,6),(3,8,0),(3,8,1),(3,8,6),(3,9,4),(3,9,5),(4,8,3),
     (5,0,0),(5,0,3),(5,8,4),(5,9,0),(5,9,1),(6,8,5),(6,9,6)]
    10 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

/-- Table II Code 2 (`3_7_uni_ini`): `[[5800, ≥ 1600, ≤ 10]]` (`m = (2, 2)`). -/
theorem code3_7_uni_ini_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 7)
    let H := hgpComponents 2 2 (c code3_7_uni_iniPartA) (c code3_7_uni_iniPartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 2 2 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 1600 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 10 :=
  table2_code_bound (by decide) (by decide) code3_7_uni_iniIntA code3_7_uni_iniIntB
    code3_7_uni_iniPartA code3_7_uni_iniPartB rfl rfl 0 4
    [(4,0,5),(4,1,2),(4,3,4),(4,8,0),(5,0,4),(6,0,0),(6,2,5),(6,9,6),(7,0,2),(8,1,6)]
    [(0,0,4),(0,1,5),(2,0,4),(2,1,5),(4,0,4),(4,1,5),(6,0,4),(6,1,5),(8,0,4),(8,1,5)]
    10 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

/-- Table II Code 3 (`3_7_gd_opt`): `[[5800, ≥ 1600, ≤ 14]]` (`m = (2, 2)`). -/
theorem code3_7_gd_opt_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 7)
    let H := hgpComponents 2 2 (c code3_7_gd_optPartA) (c code3_7_gd_optPartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 2 2 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 1600 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 14 :=
  table2_code_bound (by decide) (by decide) code3_7_gd_optIntA code3_7_gd_optIntB
    code3_7_gd_optPartA code3_7_gd_optPartB rfl rfl 0 0
    [(0,2,4),(0,3,1),(0,3,2),(1,2,0),(1,2,4),(1,3,1),(1,3,6),(1,4,5),(1,5,4),(2,2,5),(2,2,6),
     (2,4,4),(9,2,6),(9,3,1),(9,3,2),(9,4,3)]
    [(0,3,5),(1,1,4),(1,2,0),(1,2,1),(1,2,4),(1,3,2),(1,3,6),(2,0,4),(2,1,3),(2,1,5),(2,2,1),
     (2,2,5),(2,3,2),(3,4,2)]
    14 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))

/-- Table II Code 4 (`3_7_gd_ini`): `[[5800, ≥ 1600, ≤ 10]]` (`m = (2, 2)`). -/
theorem code3_7_gd_ini_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 7)
    let H := hgpComponents 2 2 (c code3_7_gd_iniPartA) (c code3_7_gd_iniPartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 2 2 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 1600 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 10 :=
  table2_code_bound (by decide) (by decide) code3_7_gd_iniIntA code3_7_gd_iniIntB
    code3_7_gd_iniPartA code3_7_gd_iniPartB rfl rfl 0 1
    [(0,4,0),(0,6,2),(0,6,5),(1,2,5),(1,4,1),(1,4,2),(1,4,5),(1,5,0),(2,3,2),(2,5,1),(8,4,5),
     (9,5,2)]
    [(0,4,1),(0,4,2),(0,4,4),(1,3,1),(1,3,2),(1,3,4),(1,3,5),(1,3,6),(1,4,6),(2,3,5)]
    10 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))

/-- Table II Code 5 (`3_7_gd_m1`): `[[5800, ≥ 1600, ≤ 8]]` (`m = (1, 1)`). -/
theorem code3_7_gd_m1_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 7)
    let H := hgpComponents 1 1 (c code3_7_gd_m1PartA) (c code3_7_gd_m1PartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 1 1 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 1600 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 8 :=
  table2_code_bound (by decide) (by decide) code3_7_gd_m1IntA code3_7_gd_m1IntB
    code3_7_gd_m1PartA code3_7_gd_m1PartB rfl rfl 1 1
    [(0,3,2),(0,3,3),(0,3,5),(1,1,1),(1,1,4),(1,1,6),(1,2,1),(1,2,3),(1,2,4),(1,3,2)]
    [(0,1,2),(0,1,3),(1,1,1),(1,1,2),(1,1,6),(9,1,3),(9,1,4),(9,1,5)]
    8 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))

/-- Table II Code 6 (`3_7_gd_m12`): `[[5800, ≥ 1600, ≤ 6]]` (`m = (1, 2)`). -/
theorem code3_7_gd_m12_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 7)
    let H := hgpComponents 1 2 (c code3_7_gd_m12PartA) (c code3_7_gd_m12PartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 1 2 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 1600 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 6 :=
  table2_code_bound (by decide) (by decide) code3_7_gd_m12IntA code3_7_gd_m12IntB
    code3_7_gd_m12PartA code3_7_gd_m12PartB rfl rfl 0 0
    [(0,0,3),(0,0,6),(0,1,0),(0,1,2),(0,1,3),(0,1,6)]
    [(0,1,0),(0,1,6),(0,3,0),(0,3,6),(0,5,0),(0,5,6),(0,7,0),(0,7,6),(0,9,0),(0,9,6)]
    6 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

/-- Table II Code 7 (`3_7_gd_m3`): `[[5800, ≥ 1600, ≤ 16]]` (`m = (3, 3)`). -/
theorem code3_7_gd_m3_params_and_distance :
    let c := componentProtograph2D (allOnesMatrix 3 7)
    let H := hgpComponents 3 3 (c code3_7_gd_m3PartA) (c code3_7_gd_m3PartB)
    let M := flatten2DMatrix (twoDimSCMatrixTB 3 3 10 10 H)
    IsStabilizerGroup (generatedGroup (fun i ↦ pauliOp (M i))) ∧
    2 ^ 1600 ≤ Module.finrank ℂ (stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) ∧
    0 < scMinDistance H 10 10 ∧ scMinDistance H 10 10 ≤ 16 :=
  table2_code_bound (by decide) (by decide) code3_7_gd_m3IntA code3_7_gd_m3IntB
    code3_7_gd_m3PartA code3_7_gd_m3PartB rfl rfl 0 0
    [(1,3,1),(1,8,1),(2,0,0),(2,5,0),(8,0,1),(8,5,1),(9,0,2),(9,1,2),(9,2,0),(9,2,5),(9,3,5),
     (9,5,2),(9,6,2),(9,7,0),(9,7,5),(9,8,5)]
    [(0,8,2),(0,9,6),(1,0,2),(1,8,2),(1,9,3),(2,0,1),(2,1,1),(2,8,1),(2,9,2),(3,1,4),(3,9,1),
     (4,0,5),(4,7,4),(4,9,4),(6,0,6),(6,2,2),(7,0,1),(7,8,1),(8,7,4),(9,2,0),(9,8,5),(9,9,4)]
    16 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))

/-- Bundled verification of all seven Table I (`[[7300, ≥ 2500]]`) `Minimum Distances (<=)`
entries (`10, 6, 12, 8, 6, 8, 20`, with Code 7 sharpened to `≤ 16` as in Fig. 9,
`SC_QLDPC_QuantumJournal.tex:1548-1553`). -/
theorem table1_min_distance_upper_bounds :
    scMinDistance (hgpComponents 2 2
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_uni_optPartA)
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_uni_optPartB)) 10 10 ≤ 10 ∧
    scMinDistance (hgpComponents 2 2
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_uni_iniPartA)
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_uni_iniPartB)) 10 10 ≤ 6 ∧
    scMinDistance (hgpComponents 2 2
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_optPartA)
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_optPartB)) 10 10 ≤ 12 ∧
    scMinDistance (hgpComponents 2 2
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_iniPartA)
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_iniPartB)) 10 10 ≤ 8 ∧
    scMinDistance (hgpComponents 1 1
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_m1PartA)
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_m1PartB)) 10 10 ≤ 6 ∧
    scMinDistance (hgpComponents 1 2
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_m12PartA)
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_m12PartB)) 10 10 ≤ 8 ∧
    scMinDistance (hgpComponents 3 3
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_m3PartA)
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_m3PartB)) 10 10 ≤ 16 ∧
    scMinDistance (hgpComponents 3 3
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_m3PartA)
      (componentProtograph2D (allOnesMatrix 3 8) code3_8_gd_m3PartB)) 10 10 ≤ 20 :=
  ⟨code3_8_uni_opt_params_and_distance.2.2.2, code3_8_uni_ini_params_and_distance.2.2.2,
   code3_8_gd_opt_params_and_distance.2.2.2, code3_8_gd_ini_params_and_distance.2.2.2,
   code3_8_gd_m1_params_and_distance.2.2.2, code3_8_gd_m12_params_and_distance.2.2.2,
   code3_8_gd_m3_params_and_distance.2.2.2.1, code3_8_gd_m3_params_and_distance.2.2.2.2⟩

/-- Bundled verification of all seven Table II (`[[5800, ≥ 1600]]`) `Minimum Distances (<=)`
entries (`10, 10, 14, 10, 8, 6, 16`). -/
theorem table2_min_distance_upper_bounds :
    scMinDistance (hgpComponents 2 2
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_uni_optPartA)
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_uni_optPartB)) 10 10 ≤ 10 ∧
    scMinDistance (hgpComponents 2 2
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_uni_iniPartA)
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_uni_iniPartB)) 10 10 ≤ 10 ∧
    scMinDistance (hgpComponents 2 2
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_gd_optPartA)
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_gd_optPartB)) 10 10 ≤ 14 ∧
    scMinDistance (hgpComponents 2 2
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_gd_iniPartA)
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_gd_iniPartB)) 10 10 ≤ 10 ∧
    scMinDistance (hgpComponents 1 1
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_gd_m1PartA)
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_gd_m1PartB)) 10 10 ≤ 8 ∧
    scMinDistance (hgpComponents 1 2
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_gd_m12PartA)
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_gd_m12PartB)) 10 10 ≤ 6 ∧
    scMinDistance (hgpComponents 3 3
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_gd_m3PartA)
      (componentProtograph2D (allOnesMatrix 3 7) code3_7_gd_m3PartB)) 10 10 ≤ 16 :=
  ⟨code3_7_uni_opt_params_and_distance.2.2.2, code3_7_uni_ini_params_and_distance.2.2.2,
   code3_7_gd_opt_params_and_distance.2.2.2, code3_7_gd_ini_params_and_distance.2.2.2,
   code3_7_gd_m1_params_and_distance.2.2.2, code3_7_gd_m12_params_and_distance.2.2.2,
   code3_7_gd_m3_params_and_distance.2.2.2⟩

end TableDistances

end Papers.arxiv_2305_00137
