module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v1), https://arxiv.org/abs/2305.05860v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.Fig3Spectra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Harmonic Cross-Hubs, Principal Cross-Hubs, and Persistence for Figure 3

Complete formal verification of the harmonic cross-hubs, Table `SI_harmonic-xcycles`, bottom
harmonic cross-hubness (`v^1_6` with `2 > √2`), principal cross-hubs, and spectral persistence
bars of `fig3Bicomplex` (`hodge.tex:169-172, 237, 311-316`, `tables/SI_harmonic-xcycles.tex`,
`tables/SI_principal_eigenvector.tex`).

## Main declarations

- `Papers.arxiv_2305_05860.isTopHarmonicCrossHub_fig3Bicomplex_iff`,
  `Papers.arxiv_2305_05860.topHarmonicCrossCluster_fig3Bicomplex_one`,
  `Papers.arxiv_2305_05860.topHarmonicCrossCluster_fig3Bicomplex_four`,
  `Papers.arxiv_2305_05860.isBotHarmonicCrossHub_fig3Bicomplex_iff`,
  `Papers.arxiv_2305_05860.botHarmonicCrossCluster_fig3Bicomplex_four`,
  `Papers.arxiv_2305_05860.botHarmonicCrossCluster_fig3Bicomplex_six`.
- `Papers.arxiv_2305_05860.fig3HarmonicOmega`,
  `Papers.arxiv_2305_05860.topCrossLaplacian_fig3HarmonicOmega_one_ne_zero`,
  `Papers.arxiv_2305_05860.topCrossHubnessLInf_fig3HarmonicOmega_one`,
  `Papers.arxiv_2305_05860.topCrossHubnessLInf_fig3HarmonicOmega_four`,
  `Papers.arxiv_2305_05860.topCrossHubnessL1_fig3HarmonicOmega_one`,
  `Papers.arxiv_2305_05860.topCrossHubnessL1_fig3HarmonicOmega_four`.
- `Papers.arxiv_2305_05860.fig3BotHarmonicBasis`,
  `Papers.arxiv_2305_05860.fig3BotHarmonicBasis_mem_ker`,
  `Papers.arxiv_2305_05860.orthonormal_fig3BotHarmonicBasis`,
  `Papers.arxiv_2305_05860.botCrossHubnessL1_fig3BotHarmonicBasis`,
  `Papers.arxiv_2305_05860.botCrossHubnessL1_fig3BotHarmonicBasis_six_gt_four`,
  `Papers.arxiv_2305_05860.botCrossHubnessLInf_fig3BotHarmonicBasis`,
  `Papers.arxiv_2305_05860.botCrossHubnessLInf_fig3BotHarmonicBasis_six_gt_four`.
- `Papers.arxiv_2305_05860.isTopPrincipalCrossHub_fig3Bicomplex_iff`,
  `Papers.arxiv_2305_05860.topSimpleCrossHubness_fig3Bicomplex_five_one`,
  `Papers.arxiv_2305_05860.isBotPrincipalCrossHub_fig3Bicomplex_iff`,
  `Papers.arxiv_2305_05860.botSimpleCrossHubness_fig3Bicomplex_four_six`,
  `Papers.arxiv_2305_05860.topSpectralPersistenceSet_fig3Bicomplex`,
  `Papers.arxiv_2305_05860.topSpectralPersistence_fig3Bicomplex`,
  `Papers.arxiv_2305_05860.botSpectralPersistenceSet_fig3Bicomplex`,
  `Papers.arxiv_2305_05860.botSpectralPersistence_fig3Bicomplex`.

## Source correspondence

- `hodge.tex:169-172`: top harmonic cross-hubs `{v^2_1, v^2_4}` with clusters
  `{v^1_0, v^1_1, v^1_2, v^1_4, v^1_6}` and `{v^1_4, v^1_6}`, and bottom harmonic cross-hubs
  `{v^1_4, v^1_6}` where `v^1_6` uniquely maximizes bottom harmonic cross-hubness (`2 > √2`).
- `tables/SI_harmonic-xcycles.tex`: tabulated 4-decimal harmonic vectors `ω_1, ω_2, ω_3`
  (`fig3HarmonicOmega`) and reported cross-hubness values for `v^2_1` and `v^2_4`.
- `hodge.tex:237, 311-316`, `tables/SI_principal_eigenvector.tex`: principal cross-hubs `v^2_1`
  (`√5`) and `v^1_6` (`2`), and Figure 4 spectral persistence counts `(4, 2, 1, 1, 0, 0)` and
  `(3, 2, 1, 1, 1, 0, 0, 0)`.

## Formalization Notes

- `tables/SI_harmonic-xcycles.tex:17` prints `-0.28721` alongside `-0.2872` in the second
  tabulated vector `ω_2`, leaving a `10⁻⁵` rounding residual
  (`topCrossLaplacian_fig3HarmonicOmega_one_ne_zero`).
- `hodge.tex:170–172` defines `L¹` cross-edge intensities, whereas `2.6177` (printed for `2.61761`)
  and `1.4070` match the `L∞` cross-edge intensity sums (`topCrossHubnessLInf_fig3HarmonicOmega_*`)
  rather than `L¹` (`3.68601` and `1.5490`).
- `hodge.tex:316` prints `2.2360` for `√5 = 2.236067977…`
  (`topSimpleCrossHubness_fig3Bicomplex_five_one`).
-/

public section

noncomputable section

open Finset Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_05860

/-! ### 1. Harmonic cross-hubs, Table `SI_harmonic-xcycles`, and bottom HCH (`hodge.tex:169-172`) -/

section Fig3HubsAndPersistence

/-- The bottom nodes of `fig3Bicomplex` that are top harmonic cross-hubs are precisely `v^2_1`
and `v^2_4` (`hodge.tex:169`). -/
theorem isTopHarmonicCrossHub_fig3Bicomplex_iff (v₂ : Fin 6) :
    IsTopHarmonicCrossHub fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) v₂ ↔
      v₂ = 1 ∨ v₂ = 4 := by
  rw [isTopHarmonicCrossHub_iff_two_le_card_connectedComponent, card_topFiber_comp_fig3]
  fin_cases v₂ <;> decide

/-- Top harmonic cross-cluster controlled by `v^2_1` is `{v^1_0, v^1_1, v^1_2, v^1_4, v^1_6}`
(`hodge.tex:170`). -/
theorem topHarmonicCrossCluster_fig3Bicomplex_one :
    topHarmonicCrossCluster fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 1 =
      (({0, 1, 2, 4, 6} : Finset (Fin 8)) : Set (Fin 8)) := by
  rw [topHarmonicCrossCluster_eq_topNeighborSet _ _ _
    ((isTopHarmonicCrossHub_fig3Bicomplex_iff 1).mpr (Or.inl rfl))]
  ext u
  rw [CrossBicomplex.mem_topNeighborSet_iff, mem_fig3Bicomplex_zero_zero_iff]
  fin_cases u <;> decide

/-- Top harmonic cross-cluster controlled by `v^2_4` is `{v^1_4, v^1_6}` (`hodge.tex:170`). -/
theorem topHarmonicCrossCluster_fig3Bicomplex_four :
    topHarmonicCrossCluster fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 4 =
      (({4, 6} : Finset (Fin 8)) : Set (Fin 8)) := by
  rw [topHarmonicCrossCluster_eq_topNeighborSet _ _ _
    ((isTopHarmonicCrossHub_fig3Bicomplex_iff 4).mpr (Or.inr rfl))]
  ext u
  rw [CrossBicomplex.mem_topNeighborSet_iff, mem_fig3Bicomplex_zero_zero_iff]
  fin_cases u <;> decide

/-- The top nodes of `fig3Bicomplex` that are bottom harmonic cross-hubs are precisely `v^1_4`
and `v^1_6` (`hodge.tex:172, 266`). -/
theorem isBotHarmonicCrossHub_fig3Bicomplex_iff (v₁ : Fin 8) :
    IsBotHarmonicCrossHub fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) v₁ ↔
      v₁ = 4 ∨ v₁ = 6 := by
  rw [isBotHarmonicCrossHub_iff_two_le_card_connectedComponent, card_botFiber_comp_fig3]
  fin_cases v₁ <;> decide

/-- Bottom harmonic cross-cluster controlled by `v^1_4` is `{v^2_1, v^2_4}`. -/
theorem botHarmonicCrossCluster_fig3Bicomplex_four :
    botHarmonicCrossCluster fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 4 =
      (({1, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
  rw [botHarmonicCrossCluster_eq_botNeighborSet _ _ _
    ((isBotHarmonicCrossHub_fig3Bicomplex_iff 4).mpr (Or.inl rfl))]
  ext v
  rw [CrossBicomplex.mem_botNeighborSet_iff, mem_fig3Bicomplex_zero_zero_iff]
  fin_cases v <;> decide

/-- Bottom harmonic cross-cluster controlled by `v^1_6` is `{v^2_1, v^2_2, v^2_4, v^2_5}`. -/
theorem botHarmonicCrossCluster_fig3Bicomplex_six :
    botHarmonicCrossCluster fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 6 =
      (({1, 2, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
  rw [botHarmonicCrossCluster_eq_botNeighborSet _ _ _
    ((isBotHarmonicCrossHub_fig3Bicomplex_iff 6).mpr (Or.inr rfl))]
  ext v
  rw [CrossBicomplex.mem_botNeighborSet_iff, mem_fig3Bicomplex_zero_zero_iff]
  fin_cases v <;> decide

/-- The three tabulated 4-decimal rounded vectors `ω_1, ω_2, ω_3` from
`tables/SI_harmonic-xcycles.tex`. Note that `fig3HarmonicOmega 1` (`ω_2`) prints `-0.28721` at
`[v^1_2; v^2_1]`, leaving a `10⁻⁵` rounding residual
(`topCrossLaplacian_fig3HarmonicOmega_one_ne_zero`). -/
@[expose] def fig3HarmonicOmega : Fin 3 →
    WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0
  | 0 => fig3FormVecEquiv.symm
      ![290 / 10000, 290 / 10000, 290 / 10000, 0, 7035 / 10000, -870 / 10000, 0, -7035 / 10000, 0]
  | 1 => fig3FormVecEquiv.symm
      ![-2872 / 10000, -2872 / 10000, -28721 / 100000, 0, 710 / 10000, 8616 / 10000, 0,
        -710 / 10000, 0]
  | 2 => fig3FormVecEquiv.symm
      ![2236 / 10000, 2236 / 10000, 2236 / 10000, -8944 / 10000, 0, 2236 / 10000, 0, 0, 0]

/-- Rounding discrepancy witness for `tables/SI_harmonic-xcycles.tex`: the tabulated vector
`fig3HarmonicOmega 1` (`ω_2`) satisfies `(L^T_{0,0} ω_2)_0 = -1 / 100000 ≠ 0`. -/
theorem topCrossLaplacian_fig3HarmonicOmega_one_ne_zero :
    topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0 (fig3HarmonicOmega 1) ≠ 0 := by
  intro h0
  have hval := congrArg (fun φ ↦ fig3FormVecEquiv φ 0) h0
  rw [fig3FormVecEquiv_topCrossLaplacian, fig3HarmonicOmega, fig3FormVecEquiv.apply_symm_apply,
    map_zero] at hval
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, sum_univ_nine, fig3TopLaplacianMat_apply,
    fig3TopLaplacianRows_def, Matrix.cons_val, Fin.isValue] at hval
  norm_num at hval

private theorem sup'_univ_fin3 (f : Fin 3 → ℝ) :
    (Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty f = max (f 0) (max (f 1) (f 2)) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · refine max_le (Finset.le_sup' f (Finset.mem_univ 0))
      (max_le (Finset.le_sup' f (Finset.mem_univ 1)) (Finset.le_sup' f (Finset.mem_univ 2)))

private theorem fig3_topFiber1_finsum
    (f : {v₁ : Fin 8 // ({v₁}, {(1 : Fin 6)}) ∈ fig3Bicomplex} → ℝ) :
    (∑ᶠ p : {v₁ : Fin 8 // ({v₁}, {(1 : Fin 6)}) ∈ fig3Bicomplex}, f p) =
      f ⟨0, (mem_fig3Bicomplex_zero_zero_iff 0 1).mpr (by decide)⟩ +
      f ⟨1, (mem_fig3Bicomplex_zero_zero_iff 1 1).mpr (by decide)⟩ +
      f ⟨2, (mem_fig3Bicomplex_zero_zero_iff 2 1).mpr (by decide)⟩ +
      f ⟨4, (mem_fig3Bicomplex_zero_zero_iff 4 1).mpr (by decide)⟩ +
      f ⟨6, (mem_fig3Bicomplex_zero_zero_iff 6 1).mpr (by decide)⟩ := by
  rw [finsum_eq_sum_of_fintype]
  let eqv : {v₁ : Fin 8 // ({v₁}, {(1 : Fin 6)}) ∈ fig3Bicomplex} ≃ Fin 5 :=
    { toFun := fun p ↦ if p.1 = 0 then 0 else if p.1 = 1 then 1 else
        if p.1 = 2 then 2 else if p.1 = 4 then 3 else 4
      invFun := fun k ↦ match k with
        | 0 => ⟨0, (mem_fig3Bicomplex_zero_zero_iff 0 1).mpr (by decide)⟩
        | 1 => ⟨1, (mem_fig3Bicomplex_zero_zero_iff 1 1).mpr (by decide)⟩
        | 2 => ⟨2, (mem_fig3Bicomplex_zero_zero_iff 2 1).mpr (by decide)⟩
        | 3 => ⟨4, (mem_fig3Bicomplex_zero_zero_iff 4 1).mpr (by decide)⟩
        | 4 => ⟨6, (mem_fig3Bicomplex_zero_zero_iff 6 1).mpr (by decide)⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        have hx := (mem_fig3Bicomplex_zero_zero_iff u 1).mp hu
        fin_cases u <;> revert hx <;> intro hx <;> first | contradiction | simp
      right_inv := fun k ↦ by fin_cases k <;> simp }
  rw [← Equiv.sum_comp eqv.symm, Fin.sum_univ_five]
  dsimp only [eqv, Equiv.coe_fn_symm_mk, Function.comp_def]

private theorem fig3_topFiber4_finsum
    (f : {v₁ : Fin 8 // ({v₁}, {(4 : Fin 6)}) ∈ fig3Bicomplex} → ℝ) :
    (∑ᶠ p : {v₁ : Fin 8 // ({v₁}, {(4 : Fin 6)}) ∈ fig3Bicomplex}, f p) =
      f ⟨4, (mem_fig3Bicomplex_zero_zero_iff 4 4).mpr (by decide)⟩ +
      f ⟨6, (mem_fig3Bicomplex_zero_zero_iff 6 4).mpr (by decide)⟩ := by
  rw [finsum_eq_sum_of_fintype]
  let eqv : {v₁ : Fin 8 // ({v₁}, {(4 : Fin 6)}) ∈ fig3Bicomplex} ≃ Fin 2 :=
    { toFun := fun p ↦ if p.1 = 4 then 0 else 1
      invFun := fun k ↦ if k = 0 then
        ⟨4, (mem_fig3Bicomplex_zero_zero_iff 4 4).mpr (by decide)⟩
        else ⟨6, (mem_fig3Bicomplex_zero_zero_iff 6 4).mpr (by decide)⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        have hx := (mem_fig3Bicomplex_zero_zero_iff u 4).mp hu
        fin_cases u <;> revert hx <;> intro hx <;> first | contradiction | simp
      right_inv := fun k ↦ by fin_cases k <;> simp }
  rw [← Equiv.sum_comp eqv.symm, Fin.sum_univ_two]
  dsimp only [eqv, Equiv.coe_fn_symm_mk, Function.comp_def]
  simp

private theorem fig3_botFiber4_finsum
    (f : {v₂ : Fin 6 // ({(4 : Fin 8)}, {v₂}) ∈ fig3Bicomplex} → ℝ) :
    (∑ᶠ p : {v₂ : Fin 6 // ({(4 : Fin 8)}, {v₂}) ∈ fig3Bicomplex}, f p) =
      f ⟨1, (mem_fig3Bicomplex_zero_zero_iff 4 1).mpr (by decide)⟩ +
      f ⟨4, (mem_fig3Bicomplex_zero_zero_iff 4 4).mpr (by decide)⟩ := by
  rw [finsum_eq_sum_of_fintype]
  let eqv : {v₂ : Fin 6 // ({(4 : Fin 8)}, {v₂}) ∈ fig3Bicomplex} ≃ Fin 2 :=
    { toFun := fun p ↦ if p.1 = 1 then 0 else 1
      invFun := fun k ↦ if k = 0 then
        ⟨1, (mem_fig3Bicomplex_zero_zero_iff 4 1).mpr (by decide)⟩
        else ⟨4, (mem_fig3Bicomplex_zero_zero_iff 4 4).mpr (by decide)⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        have hx := (mem_fig3Bicomplex_zero_zero_iff 4 v).mp hv
        fin_cases v <;> revert hx <;> intro hx <;> first | contradiction | simp
      right_inv := fun k ↦ by fin_cases k <;> simp }
  rw [← Equiv.sum_comp eqv.symm, Fin.sum_univ_two]
  dsimp only [eqv, Equiv.coe_fn_symm_mk, Function.comp_def]
  simp

private theorem fig3_botFiber6_finsum
    (f : {v₂ : Fin 6 // ({(6 : Fin 8)}, {v₂}) ∈ fig3Bicomplex} → ℝ) :
    (∑ᶠ p : {v₂ : Fin 6 // ({(6 : Fin 8)}, {v₂}) ∈ fig3Bicomplex}, f p) =
      f ⟨1, (mem_fig3Bicomplex_zero_zero_iff 6 1).mpr (by decide)⟩ +
      f ⟨2, (mem_fig3Bicomplex_zero_zero_iff 6 2).mpr (by decide)⟩ +
      f ⟨4, (mem_fig3Bicomplex_zero_zero_iff 6 4).mpr (by decide)⟩ +
      f ⟨5, (mem_fig3Bicomplex_zero_zero_iff 6 5).mpr (by decide)⟩ := by
  rw [finsum_eq_sum_of_fintype]
  let eqv : {v₂ : Fin 6 // ({(6 : Fin 8)}, {v₂}) ∈ fig3Bicomplex} ≃ Fin 4 :=
    { toFun := fun p ↦ if p.1 = 1 then 0 else if p.1 = 2 then 1 else if p.1 = 4 then 2 else 3
      invFun := fun k ↦ match k with
        | 0 => ⟨1, (mem_fig3Bicomplex_zero_zero_iff 6 1).mpr (by decide)⟩
        | 1 => ⟨2, (mem_fig3Bicomplex_zero_zero_iff 6 2).mpr (by decide)⟩
        | 2 => ⟨4, (mem_fig3Bicomplex_zero_zero_iff 6 4).mpr (by decide)⟩
        | 3 => ⟨5, (mem_fig3Bicomplex_zero_zero_iff 6 5).mpr (by decide)⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        have hx := (mem_fig3Bicomplex_zero_zero_iff 6 v).mp hv
        fin_cases v <;> revert hx <;> intro hx <;> first | contradiction | simp
      right_inv := fun k ↦ by fin_cases k <;> simp }
  rw [← Equiv.sum_comp eqv.symm, Fin.sum_univ_four]
  dsimp only [eqv, Equiv.coe_fn_symm_mk, Function.comp_def]

private theorem fig3_cell_eq_symm_idx (u : Fin 8) (v : Fin 6) (hmem : ({u}, {v}) ∈ fig3Bicomplex)
    (i : Fin 9) (hi : fig3CrossEdges[i] = (u, v)) :
    (fig3Bicomplex.cellZeroZeroEquiv).symm ⟨(u, v), hmem⟩ = fig3CellZeroZeroEquiv.symm i :=
  CrossBicomplex.Cell.ext (by
    change ({u}, {v}) = ({fig3CrossEdges[i].1}, {fig3CrossEdges[i].2})
    rw [hi])

/-- `L∞` harmonic cross-hubness of `v^2_1` on `fig3HarmonicOmega` is `2.61761`
(`tables/SI_harmonic-xcycles.tex:17`, printed as `2.6177`). -/
theorem topCrossHubnessLInf_fig3HarmonicOmega_one :
    topCrossHubnessLInf fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ_nonempty
      fig3HarmonicOmega 1 = 261761 / 100000 := by
  simp only [topCrossHubnessLInf_def, crossEdgeLInfIntensity_def]
  rw [fig3_topFiber1_finsum]
  rw [fig3_cell_eq_symm_idx 0 1 _ 0 rfl, fig3_cell_eq_symm_idx 1 1 _ 1 rfl,
    fig3_cell_eq_symm_idx 2 1 _ 2 rfl, fig3_cell_eq_symm_idx 4 1 _ 3 rfl,
    fig3_cell_eq_symm_idx 6 1 _ 5 rfl]
  simp only [sup'_univ_fin3, fig3HarmonicOmega, fig3FormVecEquiv_symm_apply]
  norm_num

/-- `L∞` harmonic cross-hubness of `v^2_4` on `fig3HarmonicOmega` is `1.4070`
(`tables/SI_harmonic-xcycles.tex:17`). -/
theorem topCrossHubnessLInf_fig3HarmonicOmega_four :
    topCrossHubnessLInf fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ_nonempty
      fig3HarmonicOmega 4 = 14070 / 10000 := by
  simp only [topCrossHubnessLInf_def, crossEdgeLInfIntensity_def]
  rw [fig3_topFiber4_finsum]
  rw [fig3_cell_eq_symm_idx 4 4 _ 4 rfl, fig3_cell_eq_symm_idx 6 4 _ 7 rfl]
  simp only [sup'_univ_fin3, fig3HarmonicOmega, fig3FormVecEquiv_symm_apply]
  norm_num

/-- True `L¹` harmonic cross-hubness of `v^2_1` on `fig3HarmonicOmega` is `3.68601`. -/
theorem topCrossHubnessL1_fig3HarmonicOmega_one :
    topCrossHubnessL1 fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ
      fig3HarmonicOmega 1 = 368601 / 100000 := by
  simp only [topCrossHubnessL1_def, crossEdgeL1Intensity_def]
  rw [fig3_topFiber1_finsum]
  rw [fig3_cell_eq_symm_idx 0 1 _ 0 rfl, fig3_cell_eq_symm_idx 1 1 _ 1 rfl,
    fig3_cell_eq_symm_idx 2 1 _ 2 rfl, fig3_cell_eq_symm_idx 4 1 _ 3 rfl,
    fig3_cell_eq_symm_idx 6 1 _ 5 rfl]
  simp only [Fin.sum_univ_three, fig3HarmonicOmega, fig3FormVecEquiv_symm_apply]
  norm_num

/-- True `L¹` harmonic cross-hubness of `v^2_4` on `fig3HarmonicOmega` is `1.5490`. -/
theorem topCrossHubnessL1_fig3HarmonicOmega_four :
    topCrossHubnessL1 fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ
      fig3HarmonicOmega 4 = 15490 / 10000 := by
  simp only [topCrossHubnessL1_def, crossEdgeL1Intensity_def]
  rw [fig3_topFiber4_finsum]
  rw [fig3_cell_eq_symm_idx 4 4 _ 4 rfl, fig3_cell_eq_symm_idx 6 4 _ 7 rfl]
  simp only [Fin.sum_univ_three, fig3HarmonicOmega, fig3FormVecEquiv_symm_apply]
  norm_num

/-- Exact orthonormal basis `{w_0 / √2, w_1 / 2}` of the bottom harmonic subspace `ker L^B_{0,0}`
on `fig3Bicomplex` (`hodge.tex:172`). -/
@[expose] def fig3BotHarmonicBasis : Fin 2 →
    WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0
  | 0 => (Real.sqrt 2)⁻¹ • fig3FormVecEquiv.symm (fig3BotEigVec 0)
  | 1 => ((2 : ℝ)⁻¹) • fig3FormVecEquiv.symm (fig3BotEigVec 1)

/-- Both vectors of `fig3BotHarmonicBasis` belong to `ker L^B_{0,0}` on `fig3Bicomplex`. -/
theorem fig3BotHarmonicBasis_mem_ker (i : Fin 2) :
    fig3BotHarmonicBasis i ∈ LinearMap.ker (botCrossLaplacian fig3Bicomplex
      fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap := by
  rw [← Module.End.eigenspace_zero]
  fin_cases i
  · exact Submodule.smul_mem _ _ (fig3BotEigVec_mem_eigenspace 0)
  · exact Submodule.smul_mem _ _ (fig3BotEigVec_mem_eigenspace 1)

/-- `fig3BotHarmonicBasis` is orthonormal in `WeightedCrossForm fig3Bicomplex`. -/
theorem orthonormal_fig3BotHarmonicBasis : Orthonormal ℝ fig3BotHarmonicBasis := by
  classical
  let _ := Fintype.ofFinite (fig3Bicomplex.Cell 0 0)
  rw [orthonormal_iff_ite]
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  intro i j
  rw [WeightedCrossForm.inner_eq_sum, ← Equiv.sum_comp fig3CellZeroZeroEquiv.symm, sum_univ_nine]
  simp only [CrossBicomplex.unitWeight_apply, one_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [fig3BotHarmonicBasis, WeightedCrossForm.smul_apply, fig3FormVecEquiv_symm_apply,
      fig3BotEigVec_eq, Matrix.cons_val, Fin.isValue] <;>
    ring_nf <;> norm_num

/-- Exact bottom `L¹` harmonic cross-hubness of `v^1_4` and `v^1_6` (`√2` and `2`, `hodge.tex:172`).
-/
theorem botCrossHubnessL1_fig3BotHarmonicBasis :
    botCrossHubnessL1 fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ
        fig3BotHarmonicBasis 4 = Real.sqrt 2 ∧
      botCrossHubnessL1 fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ
        fig3BotHarmonicBasis 6 = 2 := by
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hsq2
  have hmul2 : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    rw [mul_inv_eq_iff_eq_mul₀ hsq2.ne']
    exact (Real.mul_self_sqrt (by norm_num)).symm
  constructor
  · simp only [botCrossHubnessL1_def, crossEdgeL1Intensity_def]
    rw [fig3_botFiber4_finsum, fig3_cell_eq_symm_idx 4 1 _ 3 rfl,
      fig3_cell_eq_symm_idx 4 4 _ 4 rfl]
    simp only [Fin.sum_univ_two, fig3BotHarmonicBasis, WeightedCrossForm.smul_apply,
      fig3FormVecEquiv_symm_apply, fig3BotEigVec_eq, Matrix.cons_val, Fin.isValue,
      mul_zero, mul_one, mul_neg, abs_zero, abs_neg, add_zero]
    rw [abs_of_pos hsq2_pos, ← two_mul, hmul2]
  · simp only [botCrossHubnessL1_def, crossEdgeL1Intensity_def]
    rw [fig3_botFiber6_finsum, fig3_cell_eq_symm_idx 6 1 _ 5 rfl,
      fig3_cell_eq_symm_idx 6 2 _ 6 rfl, fig3_cell_eq_symm_idx 6 4 _ 7 rfl,
      fig3_cell_eq_symm_idx 6 5 _ 8 rfl]
    simp only [Fin.sum_univ_two, fig3BotHarmonicBasis, WeightedCrossForm.smul_apply,
      fig3FormVecEquiv_symm_apply, fig3BotEigVec_eq, Matrix.cons_val, Fin.isValue]
    norm_num

/-- `v^1_6` has strictly highest bottom `L¹` harmonic cross-hubness (`2 > √2`, `hodge.tex:172`). -/
theorem botCrossHubnessL1_fig3BotHarmonicBasis_six_gt_four :
    botCrossHubnessL1 fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ
        fig3BotHarmonicBasis 4 <
      botCrossHubnessL1 fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ
        fig3BotHarmonicBasis 6 := by
  rw [botCrossHubnessL1_fig3BotHarmonicBasis.1, botCrossHubnessL1_fig3BotHarmonicBasis.2,
    Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem sup'_univ_fin2 (f : Fin 2 → ℝ) :
    (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

/-- Exact bottom `L∞` harmonic cross-hubness of `v^1_4` and `v^1_6` (`√2` and `2`, `hodge.tex:172`).
-/
theorem botCrossHubnessLInf_fig3BotHarmonicBasis :
    botCrossHubnessLInf fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ_nonempty
        fig3BotHarmonicBasis 4 = Real.sqrt 2 ∧
      botCrossHubnessLInf fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ_nonempty
        fig3BotHarmonicBasis 6 = 2 := by
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hsq2
  have hmul2 : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    rw [mul_inv_eq_iff_eq_mul₀ hsq2.ne']
    exact (Real.mul_self_sqrt (by norm_num)).symm
  constructor
  · simp only [botCrossHubnessLInf_def, crossEdgeLInfIntensity_def]
    rw [fig3_botFiber4_finsum, fig3_cell_eq_symm_idx 4 1 _ 3 rfl,
      fig3_cell_eq_symm_idx 4 4 _ 4 rfl]
    simp only [sup'_univ_fin2, fig3BotHarmonicBasis, WeightedCrossForm.smul_apply,
      fig3FormVecEquiv_symm_apply, fig3BotEigVec_eq, Matrix.cons_val, Fin.isValue,
      mul_zero, mul_one, mul_neg, abs_zero, abs_neg]
    rw [abs_of_pos hsq2_pos, max_eq_left hsq2_pos.le, ← two_mul, hmul2]
  · simp only [botCrossHubnessLInf_def, crossEdgeLInfIntensity_def]
    rw [fig3_botFiber6_finsum, fig3_cell_eq_symm_idx 6 1 _ 5 rfl,
      fig3_cell_eq_symm_idx 6 2 _ 6 rfl, fig3_cell_eq_symm_idx 6 4 _ 7 rfl,
      fig3_cell_eq_symm_idx 6 5 _ 8 rfl]
    simp only [sup'_univ_fin2, fig3BotHarmonicBasis, WeightedCrossForm.smul_apply,
      fig3FormVecEquiv_symm_apply, fig3BotEigVec_eq, Matrix.cons_val, Fin.isValue]
    norm_num

/-- `v^1_6` has strictly highest bottom `L∞` harmonic cross-hubness (`2 > √2`, `hodge.tex:172`). -/
theorem botCrossHubnessLInf_fig3BotHarmonicBasis_six_gt_four :
    botCrossHubnessLInf fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ_nonempty
        fig3BotHarmonicBasis 4 <
      botCrossHubnessLInf fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) Finset.univ_nonempty
        fig3BotHarmonicBasis 6 := by
  rw [botCrossHubnessLInf_fig3BotHarmonicBasis.1, botCrossHubnessLInf_fig3BotHarmonicBasis.2,
    Real.sqrt_lt' (by norm_num)]
  norm_num

/-! ### 2. Principal cross-hubs and spectral persistence (`hodge.tex:237, 311-316`) -/

private theorem fig3Top_eigenspace_five_eq_span
    {φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0}
    (hφ : φ ∈ Module.End.eigenspace (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap 5) :
    ∃ r : ℝ, φ = r • fig3FormVecEquiv.symm (fig3TopEigVec 8) := by
  refine ⟨fig3TopCoord (fig3FormVecEquiv φ) 8, ?_⟩
  apply fig3FormVecEquiv.injective
  have hc0 : fig3TopCoord (fig3FormVecEquiv φ) 0 = 0 :=
    fig3TopCoord_eq_zero_of_ne hφ 0 (by simp [fig3TopEigVal_eq])
  have hc1 : fig3TopCoord (fig3FormVecEquiv φ) 1 = 0 :=
    fig3TopCoord_eq_zero_of_ne hφ 1 (by simp [fig3TopEigVal_eq])
  have hc2 : fig3TopCoord (fig3FormVecEquiv φ) 2 = 0 :=
    fig3TopCoord_eq_zero_of_ne hφ 2 (by simp [fig3TopEigVal_eq])
  have hc3 : fig3TopCoord (fig3FormVecEquiv φ) 3 = 0 :=
    fig3TopCoord_eq_zero_of_ne hφ 3 (by simp [fig3TopEigVal_eq])
  have hc4 : fig3TopCoord (fig3FormVecEquiv φ) 4 = 0 :=
    fig3TopCoord_eq_zero_of_ne hφ 4 (by simp [fig3TopEigVal_eq])
  have hc5 : fig3TopCoord (fig3FormVecEquiv φ) 5 = 0 :=
    fig3TopCoord_eq_zero_of_ne hφ 5 (by simp [fig3TopEigVal_eq])
  have hc6 : fig3TopCoord (fig3FormVecEquiv φ) 6 = 0 :=
    fig3TopCoord_eq_zero_of_ne hφ 6 (by simp [fig3TopEigVal_eq])
  have hc7 : fig3TopCoord (fig3FormVecEquiv φ) 7 = 0 :=
    fig3TopCoord_eq_zero_of_ne hφ 7 (by simp [fig3TopEigVal_eq])
  rw [map_smul, fig3FormVecEquiv.apply_symm_apply]
  conv_lhs => rw [fig3TopEigVec_decomp (fig3FormVecEquiv φ), sum_univ_nine]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  simp

private theorem fig3Bot_eigenspace_four_eq_span
    {φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0}
    (hφ : φ ∈ Module.End.eigenspace (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap 4) :
    ∃ r : ℝ, φ = r • fig3FormVecEquiv.symm (fig3BotEigVec 8) := by
  refine ⟨fig3BotCoord (fig3FormVecEquiv φ) 8, ?_⟩
  apply fig3FormVecEquiv.injective
  have hc0 : fig3BotCoord (fig3FormVecEquiv φ) 0 = 0 :=
    fig3BotCoord_eq_zero_of_ne hφ 0 (by simp [fig3BotEigVal_eq])
  have hc1 : fig3BotCoord (fig3FormVecEquiv φ) 1 = 0 :=
    fig3BotCoord_eq_zero_of_ne hφ 1 (by simp [fig3BotEigVal_eq])
  have hc2 : fig3BotCoord (fig3FormVecEquiv φ) 2 = 0 :=
    fig3BotCoord_eq_zero_of_ne hφ 2 (by simp [fig3BotEigVal_eq])
  have hc3 : fig3BotCoord (fig3FormVecEquiv φ) 3 = 0 :=
    fig3BotCoord_eq_zero_of_ne hφ 3 (by simp [fig3BotEigVal_eq])
  have hc4 : fig3BotCoord (fig3FormVecEquiv φ) 4 = 0 :=
    fig3BotCoord_eq_zero_of_ne hφ 4 (by simp [fig3BotEigVal_eq])
  have hc5 : fig3BotCoord (fig3FormVecEquiv φ) 5 = 0 :=
    fig3BotCoord_eq_zero_of_ne hφ 5 (by simp [fig3BotEigVal_eq])
  have hc6 : fig3BotCoord (fig3FormVecEquiv φ) 6 = 0 :=
    fig3BotCoord_eq_zero_of_ne hφ 6 (by simp [fig3BotEigVal_eq])
  have hc7 : fig3BotCoord (fig3FormVecEquiv φ) 7 = 0 :=
    fig3BotCoord_eq_zero_of_ne hφ 7 (by simp [fig3BotEigVal_eq])
  rw [map_smul, fig3FormVecEquiv.apply_symm_apply]
  conv_lhs => rw [fig3BotEigVec_decomp (fig3FormVecEquiv φ), sum_univ_nine]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  simp

private theorem fig3_isTopSCH_iff (μ : ℝ) (v₂ : Fin 6) :
    IsTopSpectralCrossHub fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) μ v₂ ↔
      (μ = 0 ∧ (v₂ = 1 ∨ v₂ = 4)) ∨
      (μ = 1 ∧ (v₂ = 1 ∨ v₂ = 2 ∨ v₂ = 5)) ∨
      (μ = 2 ∧ v₂ = 4) ∨
      (μ = 3 ∧ v₂ = 1) ∨
      (μ = 5 ∧ v₂ = 1) := by
  constructor
  · rintro ⟨φ, hφ, v₁, hmem, hne⟩
    have hμ_eig : Module.End.HasEigenvalue (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap μ :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨hφ, fun h0 ↦ hne (by rw [h0]; rfl)⟩
    have hx := (mem_fig3Bicomplex_zero_zero_iff v₁ v₂).mp hmem
    have hvec := fig3TopEigVec_decomp (fig3FormVecEquiv φ)
    rcases (hasEigenvalue_topCrossLaplacian_fig3_iff μ).mp hμ_eig with rfl | rfl | rfl | rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      exact (isTopHarmonicCrossHub_fig3Bicomplex_iff v₂).mp ⟨φ, hφ, v₁, hmem, hne⟩
    · right; left; refine ⟨rfl, ?_⟩
      by_contra hv₂
      have hv₂' : v₂ = 0 ∨ v₂ = 3 ∨ v₂ = 4 := by fin_cases v₂ <;> simp at hv₂ ⊢
      have hc0 := fig3TopCoord_eq_zero_of_ne hφ 0 (by simp [fig3TopEigVal_eq])
      have hc1 := fig3TopCoord_eq_zero_of_ne hφ 1 (by simp [fig3TopEigVal_eq])
      have hc2 := fig3TopCoord_eq_zero_of_ne hφ 2 (by simp [fig3TopEigVal_eq])
      have hc6 := fig3TopCoord_eq_zero_of_ne hφ 6 (by simp [fig3TopEigVal_eq])
      have hc7 := fig3TopCoord_eq_zero_of_ne hφ 7 (by simp [fig3TopEigVal_eq])
      have hc8 := fig3TopCoord_eq_zero_of_ne hφ 8 (by simp [fig3TopEigVal_eq])
      fin_cases v₁ <;> fin_cases v₂ <;> revert hx hv₂' <;> intro hx hv₂' <;>
        first
        | contradiction
        | (exfalso; apply hne
           first
           | rw [fig3_cell_eq_symm_idx _ _ hmem 4 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 7 rfl]
           rw [← fig3FormVecEquiv_apply]
           rw [hvec, sum_univ_nine, hc0, hc1, hc2, hc6, hc7, hc8]
           simp [fig3TopEigVec_eq])
    · right; right; left; refine ⟨rfl, ?_⟩
      by_contra hv₂
      have hc0 := fig3TopCoord_eq_zero_of_ne hφ 0 (by simp [fig3TopEigVal_eq])
      have hc1 := fig3TopCoord_eq_zero_of_ne hφ 1 (by simp [fig3TopEigVal_eq])
      have hc2 := fig3TopCoord_eq_zero_of_ne hφ 2 (by simp [fig3TopEigVal_eq])
      have hc3 := fig3TopCoord_eq_zero_of_ne hφ 3 (by simp [fig3TopEigVal_eq])
      have hc4 := fig3TopCoord_eq_zero_of_ne hφ 4 (by simp [fig3TopEigVal_eq])
      have hc5 := fig3TopCoord_eq_zero_of_ne hφ 5 (by simp [fig3TopEigVal_eq])
      have hc7 := fig3TopCoord_eq_zero_of_ne hφ 7 (by simp [fig3TopEigVal_eq])
      have hc8 := fig3TopCoord_eq_zero_of_ne hφ 8 (by simp [fig3TopEigVal_eq])
      have hidx : ∀ i : Fin 9, i ≠ 4 → i ≠ 7 → fig3FormVecEquiv φ i = 0 := by
        intro i hi4 hi7
        rw [hvec, sum_univ_nine, hc0, hc1, hc2, hc3, hc4, hc5, hc7, hc8]
        fin_cases i <;>
          first | exact absurd rfl hi4 | exact absurd rfl hi7 | simp [fig3TopEigVec_eq]
      obtain ⟨i, hi⟩ := fig3CellZeroZeroEquiv.symm.surjective
        ((fig3Bicomplex.cellZeroZeroEquiv).symm ⟨(v₁, v₂), hmem⟩)
      have hpair : fig3CrossEdges[i] = (v₁, v₂) := by
        have hval := congrArg (fun c ↦ c.1) hi
        change ({fig3CrossEdges[i].1}, {fig3CrossEdges[i].2}) = ({v₁}, {v₂}) at hval
        exact Prod.ext (Finset.singleton_injective (congrArg Prod.fst hval))
          (Finset.singleton_injective (congrArg Prod.snd hval))
      have hi4 : i ≠ 4 := fun h ↦ hv₂ (by subst h; exact (congrArg Prod.snd hpair).symm)
      have hi7 : i ≠ 7 := fun h ↦ hv₂ (by subst h; exact (congrArg Prod.snd hpair).symm)
      exact hne (by rw [← hi, ← fig3FormVecEquiv_apply]; exact hidx i hi4 hi7)
    · right; right; right; left; refine ⟨rfl, ?_⟩
      by_contra hv₂
      have hc0 := fig3TopCoord_eq_zero_of_ne hφ 0 (by simp [fig3TopEigVal_eq])
      have hc1 := fig3TopCoord_eq_zero_of_ne hφ 1 (by simp [fig3TopEigVal_eq])
      have hc2 := fig3TopCoord_eq_zero_of_ne hφ 2 (by simp [fig3TopEigVal_eq])
      have hc3 := fig3TopCoord_eq_zero_of_ne hφ 3 (by simp [fig3TopEigVal_eq])
      have hc4 := fig3TopCoord_eq_zero_of_ne hφ 4 (by simp [fig3TopEigVal_eq])
      have hc5 := fig3TopCoord_eq_zero_of_ne hφ 5 (by simp [fig3TopEigVal_eq])
      have hc6 := fig3TopCoord_eq_zero_of_ne hφ 6 (by simp [fig3TopEigVal_eq])
      have hc8 := fig3TopCoord_eq_zero_of_ne hφ 8 (by simp [fig3TopEigVal_eq])
      have hidx : ∀ i : Fin 9, i ≠ 0 → i ≠ 1 → i ≠ 2 → fig3FormVecEquiv φ i = 0 := by
        intro i hi0 hi1 hi2
        rw [hvec, sum_univ_nine, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc8]
        fin_cases i <;>
          first | exact absurd rfl hi0 | exact absurd rfl hi1 | exact absurd rfl hi2 |
            simp [fig3TopEigVec_eq]
      obtain ⟨i, hi⟩ := fig3CellZeroZeroEquiv.symm.surjective
        ((fig3Bicomplex.cellZeroZeroEquiv).symm ⟨(v₁, v₂), hmem⟩)
      have hpair : fig3CrossEdges[i] = (v₁, v₂) := by
        have hval := congrArg (fun c ↦ c.1) hi
        change ({fig3CrossEdges[i].1}, {fig3CrossEdges[i].2}) = ({v₁}, {v₂}) at hval
        exact Prod.ext (Finset.singleton_injective (congrArg Prod.fst hval))
          (Finset.singleton_injective (congrArg Prod.snd hval))
      have hi0 : i ≠ 0 := fun h ↦ hv₂ (by subst h; exact (congrArg Prod.snd hpair).symm)
      have hi1 : i ≠ 1 := fun h ↦ hv₂ (by subst h; exact (congrArg Prod.snd hpair).symm)
      have hi2 : i ≠ 2 := fun h ↦ hv₂ (by subst h; exact (congrArg Prod.snd hpair).symm)
      exact hne (by rw [← hi, ← fig3FormVecEquiv_apply]; exact hidx i hi0 hi1 hi2)
    · right; right; right; right; refine ⟨rfl, ?_⟩
      obtain ⟨r, rfl⟩ := fig3Top_eigenspace_five_eq_span hφ
      by_contra hv₂
      fin_cases v₁ <;> fin_cases v₂ <;> revert hx hv₂ <;> intro hx hv₂ <;>
        first
        | contradiction
        | (exfalso; apply hne
           first
           | rw [fig3_cell_eq_symm_idx _ _ hmem 4 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 6 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 7 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 8 rfl]
           simp [fig3FormVecEquiv_symm_apply, fig3TopEigVec_eq])
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases hv with rfl | rfl
      · exact ⟨fig3FormVecEquiv.symm (fig3TopEigVec 1), fig3TopEigVec_mem_eigenspace 1, 0,
          (mem_fig3Bicomplex_zero_zero_iff 0 1).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 0 1 _ 0 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3TopEigVec_eq]⟩
      · exact ⟨fig3FormVecEquiv.symm (fig3TopEigVec 0), fig3TopEigVec_mem_eigenspace 0, 4,
          (mem_fig3Bicomplex_zero_zero_iff 4 4).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 4 4 _ 4 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3TopEigVec_eq]⟩
    · rcases hv with rfl | rfl | rfl
      · exact ⟨fig3FormVecEquiv.symm (fig3TopEigVec 5), fig3TopEigVec_mem_eigenspace 5, 0,
          (mem_fig3Bicomplex_zero_zero_iff 0 1).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 0 1 _ 0 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3TopEigVec_eq]⟩
      · exact ⟨fig3FormVecEquiv.symm (fig3TopEigVec 3), fig3TopEigVec_mem_eigenspace 3, 6,
          (mem_fig3Bicomplex_zero_zero_iff 6 2).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 6 2 _ 6 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3TopEigVec_eq]⟩
      · exact ⟨fig3FormVecEquiv.symm (fig3TopEigVec 4), fig3TopEigVec_mem_eigenspace 4, 6,
          (mem_fig3Bicomplex_zero_zero_iff 6 5).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 6 5 _ 8 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3TopEigVec_eq]⟩
    · exact ⟨fig3FormVecEquiv.symm (fig3TopEigVec 6), fig3TopEigVec_mem_eigenspace 6, 4,
        (mem_fig3Bicomplex_zero_zero_iff 4 4).mpr (by decide), by
        rw [fig3_cell_eq_symm_idx 4 4 _ 4 rfl, fig3FormVecEquiv_symm_apply]
        simp [fig3TopEigVec_eq]⟩
    · exact ⟨fig3FormVecEquiv.symm (fig3TopEigVec 7), fig3TopEigVec_mem_eigenspace 7, 0,
        (mem_fig3Bicomplex_zero_zero_iff 0 1).mpr (by decide), by
        rw [fig3_cell_eq_symm_idx 0 1 _ 0 rfl, fig3FormVecEquiv_symm_apply]
        simp [fig3TopEigVec_eq]⟩
    · exact ⟨fig3FormVecEquiv.symm (fig3TopEigVec 8), fig3TopEigVec_mem_eigenspace 8, 0,
        (mem_fig3Bicomplex_zero_zero_iff 0 1).mpr (by decide), by
        rw [fig3_cell_eq_symm_idx 0 1 _ 0 rfl, fig3FormVecEquiv_symm_apply]
        simp [fig3TopEigVec_eq]⟩

private theorem fig3_isBotSCH_iff (μ : ℝ) (v₁ : Fin 8) :
    IsBotSpectralCrossHub fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) μ v₁ ↔
      (μ = 0 ∧ (v₁ = 4 ∨ v₁ = 6)) ∨
      (μ = 1 ∧ (v₁ = 0 ∨ v₁ = 1 ∨ v₁ = 2)) ∨
      (μ = 2 ∧ (v₁ = 4 ∨ v₁ = 6)) ∨
      (μ = 4 ∧ v₁ = 6) := by
  constructor
  · rintro ⟨φ, hφ, v₂, hmem, hne⟩
    have hμ_eig : Module.End.HasEigenvalue (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap μ :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨hφ, fun h0 ↦ hne (by rw [h0]; rfl)⟩
    have hx := (mem_fig3Bicomplex_zero_zero_iff v₁ v₂).mp hmem
    have hvec := fig3BotEigVec_decomp (fig3FormVecEquiv φ)
    rcases (hasEigenvalue_botCrossLaplacian_fig3_iff μ).mp hμ_eig with rfl | rfl | rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      exact (isBotHarmonicCrossHub_fig3Bicomplex_iff v₁).mp ⟨φ, hφ, v₂, hmem, hne⟩
    · right; left; refine ⟨rfl, ?_⟩
      by_contra hv₁
      have hv₁' : v₁ = 3 ∨ v₁ = 4 ∨ v₁ = 5 ∨ v₁ = 6 ∨ v₁ = 7 := by
        fin_cases v₁ <;> simp at hv₁ ⊢
      have hc0 := fig3BotCoord_eq_zero_of_ne hφ 0 (by simp [fig3BotEigVal_eq])
      have hc1 := fig3BotCoord_eq_zero_of_ne hφ 1 (by simp [fig3BotEigVal_eq])
      have hc5 := fig3BotCoord_eq_zero_of_ne hφ 5 (by simp [fig3BotEigVal_eq])
      have hc6 := fig3BotCoord_eq_zero_of_ne hφ 6 (by simp [fig3BotEigVal_eq])
      have hc7 := fig3BotCoord_eq_zero_of_ne hφ 7 (by simp [fig3BotEigVal_eq])
      have hc8 := fig3BotCoord_eq_zero_of_ne hφ 8 (by simp [fig3BotEigVal_eq])
      fin_cases v₁ <;> fin_cases v₂ <;> revert hx hv₁' <;> intro hx hv₁' <;>
        first
        | contradiction
        | (exfalso; apply hne
           first
           | rw [fig3_cell_eq_symm_idx _ _ hmem 3 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 4 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 5 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 6 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 7 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 8 rfl]
           rw [← fig3FormVecEquiv_apply]
           rw [hvec, sum_univ_nine, hc0, hc1, hc5, hc6, hc7, hc8]
           simp [fig3BotEigVec_eq])
    · right; right; left; refine ⟨rfl, ?_⟩
      by_contra hv₁
      have hc0 := fig3BotCoord_eq_zero_of_ne hφ 0 (by simp [fig3BotEigVal_eq])
      have hc1 := fig3BotCoord_eq_zero_of_ne hφ 1 (by simp [fig3BotEigVal_eq])
      have hc2 := fig3BotCoord_eq_zero_of_ne hφ 2 (by simp [fig3BotEigVal_eq])
      have hc3 := fig3BotCoord_eq_zero_of_ne hφ 3 (by simp [fig3BotEigVal_eq])
      have hc4 := fig3BotCoord_eq_zero_of_ne hφ 4 (by simp [fig3BotEigVal_eq])
      have hc8 := fig3BotCoord_eq_zero_of_ne hφ 8 (by simp [fig3BotEigVal_eq])
      have hidx : ∀ i : Fin 9, i = 0 ∨ i = 1 ∨ i = 2 → fig3FormVecEquiv φ i = 0 := by
        intro i hi
        rw [hvec, sum_univ_nine, hc0, hc1, hc2, hc3, hc4, hc8]
        rcases hi with rfl | rfl | rfl <;> simp [fig3BotEigVec_eq]
      obtain ⟨i, hi⟩ := fig3CellZeroZeroEquiv.symm.surjective
        ((fig3Bicomplex.cellZeroZeroEquiv).symm ⟨(v₁, v₂), hmem⟩)
      have hpair : fig3CrossEdges[i] = (v₁, v₂) := by
        have hval := congrArg (fun c ↦ c.1) hi
        change ({fig3CrossEdges[i].1}, {fig3CrossEdges[i].2}) = ({v₁}, {v₂}) at hval
        exact Prod.ext (Finset.singleton_injective (congrArg Prod.fst hval))
          (Finset.singleton_injective (congrArg Prod.snd hval))
      have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd (Or.inl (congrArg Prod.fst hpair).symm) hv₁
        · exact absurd (Or.inl (congrArg Prod.fst hpair).symm) hv₁
        · exact absurd (Or.inr (congrArg Prod.fst hpair).symm) hv₁
        · exact absurd (Or.inr (congrArg Prod.fst hpair).symm) hv₁
        · exact absurd (Or.inr (congrArg Prod.fst hpair).symm) hv₁
        · exact absurd (Or.inr (congrArg Prod.fst hpair).symm) hv₁
      exact hne (by rw [← hi, ← fig3FormVecEquiv_apply]; exact hidx i hi012)
    · right; right; right; refine ⟨rfl, ?_⟩
      obtain ⟨r, rfl⟩ := fig3Bot_eigenspace_four_eq_span hφ
      by_contra hv₁
      fin_cases v₁ <;> fin_cases v₂ <;> revert hx hv₁ <;> intro hx hv₁ <;>
        first
        | contradiction
        | (exfalso; apply hne
           first
           | rw [fig3_cell_eq_symm_idx _ _ hmem 0 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 1 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 2 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 3 rfl]
           | rw [fig3_cell_eq_symm_idx _ _ hmem 4 rfl]
           simp [fig3FormVecEquiv_symm_apply, fig3BotEigVec_eq])
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, rfl⟩)
    · rcases hv with rfl | rfl
      · exact ⟨fig3FormVecEquiv.symm (fig3BotEigVec 0), fig3BotEigVec_mem_eigenspace 0, 1,
          (mem_fig3Bicomplex_zero_zero_iff 4 1).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 4 1 _ 3 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3BotEigVec_eq]⟩
      · exact ⟨fig3FormVecEquiv.symm (fig3BotEigVec 1), fig3BotEigVec_mem_eigenspace 1, 1,
          (mem_fig3Bicomplex_zero_zero_iff 6 1).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 6 1 _ 5 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3BotEigVec_eq]⟩
    · rcases hv with rfl | rfl | rfl
      · exact ⟨fig3FormVecEquiv.symm (fig3BotEigVec 2), fig3BotEigVec_mem_eigenspace 2, 1,
          (mem_fig3Bicomplex_zero_zero_iff 0 1).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 0 1 _ 0 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3BotEigVec_eq]⟩
      · exact ⟨fig3FormVecEquiv.symm (fig3BotEigVec 3), fig3BotEigVec_mem_eigenspace 3, 1,
          (mem_fig3Bicomplex_zero_zero_iff 1 1).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 1 1 _ 1 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3BotEigVec_eq]⟩
      · exact ⟨fig3FormVecEquiv.symm (fig3BotEigVec 4), fig3BotEigVec_mem_eigenspace 4, 1,
          (mem_fig3Bicomplex_zero_zero_iff 2 1).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 2 1 _ 2 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3BotEigVec_eq]⟩
    · rcases hv with rfl | rfl
      · exact ⟨fig3FormVecEquiv.symm (fig3BotEigVec 5), fig3BotEigVec_mem_eigenspace 5, 1,
          (mem_fig3Bicomplex_zero_zero_iff 4 1).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 4 1 _ 3 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3BotEigVec_eq]⟩
      · exact ⟨fig3FormVecEquiv.symm (fig3BotEigVec 6), fig3BotEigVec_mem_eigenspace 6, 1,
          (mem_fig3Bicomplex_zero_zero_iff 6 1).mpr (by decide), by
          rw [fig3_cell_eq_symm_idx 6 1 _ 5 rfl, fig3FormVecEquiv_symm_apply]
          simp [fig3BotEigVec_eq]⟩
    · exact ⟨fig3FormVecEquiv.symm (fig3BotEigVec 8), fig3BotEigVec_mem_eigenspace 8, 1,
        (mem_fig3Bicomplex_zero_zero_iff 6 1).mpr (by decide), by
        rw [fig3_cell_eq_symm_idx 6 1 _ 5 rfl, fig3FormVecEquiv_symm_apply]
        simp [fig3BotEigVec_eq]⟩

/-- The unique top principal cross-hub (PCH) of `fig3Bicomplex` is `v^2_1`
(`hodge.tex:316`). -/
theorem isTopPrincipalCrossHub_fig3Bicomplex_iff (v₂ : Fin 6) :
    IsTopPrincipalCrossHub fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) v₂ ↔ v₂ = 1 := by
  rw [isTopPrincipalCrossHub_def, topMaxEigenvalue_fig3Bicomplex, fig3_isTopSCH_iff]
  fin_cases v₂ <;> norm_num

/-- Principal cross-hubness of `v^2_1` at `\lambda^T_{\max} = 5` is `\sqrt{5}` (`\approx 2.2360`,
`hodge.tex:316`, `tables/SI_principal_eigenvector.tex`). -/
theorem topSimpleCrossHubness_fig3Bicomplex_five_one :
    topSimpleCrossHubness fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 5 1 = Real.sqrt 5 := by
  classical
  let ψ0 := fig3FormVecEquiv.symm (fig3TopEigVec 8)
  have hψ0_eig : ψ0 ∈ Module.End.eigenspace
      (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap 5 :=
    fig3TopEigVec_mem_eigenspace 8
  have hdim : Module.finrank ℝ
      (Module.End.eigenspace (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap 5) = 1 := by
    rw [finrank_eq_one_iff']
    refine ⟨⟨ψ0, hψ0_eig⟩, ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
    · intro h0
      have hcoord := congrArg (fun x ↦ fig3FormVecEquiv x.1 0) h0
      simp only [ZeroMemClass.coe_zero, map_zero, Pi.zero_apply, ψ0,
        fig3FormVecEquiv.apply_symm_apply, fig3TopEigVec_eq, Matrix.cons_val_zero] at hcoord
      norm_num at hcoord
    · obtain ⟨r, hr⟩ := fig3Top_eigenspace_five_eq_span hφ
      exact ⟨r, Subtype.ext hr.symm⟩
  let φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0 :=
    (Real.sqrt 5)⁻¹ • ψ0
  have hφ_eig : φ ∈ Module.End.eigenspace (topCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap 5 :=
    Submodule.smul_mem _ _ hψ0_eig
  have hsq5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_ψ0 : ‖ψ0‖ = Real.sqrt 5 := by
    rw [norm_eq_sqrt_real_inner, WeightedCrossForm.inner_eq_sum,
      ← Equiv.sum_comp fig3CellZeroZeroEquiv.symm, sum_univ_nine]
    simp only [CrossBicomplex.unitWeight_apply, one_mul, ψ0, fig3FormVecEquiv_symm_apply,
      fig3TopEigVec_eq]
    norm_num
  have hφ1 : ‖φ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq5), hnorm_ψ0,
      inv_mul_cancel₀ hsq5.ne']
  rw [topSimpleCrossHubness_eq_of_finrank_eq_one _ _ _ hdim hφ_eig hφ1 1, fig3_topFiber1_finsum,
    fig3_cell_eq_symm_idx 0 1 _ 0 rfl, fig3_cell_eq_symm_idx 1 1 _ 1 rfl,
    fig3_cell_eq_symm_idx 2 1 _ 2 rfl, fig3_cell_eq_symm_idx 4 1 _ 3 rfl,
    fig3_cell_eq_symm_idx 6 1 _ 5 rfl]
  simp only [φ, WeightedCrossForm.smul_apply, abs_mul, abs_of_pos (inv_pos.mpr hsq5), ψ0,
    fig3FormVecEquiv_symm_apply, fig3TopEigVec_eq]
  norm_num
  calc (Real.sqrt 5)⁻¹ + (Real.sqrt 5)⁻¹ + (Real.sqrt 5)⁻¹ + (Real.sqrt 5)⁻¹ + (Real.sqrt 5)⁻¹
      = 5 / Real.sqrt 5 := by ring
    _ = Real.sqrt 5 := by
      rw [div_eq_iff hsq5.ne', Real.mul_self_sqrt (by norm_num)]

/-- The unique bottom principal cross-hub (PCH) of `fig3Bicomplex` is `v^1_6`
(`hodge.tex:237`). -/
theorem isBotPrincipalCrossHub_fig3Bicomplex_iff (v₁ : Fin 8) :
    IsBotPrincipalCrossHub fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) v₁ ↔ v₁ = 6 := by
  rw [isBotPrincipalCrossHub_def, botMaxEigenvalue_fig3Bicomplex, fig3_isBotSCH_iff]
  fin_cases v₁ <;> norm_num

/-- Principal cross-hubness of `v^1_6` at `\lambda^B_{\max} = 4` is `2`. -/
theorem botSimpleCrossHubness_fig3Bicomplex_four_six :
    botSimpleCrossHubness fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 4 6 = 2 := by
  classical
  let ψ0 := fig3FormVecEquiv.symm (fig3BotEigVec 8)
  have hψ0_eig : ψ0 ∈ Module.End.eigenspace
      (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap 4 :=
    fig3BotEigVec_mem_eigenspace 8
  have hdim : Module.finrank ℝ
      (Module.End.eigenspace (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap 4) = 1 := by
    rw [finrank_eq_one_iff']
    refine ⟨⟨ψ0, hψ0_eig⟩, ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
    · intro h0
      have hcoord := congrArg (fun x ↦ fig3FormVecEquiv x.1 5) h0
      simp only [ZeroMemClass.coe_zero, map_zero, Pi.zero_apply, ψ0,
        fig3FormVecEquiv.apply_symm_apply, fig3BotEigVec_eq, Matrix.cons_val, Fin.isValue] at hcoord
      norm_num at hcoord
    · obtain ⟨r, hr⟩ := fig3Bot_eigenspace_four_eq_span hφ
      exact ⟨r, Subtype.ext hr.symm⟩
  let φ : WeightedCrossForm fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0 :=
    ((2 : ℝ)⁻¹) • ψ0
  have hφ_eig : φ ∈ Module.End.eigenspace (botCrossLaplacian fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) 0 0).toLinearMap 4 :=
    Submodule.smul_mem _ _ hψ0_eig
  have hnorm_ψ0 : ‖ψ0‖ = 2 := by
    rw [norm_eq_sqrt_real_inner, WeightedCrossForm.inner_eq_sum,
      ← Equiv.sum_comp fig3CellZeroZeroEquiv.symm, sum_univ_nine]
    simp only [CrossBicomplex.unitWeight_apply, one_mul, ψ0, fig3FormVecEquiv_symm_apply,
      fig3BotEigVec_eq]
    calc Real.sqrt (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 +
            1 * 1 + 1 * 1 + 1 * 1 + 1 * 1)
        = Real.sqrt (2 ^ 2) := by norm_num
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hφ1 : ‖φ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hnorm_ψ0]; norm_num
  rw [botSimpleCrossHubness_eq_of_finrank_eq_one _ _ _ hdim hφ_eig hφ1 6, fig3_botFiber6_finsum,
    fig3_cell_eq_symm_idx 6 1 _ 5 rfl, fig3_cell_eq_symm_idx 6 2 _ 6 rfl,
    fig3_cell_eq_symm_idx 6 4 _ 7 rfl, fig3_cell_eq_symm_idx 6 5 _ 8 rfl]
  simp only [φ, WeightedCrossForm.smul_apply, abs_mul, ψ0, fig3FormVecEquiv_symm_apply,
    fig3BotEigVec_eq]
  norm_num

/-- Spectral persistence sets of bottom nodes along `L^T_{0,0}` on `fig3Bicomplex`
(`hodge.tex:237`, Figure 4C): `v^2_1` persists at `{0, 1, 3, 5}`, `v^2_4` at `{0, 2}`,
`v^2_2` and `v^2_5` at `{1}`, and `v^2_0, v^2_3` never emerge (`∅`). -/
theorem topSpectralPersistenceSet_fig3Bicomplex (v₂ : Fin 6) :
    topSpectralPersistenceSet fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) v₂ =
      if v₂ = 1 then {0, 1, 3, 5}
      else if v₂ = 4 then {0, 2}
      else if v₂ = 2 ∨ v₂ = 5 then {1}
      else ∅ := by
  ext μ
  simp only [topSpectralPersistenceSet_def, Set.mem_ofPred_eq, fig3_isTopSCH_iff]
  fin_cases v₂ <;> simp

/-- Top spectral persistence counts `(4, 2, 1, 1, 0, 0)` of bottom nodes on `fig3Bicomplex`
(`hodge.tex:237`, Figure 4C). -/
theorem topSpectralPersistence_fig3Bicomplex (v₂ : Fin 6) :
    topSpectralPersistence fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) v₂ =
      if v₂ = 1 then 4
      else if v₂ = 4 then 2
      else if v₂ = 2 ∨ v₂ = 5 then 1
      else 0 := by
  rw [topSpectralPersistence_def, topSpectralPersistenceSet_fig3Bicomplex]
  fin_cases v₂
  · simp
  · have h4 : ({0, 1, 3, 5} : Set ℝ) = (({0, 1, 3, 5} : Finset ℝ) : Set ℝ) := by simp
    change ({0, 1, 3, 5} : Set ℝ).ncard = 4
    rw [h4, Set.ncard_coe_finset]
    norm_num
  · simp
  · simp
  · have h2 : ({0, 2} : Set ℝ) = (({0, 2} : Finset ℝ) : Set ℝ) := by simp
    change ({0, 2} : Set ℝ).ncard = 2
    rw [h2, Set.ncard_coe_finset]
    norm_num
  · simp

/-- Spectral persistence sets of top nodes along `L^B_{0,0}` on `fig3Bicomplex`
(`hodge.tex:237`, Figure 4D): `v^1_6` persists at `{0, 2, 4}`, `v^1_4` at `{0, 2}`,
`v^1_0, v^1_1, v^1_2` at `{1}`, and `v^1_3, v^1_5, v^1_7` never emerge (`∅`). -/
theorem botSpectralPersistenceSet_fig3Bicomplex (v₁ : Fin 8) :
    botSpectralPersistenceSet fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) v₁ =
      if v₁ = 6 then {0, 2, 4}
      else if v₁ = 4 then {0, 2}
      else if v₁ = 0 ∨ v₁ = 1 ∨ v₁ = 2 then {1}
      else ∅ := by
  ext μ
  simp only [botSpectralPersistenceSet_def, Set.mem_ofPred_eq, fig3_isBotSCH_iff]
  fin_cases v₁ <;> simp

/-- Bottom spectral persistence counts `(3, 2, 1, 1, 1, 0, 0, 0)` of top nodes on `fig3Bicomplex`
(`hodge.tex:237`, Figure 4D). -/
theorem botSpectralPersistence_fig3Bicomplex (v₁ : Fin 8) :
    botSpectralPersistence fig3Bicomplex fig3Bicomplex.unitWeight
      (CrossBicomplex.isPositiveWeight_unitWeight fig3Bicomplex) v₁ =
      if v₁ = 6 then 3
      else if v₁ = 4 then 2
      else if v₁ = 0 ∨ v₁ = 1 ∨ v₁ = 2 then 1
      else 0 := by
  rw [botSpectralPersistence_def, botSpectralPersistenceSet_fig3Bicomplex]
  fin_cases v₁
  · simp
  · simp
  · simp
  · simp
  · have h2 : ({0, 2} : Set ℝ) = (({0, 2} : Finset ℝ) : Set ℝ) := by simp
    change ({0, 2} : Set ℝ).ncard = 2
    rw [h2, Set.ncard_coe_finset]
    norm_num
  · simp
  · have h3 : ({0, 2, 4} : Set ℝ) = (({0, 2, 4} : Finset ℝ) : Set ℝ) := by simp
    change ({0, 2, 4} : Set ℝ).ncard = 3
    rw [h3, Set.ncard_coe_finset]
    norm_num
  · simp

end Fig3HubsAndPersistence

end Papers.arxiv_2305_05860

end

end
