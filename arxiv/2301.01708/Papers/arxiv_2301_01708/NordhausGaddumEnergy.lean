module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01708.EnergyComplement
public import Papers.arxiv_2301_01708.TreeEccentricityBounds

import Papers.arxiv_2301_01708.PathEnergyAndCoulson
import PaperLib.Combinatorics.DistanceSpectrum.Barbell

/-!
# Nordhaus–Gaddum Lower Bound for $\mathcal{E}$-Energy of Trees and Complements

This module formalizes the final result of Section 5 (`24-12-22.tex`, lines 661–665) of Iswar
Mahato and M. Rajesh Kannan, *Extremal problems for the eccentricity matrices of complements of
trees* (`arXiv:2301.01708v1`), under standard Lean axioms:

- For every finite tree $T$ of order $n \ge 4$ with connected complement ($3 \le \mathrm{diam}(T)$,
  equivalently $T \not\cong K_{1, n - 1}$),
  $$E_{\mathcal{E}}(T) + E_{\mathcal{E}}(T^c) \ge
    2\left(\sqrt{13n - 35 + 8\sqrt{n - 3}} + \sqrt{4n + 1 + 8\sqrt{n - 3}}\right),$$
  with equality if and only if $T \cong T_{n,3}^{0, n - 4}$.
- Although the source proof sketch combines the separate tree and complement bounds (which require
  $n \ge 5$ and $n = 4 \lor n \ge 7$, respectively), the Nordhaus–Gaddum sum inequality and its
  unique extremal characterization hold unconditionally for **all** $n \ge 4$: at $n = 5$ and
  $n = 6$, the strict excess of $E_{\mathcal{E}}(T)$ on trees of diameter at least $4$ strictly
  outweighs the small-order deficit in $E_{\mathcal{E}}(T^c)$.

## Main declarations

- `eccEnergy_add_compl_ge`, `eccEnergy_add_compl_eq_iff`
- `eccEnergy_add_compl_ge_of_compl_connected`, `eccEnergy_add_compl_eq_iff_of_compl_connected`
- Active witnesses: `eccEnergy_add_compl_treeT3_zero_zero_witness`,
  `eccEnergy_add_compl_treeT3_zero_one_witness`,
  `eccEnergy_add_compl_pathGraph_five_strict_witness`,
  `eccEnergy_add_compl_endStarTree_four_zero_one_strict_witness`.

## Source correspondence

- Section 5, final Nordhaus–Gaddum theorem (`24-12-22.tex`, lines 661–665):
  `eccEnergy_add_compl_ge`, `eccEnergy_add_compl_eq_iff`,
  `eccEnergy_add_compl_ge_of_compl_connected`, `eccEnergy_add_compl_eq_iff_of_compl_connected`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2301_01708

section NordhausGaddumEccEnergy

private def complIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by simp [compl_adj, φ.map_adj_iff, φ.injective.eq_iff]

private def pathGraphCongrIso {n m : ℕ} (h : n = m) : pathGraph n ≃g pathGraph m where
  toEquiv := finCongr h
  map_rel_iff' := by subst h; intro _ _; rfl

private lemma iso_pathGraph_five_of_four_le_diam {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : Fintype.card V = 5) (hd4 : 4 ≤ T.diam) :
    Nonempty (T ≃g pathGraph 5) := by
  classical
  have hge := energy_endStarTree_four_le_of_four_le_diam hT (by omega) hd4
  have hle := isAcyclic_energy_le_pathGraph hT.isAcyclic
  rw [hV] at hge hle
  have href : (endStarTree 4 0 0).energy = (pathGraph 5).energy :=
    (endStarTreeZeroZeroIsoPathGraph 4).energy_eq
  have heq : T.energy = (pathGraph (Fintype.card V)).energy := by
    rw [hV]; linarith
  obtain ⟨φ⟩ := (isTree_energy_eq_pathGraph_iff_iso hT).mp heq
  exact ⟨φ.trans (pathGraphCongrIso hV)⟩

private lemma eccEnergy_add_compl_gt_of_four_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd4 : 4 ≤ T.diam) :
    eccEnergy (treeT3 0 (Fintype.card V - 4)) + eccEnergy (treeT3 0 (Fintype.card V - 4))ᶜ <
      eccEnergy T + eccEnergy Tᶜ := by
  have : Nonempty V := hT.connected.nonempty
  have hV5 : 5 ≤ Fintype.card V := by
    have := hT.connected.diam_le_card_sub_one; omega
  have hd3 : 3 ≤ T.diam := by omega
  rcases (show Fintype.card V = 5 ∨ Fintype.card V = 6 ∨ 7 ≤ Fintype.card V by omega) with
    hn5 | hn6 | hn7
  · obtain ⟨φ⟩ := iso_pathGraph_five_of_four_le_diam hT hn5 hd4
    have hT_gt : (15 : ℝ) < eccEnergy T := by
      rw [eccEnergy_iso φ]; exact eccEnergy_pathGraph_five_gt
    have hTc_ge : 2 * Real.sqrt (16 + 8 * Real.sqrt 3) ≤ eccEnergy Tᶜ := by
      rw [← counterexample_thm_5_2_and_5_3_order_five.2.2.2.2.1]
      exact eccEnergy_compl_min_order_five hT hn5 hd3
    have hs3 : (3 : ℝ) / 2 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hTc_gt10 : (10 : ℝ) < 2 * Real.sqrt (16 + 8 * Real.sqrt 3) := by
      have h5 : (5 : ℝ) < Real.sqrt (16 + 8 * Real.sqrt 3) :=
        (Real.lt_sqrt (by norm_num)).mpr (by linarith)
      linarith
    have h1 : eccEnergy (treeT3 0 (Fintype.card V - 4)) = 2 * Real.sqrt (30 + 8 * Real.sqrt 2) := by
      rw [hn5]; exact (eccEnergy_treeT3_zero (n := 5) (by decide)).trans (by norm_num)
    have h2 :
        eccEnergy (treeT3 0 (Fintype.card V - 4))ᶜ = 2 * Real.sqrt (21 + 8 * Real.sqrt 2) := by
      rw [hn5]; exact (eccEnergy_compl_treeT3_zero_eq (n := 5) (by decide)).trans (by norm_num)
    have hs2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hr1 : Real.sqrt (30 + 8 * Real.sqrt 2) < 13 / 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hr2 : Real.sqrt (21 + 8 * Real.sqrt 2) < 23 / 4 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    linarith
  · have hT_gt : (31 : ℝ) / 2 < eccEnergy T := eccEnergy_six_gt_of_four_le_diam hT hn6 hd4
    have hTc_ge : 2 * Real.sqrt (20 + 8 * Real.sqrt 5) ≤ eccEnergy Tᶜ := by
      rw [← counterexample_thm_5_2_order_six.2.2.1]
      exact eccEnergy_compl_min_order_six hT hn6 hd3
    have hs5 : (11 : ℝ) / 5 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hTc_gt : (61 : ℝ) / 5 < 2 * Real.sqrt (20 + 8 * Real.sqrt 5) := by
      have h61 : (61 : ℝ) / 10 < Real.sqrt (20 + 8 * Real.sqrt 5) :=
        (Real.lt_sqrt (by norm_num)).mpr (by linarith)
      linarith
    have h1 : eccEnergy (treeT3 0 (Fintype.card V - 4)) = 2 * Real.sqrt (43 + 8 * Real.sqrt 3) := by
      rw [hn6]; exact (eccEnergy_treeT3_zero (n := 6) (by decide)).trans (by norm_num)
    have h2 :
        eccEnergy (treeT3 0 (Fintype.card V - 4))ᶜ = 2 * Real.sqrt (25 + 8 * Real.sqrt 3) := by
      rw [hn6]; exact (eccEnergy_compl_treeT3_zero_eq (n := 6) (by decide)).trans (by norm_num)
    have hs3 : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hr1 : Real.sqrt (43 + 8 * Real.sqrt 3) < 151 / 20 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hr2 : Real.sqrt (25 + 8 * Real.sqrt 3) < 25 / 4 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    linarith
  · exact add_lt_add_of_lt_of_le (eccEnergy_gt_treeT3_zero_of_four_le_diam hT hd4)
      (eccEnergy_compl_ge_treeT3_zero hT hd3 (Or.inr hn7))

/-- **Nordhaus–Gaddum sharp lower bound for $E_{\mathcal{E}}(T) + E_{\mathcal{E}}(T^c)$**: for
every finite tree `T` on `n = Fintype.card V ≥ 4` vertices with connected complement
(`3 ≤ T.diam`),
`2 * (√(13n - 35 + 8√(n - 3)) + √(4n + 1 + 8√(n - 3))) ≤ eccEnergy T + eccEnergy Tᶜ`. -/
theorem eccEnergy_add_compl_ge {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    2 * (Real.sqrt
            (13 * (Fintype.card V : ℝ) - 35 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3)) +
          Real.sqrt
            (4 * (Fintype.card V : ℝ) + 1 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3))) ≤
      eccEnergy T + eccEnergy Tᶜ := by
  rw [mul_add, ← eccEnergy_treeT3_zero hV, ← eccEnergy_compl_treeT3_zero_eq hV]
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · have h1 := eccEnergy_ge_treeT3_zero_of_three_le_diam hT hV hd
    have h2 := eccEnergy_compl_ge_of_diam_eq_three hT hd3
    rw [← eccEnergy_compl_treeT3_zero_eq hV] at h2
    exact add_le_add h1 h2
  · exact (eccEnergy_add_compl_gt_of_four_le_diam hT hd4).le

/-- **Equality characterization for `eccEnergy_add_compl_ge`**: for every finite tree `T` on
`n = Fintype.card V ≥ 4` vertices with `3 ≤ T.diam`, equality holds in `eccEnergy_add_compl_ge`
if and only if `Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem eccEnergy_add_compl_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    eccEnergy T + eccEnergy Tᶜ =
        2 * (Real.sqrt
              (13 * (Fintype.card V : ℝ) - 35 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3)) +
            Real.sqrt
              (4 * (Fintype.card V : ℝ) + 1 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3))) ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  rw [mul_add, ← eccEnergy_treeT3_zero hV, ← eccEnergy_compl_treeT3_zero_eq hV]
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ by
    rw [eccEnergy_iso φ, eccEnergy_iso (complIsoOfIso φ)]⟩
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · have h1 := eccEnergy_ge_treeT3_zero_of_three_le_diam hT hV hd
    have h2 := eccEnergy_compl_ge_of_diam_eq_three hT hd3
    rw [← eccEnergy_compl_treeT3_zero_eq hV] at h2
    exact (eccEnergy_eq_treeT3_zero_iff_of_three_le_diam hT hV hd).mp (by linarith)
  · exact ((eccEnergy_add_compl_gt_of_four_le_diam hT hd4).ne' heq).elim

/-- Connected-complement formulation of `eccEnergy_add_compl_ge`: for every finite tree `T` on
`n = Fintype.card V ≥ 4` vertices with `Tᶜ.Connected`,
`2 * (√(13n - 35 + 8√(n - 3)) + √(4n + 1 + 8√(n - 3))) ≤ eccEnergy T + eccEnergy Tᶜ`. -/
theorem eccEnergy_add_compl_ge_of_compl_connected {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hconn : Tᶜ.Connected) :
    2 * (Real.sqrt
            (13 * (Fintype.card V : ℝ) - 35 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3)) +
          Real.sqrt
            (4 * (Fintype.card V : ℝ) + 1 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3))) ≤
      eccEnergy T + eccEnergy Tᶜ :=
  eccEnergy_add_compl_ge hT hV ((compl_connected_iff_three_le_diam hT (by omega)).mp hconn)

/-- Connected-complement formulation of `eccEnergy_add_compl_eq_iff`. -/
theorem eccEnergy_add_compl_eq_iff_of_compl_connected {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hconn : Tᶜ.Connected) :
    eccEnergy T + eccEnergy Tᶜ =
        2 * (Real.sqrt
              (13 * (Fintype.card V : ℝ) - 35 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3)) +
            Real.sqrt
              (4 * (Fintype.card V : ℝ) + 1 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3))) ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) :=
  eccEnergy_add_compl_eq_iff hT hV ((compl_connected_iff_three_le_diam hT (by omega)).mp hconn)

/-! ### Non-Vacuity and Small-Order Sharpness Witnesses -/

/-- Active order-`4` equality witness (`treeT3 0 0` $\cong P_4$):
`eccEnergy (treeT3 0 0) + eccEnergy (treeT3 0 0)ᶜ = 20`. -/
theorem eccEnergy_add_compl_treeT3_zero_zero_witness :
    (treeT3 0 0).IsTree ∧
      (treeT3 0 0)ᶜ.Connected ∧
      Fintype.card (EndStarVertex 3 0 0) = 4 ∧
      eccEnergy (treeT3 0 0) + eccEnergy (treeT3 0 0)ᶜ = 20 := by
  have hcard : Fintype.card (EndStarVertex 3 0 0) = 4 := by rw [card_endStarVertex]
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heq : eccEnergy (treeT3 0 0) + eccEnergy (treeT3 0 0)ᶜ = 20 := by
    have h := (eccEnergy_add_compl_eq_iff (isTree_endStarTree 3 0 0)
      (by rw [hcard]) (by rw [diam_endStarTree (by decide : 2 ≤ 3)])).mpr
      (by rw [hcard]; exact ⟨Iso.refl⟩)
    rw [h, hcard,
      show 13 * ((4 : ℕ) : ℝ) - 35 + 8 * Real.sqrt (((4 : ℕ) : ℝ) - 3) = 25 by norm_num,
      show 4 * ((4 : ℕ) : ℝ) + 1 + 8 * Real.sqrt (((4 : ℕ) : ℝ) - 3) = 25 by norm_num, h25]
    norm_num
  exact ⟨isTree_endStarTree 3 0 0, connected_compl_endStarTree (by decide) 0 0, hcard, heq⟩

/-- Active order-`5` equality witness (`treeT3 0 1`, i.e., $T_{5,3}^{0,1}$). -/
theorem eccEnergy_add_compl_treeT3_zero_one_witness :
    (treeT3 0 1).IsTree ∧
      (treeT3 0 1)ᶜ.Connected ∧
      Fintype.card (EndStarVertex 3 0 1) = 5 ∧
      eccEnergy (treeT3 0 1) + eccEnergy (treeT3 0 1)ᶜ =
        2 * (Real.sqrt (30 + 8 * Real.sqrt 2) + Real.sqrt (21 + 8 * Real.sqrt 2)) := by
  have hcard : Fintype.card (EndStarVertex 3 0 1) = 5 := by rw [card_endStarVertex]
  have h := (eccEnergy_add_compl_eq_iff (isTree_endStarTree 3 0 1)
    (by rw [hcard]; decide) (by rw [diam_endStarTree (by decide : 2 ≤ 3)])).mpr
    (by rw [hcard]; exact ⟨Iso.refl⟩)
  refine ⟨isTree_endStarTree 3 0 1, connected_compl_endStarTree (by decide) 0 1, hcard, ?_⟩
  rw [h, hcard]
  norm_num

/-- Active order-`5` strict-inequality witness on `pathGraph 5`: although
`eccEnergy (pathGraph 5)ᶜ < eccEnergy (treeT3 0 1)ᶜ`, the Nordhaus–Gaddum sum satisfies
`eccEnergy (treeT3 0 1) + eccEnergy (treeT3 0 1)ᶜ < eccEnergy (pathGraph 5) +
eccEnergy (pathGraph 5)ᶜ`. -/
theorem eccEnergy_add_compl_pathGraph_five_strict_witness :
    (pathGraph 5).IsTree ∧
      (pathGraph 5)ᶜ.Connected ∧
      eccEnergy (pathGraph 5)ᶜ < eccEnergy (treeT3 0 1)ᶜ ∧
      eccEnergy (treeT3 0 1) + eccEnergy (treeT3 0 1)ᶜ <
        eccEnergy (pathGraph 5) + eccEnergy (pathGraph 5)ᶜ := by
  have hcex := counterexample_thm_5_2_and_5_3_order_five
  have hgt := eccEnergy_add_compl_gt_of_four_le_diam hcex.1 (by rw [diam_pathGraph])
  rw [Fintype.card_fin] at hgt
  exact ⟨hcex.1, hcex.2.1, hcex.2.2.2.2.2.2, hgt⟩

/-- Active order-`6` strict-inequality witness on `endStarTree 4 0 1` ($T_{6,4}^{0,1}$): although
`eccEnergy (endStarTree 4 0 1)ᶜ < eccEnergy (treeT3 0 2)ᶜ`, the Nordhaus–Gaddum sum satisfies
`eccEnergy (treeT3 0 2) + eccEnergy (treeT3 0 2)ᶜ < eccEnergy (endStarTree 4 0 1) +
eccEnergy (endStarTree 4 0 1)ᶜ`. -/
theorem eccEnergy_add_compl_endStarTree_four_zero_one_strict_witness :
    (endStarTree 4 0 1).IsTree ∧
      (endStarTree 4 0 1)ᶜ.Connected ∧
      eccEnergy (endStarTree 4 0 1)ᶜ < eccEnergy (treeT3 0 2)ᶜ ∧
      eccEnergy (treeT3 0 2) + eccEnergy (treeT3 0 2)ᶜ <
        eccEnergy (endStarTree 4 0 1) + eccEnergy (endStarTree 4 0 1)ᶜ := by
  have hcex := counterexample_thm_5_2_order_six
  have hcard : Fintype.card (EndStarVertex 4 0 1) = 6 := by rw [card_endStarVertex]
  have hgt := eccEnergy_add_compl_gt_of_four_le_diam hcex.1
    (by rw [diam_endStarTree (by decide : 2 ≤ 4)])
  rw [hcard] at hgt
  exact ⟨hcex.1, hcex.2.1, hcex.2.2.2.2, hgt⟩

end NordhausGaddumEccEnergy

end Papers.arxiv_2301_01708
