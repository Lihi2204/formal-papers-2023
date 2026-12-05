module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nijara Konch, A. Bharali, S. Pirzada, "On
   the eigenvalues and energy of the $A_\alpha$-matrix of graphs", arXiv:2304.00554,
   https://arxiv.org/abs/2304.00554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00554.EnergyLowerBounds
public import Papers.arxiv_2304_00554.ZeroDevEnergyBounds

/-!
# $A_\alpha$-Energy Lower Bounds for Connected Regular Graphs

Formalizes the regular-graph corollary (`main.tex:416-428`) from Section 4 of
Konch–Bharali–Pirzada (`arXiv:2304.00554`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

* `cor_regular_zero_min_dev`, `cor_regular_pos_min_dev`, `cor_regular_piecewise`: zero- and
  positive-minimal-deviation bounds and bundled piecewise regular corollary
  (`main.tex:416-428`), with $K_{n/2, n/2}$ equality characterization when $s_{n-1} = 0$.
* `cor_regular_cycleGraph_five_zero`: concrete non-vacuity check on `cycleGraph 5` at
  $\alpha = 0$ ($r = 2$, $s_4 = (\sqrt{5} - 1)/2 > 0$).
-/

public section

namespace Papers.arxiv_2304_00554

open scoped Finset
open SimpleGraph

/-! ### 1. Regular-Graph Spectral and Variance Helpers -/

section Helpers

private lemma connected_pos_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    1 ≤ #G.edgeFinset := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ => exact Finset.card_pos.mpr ⟨s(u, w), G.mem_edgeFinset.mpr hadj⟩

private lemma isRegularOfDegree_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
  have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp_rw [fun v ↦ show (G.degree v : ℝ) = r from congrArg Nat.cast (hreg v)] at hsum
  simpa [nsmul_eq_mul] using hsum.symm

private lemma isRegularOfDegree_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) : 1 ≤ r := by
  have hm : (0 : ℝ) < (#G.edgeFinset : ℝ) := by
    exact_mod_cast connected_pos_card_edgeFinset hG hn
  have h2m := isRegularOfDegree_two_mul_card_edgeFinset hreg
  by_contra hr0; rw [show r = 0 by omega, Nat.cast_zero, mul_zero] at h2m; linarith

private lemma isRegularOfDegree_sortedConvexAdjAbsDev_zero_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ = (1 - α) * (r : ℝ) := by
  have hp0 : G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ = (r : ℝ) := by
    rw [← G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le,
      (lemma_4_maxEigenvalue_eq_iff_isRegular G hα0 hα1.le).mpr hreg.isRegular,
      isRegularOfDegree_two_mul_card_edgeFinset hreg]
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  have hmean : convexAdjMean G α = α * (r : ℝ) := isRegularOfDegree_convexAdjMean_eq hreg α
  have hle_s0 : (1 - α) * (r : ℝ) ≤ sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ := by
    have h := abs_convexAdjDeviation_le_sortedConvexAdjAbsDev_zero G α ⟨0, Fintype.card_pos⟩
    have hnn : 0 ≤ (1 - α) * (r : ℝ) := mul_nonneg (sub_nonneg.mpr hα1.le) (Nat.cast_nonneg r)
    rwa [convexAdjDeviation_def, hp0, hmean,
      show (r : ℝ) - α * (r : ℝ) = (1 - α) * (r : ℝ) by ring, abs_of_nonneg hnn] at h
  have hs0_le : sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ ≤ (1 - α) * (r : ℝ) := by
    have h := sortedConvexAdjAbsDev_zero_le_nonregularUpperBound G hα0 hα1.le
    rw [nonregularAbsDevUpperBound_def, hreg.maxDegree_eq, hreg.minDegree_eq, hmean] at h
    split_ifs at h <;>
      rwa [show (r : ℝ) - α * (r : ℝ) = (1 - α) * (r : ℝ) by ring,
        show α * (r : ℝ) - (2 * α - 1) * (r : ℝ) = (1 - α) * (r : ℝ) by ring, max_self] at h
  exact le_antisymm hs0_le hle_s0

end Helpers

/-! ### 2. Regular-Graph Corollary (`main.tex:416-428`) -/

section RegularCorollary

/-- Zero-minimal-deviation $A_\alpha$-energy lower bound for a connected $r$-regular graph `G`
of order $n \ge 2$ and $\alpha \in [0, 1)$: if $s_{n-1} = 0$, then
$(1 - \alpha) n \le E(A_\alpha(G))$, with equality iff $n \ge 4$ is even and
$G \cong K_{n/2, n/2}$. -/
theorem cor_regular_zero_min_dev {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hslast : sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩ = 0) :
    (1 - α) * (Fintype.card V : ℝ) ≤ convexAdjEnergy G α ∧
      (convexAdjEnergy G α = (1 - α) * (Fintype.card V : ℝ) ↔
        Even (Fintype.card V) ∧ 4 ≤ Fintype.card V ∧
          Nonempty (G ≃g completeBipartiteGraph (Fin (Fintype.card V / 2))
            (Fin (Fintype.card V / 2)))) :=
  cor_thm_4_regular hG hn hreg.isRegular hα0 hα1 hslast

/-- Positive-minimal-deviation $A_\alpha$-energy lower bound for a connected $r$-regular graph `G`
of order $n \ge 2$ and $\alpha \in [0, 1)$: if $s_{n-1} > 0$, then
$2(1 - \alpha) n r \sqrt{s_{n-1}} / (r + s_{n-1}) \le E(A_\alpha(G))$. -/
theorem cor_regular_pos_min_dev {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hslast : 0 < sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩) :
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    2 * (1 - α) * (Fintype.card V : ℝ) * (r : ℝ) * Real.sqrt slast / ((r : ℝ) + slast) ≤
      convexAdjEnergy G α := by
  intro slast
  have : Nonempty V := hG.nonempty
  have hm : 1 ≤ #G.edgeFinset := connected_pos_card_edgeFinset hG hn
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast isRegularOfDegree_pos_of_connected hG hn hreg
  have hnR_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hy_eq : convexAdjEnergyVar G α = (1 - α) ^ 2 * ((Fintype.card V : ℝ) * (r : ℝ)) := by
    rw [convexAdjEnergyVar_eq_alpha_sq_degVar_add, hreg.isRegular.degreeVariance_eq_zero,
      mul_zero, mul_zero, zero_add, isRegularOfDegree_two_mul_card_edgeFinset hreg]
  have hs0_eq : sortedConvexAdjAbsDev G α ⟨0, by omega⟩ = (1 - α) * (r : ℝ) :=
    isRegularOfDegree_sortedConvexAdjAbsDev_zero_eq hreg hα0 hα1
  have hslast_le : slast ≤ (1 - α) * (r : ℝ) :=
    (sortedConvexAdjAbsDev_antitone G α (Fin.mk_le_mk.mpr (by omega))).trans_eq hs0_eq
  let u : ℝ := Real.sqrt (1 - α)
  have hu_le1 : u ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hu_sq : u ^ 2 = 1 - α := Real.sq_sqrt h1α_pos.le
  have hratio : 1 / ((r : ℝ) + slast) ≤ u / ((1 - α) * (r : ℝ) + slast) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu2_le : u ^ 2 ≤ u := by nlinarith
    have hslast_le_ru : slast ≤ (r : ℝ) * u := by
      have hmul := mul_le_mul_of_nonneg_right hu2_le hrR_pos.le
      rw [hu_sq] at hmul; linarith [hslast_le]
    have hdiff : u * ((r : ℝ) + slast) - ((1 - α) * (r : ℝ) + slast) =
        (1 - u) * ((r : ℝ) * u - slast) := by rw [← hu_sq]; ring
    linarith [mul_nonneg (sub_nonneg.mpr hu_le1) (sub_nonneg.mpr hslast_le_ru)]
  have hthm3 := thm_3_convexAdjEnergy_ge G hn hm hα1
  dsimp only at hthm3
  have hsqrt_yn : Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) =
      (1 - α) * (Fintype.card V : ℝ) * Real.sqrt (r : ℝ) := by
    rw [hy_eq, show (1 - α) ^ 2 * ((Fintype.card V : ℝ) * (r : ℝ)) * (Fintype.card V : ℝ) =
        ((1 - α) * (Fintype.card V : ℝ)) ^ 2 * (r : ℝ) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg h1α_pos.le hnR_pos.le)]
  have hsqrt_s : Real.sqrt (sortedConvexAdjAbsDev G α ⟨0, by omega⟩ * slast) =
      u * (Real.sqrt (r : ℝ) * Real.sqrt slast) := by
    rw [hs0_eq, mul_assoc, Real.sqrt_mul h1α_pos.le, Real.sqrt_mul hrR_pos.le]
  have hmul_le := mul_le_mul_of_nonneg_left hratio (show 0 ≤
    2 * (1 - α) * (Fintype.card V : ℝ) * (r : ℝ) * Real.sqrt slast by positivity)
  rw [show (2 * (1 - α) * (Fintype.card V : ℝ) * (r : ℝ) * Real.sqrt slast) *
      (1 / ((r : ℝ) + slast)) = 2 * (1 - α) * (Fintype.card V : ℝ) * (r : ℝ) *
      Real.sqrt slast / ((r : ℝ) + slast) by ring] at hmul_le
  have hrhs_eq :
      (2 * (1 - α) * (Fintype.card V : ℝ) * (r : ℝ) * Real.sqrt slast) *
          (u / ((1 - α) * (r : ℝ) + slast)) =
        2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
          (Real.sqrt (sortedConvexAdjAbsDev G α ⟨0, by omega⟩ * slast) /
            (sortedConvexAdjAbsDev G α ⟨0, by omega⟩ + slast)) := by
    rw [hsqrt_yn, hsqrt_s, hs0_eq]
    calc (2 * (1 - α) * (Fintype.card V : ℝ) * (r : ℝ) * Real.sqrt slast) *
          (u / ((1 - α) * (r : ℝ) + slast))
        = (2 * (1 - α) * (Fintype.card V : ℝ) * (Real.sqrt (r : ℝ) ^ 2) * Real.sqrt slast) *
            (u / ((1 - α) * (r : ℝ) + slast)) := by rw [Real.sq_sqrt hrR_pos.le]
      _ = _ := by ring
  exact hmul_le.trans (hrhs_eq.trans_le hthm3)

/-- Piecewise $A_\alpha$-energy lower bound for a connected $r$-regular graph `G` of order
$n \ge 2$ and $\alpha \in [0, 1)$, together with the $s_{n-1} = 0$ equality characterization
($n \ge 4$ even, $G \cong K_{n/2,n/2}$). -/
theorem cor_regular_piecewise {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    (if slast = 0 then (1 - α) * (Fintype.card V : ℝ)
      else 2 * (1 - α) * (Fintype.card V : ℝ) * (r : ℝ) * Real.sqrt slast /
        ((r : ℝ) + slast)) ≤ convexAdjEnergy G α ∧
      (slast = 0 →
        (convexAdjEnergy G α = (1 - α) * (Fintype.card V : ℝ) ↔
          Even (Fintype.card V) ∧ 4 ≤ Fintype.card V ∧
            Nonempty (G ≃g completeBipartiteGraph (Fin (Fintype.card V / 2))
              (Fin (Fintype.card V / 2))))) := by
  intro slast
  by_cases hsl : slast = 0
  · obtain ⟨hineq, heq⟩ := cor_regular_zero_min_dev hG hn hreg hα0 hα1 hsl
    exact ⟨by rw [ite_eq_left_iff.mpr fun h ↦ absurd hsl h]; exact hineq, fun _ ↦ heq⟩
  · have hsl_pos : 0 < slast := (sortedConvexAdjAbsDev_nonneg G α _).lt_of_ne' hsl
    refine ⟨?_, fun h ↦ absurd h hsl⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsl]
    exact cor_regular_pos_min_dev hG hn hreg hα0 hα1 hsl_pos

end RegularCorollary

/-! ### 3. Concrete Non-Vacuity Check on `cycleGraph 5` -/

section ConcreteWitness

/-- Non-vacuity and bound instantiation check on the $5$-cycle `cycleGraph 5` at $\alpha = 0$:
`cycleGraph 5` is connected, $2$-regular on $5$ vertices, has $s_4 = (\sqrt{5} - 1)/2 > 0$,
and satisfies `cor_regular_piecewise` and `cor_regular_pos_min_dev`. -/
theorem cor_regular_cycleGraph_five_zero :
    let slast := sortedConvexAdjAbsDev (cycleGraph 5) 0 ⟨Fintype.card (Fin 5) - 1, by simp⟩
    (cycleGraph 5).Connected ∧ 2 ≤ Fintype.card (Fin 5) ∧ (cycleGraph 5).IsRegularOfDegree 2 ∧
      slast = (Real.sqrt 5 - 1) / 2 ∧ 0 < slast ∧
      2 * (1 - (0 : ℝ)) * (Fintype.card (Fin 5) : ℝ) * (2 : ℝ) * Real.sqrt slast /
        ((2 : ℝ) + slast) ≤ convexAdjEnergy (cycleGraph 5) 0 ∧
      20 * Real.sqrt ((Real.sqrt 5 - 1) / 2) / (2 + (Real.sqrt 5 - 1) / 2) ≤
        convexAdjEnergy (cycleGraph 5) 0 := by
  intro slast
  have hsrg := SimpleGraph.isSRGWith_cycleGraph_five
  have hconn : (cycleGraph 5).Connected := hsrg.connected (by norm_num) (by norm_num)
  have hn5 : 2 ≤ Fintype.card (Fin 5) := by simp
  have hreg5 : (cycleGraph 5).IsRegularOfDegree 2 := hsrg.regular
  have hmean0 : convexAdjMean (cycleGraph 5) 0 = 0 := by simp [convexAdjMean_def]
  have hspec0 : (cycleGraph 5).convexAdjSpectrum 0 =
      {(2 : ℝ)} + Multiset.replicate 2 ((-1 - Real.sqrt 5) / 2) +
        Multiset.replicate 2 ((Real.sqrt 5 - 1) / 2) := by
    rw [cycleGraph_five_srg_convexAdjSpectrum 0,
      show (5 * (0 : ℝ) - 1 - Real.sqrt 5 * (1 - 0)) / 2 = (-1 - Real.sqrt 5) / 2 by ring,
      show (5 * (0 : ℝ) - 1 + Real.sqrt 5 * (1 - 0)) / 2 = (Real.sqrt 5 - 1) / 2 by ring]
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hslast_eq : slast = (Real.sqrt 5 - 1) / 2 := by
    refine le_antisymm ?_ ?_
    · have hmem : (Real.sqrt 5 - 1) / 2 ∈ (cycleGraph 5).convexAdjSpectrum 0 := by
        rw [hspec0, Multiset.mem_add, Multiset.mem_replicate]; exact Or.inr ⟨by norm_num, rfl⟩
      obtain ⟨j, -, hj⟩ :=
        Multiset.mem_map.mp (convexAdjSpectrum_eq_map_univ_sorted (cycleGraph 5) 0 ▸ hmem)
      have hle := sortedConvexAdjAbsDev_last_le_abs_convexAdjDeviation (cycleGraph 5) 0 j
      rwa [convexAdjDeviation_def, hj, hmean0, sub_zero,
        abs_of_pos (by linarith : 0 < (Real.sqrt 5 - 1) / 2)] at hle
    · obtain ⟨j, hj⟩ := exists_sortedConvexAdjAbsDev_eq (cycleGraph 5) 0
        ⟨Fintype.card (Fin 5) - 1, by simp⟩
      have hmem := convexAdjSpectrum_eq_map_univ_sorted (cycleGraph 5) 0 ▸
        Multiset.mem_map_of_mem ((cycleGraph 5).sortedConvexAdjEigenvalue 0) (Finset.mem_univ j)
      rw [hspec0, Multiset.mem_add, Multiset.mem_add, Multiset.mem_singleton,
        Multiset.mem_replicate, Multiset.mem_replicate] at hmem
      change slast = |convexAdjDeviation (cycleGraph 5) 0 j| at hj
      rw [hj, convexAdjDeviation_def, hmean0, sub_zero]
      rcases hmem with (h1 | ⟨_, h2⟩) | ⟨_, h3⟩
      · rw [h1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.sqrt 5 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith
      · rw [h2, abs_of_neg (by linarith : (-1 - Real.sqrt 5) / 2 < 0)]; linarith
      · rw [h3, abs_of_pos (by linarith : 0 < (Real.sqrt 5 - 1) / 2)]
  have hslast_pos : 0 < slast := by rw [hslast_eq]; linarith
  have hpiece := (cor_regular_piecewise hconn hn5 hreg5 le_rfl zero_lt_one).1
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hslast_pos.ne'] at hpiece
  have hsim : 2 * (1 - (0 : ℝ)) * (Fintype.card (Fin 5) : ℝ) * (2 : ℝ) * Real.sqrt slast /
      ((2 : ℝ) + slast) =
      20 * Real.sqrt ((Real.sqrt 5 - 1) / 2) / (2 + (Real.sqrt 5 - 1) / 2) := by
    rw [hslast_eq, Fintype.card_fin]; norm_num
  exact ⟨hconn, hn5, hreg5, hslast_eq, hslast_pos, hpiece, hsim ▸ hpiece⟩

end ConcreteWitness

end Papers.arxiv_2304_00554
