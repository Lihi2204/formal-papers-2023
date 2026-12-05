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

public import Papers.arxiv_2304_00554.Eigenvalues
public import Papers.arxiv_2304_00554.ZagrebBounds
public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacianSpec

import PaperLib.Analysis.Matrix.BhatiaDavis

/-!
# Zero-Minimal-Deviation Energy Lower Bounds for the $A_\alpha$-Matrix

Formalizes Section 4 `theorem4` and its regular and repaired non-regular corollaries from
Konch–Bharali–Pirzada (`arXiv:2304.00554`) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

* `thm_4_convexAdjEnergy_ge_of_min_zero`, `thm_4_convexAdjEnergy_eq_iff_of_min_zero`:
  when $s_{n-1} = 0$, $E(A_\alpha(G)) \ge y / s_0$, with equality iff either $G \cong K_{n/2,n/2}$
  ($n \ge 4$ even) or $G$ has spectrum $\{\bar{p} + h, \bar{p} - h, [\bar{p}]^{n-2}\}$ with
  $h > \frac{2m}{n}(1 - \alpha)$.
* `nonregularAbsDevUpperBound`, `nonregularAbsDevUpperBound_def`,
  `nonregularAbsDevUpperBound_pos`: repaired upper bound on the largest absolute deviation $s_0$
  for general and non-regular graphs.
* `convexAdjLowerGershgorin`, `sortedConvexAdjAbsDev_zero_le_nonregularUpperBound`:
  signed Gershgorin lower bound on $p_{n-1}$ and induced upper bound on $s_0$.
* `cor_thm_4_regular`, `cor_thm_4_nonregular_repaired`, `cor_thm_4_nonregular_repaired_lt`:
  regular lower bound $E(A_\alpha(G)) \ge (1 - \alpha) n$ (equality iff $G \cong K_{n/2,n/2}$) and
  repaired Milovanović lower bound for connected non-regular graphs.

## Source correspondence (`main.tex`, `arXiv:2304.00554`)

* `\label{theorem4}` (`L373-398`): `thm_4_convexAdjEnergy_ge_of_min_zero`,
  `thm_4_convexAdjEnergy_eq_iff_of_min_zero`.
* Corollary of `\label{theorem4}` (`L399-415`): `cor_thm_4_regular`,
  `nonregularAbsDevUpperBound`, `convexAdjLowerGershgorin`,
  `sortedConvexAdjAbsDev_zero_le_nonregularUpperBound`, `cor_thm_4_nonregular_repaired`,
  `cor_thm_4_nonregular_repaired_lt` (repaired $\alpha^2$ factor and corrected $s_0$ bound).
-/

public section

open scoped Matrix Finset
open SimpleGraph

namespace Papers.arxiv_2304_00554

/-! ### 1. Combinatorial, Spectral, and Bipartite Helpers -/

section Helpers

private lemma connected_pos_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    1 ≤ #G.edgeFinset := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ => exact Finset.card_pos.mpr ⟨s(u, w), G.mem_edgeFinset.mpr hadj⟩

private lemma sortedConvexAdjAbsDev_zero_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα1 : α < 1) :
    0 < sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ := by
  have hy_pos : 0 < convexAdjEnergyVar G α := convexAdjEnergyVar_pos G hm hα1
  have hs0_nn : 0 ≤ sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ :=
    sortedConvexAdjAbsDev_nonneg G α ⟨0, Fintype.card_pos⟩
  refine hs0_nn.lt_of_ne' fun h0 ↦ ?_
  have hsum : ∑ i : Fin (Fintype.card V), convexAdjDeviation G α i ^ 2 ≤ 0 := by
    rw [← sum_sq_sortedConvexAdjAbsDev]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hle : sortedConvexAdjAbsDev G α i ≤ 0 :=
      h0 ▸ sortedConvexAdjAbsDev_antitone G α (Fin.zero_le i)
    have hzero : sortedConvexAdjAbsDev G α i = 0 :=
      le_antisymm hle (sortedConvexAdjAbsDev_nonneg G α i)
    rw [hzero]
    norm_num
  rw [lemma_2_sum_sq_deviation] at hsum
  linarith

private lemma isRegularOfDegree_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
  have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hreg_sum : ∑ _v : V, (r : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum, ← hreg_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [hreg v]

private lemma averageDegree_lt_maxDegree_of_not_isRegular {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hnreg : ¬ G.IsRegular) :
    G.averageDegree < (G.maxDegree : ℝ) := by
  have hsum : ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) * G.averageDegree := by
    rw [mul_comm, G.averageDegree_mul_card_eq_sum_degrees]
  have hle :
      (Fintype.card V : ℝ) * G.averageDegree ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
    rw [← hsum]
    calc ∑ v : V, (G.degree v : ℝ) ≤ ∑ _v : V, (G.maxDegree : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.degree_le_maxDegree v)
      _ = (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (le_of_mul_le_mul_left hle hn_pos).lt_of_ne fun heq ↦ hnreg ?_
  have hdiff : ∑ v : V, ((G.maxDegree : ℝ) - (G.degree v : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum, heq,
      sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
    sub_nonneg.mpr (Nat.cast_le.mpr (G.degree_le_maxDegree v))).mp hdiff
  refine G.isRegular_iff.mpr ⟨G.maxDegree, fun v ↦ ?_⟩
  exact Nat.cast_injective (sub_eq_zero.mp (hzero v (Finset.mem_univ v))).symm

private lemma convexAdjMatrix_eigenvector_neighbor_flip {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {α : ℝ} (hα1 : α < 1) {x : V → ℝ}
    (hx_eig : G.convexAdjMatrix α *ᵥ x = ((r : ℝ) * (2 * α - 1)) • x) :
    ∀ u : V, ∑ w ∈ G.neighborFinset u, x w = -(r : ℝ) * x u := by
  intro u
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hu := congrFun hx_eig u
  rw [convexAdjMatrix_mulVec_apply, hreg u, Pi.smul_apply, smul_eq_mul] at hu
  have hfac : (1 - α) * (∑ w ∈ G.neighborFinset u, x w + (r : ℝ) * x u) = 0 := by
    linear_combination hu
  linarith [(mul_eq_zero.mp hfac).resolve_left h1α]

private lemma exists_iso_completeBipartite_self_of_connected_regular {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r : ℕ}
    (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree r) (hn : Fintype.card V = 2 * r) {α : ℝ}
    (hα1 : α < 1) (hmem : (r : ℝ) * (2 * α - 1) ∈ G.convexAdjSpectrum α) :
    Nonempty (G ≃g completeBipartiteGraph (Fin (Fintype.card V / 2))
      (Fin (Fintype.card V / 2))) := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨x, hx_ne, hx_eig⟩ := (mem_convexAdjSpectrum_iff_exists_eigenvector G α _).mp hmem
  have hsum := convexAdjMatrix_eigenvector_neighbor_flip hreg hα1 hx_eig
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun v ↦ |x v|)
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun v ↦ |x v|)
  have hu₀_eq : |x u₀| = M := hu₀.symm
  have hleM : ∀ w : V, |x w| ≤ M := fun w ↦ Finset.le_sup' (fun v ↦ |x v|) (Finset.mem_univ w)
  have hM_pos : 0 < M := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
    exact lt_of_lt_of_le (abs_pos.mpr hv₀) (hleM v₀)
  have hflip : ∀ u : V, |x u| = M → ∀ w ∈ G.neighborFinset u, x w = -x u := by
    intro u hu w hw
    rcases le_or_gt 0 (x u) with hxu | hxu
    · have hxuM : x u = M := by rwa [abs_of_nonneg hxu] at hu
      have hzero : ∑ y ∈ G.neighborFinset u, (M + x y) = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, hreg u,
          nsmul_eq_mul, hsum u, hxuM]
        ring
      have hnonneg : ∀ y ∈ G.neighborFinset u, 0 ≤ M + x y := fun y _ ↦ by
        have := (abs_le.mp (hleM y)).1
        linarith
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero w hw
      linarith
    · have hxuM : x u = -M := by
        rw [abs_of_neg hxu] at hu
        linarith
      have hzero : ∑ y ∈ G.neighborFinset u, (M - x y) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, hreg u,
          nsmul_eq_mul, hsum u, hxuM]
        ring
      have hnonneg : ∀ y ∈ G.neighborFinset u, 0 ≤ M - x y := fun y _ ↦ by
        have := (abs_le.mp (hleM y)).2
        linarith
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero w hw
      linarith
  have hwalk : ∀ {a b : V}, G.Walk a b → |x a| = M → |x b| = M := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | @cons u v w huv _ ih =>
      apply ih
      have hv_eq := hflip u ha v ((G.mem_neighborFinset u v).mpr huv)
      rwa [hv_eq, abs_neg]
  have hall_abs : ∀ v : V, |x v| = M := fun v ↦ by
    obtain ⟨p⟩ := hG u₀ v
    exact hwalk p hu₀_eq
  have hadj_flip : ∀ {u v : V}, G.Adj u v → x v = -x u := fun {u v} huv ↦
    hflip u (hall_abs u) v ((G.mem_neighborFinset u v).mpr huv)
  have hall_sign : ∀ v : V, x v = M ∨ x v = -M := fun v ↦ abs_eq hM_pos.le |>.mp (hall_abs v)
  let A : Finset V := Finset.univ.filter (fun v : V ↦ 0 < x v)
  let B : Finset V := Finset.univ.filter (fun v : V ↦ x v < 0)
  have hmemA : ∀ {v : V}, v ∈ A ↔ x v = M := fun {v} ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hall_sign v with h | h <;> rw [h] <;> constructor <;> intro hv <;> linarith
  have hmemB : ∀ {v : V}, v ∈ B ↔ x v = -M := fun {v} ↦ by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hall_sign v with h | h <;> rw [h] <;> constructor <;> intro hv <;> linarith
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [Finset.mem_union, hmemA, hmemB, Finset.mem_univ, iff_true]
    exact hall_sign v
  have hcard_sum : A.card + B.card = 2 * r := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hn]
  have hsubAB : ∀ u ∈ A, G.neighborFinset u ⊆ B := fun u hu w hw ↦ by
    have hwu := hadj_flip ((G.mem_neighborFinset u w).mp hw)
    rw [hmemB, hwu, hmemA.mp hu]
  have hsubBA : ∀ u ∈ B, G.neighborFinset u ⊆ A := fun u hu w hw ↦ by
    have hwu := hadj_flip ((G.mem_neighborFinset u w).mp hw)
    rw [hmemA, hwu, hmemB.mp hu, neg_neg]
  have hr_le_B : ∀ u ∈ A, r ≤ B.card := fun u hu ↦ by
    rw [← hreg u, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (hsubAB u hu)
  have hr_le_A : ∀ u ∈ B, r ≤ A.card := fun u hu ↦ by
    rw [← hreg u, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (hsubBA u hu)
  have hdeg0 : 1 ≤ (G.neighborFinset u₀).card := by
    rw [G.card_neighborFinset_eq_degree, hreg u₀]; exact hr
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hdeg0
  have hA_ne : A.Nonempty := by
    rcases hall_sign u₀ with hu | hu
    · exact ⟨u₀, hmemA.mpr hu⟩
    · exact ⟨w₀, hsubBA u₀ (hmemB.mpr hu) hw₀⟩
  have hB_ne : B.Nonempty := by
    rcases hall_sign u₀ with hu | hu
    · exact ⟨w₀, hsubAB u₀ (hmemA.mpr hu) hw₀⟩
    · exact ⟨u₀, hmemB.mpr hu⟩
  obtain ⟨a₀, ha₀⟩ := hA_ne
  obtain ⟨b₀, hb₀⟩ := hB_ne
  have hB_card : B.card = r := by have := hr_le_B a₀ ha₀; have := hr_le_A b₀ hb₀; omega
  have hA_card : A.card = r := by omega
  have hnbrA : ∀ u ∈ A, G.neighborFinset u = B := fun u hu ↦ by
    refine Finset.eq_of_subset_of_card_le (hsubAB u hu) ?_
    rw [G.card_neighborFinset_eq_degree, hreg u, hB_card]
  have hadj_iff : ∀ u v : V, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
    intro u v
    constructor
    · intro huv
      have hvu := hadj_flip huv
      rcases hall_sign u with hu | hu
      · left; exact ⟨hmemA.mpr hu, hmemB.mpr (by linarith)⟩
      · right; exact ⟨hmemB.mpr hu, hmemA.mpr (by linarith)⟩
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact (G.mem_neighborFinset u v).mp (hnbrA u hu ▸ hv)
      · exact ((G.mem_neighborFinset v u).mp (hnbrA v hv ▸ hu)).symm
  have hnotA_iff_B : ∀ u : V, u ∉ A ↔ u ∈ B := fun u ↦ by
    constructor
    · intro hu
      have := hunion ▸ Finset.mem_univ u
      exact (Finset.mem_union.mp this).resolve_left hu
    · intro hu ha
      exact Finset.disjoint_left.mp hdisj ha hu
  let ePart : V ≃ ↥A ⊕ ↥B :=
    { toFun := fun v ↦ if hv : v ∈ A then Sum.inl ⟨v, hv⟩
        else Sum.inr ⟨v, (hnotA_iff_B v).mp hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp [hv]
        · simp [(hnotA_iff_B v).mpr hv] }
  have hisoPart : G ≃g completeBipartiteGraph ↥A ↥B :=
    { toEquiv := ePart
      map_rel_iff' := by
        intro u v
        rw [hadj_iff u v]
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
        · have huB : u ∉ B := fun h ↦ Finset.disjoint_left.mp hdisj hu h
          have hvB : v ∉ B := fun h ↦ Finset.disjoint_left.mp hdisj hv h
          simp [ePart, hu, hv, huB, hvB]
        · have hvB := (hnotA_iff_B v).mp hv
          simp [ePart, hu, hv, hvB]
        · have huB := (hnotA_iff_B u).mp hu
          simp [ePart, hu, hv, huB]
        · have huB := (hnotA_iff_B u).mp hu
          have hvB := (hnotA_iff_B v).mp hv
          simp [ePart, hu, hv, huB, hvB] }
  have hr_div : Fintype.card V / 2 = r := by omega
  let eA : ↥A ≃ Fin (Fintype.card V / 2) :=
    Fintype.equivFinOfCardEq (by simp [hr_div, hA_card])
  let eB : ↥B ≃ Fin (Fintype.card V / 2) :=
    Fintype.equivFinOfCardEq (by simp [hr_div, hB_card])
  exact ⟨hisoPart.trans (completeBipartiteGraphCongr eA eB)⟩

private lemma convexAdjSpectrum_completeBipartiteGraph_self {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα1 : α ≤ 1)
    [DecidableRel (completeBipartiteGraph (Fin k) (Fin k)).Adj] :
    (completeBipartiteGraph (Fin k) (Fin k)).convexAdjSpectrum α =
      {(k : ℝ), (k : ℝ) * (2 * α - 1)} + Multiset.replicate (2 * k - 2) (α * (k : ℝ)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hiso := IsBipartite.completeBipartiteGraph (Fin k) (Fin k)
  rw [← hiso.convexLapSpectrum_eq_convexAdjSpectrum α, convexLapSpectrum_completeBipartiteGraph α]
  simp only [Fintype.card_fin]
  have h1α : 0 ≤ 2 * (k : ℝ) * (1 - α) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hα_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    positivity
  have hdisc : α ^ 2 * ((k : ℝ) + (k : ℝ)) ^ 2 + 4 * (k : ℝ) * (k : ℝ) * (1 - 2 * α) =
      (2 * (k : ℝ) * (1 - α)) ^ 2 := by
    ring
  have hplus : completeBipartiteLapRootPlus k k α = (k : ℝ) := by
    rw [completeBipartiteLapRootPlus_def, hdisc, Real.sqrt_sq h1α]
    ring
  have hminus : completeBipartiteLapRootMinus k k α = (k : ℝ) * (2 * α - 1) := by
    rw [completeBipartiteLapRootMinus_def, hdisc, Real.sqrt_sq h1α]
    ring
  rw [hplus, hminus, add_assoc, ← Multiset.replicate_add, show (k - 1) + (k - 1) = 2 * k - 2 by
    omega]

private lemma convexAdjEnergy_eq_div_of_spectrum_eq_pair_add_replicate {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {α h : ℝ} (hh : 0 < h)
    (hspec : G.convexAdjSpectrum α =
      {convexAdjMean G α + h, convexAdjMean G α - h} +
        Multiset.replicate (Fintype.card V - 2) (convexAdjMean G α)) :
    convexAdjEnergy G α =
      convexAdjEnergyVar G α / sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ := by
  let pmean := convexAdjMean G α
  have hsum_abs : ((G.convexAdjSpectrum α).map (fun x ↦ |x - pmean|)).sum =
      convexAdjEnergy G α := by
    rw [convexAdjSpectrum_eq_map_univ_sorted, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    simp only [convexAdjEnergy_def, convexAdjDeviation_def, Function.comp_def, pmean]
  have hE : convexAdjEnergy G α = 2 * h := by
    rw [← hsum_abs, hspec, Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.map_add,
      Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_singleton,
      Multiset.sum_replicate]
    simp only [pmean, add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos hh, sub_self,
      abs_zero, smul_zero, add_zero]
    ring
  have hsum_sq : ((G.convexAdjSpectrum α).map (fun x ↦ (x - pmean) ^ 2)).sum =
      convexAdjEnergyVar G α := by
    rw [← lemma_2_sum_sq_deviation, convexAdjSpectrum_eq_map_univ_sorted, Multiset.map_map,
      ← Finset.sum_eq_multiset_sum]
    simp only [convexAdjDeviation_def, Function.comp_def, pmean]
  have hy : convexAdjEnergyVar G α = 2 * h ^ 2 := by
    rw [← hsum_sq, hspec, Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.map_add,
      Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_singleton,
      Multiset.sum_replicate]
    simp only [pmean, add_sub_cancel_left, sub_sub_cancel_left, neg_sq, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_zero, add_zero]
    ring
  have hs0_le : sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ ≤ h := by
    obtain ⟨j, hj⟩ := exists_sortedConvexAdjAbsDev_eq G α ⟨0, Fintype.card_pos⟩
    have hmem : G.sortedConvexAdjEigenvalue α j ∈ G.convexAdjSpectrum α := by
      rw [convexAdjSpectrum_eq_map_univ_sorted]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    rw [hspec, Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.mem_replicate] at hmem
    rw [hj, convexAdjDeviation_def]
    rcases hmem with (h1 | h2) | ⟨_, h3⟩
    · rw [h1, add_sub_cancel_left, abs_of_pos hh]
    · rw [h2, sub_sub_cancel_left, abs_neg, abs_of_pos hh]
    · rw [h3, sub_self, abs_zero]
      exact hh.le
  have h_le_s0 : h ≤ sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ := by
    have hmem : pmean + h ∈ G.convexAdjSpectrum α := by
      rw [hspec, Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons]
      exact Or.inl (Or.inl rfl)
    rw [convexAdjSpectrum_eq_map_univ_sorted, Multiset.mem_map] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    have hle := abs_convexAdjDeviation_le_sortedConvexAdjAbsDev_zero G α j
    rwa [convexAdjDeviation_def, hj, add_sub_cancel_left, abs_of_pos hh] at hle
  have hs0_eq : sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ = h := le_antisymm hs0_le h_le_s0
  rw [hE, hy, hs0_eq]
  have hh_ne : h ≠ 0 := hh.ne'
  field_simp

end Helpers

/-! ### 2. `theorem4` (`main.tex:373-398`) -/

section Theorem4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Zero-minimal-deviation $A_\alpha$-energy lower bound: for any connected graph `G` of order
`n ≥ 2` and `α < 1`, if `sortedConvexAdjAbsDev G α ⟨n - 1, _⟩ = 0`, then
`convexAdjEnergyVar G α / sortedConvexAdjAbsDev G α ⟨0, _⟩ ≤ convexAdjEnergy G α`. -/
theorem thm_4_convexAdjEnergy_ge_of_min_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα1 : α < 1)
    (hslast : sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩ = 0) :
    convexAdjEnergyVar G α / sortedConvexAdjAbsDev G α ⟨0, by omega⟩ ≤ convexAdjEnergy G α := by
  have : Nonempty V := hG.nonempty
  have hm : 1 ≤ #G.edgeFinset := connected_pos_card_edgeFinset hG hn
  have hs0_pos : 0 < sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ :=
    sortedConvexAdjAbsDev_zero_pos G hm hα1
  have hob := lemma_3_oboudi_ineq (by omega : 1 ≤ Fintype.card V)
    (sortedConvexAdjAbsDev_antitone G α)
  have hslast' :
      sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = 0 :=
    hslast
  rw [hslast', mul_zero, add_zero, add_zero, sum_sq_sortedConvexAdjAbsDev,
    lemma_2_sum_sq_deviation, ← convexAdjEnergy_eq_sum_sorted] at hob
  exact (div_le_iff₀ hs0_pos).mpr hob

/-- Equality characterization for `thm_4_convexAdjEnergy_ge_of_min_zero` on connected graphs of
order `n ≥ 2` and `α ∈ [0, 1)`: equality holds iff either `n ≥ 4` is even and
`G ≃g completeBipartiteGraph (Fin (n / 2)) (Fin (n / 2))`, or there exists
`h > (2m / n) * (1 - α)` such that `G.convexAdjSpectrum α` equals
`{convexAdjMean G α + h, convexAdjMean G α - h} + replicate (n - 2) (convexAdjMean G α)`. -/
theorem thm_4_convexAdjEnergy_eq_iff_of_min_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hslast : sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩ = 0) :
    convexAdjEnergy G α =
        convexAdjEnergyVar G α / sortedConvexAdjAbsDev G α ⟨0, by omega⟩ ↔
      (Even (Fintype.card V) ∧ 4 ≤ Fintype.card V ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin (Fintype.card V / 2))
          (Fin (Fintype.card V / 2)))) ∨
      (∃ h : ℝ, 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) * (1 - α) < h ∧
        G.convexAdjSpectrum α =
          {convexAdjMean G α + h, convexAdjMean G α - h} +
            Multiset.replicate (Fintype.card V - 2) (convexAdjMean G α)) := by
  have : Nonempty V := hG.nonempty
  have hm : 1 ≤ #G.edgeFinset := connected_pos_card_edgeFinset hG hn
  have hs0_pos : 0 < sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ :=
    sortedConvexAdjAbsDev_zero_pos G hm hα1
  let n : ℕ := Fintype.card V
  let s0 : ℝ := sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩
  let slast : ℝ := sortedConvexAdjAbsDev G α ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let pmean : ℝ := convexAdjMean G α
  constructor
  · intro heq
    have hob_eq : (∑ i : Fin n, sortedConvexAdjAbsDev G α i) * (s0 + slast) =
        ∑ i : Fin n, sortedConvexAdjAbsDev G α i ^ 2 + (n : ℝ) * s0 * slast := by
      have hmul : convexAdjEnergy G α * s0 = convexAdjEnergyVar G α :=
        (eq_div_iff hs0_pos.ne').mp heq
      have hsl : slast = 0 := hslast
      rw [hsl, mul_zero, add_zero, add_zero, sum_sq_sortedConvexAdjAbsDev,
        lemma_2_sum_sq_deviation, ← convexAdjEnergy_eq_sum_sorted]
      exact hmul
    obtain ⟨t, ht1, htn, hs_head, hs_tail⟩ :=
      (lemma_3_oboudi_eq_iff (by omega : 1 ≤ n) (sortedConvexAdjAbsDev_antitone G α)).mp hob_eq
    have htn_lt : t < n := by
      by_contra hge
      have hlt_last : (n - 1 : ℕ) < t := by omega
      have heq_last := hs_head ⟨n - 1, by omega⟩ hlt_last
      have : s0 = 0 := heq_last.symm.trans hslast
      linarith [hs0_pos]
    let σ := Tuple.sortDesc (fun j : Fin n ↦ |convexAdjDeviation G α j|)
    have habs_cases : ∀ j : Fin n,
        |convexAdjDeviation G α j| = s0 ∨ |convexAdjDeviation G α j| = 0 := fun j ↦ by
      have hσ : |convexAdjDeviation G α j| = sortedConvexAdjAbsDev G α (σ.symm j) := by
        rw [sortedConvexAdjAbsDev_def]
        dsimp only [σ]
        rw [Equiv.apply_symm_apply]
      rw [hσ]
      rcases lt_or_ge (σ.symm j).1 t with hj | hj
      · exact Or.inl (hs_head _ hj)
      · exact Or.inr ((hs_tail _ hj).trans hslast)
    let j0 : Fin n := ⟨0, Fintype.card_pos⟩
    have hj0_pos : 2 * (#G.edgeFinset : ℝ) / (n : ℝ) * (1 - α) ≤ convexAdjDeviation G α j0 := by
      rw [convexAdjDeviation_def,
        ← G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le,
        convexAdjMean_def]
      have h4 : 2 * (#G.edgeFinset : ℝ) / (n : ℝ) ≤ G.convexAdjSpectralRadius α :=
        lemma_4_maxEigenvalue_ge G α
      have hring : 2 * (#G.edgeFinset : ℝ) / (n : ℝ) * (1 - α) =
          2 * (#G.edgeFinset : ℝ) / (n : ℝ) - 2 * α * (#G.edgeFinset : ℝ) / (n : ℝ) := by ring
      change 2 * (#G.edgeFinset : ℝ) / (n : ℝ) * (1 - α) ≤
        G.convexAdjSpectralRadius α - 2 * α * (#G.edgeFinset : ℝ) / (n : ℝ)
      linarith [h4, hring]
    have hm_real : (0 : ℝ) < (#G.edgeFinset : ℝ) := by exact_mod_cast hm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hbound_pos : 0 < 2 * (#G.edgeFinset : ℝ) / (n : ℝ) * (1 - α) := by positivity
    have hj0_dev_pos : 0 < convexAdjDeviation G α j0 := lt_of_lt_of_le hbound_pos hj0_pos
    have hj0_eq : convexAdjDeviation G α j0 = s0 := by
      rcases habs_cases j0 with h | h
      · rwa [abs_of_pos hj0_dev_pos] at h
      · rw [abs_of_pos hj0_dev_pos] at h
        linarith
    have hs0_ge : 2 * (#G.edgeFinset : ℝ) / (n : ℝ) * (1 - α) ≤ s0 := hj0_eq ▸ hj0_pos
    have hdev_cases : ∀ j : Fin n, j ≠ j0 →
        convexAdjDeviation G α j = -s0 ∨ convexAdjDeviation G α j = 0 := fun j hj ↦ by
      have hj_lt : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
      have hlt := proposition_1_sortedConvexAdjEigenvalue_lt_zero hG hα0 hα1 hj_lt
      have hdev_lt : convexAdjDeviation G α j < s0 := by
        rw [← hj0_eq, convexAdjDeviation_def, convexAdjDeviation_def]
        exact sub_lt_sub_right hlt pmean
      rcases habs_cases j with h | h
      · left
        rcases abs_eq hs0_pos.le |>.mp h with heq' | heq'
        · exact absurd heq' hdev_lt.ne
        · exact heq'
      · right
        exact abs_eq_zero.mp h
    let Spos : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n ↦ convexAdjDeviation G α j = s0)
    let Sneg : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n ↦ convexAdjDeviation G α j = -s0)
    let Szero : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n ↦ convexAdjDeviation G α j = 0)
    have hSpos_eq : Spos = {j0} := by
      ext j
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        by_contra hne
        rcases hdev_cases j hne with h1 | h2 <;> linarith [hs0_pos]
      · rintro rfl
        exact hj0_eq
    have hdisj_pn : Disjoint Spos Sneg :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith [hs0_pos]
    have hdisj_pz : Disjoint Spos Szero :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith [hs0_pos]
    have hdisj_nz : Disjoint Sneg Szero :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith [hs0_pos]
    have hunion_pn : Spos ∪ Sneg =
        Finset.univ.filter (fun j : Fin n ↦ |convexAdjDeviation G α j| = s0) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Spos, Sneg]
      constructor
      · rintro (h | h)
        · rw [h, abs_of_pos hs0_pos]
        · rw [h, abs_neg, abs_of_pos hs0_pos]
      · intro hj
        rcases abs_eq hs0_pos.le |>.mp hj with h | h
        · exact Or.inl h
        · exact Or.inr h
    have hcard_abs :
        (Finset.univ.filter (fun j : Fin n ↦ |convexAdjDeviation G α j| = s0)).card = t := by
      have h1 : (Finset.univ.filter (fun i : Fin n ↦ sortedConvexAdjAbsDev G α i = s0)).card =
          (Finset.univ.filter (fun i : Fin n ↦ i.1 < t)).card := by
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          by_contra hge
          have : s0 = 0 := hi.symm.trans ((hs_tail i (not_lt.mp hge)).trans hslast)
          linarith [hs0_pos]
        · exact hs_head i
      have h2 : (Finset.univ.filter (fun i : Fin n ↦ i.1 < t)).card = t := by
        rw [show Finset.univ.filter (fun i : Fin n ↦ i.1 < t) =
            Finset.univ.image (fun k : Fin t ↦ (⟨k.1, lt_of_lt_of_le k.isLt htn⟩ : Fin n)) by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩,
          Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h),
          Finset.card_univ, Fintype.card_fin]
      have hbij :
          (Finset.univ.filter (fun i : Fin n ↦ sortedConvexAdjAbsDev G α i = s0)).card =
          (Finset.univ.filter (fun j : Fin n ↦ |convexAdjDeviation G α j| = s0)).card := by
        refine Finset.card_bij (fun i _ ↦ σ i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hi' := (Finset.mem_filter.mp hi).2
            rw [sortedConvexAdjAbsDev_def] at hi'
            exact hi'⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [sortedConvexAdjAbsDev_def]
            dsimp only [σ]
            rw [Equiv.apply_symm_apply]
            exact (Finset.mem_filter.mp hj).2⟩, by simp⟩)
      rw [← hbij, h1, h2]
    have hSpos_card : Spos.card = 1 := by rw [hSpos_eq, Finset.card_singleton]
    have hSneg_card : Sneg.card = t - 1 := by
      have hsum := Finset.card_union_of_disjoint hdisj_pn
      rw [hunion_pn, hcard_abs, hSpos_card] at hsum
      omega
    have hunion_all : Spos ∪ Sneg ∪ Szero = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Spos, Sneg, Szero]
      by_cases hj : j = j0
      · subst hj; exact Or.inl (Or.inl hj0_eq)
      · rcases hdev_cases j hj with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
    have hdisj_pn_z : Disjoint (Spos ∪ Sneg) Szero :=
      Finset.disjoint_union_left.mpr ⟨hdisj_pz, hdisj_nz⟩
    have hSzero_card : Szero.card = n - t := by
      have h1 := Finset.card_union_of_disjoint hdisj_pn_z
      rw [hunion_all, Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj_pn, hSpos_card, hSneg_card] at h1
      omega
    have hsum_dev : ∑ j : Fin n, convexAdjDeviation G α j = (2 - (t : ℝ)) * s0 := by
      rw [← hunion_all, Finset.sum_union hdisj_pn_z, Finset.sum_union hdisj_pn]
      have hs1 : ∑ j ∈ Spos, convexAdjDeviation G α j = s0 := by
        rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
          hSpos_card, one_nsmul]
      have hs2 : ∑ j ∈ Sneg, convexAdjDeviation G α j = -((t - 1 : ℕ) : ℝ) * s0 := by
        rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
          hSneg_card, nsmul_eq_mul]
        ring
      have hs3 : ∑ j ∈ Szero, convexAdjDeviation G α j = 0 := by
        rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2]
        simp
      rw [hs1, hs2, hs3, Nat.cast_sub ht1, Nat.cast_one]
      ring
    have ht_eq : t = 2 := by
      have h0 : (2 - (t : ℝ)) * s0 = 0 := hsum_dev.symm.trans (lemma_2_sum_deviation_eq_zero G α)
      have htR : (t : ℝ) = ((2 : ℕ) : ℝ) := by
        have := (mul_eq_zero.mp h0).resolve_right hs0_pos.ne'
        push_cast
        linarith
      exact Nat.cast_injective htR
    have hn3 : 3 ≤ n := by omega
    have hSneg_card' : Sneg.card = 1 := by omega
    have hSzero_card' : Szero.card = n - 2 := by omega
    have hspec : G.convexAdjSpectrum α =
        {pmean + s0, pmean - s0} + Multiset.replicate (n - 2) pmean := by
      have hval : (Finset.univ : Finset (Fin n)).val = Spos.val + Sneg.val + Szero.val := by
        calc (Finset.univ : Finset (Fin n)).val
            = ((Spos ∪ Sneg) ∪ Szero).val := by rw [hunion_all]
          _ = ((Spos ∪ Sneg).disjUnion Szero hdisj_pn_z).val := by
              rw [Finset.disjUnion_eq_union]
          _ = (Spos ∪ Sneg).val + Szero.val := Finset.disjUnion_val _ _ _
          _ = (Spos.disjUnion Sneg hdisj_pn).val + Szero.val := by
              rw [Finset.disjUnion_eq_union]
          _ = Spos.val + Sneg.val + Szero.val := by rw [Finset.disjUnion_val]
      have hm1 : Multiset.map (G.sortedConvexAdjEigenvalue α) Spos.val =
          Multiset.replicate 1 (pmean + s0) := by
        calc Multiset.map (G.sortedConvexAdjEigenvalue α) Spos.val
            = Multiset.map (fun _ ↦ pmean + s0) Spos.val := by
              refine Multiset.map_congr rfl fun j hj ↦ ?_
              have hj' := (Finset.mem_filter.mp (show j ∈ Spos from hj)).2
              rw [convexAdjDeviation_def] at hj'
              linarith
          _ = Multiset.replicate Spos.val.card (pmean + s0) := Multiset.map_const' _ _
          _ = Multiset.replicate 1 (pmean + s0) := by rw [Finset.card_val, hSpos_card]
      have hm2 : Multiset.map (G.sortedConvexAdjEigenvalue α) Sneg.val =
          Multiset.replicate 1 (pmean - s0) := by
        calc Multiset.map (G.sortedConvexAdjEigenvalue α) Sneg.val
            = Multiset.map (fun _ ↦ pmean - s0) Sneg.val := by
              refine Multiset.map_congr rfl fun j hj ↦ ?_
              have hj' := (Finset.mem_filter.mp (show j ∈ Sneg from hj)).2
              rw [convexAdjDeviation_def] at hj'
              linarith
          _ = Multiset.replicate Sneg.val.card (pmean - s0) := Multiset.map_const' _ _
          _ = Multiset.replicate 1 (pmean - s0) := by rw [Finset.card_val, hSneg_card']
      have hm3 : Multiset.map (G.sortedConvexAdjEigenvalue α) Szero.val =
          Multiset.replicate (n - 2) pmean := by
        calc Multiset.map (G.sortedConvexAdjEigenvalue α) Szero.val
            = Multiset.map (fun _ ↦ pmean) Szero.val := by
              refine Multiset.map_congr rfl fun j hj ↦ ?_
              have hj' := (Finset.mem_filter.mp (show j ∈ Szero from hj)).2
              rw [convexAdjDeviation_def] at hj'
              linarith
          _ = Multiset.replicate Szero.val.card pmean := Multiset.map_const' _ _
          _ = Multiset.replicate (n - 2) pmean := by rw [Finset.card_val, hSzero_card']
      rw [convexAdjSpectrum_eq_map_univ_sorted, hval, Multiset.map_add, Multiset.map_add,
        hm1, hm2, hm3]
      simp [Multiset.insert_eq_cons, Multiset.singleton_add]
    rcases lt_or_eq_of_le hs0_ge with hs0_lt | hs0_eq'
    · exact Or.inr ⟨s0, hs0_lt, hspec⟩
    · left
      have hrad : G.convexAdjSpectralRadius α = 2 * (#G.edgeFinset : ℝ) / (n : ℝ) := by
        rw [G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le]
        have hj0' : convexAdjDeviation G α j0 = s0 := hj0_eq
        rw [convexAdjDeviation_def, convexAdjMean_def] at hj0'
        change G.sortedConvexAdjEigenvalue α j0 -
          2 * α * (#G.edgeFinset : ℝ) / (n : ℝ) = s0 at hj0'
        have hring : 2 * (#G.edgeFinset : ℝ) / (n : ℝ) * (1 - α) =
            2 * (#G.edgeFinset : ℝ) / (n : ℝ) -
              2 * α * (#G.edgeFinset : ℝ) / (n : ℝ) := by ring
        change G.sortedConvexAdjEigenvalue α j0 = 2 * (#G.edgeFinset : ℝ) / (n : ℝ)
        linarith [hj0', hs0_eq', hring]
      have hreg : G.IsRegular := (lemma_4_maxEigenvalue_eq_iff_isRegular G hα0 hα1.le).mp hrad
      obtain ⟨r, hreg_r⟩ := (G.isRegular_iff).mp hreg
      have h2m : 2 * (#G.edgeFinset : ℝ) = (n : ℝ) * (r : ℝ) :=
        isRegularOfDegree_two_mul_card_edgeFinset hreg_r
      have hr_pos : 1 ≤ r := by
        by_contra hr0
        have hr_eq0 : r = 0 := by omega
        rw [hr_eq0, Nat.cast_zero, mul_zero] at h2m
        linarith
      have hy_reg : convexAdjEnergyVar G α = (1 - α) ^ 2 * ((n : ℝ) * (r : ℝ)) := by
        rw [convexAdjEnergyVar_eq_alpha_sq_degVar_add, hreg.degreeVariance_eq_zero, mul_zero,
          mul_zero, zero_add, h2m]
      have hs0_reg : s0 = (r : ℝ) * (1 - α) := by
        rw [← hs0_eq', h2m]
        field_simp [hn_pos.ne']
      have hy_spec : convexAdjEnergyVar G α = 2 * s0 ^ 2 := by
        have hsum_sq : ((G.convexAdjSpectrum α).map (fun x ↦ (x - pmean) ^ 2)).sum =
            convexAdjEnergyVar G α := by
          rw [← lemma_2_sum_sq_deviation, convexAdjSpectrum_eq_map_univ_sorted, Multiset.map_map,
            ← Finset.sum_eq_multiset_sum]
          simp only [convexAdjDeviation_def, Function.comp_def, pmean]
        rw [← hsum_sq, hspec, Multiset.insert_eq_cons, ← Multiset.singleton_add,
          Multiset.map_add, Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton,
          Multiset.map_replicate, Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton,
          Multiset.sum_singleton, Multiset.sum_replicate]
        simp only [add_sub_cancel_left, sub_sub_cancel_left, neg_sq, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_zero, add_zero]
        ring
      have hr_eq_n : 2 * r = n := by
        have hdiff : (1 - α) ^ 2 * (r : ℝ) * (2 * (r : ℝ) - (n : ℝ)) = 0 := by
          have h1 : 2 * ((r : ℝ) * (1 - α)) ^ 2 = (1 - α) ^ 2 * ((n : ℝ) * (r : ℝ)) := by
            rw [← hs0_reg, ← hy_spec, hy_reg]
          linear_combination h1
        have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2r : 2 * (r : ℝ) = (n : ℝ) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
            (mul_ne_zero (pow_ne_zero 2 h1α_pos.ne') hrR))
        exact Nat.cast_injective (show ((2 * r : ℕ) : ℝ) = (n : ℝ) by push_cast; exact h2r)
      have hpmean_r : pmean = α * (r : ℝ) := isRegularOfDegree_convexAdjMean_eq hreg_r α
      have hmem_eig : (r : ℝ) * (2 * α - 1) ∈ G.convexAdjSpectrum α := by
        rw [hspec, Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton]
        refine Or.inl (Or.inr ?_)
        rw [hpmean_r, hs0_reg]
        ring
      have heven : Even n := ⟨r, by omega⟩
      refine ⟨heven, by omega,
        exists_iso_completeBipartite_self_of_connected_regular hG hr_pos hreg_r hr_eq_n.symm hα1
          hmem_eig⟩
  · rintro (⟨heven, hn4, ⟨e⟩⟩ | ⟨h, hlt, hspec⟩)
    · classical
      let k : ℕ := n / 2
      have hk2 : 2 ≤ k := by dsimp [k]; omega
      have hnk : n = 2 * k := by dsimp [k]; obtain ⟨m, hm'⟩ := heven; omega
      have hdeg_e : ∀ v : V, G.degree v = k := fun v ↦ by
        rw [← e.degree_eq v]
        rcases hev : e v with u | w
        · rw [← SimpleGraph.card_neighborFinset_eq_degree]
          change ((completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (Sum.inl u)).card = k
          have hset : (completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (Sum.inl u) =
              Finset.univ.image Sum.inr := by
            ext x; cases x <;> simp
          rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
            Fintype.card_fin]
        · have hset : (completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (Sum.inr w) =
              Finset.univ.image Sum.inl := by
            ext x; cases x <;> simp
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          change ((completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (Sum.inr w)).card = k
          rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
            Fintype.card_fin]
      have hmean_k : pmean = α * (k : ℝ) := isRegularOfDegree_convexAdjMean_eq hdeg_e α
      have hh_pos : 0 < (1 - α) * (k : ℝ) := mul_pos (sub_pos.mpr hα1) (by exact_mod_cast (by
        omega : 0 < k))
      have hspec_k : G.convexAdjSpectrum α =
          {pmean + (1 - α) * (k : ℝ), pmean - (1 - α) * (k : ℝ)} +
            Multiset.replicate (n - 2) pmean := by
        rw [e.convexAdjSpectrum_eq α,
          convexAdjSpectrum_completeBipartiteGraph_self (by omega) hα1.le, hmean_k, ← hnk]
        congr 1
        · congr 1
          · ring
          · congr 1; ring
      exact convexAdjEnergy_eq_div_of_spectrum_eq_pair_add_replicate G hh_pos hspec_k
    · have hm_real : (0 : ℝ) < (#G.edgeFinset : ℝ) := by exact_mod_cast hm
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
      have hh_pos : 0 < h := lt_trans (by positivity) hlt
      exact convexAdjEnergy_eq_div_of_spectrum_eq_pair_add_replicate G hh_pos hspec

end Theorem4

/-! ### 3. Signed Gershgorin Lower Bound and Corollaries of Theorem 4 -/

section Corollaries

/-- Repaired upper bound on the largest absolute eigenvalue deviation $s_0$:
$\max\bigl(\Delta - \bar{p},\; \bar{p} - b(\alpha)\bigr)$, where $b(\alpha) = (2\alpha - 1)\delta$
for $\alpha \ge 1/2$ and $b(\alpha) = (2\alpha - 1)\Delta$ for $\alpha < 1/2$. -/
noncomputable def nonregularAbsDevUpperBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  max ((G.maxDegree : ℝ) - convexAdjMean G α)
    (convexAdjMean G α -
      if 1 / 2 ≤ α then (2 * α - 1) * (G.minDegree : ℝ)
      else (2 * α - 1) * (G.maxDegree : ℝ))

/-- Definitional expansion of `nonregularAbsDevUpperBound`. -/
theorem nonregularAbsDevUpperBound_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    nonregularAbsDevUpperBound G α =
      max ((G.maxDegree : ℝ) - convexAdjMean G α)
        (convexAdjMean G α -
          if 1 / 2 ≤ α then (2 * α - 1) * (G.minDegree : ℝ)
          else (2 * α - 1) * (G.maxDegree : ℝ)) := by
  rfl

/-- Signed Gershgorin lower bound on the smallest $A_\alpha$-eigenvalue for $\alpha \le 1$:
$(2\alpha - 1)\delta \le p_{n-1}$ for $\alpha \ge 1/2$ and $(2\alpha - 1)\Delta \le p_{n-1}$ for
$\alpha < 1/2$. -/
theorem convexAdjLowerGershgorin {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα1 : α ≤ 1) :
    (if 1 / 2 ≤ α then (2 * α - 1) * (G.minDegree : ℝ)
      else (2 * α - 1) * (G.maxDegree : ℝ)) ≤
      G.sortedConvexAdjEigenvalue α
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let hH := G.isHermitian_convexAdjMatrix α
  have hmin : hH.minEigenvalue = G.sortedConvexAdjEigenvalue α
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    rw [sortedConvexAdjEigenvalue_def, Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  rw [← hmin]
  refine le_trans ?_ hH.inf'_diag_sub_offDiagRowSum_le_minEigenvalue
  refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
  have hdiag : RCLike.re (G.convexAdjMatrix α u u) = α * (G.degree u : ℝ) := by
    simp [convexAdjMatrix_apply_self]
  have hoff : (G.convexAdjMatrix α).offDiagRowSum u = (1 - α) * (G.degree u : ℝ) := by
    rw [Matrix.offDiagRowSum_def]
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hterm : ∀ v ∈ Finset.univ.erase u, ‖G.convexAdjMatrix α u v‖ =
        if G.Adj u v then 1 - α else 0 := fun v hv ↦ by
      have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
      rw [convexAdjMatrix_apply_ne G α huv]
      split_ifs
      · exact Real.norm_of_nonneg h1α
      · exact norm_zero
    rw [Finset.sum_congr rfl hterm]
    have hfull : ∑ v : V, (if G.Adj u v then 1 - α else 0) =
        ∑ v ∈ Finset.univ.erase u, (if G.Adj u v then 1 - α else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      simp
    have hsub : Finset.univ.filter (fun v : V ↦ G.Adj u v) = G.neighborFinset u := by
      ext v; simp [mem_neighborFinset]
    rw [← hfull, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hsub,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  rw [hdiag, hoff, show α * (G.degree u : ℝ) - (1 - α) * (G.degree u : ℝ) =
      (2 * α - 1) * (G.degree u : ℝ) by ring]
  split_ifs with hhalf
  · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact_mod_cast G.minDegree_le_degree u
  · refine mul_le_mul_of_nonpos_left ?_ (by linarith)
    exact_mod_cast G.degree_le_maxDegree u

/-- Upper bound $s_0 \le \mathrm{nonregularAbsDevUpperBound}(G, \alpha)$ for $0 \le \alpha \le 1$.
-/
theorem sortedConvexAdjAbsDev_zero_le_nonregularUpperBound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ ≤ nonregularAbsDevUpperBound G α := by
  obtain ⟨j, hj⟩ := exists_sortedConvexAdjAbsDev_eq G α ⟨0, Fintype.card_pos⟩
  rw [hj, convexAdjDeviation_def, nonregularAbsDevUpperBound_def]
  have hup : G.sortedConvexAdjEigenvalue α j ≤ (G.maxDegree : ℝ) := by
    calc G.sortedConvexAdjEigenvalue α j
        ≤ G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ :=
          G.sortedConvexAdjEigenvalue_antitone α (Fin.zero_le j)
      _ = G.convexAdjSpectralRadius α :=
          (G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1).symm
      _ ≤ (G.maxDegree : ℝ) := convexAdjSpectralRadius_le_maxDegree G hα0 hα1
  have hlo : (if 1 / 2 ≤ α then (2 * α - 1) * (G.minDegree : ℝ)
        else (2 * α - 1) * (G.maxDegree : ℝ)) ≤ G.sortedConvexAdjEigenvalue α j := by
    refine (convexAdjLowerGershgorin G hα1).trans (G.sortedConvexAdjEigenvalue_antitone α ?_)
    change j.1 ≤ Fintype.card V - 1
    have := j.isLt
    omega
  rw [abs_le]
  constructor
  · linarith [le_max_right ((G.maxDegree : ℝ) - convexAdjMean G α)
      (convexAdjMean G α - if 1 / 2 ≤ α then (2 * α - 1) * (G.minDegree : ℝ)
        else (2 * α - 1) * (G.maxDegree : ℝ))]
  · linarith [le_max_left ((G.maxDegree : ℝ) - convexAdjMean G α)
      (convexAdjMean G α - if 1 / 2 ≤ α then (2 * α - 1) * (G.minDegree : ℝ)
        else (2 * α - 1) * (G.maxDegree : ℝ))]

/-- Strict positivity of `nonregularAbsDevUpperBound G α` whenever $1 \le m$ and
$0 \le \alpha < 1$. -/
theorem nonregularAbsDevUpperBound_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 < nonregularAbsDevUpperBound G α := by
  have hmax_pos : 1 ≤ G.maxDegree := by
    have hsum : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
    by_contra h0
    have hmax0 : G.maxDegree = 0 := by omega
    have hall0 : ∀ v : V, G.degree v = 0 := fun v ↦ by
      have := G.degree_le_maxDegree v
      omega
    have hzero : ∑ v : V, G.degree v = 0 := Finset.sum_eq_zero fun v _ ↦ hall0 v
    rw [hzero] at hsum
    omega
  have havg_le : G.averageDegree ≤ (G.maxDegree : ℝ) := by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) * G.averageDegree := by
      rw [mul_comm, G.averageDegree_mul_card_eq_sum_degrees]
    have hle : (Fintype.card V : ℝ) * G.averageDegree ≤
        (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
      rw [← hsum]
      calc ∑ v : V, (G.degree v : ℝ) ≤ ∑ _v : V, (G.maxDegree : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.degree_le_maxDegree v)
        _ = (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_mul_le_mul_left hle hn_pos
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hmax_real : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hmax_pos
  have hpos : 0 < (G.maxDegree : ℝ) - convexAdjMean G α := by
    rw [convexAdjMean_eq_alpha_mul_averageDegree]
    have hmul : α * G.averageDegree ≤ α * (G.maxDegree : ℝ) :=
      mul_le_mul_of_nonneg_left havg_le hα0
    nlinarith
  rw [nonregularAbsDevUpperBound_def]
  exact lt_of_lt_of_le hpos (le_max_left _ _)

private lemma not_convexAdj_minEigenvalue_le_of_connected_not_isRegular {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hnreg : ¬ G.IsRegular) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hα_half : α ≠ 1 / 2) :
    (if 1 / 2 ≤ α then (2 * α - 1) * (G.minDegree : ℝ)
      else (2 * α - 1) * (G.maxDegree : ℝ)) <
      G.sortedConvexAdjEigenvalue α ⟨Fintype.card V - 1, by
        have := hG.nonempty; exact Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have : Nonempty V := hG.nonempty
  refine (convexAdjLowerGershgorin G hα1.le).lt_of_ne' fun heq ↦ hnreg ?_
  let zlast : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmem : G.sortedConvexAdjEigenvalue α zlast ∈ G.convexAdjSpectrum α := by
    rw [convexAdjSpectrum_eq_map_univ_sorted]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ zlast)
  obtain ⟨v, hv_ne, hv_eig⟩ := (mem_convexAdjSpectrum_iff_exists_eigenvector G α _).mp hmem
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u ↦ |v u|)
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u ↦ |v u|)
  have hu₀_eq : |v u₀| = M := hu₀.symm
  have hleM : ∀ w : V, |v w| ≤ M := fun w ↦ Finset.le_sup' (fun u ↦ |v u|) (Finset.mem_univ w)
  have hM_pos : 0 < M := by
    obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hv_ne
    exact lt_of_lt_of_le (abs_pos.mpr hw₀) (hleM w₀)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  rcases lt_or_gt_of_ne hα_half with hlt | hgt
  · have hbound : G.sortedConvexAdjEigenvalue α zlast = (2 * α - 1) * (G.maxDegree : ℝ) := by
      split_ifs at heq with hhalf
      · linarith
      · exact heq
    have hstep : ∀ u : V, |v u| = M →
        G.degree u = G.maxDegree ∧ ∀ w ∈ G.neighborFinset u, |v w| = M := by
      intro u hu
      have hrow := congrFun hv_eig u
      rw [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hbound] at hrow
      have heq_row : (α * (G.degree u : ℝ) - (2 * α - 1) * (G.maxDegree : ℝ)) * v u =
          -(1 - α) * ∑ w ∈ G.neighborFinset u, v w := by
        linarith
      have hcoef : 0 ≤ α * (G.degree u : ℝ) - (2 * α - 1) * (G.maxDegree : ℝ) := by
        have hdu : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) :=
          Nat.cast_le.mpr (G.degree_le_maxDegree u)
        nlinarith
      have hLHS :
          (α * (G.degree u : ℝ) - (2 * α - 1) * (G.maxDegree : ℝ)) * M =
            |(α * (G.degree u : ℝ) - (2 * α - 1) * (G.maxDegree : ℝ)) * v u| := by
        rw [abs_mul, abs_of_nonneg hcoef, hu]
      have hRHS : |-(1 - α) * ∑ w ∈ G.neighborFinset u, v w| ≤
          (1 - α) * ∑ w ∈ G.neighborFinset u, |v w| := by
        rw [abs_mul, abs_neg, abs_of_pos h1α_pos]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h1α_pos.le
      have hsum_abs : (1 - α) * ∑ w ∈ G.neighborFinset u, |v w| ≤
          (1 - α) * ((G.degree u : ℝ) * M) := by
        refine mul_le_mul_of_nonneg_left ?_ h1α_pos.le
        calc ∑ w ∈ G.neighborFinset u, |v w|
            ≤ ∑ _w ∈ G.neighborFinset u, M := Finset.sum_le_sum fun w _ ↦ hleM w
          _ = (G.degree u : ℝ) * M := by
              rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      have hchain : (1 - 2 * α) * ((G.maxDegree : ℝ) - (G.degree u : ℝ)) * M ≤ 0 := by
        have hid : (1 - 2 * α) * ((G.maxDegree : ℝ) - (G.degree u : ℝ)) * M =
            (α * (G.degree u : ℝ) - (2 * α - 1) * (G.maxDegree : ℝ)) * M -
              (1 - α) * ((G.degree u : ℝ) * M) := by ring
        linarith [hLHS, heq_row ▸ hRHS, hsum_abs]
      have hdiff_le : (1 - 2 * α) * ((G.maxDegree : ℝ) - (G.degree u : ℝ)) ≤ 0 :=
        nonpos_of_mul_nonpos_left hchain hM_pos
      have hdiff_ge : 0 ≤ (1 - 2 * α) * ((G.maxDegree : ℝ) - (G.degree u : ℝ)) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (Nat.cast_le.mpr (G.degree_le_maxDegree u)))
      have hdeg_eq : G.degree u = G.maxDegree := by
        have hmul0 : (1 - 2 * α) * ((G.maxDegree : ℝ) - (G.degree u : ℝ)) = 0 :=
          le_antisymm hdiff_le hdiff_ge
        have hsub0 := (mul_eq_zero.mp hmul0).resolve_left (by linarith)
        exact Nat.cast_injective (sub_eq_zero.mp hsub0).symm
      refine ⟨hdeg_eq, fun w hw ↦ ?_⟩
      have hsum_eq : ∑ y ∈ G.neighborFinset u, (M - |v y|) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
          nsmul_eq_mul]
        have hge_sum : (1 - α) * ((G.degree u : ℝ) * M) ≤
            (1 - α) * ∑ y ∈ G.neighborFinset u, |v y| := by
          have hid2 : (α * (G.degree u : ℝ) - (2 * α - 1) * (G.maxDegree : ℝ)) * M =
              (1 - α) * ((G.degree u : ℝ) * M) := by rw [hdeg_eq]; ring
          linarith [hLHS, heq_row ▸ hRHS, hid2]
        have hge' := le_of_mul_le_mul_left hge_sum h1α_pos
        have hle' := le_of_mul_le_mul_left hsum_abs h1α_pos
        linarith [hge', hle']
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sub_nonneg.mpr (hleM y)).mp
        hsum_eq w hw
      linarith
    have hwalk : ∀ {a b : V}, G.Walk a b → |v a| = M → |v b| = M := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons x y z hxy _ ih => exact ih ((hstep x ha).2 y ((G.mem_neighborFinset x y).mpr hxy))
    refine G.isRegular_iff.mpr ⟨G.maxDegree, fun u ↦ ?_⟩
    obtain ⟨p⟩ := hG u₀ u
    exact (hstep u (hwalk p hu₀_eq)).1
  · have hbound : G.sortedConvexAdjEigenvalue α zlast = (2 * α - 1) * (G.minDegree : ℝ) := by
      split_ifs at heq with hhalf
      · exact heq
      · linarith
    have hstep : ∀ u : V, |v u| = M →
        G.degree u = G.minDegree ∧ ∀ w ∈ G.neighborFinset u, |v w| = M := by
      intro u hu
      have hrow := congrFun hv_eig u
      rw [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hbound] at hrow
      have heq_row : (α * (G.degree u : ℝ) - (2 * α - 1) * (G.minDegree : ℝ)) * v u =
          -(1 - α) * ∑ w ∈ G.neighborFinset u, v w := by
        linarith
      have hcoef : 0 ≤ α * (G.degree u : ℝ) - (2 * α - 1) * (G.minDegree : ℝ) := by
        have hdu : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) :=
          Nat.cast_le.mpr (G.minDegree_le_degree u)
        nlinarith
      have hLHS :
          (α * (G.degree u : ℝ) - (2 * α - 1) * (G.minDegree : ℝ)) * M =
            |(α * (G.degree u : ℝ) - (2 * α - 1) * (G.minDegree : ℝ)) * v u| := by
        rw [abs_mul, abs_of_nonneg hcoef, hu]
      have hRHS : |-(1 - α) * ∑ w ∈ G.neighborFinset u, v w| ≤
          (1 - α) * ∑ w ∈ G.neighborFinset u, |v w| := by
        rw [abs_mul, abs_neg, abs_of_pos h1α_pos]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h1α_pos.le
      have hsum_abs : (1 - α) * ∑ w ∈ G.neighborFinset u, |v w| ≤
          (1 - α) * ((G.degree u : ℝ) * M) := by
        refine mul_le_mul_of_nonneg_left ?_ h1α_pos.le
        calc ∑ w ∈ G.neighborFinset u, |v w|
            ≤ ∑ _w ∈ G.neighborFinset u, M := Finset.sum_le_sum fun w _ ↦ hleM w
          _ = (G.degree u : ℝ) * M := by
              rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      have hchain : (2 * α - 1) * ((G.degree u : ℝ) - (G.minDegree : ℝ)) * M ≤ 0 := by
        have hid : (2 * α - 1) * ((G.degree u : ℝ) - (G.minDegree : ℝ)) * M =
            (α * (G.degree u : ℝ) - (2 * α - 1) * (G.minDegree : ℝ)) * M -
              (1 - α) * ((G.degree u : ℝ) * M) := by ring
        linarith [hLHS, heq_row ▸ hRHS, hsum_abs]
      have hdiff_le : (2 * α - 1) * ((G.degree u : ℝ) - (G.minDegree : ℝ)) ≤ 0 :=
        nonpos_of_mul_nonpos_left hchain hM_pos
      have hdiff_ge : 0 ≤ (2 * α - 1) * ((G.degree u : ℝ) - (G.minDegree : ℝ)) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr (Nat.cast_le.mpr (G.minDegree_le_degree u)))
      have hdeg_eq : G.degree u = G.minDegree := by
        have hmul0 : (2 * α - 1) * ((G.degree u : ℝ) - (G.minDegree : ℝ)) = 0 :=
          le_antisymm hdiff_le hdiff_ge
        have hsub0 := (mul_eq_zero.mp hmul0).resolve_left (by linarith)
        exact Nat.cast_injective (sub_eq_zero.mp hsub0)
      refine ⟨hdeg_eq, fun w hw ↦ ?_⟩
      have hsum_eq : ∑ y ∈ G.neighborFinset u, (M - |v y|) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
          nsmul_eq_mul]
        have hge_sum : (1 - α) * ((G.degree u : ℝ) * M) ≤
            (1 - α) * ∑ y ∈ G.neighborFinset u, |v y| := by
          have hid2 : (α * (G.degree u : ℝ) - (2 * α - 1) * (G.minDegree : ℝ)) * M =
              (1 - α) * ((G.degree u : ℝ) * M) := by rw [hdeg_eq]; ring
          linarith [hLHS, heq_row ▸ hRHS, hid2]
        have hge' := le_of_mul_le_mul_left hge_sum h1α_pos
        have hle' := le_of_mul_le_mul_left hsum_abs h1α_pos
        linarith [hge', hle']
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sub_nonneg.mpr (hleM y)).mp
        hsum_eq w hw
      linarith
    have hwalk : ∀ {a b : V}, G.Walk a b → |v a| = M → |v b| = M := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons x y z hxy _ ih => exact ih ((hstep x ha).2 y ((G.mem_neighborFinset x y).mpr hxy))
    refine G.isRegular_iff.mpr ⟨G.minDegree, fun u ↦ ?_⟩
    obtain ⟨p⟩ := hG u₀ u
    exact (hstep u (hwalk p hu₀_eq)).1

/-- Regular zero-minimal-deviation $A_\alpha$-energy lower bound: for any connected regular
graph `G` of order `n ≥ 2` and `α ∈ [0, 1)`, if `sortedConvexAdjAbsDev G α ⟨n - 1, _⟩ = 0`, then
`E(A_\alpha(G)) ≥ (1 - α) n`, with equality iff `n ≥ 4` is even and `G ≃g K_{n/2, n/2}`. -/
theorem cor_thm_4_regular {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (hreg : G.IsRegular)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hslast : sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩ = 0) :
    (1 - α) * (Fintype.card V : ℝ) ≤ convexAdjEnergy G α ∧
      (convexAdjEnergy G α = (1 - α) * (Fintype.card V : ℝ) ↔
        Even (Fintype.card V) ∧ 4 ≤ Fintype.card V ∧
          Nonempty (G ≃g completeBipartiteGraph (Fin (Fintype.card V / 2))
            (Fin (Fintype.card V / 2)))) := by
  have : Nonempty V := hG.nonempty
  obtain ⟨r, hreg_r⟩ := (G.isRegular_iff).mp hreg
  have hm : 1 ≤ #G.edgeFinset := connected_pos_card_edgeFinset hG hn
  have h2m : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) :=
    isRegularOfDegree_two_mul_card_edgeFinset hreg_r
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq0 : r = 0 := by omega
    rw [hr_eq0, Nat.cast_zero, mul_zero] at h2m
    have : (0 : ℝ) < (#G.edgeFinset : ℝ) := by exact_mod_cast hm
    linarith
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hy_reg : convexAdjEnergyVar G α = (1 - α) ^ 2 * ((Fintype.card V : ℝ) * (r : ℝ)) := by
    rw [convexAdjEnergyVar_eq_alpha_sq_degVar_add, hreg.degreeVariance_eq_zero, mul_zero,
      mul_zero, zero_add, h2m]
  have hp0 : G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ = (r : ℝ) := by
    rw [← G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le,
      (lemma_4_maxEigenvalue_eq_iff_isRegular G hα0 hα1.le).mpr hreg, h2m]
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  have hmean : convexAdjMean G α = α * (r : ℝ) := isRegularOfDegree_convexAdjMean_eq hreg_r α
  have hle_s0 : (1 - α) * (r : ℝ) ≤ sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ := by
    have h := abs_convexAdjDeviation_le_sortedConvexAdjAbsDev_zero G α ⟨0, Fintype.card_pos⟩
    rwa [convexAdjDeviation_def, hp0, hmean, show (r : ℝ) - α * (r : ℝ) = (1 - α) * (r : ℝ) by
      ring, abs_of_pos (mul_pos h1α_pos hrR_pos)] at h
  have hs0_le : sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ ≤ (1 - α) * (r : ℝ) := by
    have h := sortedConvexAdjAbsDev_zero_le_nonregularUpperBound G hα0 hα1.le
    have hbound : nonregularAbsDevUpperBound G α = (1 - α) * (r : ℝ) := by
      rw [nonregularAbsDevUpperBound_def, hreg_r.maxDegree_eq, hreg_r.minDegree_eq, hmean]
      split_ifs <;>
        [rw [show (r : ℝ) - α * (r : ℝ) = (1 - α) * (r : ℝ) by ring,
          show α * (r : ℝ) - (2 * α - 1) * (r : ℝ) = (1 - α) * (r : ℝ) by ring, max_self];
         rw [show (r : ℝ) - α * (r : ℝ) = (1 - α) * (r : ℝ) by ring,
          show α * (r : ℝ) - (2 * α - 1) * (r : ℝ) = (1 - α) * (r : ℝ) by ring, max_self]]
    rwa [hbound] at h
  have hs0_eq : sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ = (1 - α) * (r : ℝ) :=
    le_antisymm hs0_le hle_s0
  have hdiv : convexAdjEnergyVar G α / sortedConvexAdjAbsDev G α ⟨0, by omega⟩ =
      (1 - α) * (Fintype.card V : ℝ) := by
    change convexAdjEnergyVar G α / sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ = _
    rw [hy_reg, hs0_eq]
    field_simp [h1α_pos.ne', hrR_pos.ne']
  refine ⟨?_, ?_⟩
  · rw [← hdiv]
    exact thm_4_convexAdjEnergy_ge_of_min_zero hG hn hα1 hslast
  · rw [← hdiv, thm_4_convexAdjEnergy_eq_iff_of_min_zero hG hn hα0 hα1 hslast]
    refine ⟨?_, fun h ↦ Or.inl h⟩
    rintro (h1 | ⟨h, hlt, hspec⟩)
    · exact h1
    · exfalso
      have hmem : convexAdjMean G α + h ∈ G.convexAdjSpectrum α := by
        rw [hspec, Multiset.mem_add, Multiset.insert_eq_cons, Multiset.mem_cons]
        exact Or.inl (Or.inl rfl)
      rw [convexAdjSpectrum_eq_map_univ_sorted, Multiset.mem_map] at hmem
      obtain ⟨j, _, hj⟩ := hmem
      have hle := abs_convexAdjDeviation_le_sortedConvexAdjAbsDev_zero G α j
      have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hlow : 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) * (1 - α) =
          (1 - α) * (r : ℝ) := by
        rw [h2m]
        field_simp
      have hh_pos : 0 < h := lt_trans (by rw [hlow]; exact mul_pos h1α_pos hrR_pos) hlt
      rw [convexAdjDeviation_def, hj, add_sub_cancel_left, abs_of_pos hh_pos, hs0_eq] at hle
      linarith

/-- Strict repaired non-regular zero-minimal-deviation lower bound: for any connected
non-regular graph `G` of order `n ≥ 2` and `α ∈ [0, 1)` with `s_{n-1} = 0`,
`((1 - α)^2 2m + α^2 (Δ - δ)^2 / 2) / nonregularAbsDevUpperBound G α < convexAdjEnergy G α`. -/
theorem cor_thm_4_nonregular_repaired_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hnreg : ¬ G.IsRegular) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hslast : sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩ = 0) :
    ((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
        α ^ 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2) /
      nonregularAbsDevUpperBound G α < convexAdjEnergy G α := by
  have : Nonempty V := hG.nonempty
  have hm : 1 ≤ #G.edgeFinset := connected_pos_card_edgeFinset hG hn
  have hbound_pos : 0 < nonregularAbsDevUpperBound G α :=
    nonregularAbsDevUpperBound_pos G hm hα0 hα1
  have hs0_pos : 0 < sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ :=
    sortedConvexAdjAbsDev_zero_pos G hm hα1
  have hs0_lt : sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ <
      nonregularAbsDevUpperBound G α := by
    obtain ⟨j, hj⟩ := exists_sortedConvexAdjAbsDev_eq G α ⟨0, Fintype.card_pos⟩
    rw [hj, convexAdjDeviation_def, nonregularAbsDevUpperBound_def]
    have hp0_lt : G.sortedConvexAdjEigenvalue α j < (G.maxDegree : ℝ) := by
      calc G.sortedConvexAdjEigenvalue α j
          ≤ G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ :=
            G.sortedConvexAdjEigenvalue_antitone α (Fin.zero_le j)
        _ = G.convexAdjSpectralRadius α :=
            (G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le).symm
        _ < (G.maxDegree : ℝ) :=
            (convexAdjSpectralRadius_le_maxDegree G hα0 hα1.le).lt_of_ne
              (fun h ↦ hnreg ((connected_convexAdjSpectralRadius_eq_maxDegree_iff_isRegular
                hG hα0 hα1).mp h))
    have hhi_lt : G.sortedConvexAdjEigenvalue α j - convexAdjMean G α <
        max ((G.maxDegree : ℝ) - convexAdjMean G α)
          (convexAdjMean G α -
            if 1 / 2 ≤ α then (2 * α - 1) * (G.minDegree : ℝ)
            else (2 * α - 1) * (G.maxDegree : ℝ)) :=
      lt_of_lt_of_le (sub_lt_sub_right hp0_lt _) (le_max_left _ _)
    have hlo_lt : convexAdjMean G α - G.sortedConvexAdjEigenvalue α j <
        max ((G.maxDegree : ℝ) - convexAdjMean G α)
          (convexAdjMean G α -
            if 1 / 2 ≤ α then (2 * α - 1) * (G.minDegree : ℝ)
            else (2 * α - 1) * (G.maxDegree : ℝ)) := by
      by_cases hhalf : α = 1 / 2
      · subst hhalf
        have hgersh := convexAdjLowerGershgorin G hα1.le
        have h0_le : 0 ≤ G.sortedConvexAdjEigenvalue (1 / 2) j := by
          have : (0 : ℝ) ≤ (if (1 / 2 : ℝ) ≤ 1 / 2 then (2 * (1 / 2 : ℝ) - 1) * (G.minDegree : ℝ)
              else (2 * (1 / 2 : ℝ) - 1) * (G.maxDegree : ℝ)) := by norm_num
          exact this.trans (hgersh.trans (G.sortedConvexAdjEigenvalue_antitone (1 / 2) (by
            change j.1 ≤ Fintype.card V - 1; have := j.isLt; omega)))
        have havg_lt : G.averageDegree < (G.maxDegree : ℝ) :=
          averageDegree_lt_maxDegree_of_not_isRegular hnreg
        have hmean_lt :
            convexAdjMean G (1 / 2) < (G.maxDegree : ℝ) - convexAdjMean G (1 / 2) := by
          rw [convexAdjMean_eq_alpha_mul_averageDegree]
          linarith
        exact lt_of_le_of_lt (by linarith) (lt_of_lt_of_le hmean_lt (le_max_left _ _))
      · have hstrict := not_convexAdj_minEigenvalue_le_of_connected_not_isRegular hG hnreg hα0 hα1
          hhalf
        have hlt_j : (if 1 / 2 ≤ α then (2 * α - 1) * (G.minDegree : ℝ)
            else (2 * α - 1) * (G.maxDegree : ℝ)) < G.sortedConvexAdjEigenvalue α j :=
          lt_of_lt_of_le hstrict (G.sortedConvexAdjEigenvalue_antitone α (by
            change j.1 ≤ Fintype.card V - 1; have := j.isLt; omega))
        exact lt_of_lt_of_le (sub_lt_sub_left hlt_j _) (le_max_right _ _)
    rw [abs_lt]
    exact ⟨by linarith, hhi_lt⟩
  have hmil : (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
      α ^ 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2 ≤ convexAdjEnergyVar G α := by
    have hmilo := mul_le_mul_of_nonneg_left (theorem_2_milovanovic_ineq G) (sq_nonneg α)
    rw [convexAdjEnergyVar_def]
    have hmul : α ^ 2 * (4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) +
        ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2) =
        4 * α ^ 2 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) +
          α ^ 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2 := by
      ring
    linarith [hmilo, hmul]
  have hy_pos : 0 < convexAdjEnergyVar G α := convexAdjEnergyVar_pos G hm hα1
  have hdiv_lt : convexAdjEnergyVar G α / nonregularAbsDevUpperBound G α <
      convexAdjEnergyVar G α / sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ :=
    div_lt_div_of_pos_left hy_pos hs0_pos hs0_lt
  have hle_lhs : ((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
        α ^ 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2) /
      nonregularAbsDevUpperBound G α ≤
      convexAdjEnergyVar G α / nonregularAbsDevUpperBound G α :=
    div_le_div_of_nonneg_right hmil hbound_pos.le
  exact lt_of_le_of_lt hle_lhs
    (lt_of_lt_of_le hdiv_lt (thm_4_convexAdjEnergy_ge_of_min_zero hG hn hα1 hslast))

/-- Repaired non-regular zero-minimal-deviation lower bound: for any connected non-regular graph
`G` of order `n ≥ 2` and `α ∈ [0, 1)` with `s_{n-1} = 0`,
`((1 - α)^2 2m + α^2 (Δ - δ)^2 / 2) / nonregularAbsDevUpperBound G α ≤ convexAdjEnergy G α`. -/
theorem cor_thm_4_nonregular_repaired {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hnreg : ¬ G.IsRegular) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hslast : sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩ = 0) :
    ((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
        α ^ 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2) /
      nonregularAbsDevUpperBound G α ≤ convexAdjEnergy G α :=
  (cor_thm_4_nonregular_repaired_lt hG hn hnreg hα0 hα1 hslast).le

end Corollaries

end Papers.arxiv_2304_00554
