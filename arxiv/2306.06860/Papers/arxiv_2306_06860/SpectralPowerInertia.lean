module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soňa Pavlíková, Daniel Ševčovič, Jozef
   Širáň, "Extreme and statistical properties of eigenvalue indices of simple connected graphs",
   arXiv:2306.06860, https://arxiv.org/abs/2306.06860, DOI:
   https://doi.org/10.1016/j.disc.2023.113635. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06860.EigenvalueBounds

import PaperLib.Combinatorics.SimpleGraph.Energetic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Spectral Inertia and Koolen–Moulton Bounds for Small-Order Spectral Power

General spectral inertia, positive/negative eigenvalue sum bounds, true-twin `-1` eigenvalue
multiplicity from isolated vertices of the complement graph `Gᶜ`, and Koolen–Moulton Cauchy–Schwarz
estimates supporting Proposition 2(b) (`paper-clean.tex:232-233, 607`) under standard Lean axioms.

## Main declarations

- `energy_le_two_mul_sub_one_of_pos_or_neg_le_one`: `G.energy ≤ 2 * (m - 1)` with equality
  uniquely at `⊤` whenever `p ≤ 1 ∨ q ≤ 1`.
- `compl_edge_sum_eq`: `G.edgeFinset.card + Gᶜ.edgeFinset.card = m * (m - 1) / 2`.
- `sum_deg_compl_sq_cs`: Cauchy–Schwarz degree-square bound on the non-isolated vertices of `Gᶜ`.
- `count_neg_one_eigenvalues_ge_compl_iso_sub_one`: `iso(Gᶜ).card - 1 ≤ mult(-1, G)`.
- `inertia_koolenMoulton_bound`: joint positive/negative inertia Cauchy–Schwarz inequalities.

## Source correspondence

- `paper-clean.tex:232-233, 607`: Proposition 2(b) extreme spectral power on `m ≤ 7` vertices.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2306_06860

/-! ### 1. Positive/Negative Eigenvalue Sums and Few-Eigenvalue Extremality -/

section PreliminaryBounds

lemma posEigFinset_energy_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i),
      G.adjEigenvalues i = G.energy / 2 := by
  have h := spectralPower_eq_two_mul_sum_pos G
  rw [spectralPower_eq_energy, ← Finset.sum_filter] at h
  linarith

lemma negEigFinset_energy_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i < 0),
      (-G.adjEigenvalues i) = G.energy / 2 := by
  have h := spectralPower_eq_two_mul_sum_neg G
  rw [spectralPower_eq_energy, ← Finset.sum_filter] at h
  linarith

lemma sum_sq_pos_add_neg_eq_twice_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i),
      G.adjEigenvalues i ^ 2) +
    (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i < 0),
      G.adjEigenvalues i ^ 2) = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  let P := Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i)
  let N := Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i < 0)
  have hdisj : Disjoint P N :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_gt h2
  have htot := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ P ∪ N)] at htot
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ P ∪ N), G.adjEigenvalues i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hm := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, N,
        not_or, not_lt] at hm
      simp [le_antisymm hm.1 hm.2]
  have hpun : Finset.univ.filter (fun i ↦ i ∈ P ∪ N) = P ∪ N := by ext i; simp
  rw [hpun, hzero, add_zero, Finset.sum_union hdisj] at htot
  exact htot

private lemma energy_top_fin_eq {m : ℕ} (hm : 1 ≤ m) [DecidableRel (⊤ : SimpleGraph (Fin m)).Adj] :
    (⊤ : SimpleGraph (Fin m)).energy = 2 * ((m : ℝ) - 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h := SimpleGraph.energy_top_of_nonempty (V := Fin m)
  rw [Fintype.card_fin] at h
  exact (congrArg (fun inst ↦ @SimpleGraph.energy (Fin m) _ _ ⊤ inst)
    (Subsingleton.elim _ _)).trans h

/-- Whenever a graph on `m` (`1 ≤ m`) vertices has at most `1` strictly positive eigenvalue or at
most `1` strictly negative eigenvalue, `G.energy ≤ 2 * (m - 1)` and equality holds iff `G = ⊤`. -/
theorem energy_le_two_mul_sub_one_of_pos_or_neg_le_one {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hpn : (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)).card ≤ 1 ∨
      (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)).card ≤ 1) :
    G.energy ≤ 2 * ((m : ℝ) - 1) ∧ (G.energy = 2 * ((m : ℝ) - 1) ↔ G = ⊤) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let P := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)
  let N := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)
  have hrad_le : G.adjSpectralRadius ≤ (m : ℝ) - 1 := by
    simpa only [Fintype.card_fin] using adjSpectralRadius_le_card_sub_one G
  have hle_rad : ∀ i : Fin (Fintype.card (Fin m)),
      |G.adjEigenvalues i| ≤ G.adjSpectralRadius := fun i ↦ by
    rw [← G.spectralRadius_eq_adjSpectralRadius]
    exact G.abs_adjEigenvalues_le_spectralRadius i
  have hbound : G.energy ≤ 2 * ((m : ℝ) - 1) := by
    rcases hpn with hp | hn
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with hp0 | hp1
      · have hP0 : P = ∅ := Finset.card_eq_zero.mp hp0
        have he : G.energy / 2 = 0 := by
          have h := (posEigFinset_energy_half G).symm
          change G.energy / 2 = ∑ i ∈ P, G.adjEigenvalues i at h
          simpa [hP0] using h
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hp1
        change P = {i₀} at hi₀
        have hP : ∑ i ∈ P, G.adjEigenvalues i = G.adjEigenvalues i₀ := by rw [hi₀]; simp
        have hE : G.energy / 2 = G.adjEigenvalues i₀ := by
          have h := (posEigFinset_energy_half G).symm
          change G.energy / 2 = ∑ i ∈ P, G.adjEigenvalues i at h
          linarith
        have habs := (le_abs_self (G.adjEigenvalues i₀)).trans (hle_rad i₀)
        linarith
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with hn0 | hn1
      · have hN0 : N = ∅ := Finset.card_eq_zero.mp hn0
        have he : G.energy / 2 = 0 := by
          have h := (negEigFinset_energy_half G).symm
          change G.energy / 2 = ∑ i ∈ N, (-G.adjEigenvalues i) at h
          simpa [hN0] using h
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hn1
        change N = {i₀} at hi₀
        have hN : ∑ i ∈ N, (-G.adjEigenvalues i) = -G.adjEigenvalues i₀ := by rw [hi₀]; simp
        have hE : G.energy / 2 = -G.adjEigenvalues i₀ := by
          have h := (negEigFinset_energy_half G).symm
          change G.energy / 2 = ∑ i ∈ N, (-G.adjEigenvalues i) at h
          linarith
        have habs := (neg_le_abs (G.adjEigenvalues i₀)).trans (hle_rad i₀)
        linarith
  refine ⟨hbound, ⟨fun heq ↦ ?_, fun htop ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hm with rfl | hm2
    · ext u v; simp [Subsingleton.elim u v]
    · have hconn_or_disc : ∃ i₀ : Fin (Fintype.card (Fin m)),
          |G.adjEigenvalues i₀| = (m : ℝ) - 1 := by
        rcases hpn with hp | hn
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with hp0 | hp1
          · have hP0 : P = ∅ := Finset.card_eq_zero.mp hp0
            have he : G.energy / 2 = 0 := by
              have h := (posEigFinset_energy_half G).symm
              change G.energy / 2 = ∑ i ∈ P, G.adjEigenvalues i at h
              simpa [hP0] using h
            have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
            linarith
          · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hp1
            change P = {i₀} at hi₀
            have hE : G.energy / 2 = G.adjEigenvalues i₀ := by
              have h := (posEigFinset_energy_half G).symm
              change G.energy / 2 = ∑ i ∈ P, G.adjEigenvalues i at h
              rw [hi₀, Finset.sum_singleton] at h; exact h
            exact ⟨i₀, le_antisymm ((hle_rad i₀).trans hrad_le)
              (le_trans (by linarith) (le_abs_self _))⟩
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with hn0 | hn1
          · have hN0 : N = ∅ := Finset.card_eq_zero.mp hn0
            have he : G.energy / 2 = 0 := by
              have h := (negEigFinset_energy_half G).symm
              change G.energy / 2 = ∑ i ∈ N, (-G.adjEigenvalues i) at h
              simpa [hN0] using h
            have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
            linarith
          · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hn1
            change N = {i₀} at hi₀
            have hE : G.energy / 2 = -G.adjEigenvalues i₀ := by
              have h := (negEigFinset_energy_half G).symm
              change G.energy / 2 = ∑ i ∈ N, (-G.adjEigenvalues i) at h
              rw [hi₀, Finset.sum_singleton] at h; exact h
            exact ⟨i₀, le_antisymm ((hle_rad i₀).trans hrad_le)
              (le_trans (by linarith) (neg_le_abs _))⟩
      obtain ⟨i₀, hi₀⟩ := hconn_or_disc
      by_contra hne_top
      have hle_edge : G.edgeFinset.card < (⊤ : SimpleGraph (Fin m)).edgeFinset.card :=
        Finset.card_lt_card
          (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr (lt_top_iff_ne_top.mpr hne_top))
      have htwo : 2 * (G.edgeFinset.card : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by
        have htop_deg : ∀ v : Fin m, (⊤ : SimpleGraph (Fin m)).degree v = m - 1 := fun v ↦ by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
            Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
        have htop_e : 2 * (⊤ : SimpleGraph (Fin m)).edgeFinset.card = m * (m - 1) := by
          rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
          simp_rw [htop_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hlt_nat : 2 * G.edgeFinset.card < m * (m - 1) := by omega
        have hcast : (2 * G.edgeFinset.card : ℝ) < ((m * (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast hlt_nat
        simpa [Nat.cast_mul, Nat.cast_sub hm] using hcast
      have hsum_sq : 2 * (G.edgeFinset.card : ℝ) =
          ∑ i : Fin (Fintype.card (Fin m)), G.adjEigenvalues i ^ 2 :=
        G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset.symm
      have hnorm : G.adjEigenvalues i₀ ^ 2 = ((m : ℝ) - 1) ^ 2 := by
        rw [← sq_abs, hi₀]
      have hE_eq : ∑ i : Fin (Fintype.card (Fin m)), |G.adjEigenvalues i| =
          2 * ((m : ℝ) - 1) := by
        simpa only [SimpleGraph.energy_def] using heq
      have hge_max_sq : G.adjEigenvalues i₀ ^ 2 +
          (∑ i ∈ Finset.univ.erase i₀, |G.adjEigenvalues i| ^ 2) =
          2 * (G.edgeFinset.card : ℝ) := by
        rw [hsum_sq, ← Finset.add_sum_erase Finset.univ (fun i ↦ G.adjEigenvalues i ^ 2)
          (Finset.mem_univ i₀)]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ sq_abs (G.adjEigenvalues j)
      have hrem_sum : ∑ i ∈ Finset.univ.erase i₀, |G.adjEigenvalues i| = (m : ℝ) - 1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ |G.adjEigenvalues i|)
          (Finset.mem_univ i₀), hi₀] at hE_eq
        linarith
      have hcs : ((m : ℝ) - 1) ^ 2 ≤ ((m : ℝ) - 1) *
          ∑ i ∈ Finset.univ.erase i₀, |G.adjEigenvalues i| ^ 2 := by
        have hcard_er : ((Finset.univ.erase i₀ : Finset (Fin (Fintype.card (Fin m)))).card : ℝ) =
            (m : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
            Fintype.card_fin, Nat.cast_sub hm, Nat.cast_one]
        have h0 := _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i₀)
          (f := fun i ↦ |G.adjEigenvalues i|)
        rw [hcard_er, hrem_sum] at h0
        exact h0
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        linarith
      have hrem_sq : (m : ℝ) - 1 ≤ ∑ i ∈ Finset.univ.erase i₀, |G.adjEigenvalues i| ^ 2 := by
        nlinarith
      nlinarith
  · subst htop
    exact energy_top_fin_eq hm

lemma compl_edge_sum_eq {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = m * (m - 1) / 2 := by
  have hdeg : ∀ v : Fin m, G.degree v + Gᶜ.degree v = m - 1 := fun v ↦ by
    have h1 := G.degree_compl v
    rw [Fintype.card_fin] at h1
    have hlt : G.degree v < m := by
      simpa only [Fintype.card_fin] using G.degree_lt_card_verts v
    omega
  have hsum : 2 * G.edgeFinset.card + 2 * Gᶜ.edgeFinset.card = m * (m - 1) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges,
      ← SimpleGraph.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

lemma sum_deg_compl_sq_cs {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hec : 1 ≤ Gᶜ.edgeFinset.card) :
    let nonIso := Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)
    let iso := Finset.univ.filter (fun v : Fin m ↦ Gᶜ.degree v = 0)
    iso.card + nonIso.card = m ∧
      2 ≤ nonIso.card ∧
      nonIso.card ≤ 2 * Gᶜ.edgeFinset.card ∧
      (2 * Gᶜ.edgeFinset.card) ^ 2 ≤ nonIso.card * ∑ v : Fin m, Gᶜ.degree v ^ 2 := by
  let nonIso := Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)
  let iso := Finset.univ.filter (fun v : Fin m ↦ Gᶜ.degree v = 0)
  have hpart : iso.card + nonIso.card = m := by
    have hdisj : Disjoint iso nonIso :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : iso ∪ nonIso = Finset.univ := by
      ext v
      simp only [iso, nonIso, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have h2non : 2 ≤ nonIso.card := by
    have hepos : 0 < Gᶜ.edgeFinset.card := hec
    obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp hepos
    have hadj : Gᶜ.Adj u v := Gᶜ.mem_edgeFinset.mp huv
    have hne : u ≠ v := hadj.ne
    have hu : u ∈ nonIso := Finset.mem_filter.mpr ⟨Finset.mem_univ u,
      Finset.card_pos.mpr ⟨v, (Gᶜ.mem_neighborFinset u v).mpr hadj⟩⟩
    have hv : v ∈ nonIso := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      Finset.card_pos.mpr ⟨u, (Gᶜ.mem_neighborFinset v u).mpr hadj.symm⟩⟩
    have hsub : ({u, v} : Finset (Fin m)) ⊆ nonIso := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  have hsum_non : ∑ v ∈ nonIso, Gᶜ.degree v = 2 * Gᶜ.edgeFinset.card := by
    rw [← Gᶜ.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ 0 < Gᶜ.degree v)]
    have hz : ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ 0 < Gᶜ.degree v), Gᶜ.degree v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have := (Finset.mem_filter.mp hv).2; omega
    simp only [nonIso, hz, add_zero]
  have hle_sum : nonIso.card ≤ 2 * Gᶜ.edgeFinset.card := by
    rw [← hsum_non]
    calc nonIso.card = ∑ _v ∈ nonIso, 1 := by simp
      _ ≤ ∑ v ∈ nonIso, Gᶜ.degree v :=
          Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hcs_nat : (∑ v ∈ nonIso, Gᶜ.degree v) ^ 2 ≤
      nonIso.card * ∑ v ∈ nonIso, Gᶜ.degree v ^ 2 :=
    _root_.sq_sum_le_card_mul_sum_sq
  have hsq_le : ∑ v ∈ nonIso, Gᶜ.degree v ^ 2 ≤ ∑ v : Fin m, Gᶜ.degree v ^ 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  refine ⟨hpart, h2non, hle_sum, ?_⟩
  rw [← hsum_non]
  exact hcs_nat.trans (Nat.mul_le_mul_left _ hsq_le)

end PreliminaryBounds

/-! ### 2. True-Twin `(-1)` Multiplicity and Koolen–Moulton Inertia Inequalities -/

section InertiaBounds

private lemma closedNeighbor_eq_of_compl_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (h : Gᶜ.neighborFinset u = Gᶜ.neighborFinset v) :
    insert u (G.neighborSet u) = insert v (G.neighborSet v) := by
  ext w
  have hmem : Gᶜ.Adj u w ↔ Gᶜ.Adj v w := by
    simpa [SimpleGraph.mem_neighborFinset] using congrArg (w ∈ ·) h
  simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
  by_cases hwu : w = u <;> by_cases hwv : w = v
  · subst hwu hwv; simp
  · subst hwu
    have hadj : G.Adj v w := by
      by_contra hna
      exact (Gᶜ.loopless.irrefl w) (hmem.mpr ⟨Ne.symm hwv, hna⟩)
    exact ⟨fun _ ↦ Or.inr hadj, fun _ ↦ Or.inl rfl⟩
  · subst hwv
    have hadj : G.Adj u w := by
      by_contra hna
      exact (Gᶜ.loopless.irrefl w) (hmem.mp ⟨Ne.symm hwu, hna⟩)
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr hadj⟩
  · have hn : ¬ Gᶜ.Adj u w ↔ ¬ Gᶜ.Adj v w := not_congr hmem
    simp only [SimpleGraph.compl_adj, ne_eq, Ne.symm hwu, Ne.symm hwv, not_false_eq_true,
      true_and, not_not] at hn
    simp [hwu, hwv, hn]

/-- Isolated vertices of `Gᶜ` are pairwise true twins in `G`, contributing at least
`iso.card - 1` to the multiplicity of `-1` as an eigenvalue of `G`. -/
theorem count_neg_one_eigenvalues_ge_compl_iso_sub_one {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] :
    (Finset.univ.filter (fun v : Fin m ↦ Gᶜ.degree v = 0)).card - 1 ≤
      (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i = -1)).card := by
  let iso := Finset.univ.filter (fun v : Fin m ↦ Gᶜ.degree v = 0)
  have htwin : ∀ u ∈ iso, ∀ v ∈ iso,
      insert u (G.neighborSet u) = insert v (G.neighborSet v) := by
    intro u hu v hv
    apply closedNeighbor_eq_of_compl_neighborFinset_eq G
    have hu0 : Gᶜ.neighborFinset u = ∅ :=
      Finset.card_eq_zero.mp (by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using (Finset.mem_filter.mp hu).2)
    have hv0 : Gᶜ.neighborFinset v = ∅ :=
      Finset.card_eq_zero.mp (by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using (Finset.mem_filter.mp hv).2)
    rw [hu0, hv0]
  have hdvd := G.le_count_neg_one_roots_charpoly_adjMatrix_of_closedNeighbor_eq htwin
  have heq : (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i = -1)).card =
      Multiset.count (-1) (G.adjMatrix ℝ).charpoly.roots := by
    rw [G.roots_charpoly_adjMatrix_real, Multiset.count_map]
    simp only [Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ ↦ eq_comm (a := G.adjEigenvalues i) (b := -1)
  exact (Nat.le_trans hdvd heq.symm.le)

/-- Joint Koolen–Moulton / inertia quadratic lower bounds on positive and negative eigenvalue
squares for a finite simple graph with `p ≥ 2` positive and `q ≥ 2` negative eigenvalues. -/
theorem inertia_koolenMoulton_bound {m : ℕ} (hm : 4 ≤ m) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj]
    (hp2 : 2 ≤ (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)).card)
    (hq2 : 2 ≤ (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)).card) :
    let P := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)
    let N := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)
    let T1 := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i = -1)
    let X := G.energy / 2
    let lam0 := G.adjSpectralRadius
    let S := X - lam0
    0 ≤ S ∧
      ((P.card : ℝ) - 1) * lam0 ^ 2 + S ^ 2 ≤
        ((P.card : ℝ) - 1) * (∑ i ∈ P, G.adjEigenvalues i ^ 2) ∧
      T1.card ≤ N.card ∧ (T1.card : ℝ) ≤ X ∧
      (T1.card < N.card →
        (T1.card : ℝ) * ((N.card : ℝ) - T1.card) + (X - T1.card) ^ 2 ≤
          ((N.card : ℝ) - T1.card) * (∑ i ∈ N, G.adjEigenvalues i ^ 2)) ∧
      ((P.card : ℝ) + N.card) * X ^ 2 ≤
        (P.card : ℝ) * (N.card : ℝ) * (2 * (G.edgeFinset.card : ℝ)) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm_card : Fintype.card (Fin m) = m := Fintype.card_fin m
  let P := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)
  let N := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)
  let T1 := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i = -1)
  let X := G.energy / 2
  let lam0 := G.adjSpectralRadius
  let S := X - lam0
  have hP2' : 2 ≤ P.card := by convert hp2
  have hQ2' : 2 ≤ N.card := by convert hq2
  have hcard_pos : 0 < Fintype.card (Fin m) := by omega
  let i0 : Fin (Fintype.card (Fin m)) := ⟨0, hcard_pos⟩
  have hlam0_eq : lam0 = G.adjEigenvalues i0 := G.adjSpectralRadius_eq_adjEigenvalues_zero
  have hi0_pos : 0 < G.adjEigenvalues i0 := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    exact lt_of_lt_of_le (Finset.mem_filter.mp hj).2
      (G.adjEigenvalues_antitone (Nat.zero_le _))
  have hi0_mem : i0 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0_pos⟩
  have hP_sum : ∑ i ∈ P, G.adjEigenvalues i = X := by
    convert posEigFinset_energy_half G
  have hN_sum : ∑ i ∈ N, (-G.adjEigenvalues i) = X := by
    convert negEigFinset_energy_half G
  have hS_eq : S = ∑ i ∈ P.erase i0, G.adjEigenvalues i := by
    dsimp [S]
    rw [← hP_sum, hlam0_eq, ← Finset.add_sum_erase P G.adjEigenvalues hi0_mem]
    ring
  have hS_nonneg : 0 ≤ S := by
    rw [hS_eq]
    exact Finset.sum_nonneg fun i hi ↦
      (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2.le
  have hcs_P : S ^ 2 ≤ ((P.card : ℝ) - 1) * ∑ i ∈ P.erase i0, G.adjEigenvalues i ^ 2 := by
    have hcard : ((P.erase i0).card : ℝ) = (P.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi0_mem, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hS_eq, ← hcard]
    exact _root_.sq_sum_le_card_mul_sum_sq
  have hP_ineq : ((P.card : ℝ) - 1) * lam0 ^ 2 + S ^ 2 ≤
      ((P.card : ℝ) - 1) * (∑ i ∈ P, G.adjEigenvalues i ^ 2) := by
    rw [← Finset.add_sum_erase P (fun i ↦ G.adjEigenvalues i ^ 2) hi0_mem, hlam0_eq]
    linarith [hcs_P]
  have hT1_sub : T1 ⊆ N := fun i hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, by rw [(Finset.mem_filter.mp hi).2]; norm_num⟩
  have hT1_card : T1.card ≤ N.card := Finset.card_le_card hT1_sub
  have hT1_sum : ∑ i ∈ T1, (-G.adjEigenvalues i) = (T1.card : ℝ) := by
    calc ∑ i ∈ T1, (-G.adjEigenvalues i) = ∑ _i ∈ T1, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; norm_num
      _ = (T1.card : ℝ) := by simp
  have hT1_sq : ∑ i ∈ T1, G.adjEigenvalues i ^ 2 = (T1.card : ℝ) := by
    calc ∑ i ∈ T1, G.adjEigenvalues i ^ 2 = ∑ _i ∈ T1, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; norm_num
      _ = (T1.card : ℝ) := by simp
  have hT1_le_X : (T1.card : ℝ) ≤ X := by
    rw [← hT1_sum, ← hN_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hT1_sub fun i hi _ ↦
      neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le
  have hN_ineq : T1.card < N.card →
      (T1.card : ℝ) * ((N.card : ℝ) - T1.card) + (X - T1.card) ^ 2 ≤
        ((N.card : ℝ) - T1.card) * (∑ i ∈ N, G.adjEigenvalues i ^ 2) := by
    intro hlt
    have hsplit_lin : ∑ i ∈ N \ T1, (-G.adjEigenvalues i) = X - T1.card := by
      have h := Finset.sum_sdiff hT1_sub (f := fun i ↦ -G.adjEigenvalues i)
      rw [hT1_sum, hN_sum] at h
      linarith
    have hsplit_sq : ∑ i ∈ N, G.adjEigenvalues i ^ 2 =
        (T1.card : ℝ) + ∑ i ∈ N \ T1, G.adjEigenvalues i ^ 2 := by
      have h := Finset.sum_sdiff hT1_sub (f := fun i ↦ G.adjEigenvalues i ^ 2)
      rw [hT1_sq] at h
      linarith
    have hcard_sdiff : ((N \ T1).card : ℝ) = (N.card : ℝ) - T1.card := by
      rw [Finset.card_sdiff_of_subset hT1_sub, Nat.cast_sub hT1_card]
    have hcs_N : (X - T1.card) ^ 2 ≤
        ((N.card : ℝ) - T1.card) * ∑ i ∈ N \ T1, (-G.adjEigenvalues i) ^ 2 := by
      rw [← hsplit_lin, ← hcard_sdiff]
      exact _root_.sq_sum_le_card_mul_sum_sq
    simp_rw [neg_sq] at hcs_N
    rw [hsplit_sq]
    nlinarith
  have hcs_P_full : X ^ 2 ≤ (P.card : ℝ) * ∑ i ∈ P, G.adjEigenvalues i ^ 2 := by
    rw [← hP_sum]; exact _root_.sq_sum_le_card_mul_sum_sq
  have hcs_N_full : X ^ 2 ≤ (N.card : ℝ) * ∑ i ∈ N, G.adjEigenvalues i ^ 2 := by
    rw [← hN_sum]
    simpa only [neg_sq] using _root_.sq_sum_le_card_mul_sum_sq (s := N)
      (f := fun i ↦ -G.adjEigenvalues i)
  have htot_sq : (∑ i ∈ P, G.adjEigenvalues i ^ 2) + (∑ i ∈ N, G.adjEigenvalues i ^ 2) =
      2 * (G.edgeFinset.card : ℝ) := by
    convert sum_sq_pos_add_neg_eq_twice_edges G
  have hP_pos : (0 : ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have hN_pos : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have hpq_ineq : ((P.card : ℝ) + N.card) * X ^ 2 ≤
      (P.card : ℝ) * (N.card : ℝ) * (2 * (G.edgeFinset.card : ℝ)) := by
    have hmul : (N.card : ℝ) * X ^ 2 + (P.card : ℝ) * X ^ 2 ≤
        (P.card : ℝ) * (N.card : ℝ) *
          ((∑ i ∈ P, G.adjEigenvalues i ^ 2) + (∑ i ∈ N, G.adjEigenvalues i ^ 2)) := by
      nlinarith
    rw [htot_sq] at hmul
    linarith
  exact ⟨hS_nonneg, by convert hP_ineq, by convert hT1_card, by convert hT1_le_X,
    by convert hN_ineq, by convert hpq_ineq⟩

/-- Because `G.adjEigenvalues` is antitone, the set of `k + 1` strictly positive eigenvalue indices
equals the prefix `{i | i.1 < k + 1}`. -/
lemma posEigFinset_eq_range {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {k : ℕ}
    (hk : (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)).card = k + 1) :
    Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i) =
      Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ i.1 < k + 1) := by
  classical
  let P := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)
  let R := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ i.1 < k + 1)
  have hPk : P.card = k + 1 := by convert hk
  have hkm : k + 1 ≤ Fintype.card (Fin m) := by
    have hle := Finset.card_le_univ P
    have hcard_eq : Fintype.card (Fin (Fintype.card (Fin m))) = Fintype.card (Fin m) :=
      Fintype.card_fin _
    omega
  have hR_card : R.card = k + 1 := by
    let f : Fin (k + 1) ↪ Fin (Fintype.card (Fin m)) :=
      ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hbij : R = (Finset.univ : Finset (Fin (k + 1))).map f := by
      ext i
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsub : P ⊆ R := by
    intro i hi
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    have hge' : k + 1 ≤ i.1 := Nat.le_of_not_lt hge
    have hipos : 0 < G.adjEigenvalues i := (Finset.mem_filter.mp hi).2
    have hRsub : R ⊆ P := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      lt_of_lt_of_le hipos (G.adjEigenvalues_antitone (by
        have hjlt := (Finset.mem_filter.mp hj).2
        simp only [Fin.le_def]; omega))⟩
    have himem : i ∉ R := by simp [R]; omega
    have hss : R ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hRsub, fun heq ↦ himem (heq ▸ hi)⟩
    have hlt := Finset.card_lt_card hss
    omega
  convert Finset.eq_of_subset_of_card_le hsub (by omega)

end InertiaBounds

end Papers.arxiv_2306_06860
