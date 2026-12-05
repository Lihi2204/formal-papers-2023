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

public import Papers.arxiv_2306_06860.ComplementInterlacing

import PaperLib.Combinatorics.SimpleGraph.Energetic
import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import Mathlib.Algebra.Order.Chebyshev

/-!
# Analytic Spectral-Power Upper Bounds for Small Graph Orders (`m ≤ 7`)

Rational integer-scaled certificate combining inertia, true-twin `-1` multiplicity, Hofmeister's
quadratic-mean degree lower bound, orthogonal-complement `(ℝ ∙ 1)ᗮ` interlacing, and the `p = 2`
Weyl bound from `SpectralPowerInertia` and `ComplementInterlacing` to establish:

- `energy_le_two_mul_sub_one_of_le_six`: `G.energy ≤ 2 * (m - 1)` for all `1 ≤ m ≤ 6`.
- `energy_eq_two_mul_sub_one_iff_of_le_six`: `G.energy = 2 * (m - 1) ↔ G = ⊤` for `1 ≤ m ≤ 6`.
- `compl_edgeFinset_card_bounds_fin7`: any noncomplete `G : SimpleGraph (Fin 7)` with
  `12 ≤ G.energy` satisfies `3 ≤ Gᶜ.edgeFinset.card ≤ 8`.

## Source correspondence

- `paper-clean.tex:232-233, 607`: Proposition 2(b) extreme spectral power on `m ≤ 7` vertices.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2306_06860

/-! ### Integer Certificate for `m ≤ 6` and `m = 7` Complement Edge Reduction -/

section SmallOrderReduction

private def perpExceedsInt (m ec k r D sd2_lb s : ℕ) : Bool :=
  let T : ℤ := (k : ℤ) * D + s
  let v1 : ℤ := (r : ℤ) * ((m : ℤ) * T) ^ 2
  let v2 : ℤ := if (2 : ℤ) * ec * D ≤ (m : ℤ) * T then
      (k : ℤ) * ((m : ℤ) * T - 2 * ec * D) ^ 2 else 0
  let rhs : ℤ := (k : ℤ) * r * (D : ℤ) ^ 2 *
      (2 * (ec : ℤ) * m ^ 2 + 4 * (ec : ℤ) ^ 2 - 2 * m * sd2_lb)
  decide (rhs < v1 + v2)

private def findSPerp (m ec k r D sd2_lb : ℕ) (lo hi fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => hi
  | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if perpExceedsInt m ec k r D sd2_lb mid then
          findSPerp m ec k r D sd2_lb lo mid fuel
        else
          findSPerp m ec k r D sd2_lb (mid + 1) hi fuel
      else lo

private def findSWeyl (ec D lo hi fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => hi
  | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if (mid + D) ^ 2 > ec * D * D then
          findSWeyl ec D lo mid fuel
        else
          findSWeyl ec D (mid + 1) hi fuel
      else lo

private def findSqrtLe (m rhs lo hi fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => lo
  | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi + 1) / 2
        if m * mid ^ 2 ≤ rhs then
          findSqrtLe m rhs mid hi fuel
        else
          findSqrtLe m rhs lo (mid - 1) fuel
      else lo

private def smallOrderBody (m ec p q iso S_hi lam0_num : ℕ) : Bool :=
  let k := p - 1
  let r := m - 1 - k
  let c1 := iso - 1
  let qp := q - c1
  let e2G := m * (m - 1) - 2 * ec
  let nonIso := m - iso
  let sd2_lb : ℕ := ((2 * ec) ^ 2 + nonIso - 1) / nonIso
  let D := 1000
  let ok_S := perpExceedsInt m ec k r D sd2_lb S_hi ||
    (p == 2 && decide ((S_hi + D) ^ 2 > ec * D * D))
  let ok_lam0 := decide (m * lam0_num ^ 2 ≤
    D * D * (m * (m - 1) ^ 2 + sd2_lb - 4 * (m - 1) * ec))
  let L0_S := if S_hi ≤ (m - 1) * D then (m - 1) * D - S_hi else 0
  let L0 := min (max lam0_num L0_S) ((m - 1) * D)
  let ok_mid := decide ((k + 1) * L0 ≥ (m - 1) * D)
  let lhs : ℕ := qp * (((k + 1) * L0 - (m - 1) * D) ^ 2 + k * ((m - 1) * D) ^ 2) +
    k * (k + 1) * (c1 * qp + (m - 1 - c1) ^ 2) * D ^ 2
  let rhs : ℕ := k * (k + 1) * qp * e2G * D ^ 2
  ok_S && ok_lam0 && ok_mid && decide (lhs > rhs)

private def smallOrderCert (m ec p q iso : ℕ) : Bool :=
  let k := p - 1
  let r := m - 1 - k
  let e2G := m * (m - 1) - 2 * ec
  if (m - 1) ^ 2 * (p + q) > p * q * e2G then true
  else
    let nonIso := m - iso
    let sd2_lb : ℕ := ((2 * ec) ^ 2 + nonIso - 1) / nonIso
    let rhs_perp : ℤ := 2 * (ec : ℤ) * m ^ 2 + 4 * (ec : ℤ) ^ 2 - 2 * m * (sd2_lb : ℤ)
    if rhs_perp < 0 then true
    else
      let D := 1000
      let s_perp := findSPerp m ec k r D sd2_lb 0 (m * D) 14
      let s_weyl := if p == 2 then findSWeyl ec D 0 (m * D) 14 else m * D
      let S_hi := min s_perp s_weyl
      let lam0_num :=
        findSqrtLe m (D * D * (m * (m - 1) ^ 2 + sd2_lb - 4 * (m - 1) * ec)) 0 ((m - 1) * D) 14
      smallOrderBody m ec p q iso S_hi lam0_num

private lemma smallOrderCert_m4 :
    ∀ ec ∈ [1, 2, 3, 4, 5, 6],
      ∀ p ∈ List.range 4, 2 ≤ p →
      ∀ q ∈ List.range 4, 2 ≤ q → p + q ≤ 4 →
      ∀ iso ∈ List.range 4,
        2 ≤ 4 - iso → 4 - iso ≤ 2 * ec → iso - 1 < q →
        smallOrderCert 4 ec p q iso = true := by
  decide

private lemma smallOrderCert_m5 :
    ∀ ec ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
      ∀ p ∈ List.range 5, 2 ≤ p →
      ∀ q ∈ List.range 5, 2 ≤ q → p + q ≤ 5 →
      ∀ iso ∈ List.range 5,
        2 ≤ 5 - iso → 5 - iso ≤ 2 * ec → iso - 1 < q →
        smallOrderCert 5 ec p q iso = true := by
  decide

private lemma smallOrderCert_m6 :
    ∀ ec ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
      ∀ p ∈ List.range 6, 2 ≤ p →
      ∀ q ∈ List.range 6, 2 ≤ q → p + q ≤ 6 →
      ∀ iso ∈ List.range 6,
        2 ≤ 6 - iso → 6 - iso ≤ 2 * ec → iso - 1 < q →
        smallOrderCert 6 ec p q iso = true := by
  decide

private lemma smallOrderCert_le_six :
    ∀ m ∈ [4, 5, 6],
      ∀ ec ∈ List.range (m * (m - 1) / 2 + 1),
        1 ≤ ec →
        ∀ p ∈ List.range m, 2 ≤ p →
        ∀ q ∈ List.range m, 2 ≤ q → p + q ≤ m →
        ∀ iso ∈ List.range m,
          2 ≤ m - iso → m - iso ≤ 2 * ec → iso - 1 < q →
          smallOrderCert m ec p q iso = true := by
  intro m hm ec hec hec1 p hp hp2 q hq hq2 hpq iso hiso h2i h2e hiq
  rw [List.mem_range] at hec
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact smallOrderCert_m4 ec (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) p hp hp2 q hq hq2 hpq
      iso hiso h2i h2e hiq
  · exact smallOrderCert_m5 ec (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) p hp hp2 q hq hq2 hpq
      iso hiso h2i h2e hiq
  · exact smallOrderCert_m6 ec (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) p hp hp2 q hq hq2 hpq
      iso hiso h2i h2e hiq

private lemma smallOrderCert_fin7_low :
    ∀ ec ∈ [1, 2],
      ∀ p ∈ List.range 7, 2 ≤ p →
      ∀ q ∈ List.range 7, 2 ≤ q → p + q ≤ 7 →
      ∀ iso ∈ List.range 7,
        2 ≤ 7 - iso → 7 - iso ≤ 2 * ec → iso - 1 < q →
        smallOrderCert 7 ec p q iso = true := by
  decide

private lemma smallOrderCert_fin7_high_a :
    ∀ ec ∈ [9, 10, 11, 12, 13, 14],
      ∀ p ∈ List.range 7, 2 ≤ p →
      ∀ q ∈ List.range 7, 2 ≤ q → p + q ≤ 7 →
      ∀ iso ∈ List.range 7,
        2 ≤ 7 - iso → 7 - iso ≤ 2 * ec → iso - 1 < q →
        smallOrderCert 7 ec p q iso = true := by
  decide

private lemma smallOrderCert_fin7_high_b :
    ∀ ec ∈ [15, 16, 17, 18, 19, 20, 21],
      ∀ p ∈ List.range 7, 2 ≤ p →
      ∀ q ∈ List.range 7, 2 ≤ q → p + q ≤ 7 →
      ∀ iso ∈ List.range 7,
        2 ≤ 7 - iso → 7 - iso ≤ 2 * ec → iso - 1 < q →
        smallOrderCert 7 ec p q iso = true := by
  decide

private lemma smallOrderCert_fin7_high :
    ∀ ec ∈ [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21],
      ∀ p ∈ List.range 7, 2 ≤ p →
      ∀ q ∈ List.range 7, 2 ≤ q → p + q ≤ 7 →
      ∀ iso ∈ List.range 7,
        2 ≤ 7 - iso → 7 - iso ≤ 2 * ec → iso - 1 < q →
        smallOrderCert 7 ec p q iso = true := by
  intro ec hec p hp hp2 q hq hq2 hpq iso hiso h2i h2e hiq
  by_cases h14 : ec ≤ 14
  · exact smallOrderCert_fin7_high_a ec (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hec ⊢; omega)
      p hp hp2 q hq hq2 hpq iso hiso h2i h2e hiq
  · exact smallOrderCert_fin7_high_b ec (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hec ⊢; omega)
      p hp hp2 q hq hq2 hpq iso hiso h2i h2e hiq

private lemma compl_iso_sub_one_lt_neg_card {m : ℕ} (hm : 4 ≤ m) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj]
    (hE : (m : ℝ) - 1 ≤ G.energy / 2)
    (hp2 : 2 ≤ (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)).card) :
    (Finset.univ.filter (fun v : Fin m ↦ Gᶜ.degree v = 0)).card - 1 <
      (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)).card := by
  classical
  let P := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)
  let N := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)
  let T1 := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i = -1)
  let iso := Finset.univ.filter (fun v : Fin m ↦ Gᶜ.degree v = 0)
  by_contra hge
  have hT1_ge : iso.card - 1 ≤ T1.card := by
    convert count_neg_one_eigenvalues_ge_compl_iso_sub_one G
  have hT1_sub : T1 ⊆ N := fun i hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, by rw [(Finset.mem_filter.mp hi).2]; norm_num⟩
  have hN_le_T1 : N.card ≤ T1.card := by
    change ¬ iso.card - 1 < N.card at hge
    omega
  have hT1_eq_N : T1 = N := Finset.eq_of_subset_of_card_le hT1_sub hN_le_T1
  have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_gt h2
  have hpq_le : P.card + N.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (P ∪ N)
  have hN_le_m2 : N.card ≤ m - 2 := by
    have hP2 : 2 ≤ P.card := hp2
    omega
  have hN_sum := negEigFinset_energy_half G
  have hT1_sum : ∑ i ∈ T1, (-G.adjEigenvalues i) = (T1.card : ℝ) := by
    calc ∑ i ∈ T1, (-G.adjEigenvalues i) = ∑ _i ∈ T1, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; norm_num
      _ = (T1.card : ℝ) := by simp
  have hX_eq : G.energy / 2 = (N.card : ℝ) := by
    change ∑ i ∈ N, (-G.adjEigenvalues i) = G.energy / 2 at hN_sum
    rw [← hN_sum, ← hT1_eq_N, hT1_sum]
  have hX_le : (N.card : ℝ) ≤ (m : ℝ) - 2 := by
    have hcast : ((N.card : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast hN_le_m2
    rwa [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_two] at hcast
  linarith

private lemma absurd_of_smallOrderCert {m : ℕ} (hm : 4 ≤ m) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj]
    (hE : (m : ℝ) - 1 ≤ G.energy / 2)
    (hp2 : 2 ≤ (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)).card)
    (hq2 : 2 ≤ (Finset.univ.filter
      (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)).card)
    (hec1 : 1 ≤ Gᶜ.edgeFinset.card)
    (hcert : smallOrderCert m Gᶜ.edgeFinset.card
      (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)).card
      (Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)).card
      (Finset.univ.filter (fun v : Fin m ↦ Gᶜ.degree v = 0)).card = true) :
    False := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let P := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)
  let N := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)
  let T1 := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i = -1)
  let iso := Finset.univ.filter (fun v : Fin m ↦ Gᶜ.degree v = 0)
  let p := P.card
  let q := N.card
  let ec := Gᶜ.edgeFinset.card
  let k := p - 1
  let r := m - 1 - k
  let c1 := iso.card - 1
  let qp := q - c1
  let e2G := m * (m - 1) - 2 * ec
  have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_gt h2
  have hpq_le : p + q ≤ m := by
    change P.card + N.card ≤ m
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (P ∪ N)
  have hsum_ec := compl_edge_sum_eq G
  have heven_m : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
  have hsum_ec2 : 2 * G.edgeFinset.card + 2 * ec = m * (m - 1) := by
    have hdiv := Nat.mul_div_cancel' heven_m
    dsimp [ec]; omega
  have h2ec_le : 2 * ec ≤ m * (m - 1) := by omega
  have he2G_eq : 2 * G.edgeFinset.card = e2G := by
    dsimp [e2G]; omega
  have he2G_real : (2 * (G.edgeFinset.card : ℝ)) = (e2G : ℝ) := by
    exact_mod_cast he2G_eq
  obtain ⟨hS_nn, hP_ineq, hT1_card, -, -, hpq_ineq⟩ :=
    inertia_koolenMoulton_bound hm G hp2 hq2
  have hc1_le_T1 : c1 ≤ T1.card := count_neg_one_eigenvalues_ge_compl_iso_sub_one G
  have hc1_le_q : c1 ≤ q := hc1_le_T1.trans hT1_card
  have hc1_lt_q : c1 < q := compl_iso_sub_one_lt_neg_card hm G hE hp2
  obtain ⟨hiso_part, h2non, _, hcs_sd2⟩ := sum_deg_compl_sq_cs G hec1
  let nonIso := m - iso.card
  have hnonIso_eq : (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card = nonIso := by
    dsimp [nonIso, iso]
    convert (by omega :
      (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card =
        m - (Finset.univ.filter (fun v : Fin m ↦ Gᶜ.degree v = 0)).card) using 2
  rw [hnonIso_eq] at h2non hcs_sd2
  have hnonIso_pos : 0 < nonIso := by omega
  let sd2 := ∑ v : Fin m, Gᶜ.degree v ^ 2
  let sd2_lb : ℕ := ((2 * ec) ^ 2 + nonIso - 1) / nonIso
  have hsd2_lb_le : sd2_lb ≤ sd2 := by
    dsimp [sd2_lb, sd2, ec]
    have hlt : (2 * Gᶜ.edgeFinset.card) ^ 2 + nonIso - 1 <
        nonIso * (∑ v : Fin m, Gᶜ.degree v ^ 2 + 1) := by
      rw [mul_add, mul_one]
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)
  change smallOrderCert m ec p q iso.card = true at hcert
  dsimp only [smallOrderCert] at hcert
  by_cases hpq_fail : (m - 1) ^ 2 * (p + q) > p * q * e2G
  · have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 :=
      sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ m))
    have hX2 : ((m : ℝ) - 1) ^ 2 ≤ (G.energy / 2) ^ 2 :=
      sq_le_sq' (by linarith) hE
    have hpq_r : ((p : ℝ) + q) * ((m : ℝ) - 1) ^ 2 ≤ (p : ℝ) * q * e2G := by
      rw [← he2G_real]
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      nlinarith
    have hpq_nat : (m - 1) ^ 2 * (p + q) ≤ p * q * e2G := by
      have hcast : (((m - 1) ^ 2 * (p + q) : ℕ) : ℝ) ≤ ((p * q * e2G : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
        linarith
      exact_mod_cast hcast
    omega
  have hpq_fail' : ¬ (m - 1) ^ 2 * (p + q) > p * q * (m * (m - 1) - 2 * ec) := hpq_fail
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq_fail')] at hcert
  have htot_sq := sum_sq_pos_add_neg_eq_twice_edges G
  obtain ⟨hperp, hweyl⟩ := perp_compl_interlacing_bound hm G hp2 hq2
  have hp2' : 2 ≤ p := hp2
  have hq2' : 2 ≤ q := hq2
  have hkr_pos : 0 < k ∧ 0 < m - 1 - k := by dsimp [k]; omega
  have hperp_rhs_nn :
      (0 : ℤ) ≤ 2 * (ec : ℤ) * m ^ 2 + 4 * (ec : ℤ) ^ 2 - 2 * m * sd2_lb := by
    have h0_le :
        (0 : ℝ) ≤ (m - 1 - k : ℕ) * ((m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius))) ^ 2 +
          (if (2 * ec : ℝ) ≤ (m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius)) then
            (k : ℝ) * ((m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius)) - 2 * ec) ^ 2
          else 0) := by
      split_ifs <;> positivity
    have hkr_pos_r : (0 : ℝ) < (k : ℝ) * (m - 1 - k : ℕ) :=
      by exact_mod_cast Nat.mul_pos hkr_pos.1 hkr_pos.2
    have hsd2_r : (sd2_lb : ℝ) ≤ (sd2 : ℝ) := by exact_mod_cast hsd2_lb_le
    have hperp' : (m - 1 - k : ℕ) * ((m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius))) ^ 2 +
          (if (2 * ec : ℝ) ≤ (m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius)) then
            (k : ℝ) * ((m : ℝ) * (k + (G.energy / 2 - G.adjSpectralRadius)) - 2 * ec) ^ 2
          else 0) ≤
        (k : ℝ) * (m - 1 - k : ℕ) *
          (2 * (ec : ℝ) * m ^ 2 + 4 * (ec : ℝ) ^ 2 - 2 * m * sd2) := by
      simpa [ec, sd2, k] using hperp
    have hnn_real : (0 : ℝ) ≤ 2 * (ec : ℝ) * m ^ 2 + 4 * (ec : ℝ) ^ 2 - 2 * m * sd2 :=
      nonneg_of_mul_nonneg_right (h0_le.trans hperp') hkr_pos_r
    have hm_sd2 : 2 * (m : ℝ) * sd2_lb ≤ 2 * (m : ℝ) * sd2 :=
      mul_le_mul_of_nonneg_left hsd2_r (by positivity)
    have hnn_real2 : (0 : ℝ) ≤ 2 * (ec : ℝ) * m ^ 2 + 4 * (ec : ℝ) ^ 2 - 2 * m * sd2_lb := by
      linarith
    have hz : ((0 : ℤ) : ℝ) ≤
        ((2 * (ec : ℤ) * m ^ 2 + 4 * (ec : ℤ) ^ 2 - 2 * m * sd2_lb : ℤ) : ℝ) := by
      push_cast; exact hnn_real2
    exact_mod_cast hz
  have hneg_cond : ¬ (2 * (ec : ℤ) * m ^ 2 + 4 * (ec : ℤ) ^ 2 - 2 * m * sd2_lb < 0) :=
    not_lt.mpr hperp_rhs_nn
  have hneg_cond' : ¬ (2 * (ec : ℤ) * m ^ 2 + 4 * (ec : ℤ) ^ 2 -
      2 * m * (((2 * ec) ^ 2 + (m - iso.card) - 1) / (m - iso.card) : ℕ) < 0) := hneg_cond
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg_cond')] at hcert
  suffices hbody : ∀ S_hi lam0_num : ℕ,
      smallOrderBody m ec p q iso.card S_hi lam0_num = true → False by
    exact hbody _ _ hcert
  intro S_hi lam0_num hcert'
  dsimp only [smallOrderBody] at hcert'
  set D : ℕ := 1000
  set L0_S := if S_hi ≤ (m - 1) * D then (m - 1) * D - S_hi else 0
  set L0 := min (max lam0_num L0_S) ((m - 1) * D)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert'
  rcases hcert' with ⟨⟨⟨hokS, hok_lam0⟩, hok_mid⟩, hlhs⟩
  let X : ℝ := G.energy / 2
  let lam0 : ℝ := G.adjSpectralRadius
  let S : ℝ := X - lam0
  have hD_pos : (0 : ℝ) < D := by norm_num [D]
  have hS_le_hi : (D : ℝ) * S ≤ (S_hi : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hS_gt : (S_hi : ℝ) < (D : ℝ) * S := hlt
    rcases hokS with hperp_b | ⟨hp2_eq, hweyl_b⟩
    · dsimp only [perpExceedsInt] at hperp_b
      rw [decide_eq_true_eq] at hperp_b
      have hm_pos : (0 : ℝ) < m := by positivity
      have hT_lt : (k : ℝ) * D + S_hi < (D : ℝ) * (k + S) := by linarith only [hS_gt]
      have hT_nn : (0 : ℝ) ≤ (k : ℝ) * D + S_hi := by positivity
      have hmT : (m : ℝ) * ((k : ℝ) * D + S_hi) ≤ (m : ℝ) * ((D : ℝ) * (k + S)) :=
        mul_le_mul_of_nonneg_left hT_lt.le hm_pos.le
      have hv1_lt : (r : ℝ) * ((m : ℝ) * ((k : ℝ) * D + S_hi)) ^ 2 ≤
          (r : ℝ) * ((m : ℝ) * ((D : ℝ) * (k + S))) ^ 2 := by
        have hmT_nn : 0 ≤ (m : ℝ) * ((k : ℝ) * D + S_hi) := mul_nonneg hm_pos.le hT_nn
        have hsq := sq_le_sq' (by linarith only [hmT_nn, hmT]) hmT
        exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      have hv2_lt : (if (2 : ℝ) * ec * D ≤ (m : ℝ) * ((k : ℝ) * D + S_hi) then
            (k : ℝ) * ((m : ℝ) * ((k : ℝ) * D + S_hi) - 2 * ec * D) ^ 2 else 0) ≤
          (if (2 : ℝ) * ec * D ≤ (m : ℝ) * ((D : ℝ) * (k + S)) then
            (k : ℝ) * ((m : ℝ) * ((D : ℝ) * (k + S)) - 2 * ec * D) ^ 2 else 0) := by
        split_ifs with h1 h2 h2
        · have hmT2 : (m : ℝ) * ((k : ℝ) * D + S_hi) - 2 * ec * D ≤
              (m : ℝ) * ((D : ℝ) * (k + S)) - 2 * ec * D := sub_le_sub_right hmT _
          have h0 : 0 ≤ (m : ℝ) * ((k : ℝ) * D + S_hi) - 2 * ec * D := sub_nonneg.mpr h1
          exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith only [h0, hmT2]) hmT2)
            (Nat.cast_nonneg _)
        · exact absurd (h1.trans hmT) h2
        · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        · rfl
      have hD2_hperp : (D : ℝ) ^ 2 * ((r : ℝ) * ((m : ℝ) * ((k : ℝ) + S)) ^ 2 +
          (if (2 : ℝ) * ec ≤ (m : ℝ) * ((k : ℝ) + S) then
            (k : ℝ) * ((m : ℝ) * ((k : ℝ) + S) - 2 * ec) ^ 2 else 0)) ≤
          (D : ℝ) ^ 2 *
            ((k : ℝ) * r * (2 * (ec : ℝ) * m ^ 2 + 4 * (ec : ℝ) ^ 2 - 2 * m * sd2)) := by
        have h' : (r : ℝ) * ((m : ℝ) * ((k : ℝ) + S)) ^ 2 +
            (if (2 : ℝ) * ec ≤ (m : ℝ) * ((k : ℝ) + S) then
              (k : ℝ) * ((m : ℝ) * ((k : ℝ) + S) - 2 * ec) ^ 2 else 0) ≤
            (k : ℝ) * r * (2 * (ec : ℝ) * m ^ 2 + 4 * (ec : ℝ) ^ 2 - 2 * m * sd2) := by
          simpa only [k, r, ec, sd2, S, X, lam0] using hperp
        exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)
      have hD2_l : (D : ℝ) ^ 2 * ((r : ℝ) * ((m : ℝ) * (k + S)) ^ 2 +
          (if (2 * ec : ℝ) ≤ (m : ℝ) * (k + S) then (k : ℝ) * ((m : ℝ) * (k + S) - 2 * ec) ^ 2
            else 0)) =
          (r : ℝ) * ((m : ℝ) * ((D : ℝ) * (k + S))) ^ 2 +
          (if (2 : ℝ) * ec * D ≤ (m : ℝ) * ((D : ℝ) * (k + S)) then
            (k : ℝ) * ((m : ℝ) * ((D : ℝ) * (k + S)) - 2 * ec * D) ^ 2 else 0) := by
        have hc1 : ((2 * ec : ℝ) ≤ (m : ℝ) * (k + S)) ↔
            ((2 : ℝ) * ec * D ≤ (m : ℝ) * ((D : ℝ) * (k + S))) := by
          rw [show (2 : ℝ) * ec * D = D * (2 * ec) by ring,
            show (m : ℝ) * ((D : ℝ) * (k + S)) = D * ((m : ℝ) * (k + S)) by ring,
            mul_le_mul_iff_right₀ hD_pos]
        by_cases hcond : (2 * ec : ℝ) ≤ (m : ℝ) * (k + S)
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd (hc1.mp hcond) hn)]; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hc1.mpr h) hcond)]; ring
      have hD2_r : (D : ℝ) ^ 2 * ((k : ℝ) * (r : ℝ) * (2 * (ec : ℝ) * m ^ 2 + 4 * (ec : ℝ) ^ 2 -
          2 * m * sd2)) ≤
          (D : ℝ) ^ 2 * ((k : ℝ) * r * (2 * (ec : ℝ) * m ^ 2 + 4 * (ec : ℝ) ^ 2 -
            2 * m * sd2_lb)) := by
        have hsd2_r : (sd2_lb : ℝ) ≤ sd2 := Nat.cast_le.mpr hsd2_lb_le
        have hkr_nn : (0 : ℝ) ≤ (D : ℝ) ^ 2 * ((k : ℝ) * r) := by positivity
        have hm_nn : (0 : ℝ) ≤ m := by positivity
        have hlin : 2 * (ec : ℝ) * m ^ 2 + 4 * (ec : ℝ) ^ 2 - 2 * m * sd2 ≤
            2 * (ec : ℝ) * m ^ 2 + 4 * (ec : ℝ) ^ 2 - 2 * m * sd2_lb := by
          nlinarith only [hsd2_r, hm_nn]
        have hmul := mul_le_mul_of_nonneg_left hlin hkr_nn
        linarith only [hmul]
      have hperp_r : (D : ℝ) ^ 2 * ((k : ℝ) * r * (2 * (ec : ℝ) * m ^ 2 + 4 * (ec : ℝ) ^ 2 -
            2 * m * sd2_lb)) <
          (r : ℝ) * ((m : ℝ) * ((k : ℝ) * D + S_hi)) ^ 2 +
            (if (2 : ℝ) * ec * D ≤ (m : ℝ) * ((k : ℝ) * D + S_hi) then
              (k : ℝ) * ((m : ℝ) * ((k : ℝ) * D + S_hi) - 2 * ec * D) ^ 2 else 0) := by
        have hlt_r := (Int.cast_lt (R := ℝ)).mpr hperp_b
        change (((k : ℤ) * r * (D : ℤ) ^ 2 *
            (2 * (ec : ℤ) * m ^ 2 + 4 * (ec : ℤ) ^ 2 - 2 * m * sd2_lb) : ℤ) : ℝ) <
          (((r : ℤ) * ((m : ℤ) * ((k : ℤ) * D + S_hi)) ^ 2 +
            (if (2 : ℤ) * ec * D ≤ (m : ℤ) * ((k : ℤ) * D + S_hi) then
              (k : ℤ) * ((m : ℤ) * ((k : ℤ) * D + S_hi) - 2 * ec * D) ^ 2 else 0) : ℤ) : ℝ) at hlt_r
        have hcast_l : (((k : ℤ) * r * (D : ℤ) ^ 2 *
              (2 * (ec : ℤ) * m ^ 2 + 4 * (ec : ℤ) ^ 2 - 2 * m * sd2_lb) : ℤ) : ℝ) =
            (D : ℝ) ^ 2 * ((k : ℝ) * r *
              (2 * (ec : ℝ) * m ^ 2 + 4 * (ec : ℝ) ^ 2 - 2 * m * sd2_lb)) := by
          push_cast; ring
        have hcast_r : (((r : ℤ) * ((m : ℤ) * ((k : ℤ) * D + S_hi)) ^ 2 +
              (if (2 : ℤ) * ec * D ≤ (m : ℤ) * ((k : ℤ) * D + S_hi) then
                (k : ℤ) * ((m : ℤ) * ((k : ℤ) * D + S_hi) - 2 * ec * D) ^ 2 else 0) : ℤ) : ℝ) =
            (r : ℝ) * ((m : ℝ) * ((k : ℝ) * D + S_hi)) ^ 2 +
            (if (2 : ℝ) * ec * D ≤ (m : ℝ) * ((k : ℝ) * D + S_hi) then
              (k : ℝ) * ((m : ℝ) * ((k : ℝ) * D + S_hi) - 2 * ec * D) ^ 2 else 0) := by
          rw [Int.cast_add]
          congr 1
          · push_cast; ring
          · split_ifs with h1 h2 h2
            · push_cast; ring
            · exfalso; apply h2
              have h1' : (((2 : ℤ) * ec * D : ℤ) : ℝ) ≤
                  (((m : ℤ) * ((k : ℤ) * D + S_hi) : ℤ) : ℝ) := Int.cast_le.mpr h1
              push_cast at h1'; exact h1'
            · exfalso; apply h1
              have h2' : (((2 : ℤ) * ec * D : ℤ) : ℝ) ≤
                  (((m : ℤ) * ((k : ℤ) * D + S_hi) : ℤ) : ℝ) := by
                push_cast; exact h2
              exact Int.cast_le.mp h2'
            · simp
        rw [← hcast_l, ← hcast_r]
        exact hlt_r
      linarith only [hD2_hperp, hD2_l, hD2_r, hperp_r, hv1_lt, hv2_lt]
    · have hw : (S + 1) ^ 2 ≤ (ec : ℝ) := by
        simpa only [S, X, lam0, ec] using hweyl hp2_eq
      have hsq : ((D : ℝ) * (S + 1)) ^ 2 ≤ (ec : ℝ) * D ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hw (sq_nonneg (D : ℝ))
        linarith only [hmul, show ((D : ℝ) * (S + 1)) ^ 2 = (D : ℝ) ^ 2 * (S + 1) ^ 2 by ring]
      have hlt_sq : ((S_hi : ℝ) + D) ^ 2 < ((D : ℝ) * (S + 1)) ^ 2 := by
        have h1 : (S_hi : ℝ) + D < (D : ℝ) * (S + 1) := by linarith only [hS_gt]
        have h0 : 0 ≤ (S_hi : ℝ) + D := by positivity
        nlinarith only [h1, h0]
      have hweyl_r : (ec : ℝ) * (D : ℝ) ^ 2 < ((S_hi : ℝ) + D) ^ 2 := by
        have hlt := (Nat.cast_lt (α := ℝ)).mpr hweyl_b
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] at hlt
        linarith only [hlt, show (ec : ℝ) * (D : ℝ) ^ 2 = (ec : ℝ) * D * D by ring]
      linarith only [hsq, hlt_sq, hweyl_r]
  have hqmd := G.quadMeanDegree_le_adjSpectralRadius
  have hdeg_G : ∀ v : Fin m, (G.degree v : ℝ) = (m : ℝ) - 1 - Gᶜ.degree v := fun v ↦ by
    have h1 := G.degree_compl v
    rw [Fintype.card_fin] at h1
    have hlt1 : G.degree v < m := by
      simpa only [Fintype.card_fin] using G.degree_lt_card_verts v
    have hsum : G.degree v + Gᶜ.degree v = m - 1 := by omega
    have hcast : ((G.degree v + Gᶜ.degree v : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast hsum
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
    linarith only [hcast]
  have hsum_deg_c : ∑ v : Fin m, (Gᶜ.degree v : ℝ) = 2 * ec := by
    exact_mod_cast Gᶜ.sum_degrees_eq_twice_card_edges
  have hsum_degG_sq : ∑ v : Fin m, (G.degree v : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) - 1) ^ 2 - 4 * ((m : ℝ) - 1) * ec + sd2 := by
    have heq : ∑ v : Fin m, (G.degree v : ℝ) ^ 2 =
        ∑ v : Fin m, (((m : ℝ) - 1) ^ 2 - 2 * ((m : ℝ) - 1) * Gᶜ.degree v +
          (Gᶜ.degree v : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hdeg_G v]; ring
    rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_deg_c]
    have hsd2_cast : (sd2 : ℝ) = ∑ v : Fin m, (Gᶜ.degree v : ℝ) ^ 2 := by
      dsimp [sd2]; push_cast; rfl
    rw [← hsd2_cast]; ring
  have hlam0_qmd : (lam0_num : ℝ) ≤ (D : ℝ) * lam0 := by
    have hsq_qmd : G.quadMeanDegree ^ 2 ≤ lam0 ^ 2 :=
      sq_le_sq' (by linarith [G.quadMeanDegree_nonneg, G.adjSpectralRadius_nonneg]) hqmd
    rw [G.sq_quadMeanDegree, Fintype.card_fin] at hsq_qmd
    have hm_pos : (0 : ℝ) < m := by positivity
    have hmul_m : ∑ v : Fin m, (G.degree v : ℝ) ^ 2 ≤ m * lam0 ^ 2 := by
      rwa [div_le_iff₀ hm_pos, mul_comm] at hsq_qmd
    rw [hsum_degG_sq] at hmul_m
    have hD2_qmd : (lam0_num : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 * (lam0 ^ 2) := by
      have hsub : 4 * (m - 1) * ec ≤ m * (m - 1) ^ 2 + sd2_lb := by
        have hns : (2 * ec) ^ 2 ≤ nonIso * sd2_lb := by
          dsimp [sd2_lb]
          have hdiv := Nat.div_add_mod ((2 * ec) ^ 2 + nonIso - 1) nonIso
          have hmod : ((2 * ec) ^ 2 + nonIso - 1) % nonIso < nonIso :=
            Nat.mod_lt _ hnonIso_pos
          omega
        have hms : (2 * ec) ^ 2 ≤ m * sd2_lb :=
          hns.trans (Nat.mul_le_mul_right sd2_lb (by dsimp [nonIso]; omega))
        have hz : ((4 * (m - 1) * ec : ℕ) : ℤ) ≤ ((m * (m - 1) ^ 2 + sd2_lb : ℕ) : ℤ) := by
          have hms_z : (4 : ℤ) * (ec : ℤ) ^ 2 ≤ (m : ℤ) * (sd2_lb : ℤ) := by
            have hcast := Int.ofNat_le.mpr hms
            push_cast at hcast
            linarith only [hcast]
          have hm_pos_z : (0 : ℤ) < (m : ℤ) := by positivity
          have hdiff : (0 : ℤ) ≤ ((m : ℤ) * ((m : ℤ) - 1) - 2 * (ec : ℤ)) ^ 2 := sq_nonneg _
          have hring : (m : ℤ) * ((m : ℤ) * ((m : ℤ) - 1) ^ 2 + sd2_lb) -
              (m : ℤ) * (4 * ((m : ℤ) - 1) * ec) =
              ((m : ℤ) * ((m : ℤ) - 1) - 2 * ec) ^ 2 + ((m : ℤ) * sd2_lb - 4 * ec ^ 2) := by ring
          have hmul_z : (m : ℤ) * ((4 : ℤ) * ((m : ℤ) - 1) * ec) ≤
              (m : ℤ) * ((m : ℤ) * ((m : ℤ) - 1) ^ 2 + sd2_lb) := by
            linarith only [hring, hdiff, hms_z]
          have hle_z := le_of_mul_le_mul_left hmul_z hm_pos_z
          push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
          exact hle_z
        exact Int.ofNat_le.mp hz
      have hcast_le : ((m * (m - 1) ^ 2 + sd2_lb - 4 * (m - 1) * ec : ℕ) : ℝ) ≤
          (m : ℝ) * ((m : ℝ) - 1) ^ 2 - 4 * ((m : ℝ) - 1) * ec + sd2 := by
        have hsd2_r : (sd2_lb : ℝ) ≤ sd2 := Nat.cast_le.mpr hsd2_lb_le
        rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        push_cast; linarith only [hsd2_r]
      have hok_r : (m : ℝ) * (lam0_num : ℝ) ^ 2 ≤
          (D : ℝ) ^ 2 * ((m * (m - 1) ^ 2 + sd2_lb - 4 * (m - 1) * ec : ℕ) : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hok_lam0
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul] at h
        change (m : ℝ) * (lam0_num : ℝ) ^ 2 ≤
          (D : ℝ) * D * ((m * (m - 1) ^ 2 + sd2_lb - 4 * (m - 1) * ec : ℕ) : ℝ) at h
        linarith only [h]
      have hmul1 : (D : ℝ) ^ 2 * ((m * (m - 1) ^ 2 + sd2_lb - 4 * (m - 1) * ec : ℕ) : ℝ) ≤
          (D : ℝ) ^ 2 * ((m : ℝ) * lam0 ^ 2) :=
        mul_le_mul_of_nonneg_left (hcast_le.trans hmul_m) (sq_nonneg _)
      have hmul_tot : (m : ℝ) * (lam0_num : ℝ) ^ 2 ≤ (m : ℝ) * ((D : ℝ) ^ 2 * lam0 ^ 2) := by
        linarith only [hok_r, hmul1]
      exact le_of_mul_le_mul_left hmul_tot hm_pos
    have hDlam0_nn : 0 ≤ (D : ℝ) * lam0 := mul_nonneg hD_pos.le G.adjSpectralRadius_nonneg
    nlinarith only [hD2_qmd, hDlam0_nn, sq_nonneg ((D : ℝ) * lam0 - (lam0_num : ℝ)),
      show (0 : ℝ) ≤ lam0_num by positivity]
  have hL0_le_lam0 : (L0 : ℝ) ≤ (D : ℝ) * lam0 := by
    have hL0S : (L0_S : ℝ) ≤ (D : ℝ) * lam0 := by
      dsimp only [L0_S]
      split_ifs with hs
      · rw [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have hE' : (m : ℝ) - 1 ≤ lam0 + S := by dsimp [S, X, lam0]; linarith only [hE]
        have : (D : ℝ) * ((m : ℝ) - 1) ≤ (D : ℝ) * (lam0 + S) :=
          mul_le_mul_of_nonneg_left hE' hD_pos.le
        linarith only [this, hS_le_hi]
      · rw [Nat.cast_zero]
        exact mul_nonneg hD_pos.le G.adjSpectralRadius_nonneg
    have hmax : ((max lam0_num L0_S : ℕ) : ℝ) ≤ (D : ℝ) * lam0 := by
      rw [Nat.cast_max]; exact max_le hlam0_qmd hL0S
    have hmin_le : (L0 : ℝ) ≤ ((max lam0_num L0_S : ℕ) : ℝ) := by
      dsimp only [L0]; rw [Nat.cast_min]; exact min_le_left _ _
    exact hmin_le.trans hmax
  have hL0_le_m1D : L0 ≤ (m - 1) * D := min_le_right _ _
  have hpos_sq_bound :
      ((k + 1 : ℝ) * L0 - (m - 1 : ℝ) * D) ^ 2 + (k : ℝ) * ((m - 1 : ℝ) * D) ^ 2 ≤
        (k + 1 : ℝ) * (D : ℝ) ^ 2 * ((k : ℝ) * lam0 ^ 2 + S ^ 2) := by
    have hS2_ge : (D : ℝ) ^ 2 * (k * lam0 ^ 2 + S ^ 2) ≥
        (k : ℝ) * ((D : ℝ) * lam0) ^ 2 + (max 0 ((m - 1 : ℝ) * D - (D : ℝ) * lam0)) ^ 2 := by
      have hE' : (m : ℝ) - 1 - lam0 ≤ S := by dsimp [S, X]; linarith only [hE]
      have h1 : (max 0 ((m - 1 : ℝ) * D - (D : ℝ) * lam0)) ≤ (D : ℝ) * S := by
        rw [max_le_iff]; constructor
        · exact mul_nonneg hD_pos.le hS_nn
        · linarith only [mul_le_mul_of_nonneg_left hE' hD_pos.le]
      have h2 : (max 0 ((m - 1 : ℝ) * D - (D : ℝ) * lam0)) ^ 2 ≤ ((D : ℝ) * S) ^ 2 :=
        sq_le_sq' (by linarith only [le_max_left (0 : ℝ) ((m - 1 : ℝ) * D - (D : ℝ) * lam0), h1]) h1
      have hring : (D : ℝ) ^ 2 * ((k : ℝ) * lam0 ^ 2 + S ^ 2) =
          (k : ℝ) * ((D : ℝ) * lam0) ^ 2 + ((D : ℝ) * S) ^ 2 := by ring
      linarith only [h2, hring]
    have hmid_r : ((m - 1 : ℝ) * D) ≤ (k + 1 : ℝ) * (L0 : ℝ) := by
      have hcast : (((m - 1) * D : ℕ) : ℝ) ≤ (((p - 1 + 1) * L0 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hok_mid
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
        Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    have hL0_le_r : (L0 : ℝ) ≤ (m - 1 : ℝ) * D := by
      have hcast : (L0 : ℝ) ≤ (((m - 1) * D : ℕ) : ℝ) := Nat.cast_le.mpr hL0_le_m1D
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
      exact hcast
    by_cases htop : (m - 1 : ℝ) * D ≤ (D : ℝ) * lam0
    · have hm1_nn : (0 : ℝ) ≤ m - 1 :=
        sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ m))
      have hlam2 : ((m - 1 : ℝ) * D) ^ 2 ≤ ((D : ℝ) * lam0) ^ 2 :=
        sq_le_sq' (by linarith only [mul_nonneg hD_pos.le hm1_nn, htop]) htop
      have hd1 : (k + 1 : ℝ) * L0 - (m - 1 : ℝ) * D ≤ (k : ℝ) * ((m - 1 : ℝ) * D) := by
        have hmul := mul_le_mul_of_nonneg_left hL0_le_r
          (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
        linarith only [hmul]
      have hsq_d1 : ((k + 1 : ℝ) * L0 - (m - 1 : ℝ) * D) ^ 2 ≤
          ((k : ℝ) * ((m - 1 : ℝ) * D)) ^ 2 :=
        sq_le_sq' (by linarith only [hmid_r, hd1]) hd1
      have hmax0 : 0 ≤ (max 0 ((m - 1 : ℝ) * D - (D : ℝ) * lam0)) ^ 2 := sq_nonneg _
      have hk_nn : (0 : ℝ) ≤ k := by positivity
      have hk1_nn : (0 : ℝ) ≤ k + 1 := by positivity
      have hmul_k := mul_le_mul_of_nonneg_left hlam2 (mul_nonneg hk1_nn hk_nn)
      have hmul_S := mul_le_mul_of_nonneg_left hS2_ge hk1_nn
      have hmax0_k1 : 0 ≤ (k + 1 : ℝ) * max 0 ((m - 1 : ℝ) * D - (D : ℝ) * lam0) ^ 2 :=
        mul_nonneg hk1_nn hmax0
      have hassoc1 : (k + 1 : ℝ) * ((k : ℝ) * ((D : ℝ) * lam0) ^ 2 +
            max 0 ((m - 1 : ℝ) * D - (D : ℝ) * lam0) ^ 2) =
          (k + 1 : ℝ) * k * (D * lam0) ^ 2 +
            (k + 1 : ℝ) * max 0 ((m - 1 : ℝ) * D - (D : ℝ) * lam0) ^ 2 := by ring
      have hassoc2 : (k + 1 : ℝ) * ((k : ℝ) * ((m - 1 : ℝ) * D) ^ 2) =
          (k + 1 : ℝ) * k * ((m - 1 : ℝ) * D) ^ 2 := by ring
      have hring : (k + 1 : ℝ) * ((k : ℝ) * ((m - 1 : ℝ) * D) ^ 2) =
          ((k : ℝ) * ((m - 1 : ℝ) * D)) ^ 2 + (k : ℝ) * ((m - 1 : ℝ) * D) ^ 2 := by ring
      linarith only [hsq_d1, hmul_k, hmul_S, hmax0_k1, hassoc1, hassoc2, hring]
    · push Not at htop
      have hmax_eq : max 0 ((m - 1 : ℝ) * D - (D : ℝ) * lam0) =
          (m - 1 : ℝ) * D - (D : ℝ) * lam0 :=
        max_eq_right (by linarith only [htop])
      rw [hmax_eq] at hS2_ge
      have hcomp : ((k + 1 : ℝ) * ((D : ℝ) * lam0) - (m - 1 : ℝ) * D) ^ 2 +
          (k : ℝ) * ((m - 1 : ℝ) * D) ^ 2 =
          (k + 1 : ℝ) * ((k : ℝ) * ((D : ℝ) * lam0) ^ 2 +
            ((m - 1 : ℝ) * D - (D : ℝ) * lam0) ^ 2) := by
        ring
      have hdif : ((k + 1 : ℝ) * L0 - (m - 1 : ℝ) * D) ^ 2 ≤
          ((k + 1 : ℝ) * ((D : ℝ) * lam0) - (m - 1 : ℝ) * D) ^ 2 := by
        have h1 : (k + 1 : ℝ) * L0 - (m - 1 : ℝ) * D ≤
            (k + 1 : ℝ) * ((D : ℝ) * lam0) - (m - 1 : ℝ) * D := by
          have hk1_nn : (0 : ℝ) ≤ k + 1 := by positivity
          linarith only [mul_le_mul_of_nonneg_left hL0_le_lam0 hk1_nn]
        exact sq_le_sq' (by linarith only [hmid_r, h1]) h1
      have hk1_nn : (0 : ℝ) ≤ k + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hS2_ge hk1_nn
      linarith only [hdif, hcomp, hmul]
  have hN_sub : (c1 : ℝ) * qp + ((m : ℝ) - 1 - c1) ^ 2 ≤
      (qp : ℝ) * ∑ i ∈ N, G.adjEigenvalues i ^ 2 := by
    have hT1_sub : T1 ⊆ N := fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, by rw [(Finset.mem_filter.mp hi).2]; norm_num⟩
    have hqp_eq : (qp : ℝ) = (N.card : ℝ) - c1 := by
      dsimp [qp, q]; rw [Nat.cast_sub hc1_le_q]
    have hm1_c1 : (0 : ℝ) ≤ (m : ℝ) - 1 - c1 := by
      have hm1_c1_nat : c1 ≤ m - 1 := by omega
      have hcast := Nat.cast_le (α := ℝ).mpr hm1_c1_nat
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
      linarith only [hcast]
    obtain ⟨T_sub, hT_sub_le, hT_sub_card⟩ := Finset.exists_subset_card_eq hc1_le_T1
    have hTs_N : T_sub ⊆ N := hT_sub_le.trans hT1_sub
    have hTs_sum : ∑ i ∈ T_sub, (-G.adjEigenvalues i) = (c1 : ℝ) := by
      calc ∑ i ∈ T_sub, (-G.adjEigenvalues i) = ∑ _i ∈ T_sub, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [(Finset.mem_filter.mp (hT_sub_le hi)).2]; norm_num
        _ = (c1 : ℝ) := by simp [hT_sub_card]
    have hTs_sq : ∑ i ∈ T_sub, G.adjEigenvalues i ^ 2 = (c1 : ℝ) := by
      calc ∑ i ∈ T_sub, G.adjEigenvalues i ^ 2 = ∑ _i ∈ T_sub, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [(Finset.mem_filter.mp (hT_sub_le hi)).2]; norm_num
        _ = (c1 : ℝ) := by simp [hT_sub_card]
    have hN_sum := negEigFinset_energy_half G
    have hsplit_lin : ∑ i ∈ N \ T_sub, (-G.adjEigenvalues i) = X - c1 := by
      have h := Finset.sum_sdiff hTs_N (f := fun i ↦ -G.adjEigenvalues i)
      change (∑ x ∈ N \ T_sub, -G.adjEigenvalues x) +
          ∑ x ∈ T_sub, -G.adjEigenvalues x = ∑ x ∈ N, -G.adjEigenvalues x at h
      rw [hTs_sum, hN_sum] at h
      dsimp [X]
      linarith only [h]
    have hsplit_sq : ∑ i ∈ N, G.adjEigenvalues i ^ 2 =
        (c1 : ℝ) + ∑ i ∈ N \ T_sub, G.adjEigenvalues i ^ 2 := by
      have h := Finset.sum_sdiff hTs_N (f := fun i ↦ G.adjEigenvalues i ^ 2)
      rw [hTs_sq] at h
      linarith only [h]
    have hcard_sdiff : ((N \ T_sub).card : ℝ) = (qp : ℝ) := by
      rw [Finset.card_sdiff_of_subset hTs_N, hT_sub_card, hqp_eq]
    have hcs_N : (X - c1) ^ 2 ≤
        (qp : ℝ) * ∑ i ∈ N \ T_sub, (-G.adjEigenvalues i) ^ 2 := by
      rw [← hsplit_lin, ← hcard_sdiff]
      exact _root_.sq_sum_le_card_mul_sum_sq
    simp_rw [neg_sq] at hcs_N
    have hm_c1_le : ((m : ℝ) - 1 - c1) ^ 2 ≤ (X - c1) ^ 2 := by
      dsimp [X] at *
      exact sq_le_sq' (by linarith only [hm1_c1, hE]) (by linarith only [hE])
    rw [hsplit_sq, mul_add]
    linarith only [hcs_N, hm_c1_le]
  have hP_pos_r : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hqp_pos_r : (0 : ℝ) < qp := by exact_mod_cast (by omega : 0 < qp)
  have hk1_pos_r : (0 : ℝ) < k + 1 := by positivity
  have hfinal_r : ((qp : ℝ) * (((k + 1 : ℝ) * L0 - (m - 1 : ℝ) * D) ^ 2 +
        (k : ℝ) * ((m - 1 : ℝ) * D) ^ 2) +
      (k : ℝ) * (k + 1 : ℝ) * ((c1 : ℝ) * qp + ((m : ℝ) - 1 - c1) ^ 2) * (D : ℝ) ^ 2) ≤
      (k : ℝ) * (k + 1 : ℝ) * qp * e2G * (D : ℝ) ^ 2 := by
    have hP_ineq' : (k : ℝ) * lam0 ^ 2 + S ^ 2 ≤
        (k : ℝ) * ∑ i ∈ P, G.adjEigenvalues i ^ 2 := by
      dsimp [k, p, lam0, S, X]
      rw [Nat.cast_sub (by omega : 1 ≤ P.card), Nat.cast_one]
      exact hP_ineq
    have h1 : (qp : ℝ) * (((k + 1 : ℝ) * L0 - (m - 1 : ℝ) * D) ^ 2 +
        (k : ℝ) * ((m - 1 : ℝ) * D) ^ 2) ≤
        (qp : ℝ) * ((k + 1 : ℝ) * (D : ℝ) ^ 2 * ((k : ℝ) * ∑ i ∈ P, G.adjEigenvalues i ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hP_ineq'
        (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ) * (D : ℝ) ^ 2)
      exact mul_le_mul_of_nonneg_left (hpos_sq_bound.trans hmul) hqp_pos_r.le
    have h2 : (k : ℝ) * (k + 1 : ℝ) * ((c1 : ℝ) * qp + ((m : ℝ) - 1 - c1) ^ 2) * (D : ℝ) ^ 2 ≤
        (k : ℝ) * (k + 1 : ℝ) * (D : ℝ) ^ 2 * ((qp : ℝ) * ∑ i ∈ N, G.adjEigenvalues i ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hN_sub
        (by positivity : (0 : ℝ) ≤ (k : ℝ) * (k + 1 : ℝ) * (D : ℝ) ^ 2)
      linarith only [hmul]
    have hsum_all :
        (qp : ℝ) * ((k + 1 : ℝ) * (D : ℝ) ^ 2 * ((k : ℝ) * ∑ i ∈ P, G.adjEigenvalues i ^ 2)) +
        (k : ℝ) * (k + 1 : ℝ) * (D : ℝ) ^ 2 * ((qp : ℝ) * ∑ i ∈ N, G.adjEigenvalues i ^ 2) =
        (k : ℝ) * (k + 1 : ℝ) * qp * e2G * (D : ℝ) ^ 2 := by
      rw [← he2G_real, ← htot_sq]
      ring
    linarith only [h1, h2, hsum_all]
  have hlhs_r : (((k : ℕ) * (k + 1) * qp * e2G * D ^ 2 : ℕ) : ℝ) <
      (((qp * (((k + 1) * L0 - (m - 1) * D) ^ 2 + k * ((m - 1) * D) ^ 2) +
        k * (k + 1) * (c1 * qp + (m - 1 - c1) ^ 2) * D ^ 2 : ℕ) : ℝ)) :=
    Nat.cast_lt.mpr hlhs
  have hm1_D : (m - 1) * D ≤ (k + 1) * L0 := hok_mid
  have h1_c1 : c1 ≤ m - 1 := by omega
  push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub hm1_D, Nat.cast_sub h1_c1] at hlhs_r
  linarith only [hfinal_r, hlhs_r]

private lemma energy_top_fin_of_ge_one {m : ℕ} (hm : 1 ≤ m)
    [DecidableRel (⊤ : SimpleGraph (Fin m)).Adj] :
    (⊤ : SimpleGraph (Fin m)).energy = 2 * ((m : ℝ) - 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h := SimpleGraph.energy_top_of_nonempty (V := Fin m)
  rw [Fintype.card_fin] at h
  exact (congrArg (fun inst ↦ @SimpleGraph.energy (Fin m) _ _ ⊤ inst)
    (Subsingleton.elim _ _)).trans h

/-- For every `1 ≤ m ≤ 6` and every finite simple graph `G : SimpleGraph (Fin m)`,
`G.energy ≤ 2 * ((m : ℝ) - 1)`. -/
theorem energy_le_two_mul_sub_one_of_le_six {m : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    G.energy ≤ 2 * ((m : ℝ) - 1) := by
  classical
  let P := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)
  let N := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)
  by_cases hpn : P.card ≤ 1 ∨ N.card ≤ 1
  · exact (energy_le_two_mul_sub_one_of_pos_or_neg_le_one hm1 G hpn).1
  · push Not at hpn
    have hp2 : 2 ≤ P.card := by omega
    have hq2 : 2 ≤ N.card := by omega
    have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_gt h2
    have hpq_le : P.card + N.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa only [Fintype.card_fin] using Finset.card_le_univ (P ∪ N)
    have hm4 : 4 ≤ m := by omega
    by_contra hlt
    push Not at hlt
    have hE : (m : ℝ) - 1 ≤ G.energy / 2 := by linarith
    have hec1 : 1 ≤ Gᶜ.edgeFinset.card := by
      by_contra h0
      have he0 : Gᶜ.edgeFinset.card = 0 := by omega
      have hGtop : G = ⊤ := by
        have hcbot : Gᶜ = ⊥ := by
          rw [← SimpleGraph.edgeFinset_eq_empty]
          convert Finset.card_eq_zero.mp he0
        simpa using congrArg compl hcbot
      have hE_top : G.energy = 2 * ((m : ℝ) - 1) := by
        subst hGtop
        convert energy_top_fin_of_ge_one hm1
      linarith
    have hsum_ec := compl_edge_sum_eq G
    have hec_le : Gᶜ.edgeFinset.card ≤ m * (m - 1) / 2 := by omega
    obtain ⟨hiso_part, h2non, hnon_le, _⟩ := sum_deg_compl_sq_cs G hec1
    let iso := Finset.univ.filter (fun v : Fin m ↦ Gᶜ.degree v = 0)
    have hc1_lt_q : iso.card - 1 < N.card := compl_iso_sub_one_lt_neg_card hm4 G hE hp2
    have hm_mem : m ∈ [4, 5, 6] := by
      simp only [List.mem_cons]; omega
    have hec_mem : Gᶜ.edgeFinset.card ∈ List.range (m * (m - 1) / 2 + 1) :=
      List.mem_range.mpr (by omega)
    have hp_mem : P.card ∈ List.range m := List.mem_range.mpr (by omega)
    have hq_mem : N.card ∈ List.range m := List.mem_range.mpr (by omega)
    have hiso_mem : iso.card ∈ List.range m := List.mem_range.mpr (by
      have : iso.card + (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card = m :=
        by convert hiso_part
      have : 2 ≤ (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card :=
        by convert h2non
      omega)
    have hiso_part' : iso.card + (m - iso.card) = m ∧ 2 ≤ m - iso.card ∧
        m - iso.card ≤ 2 * Gᶜ.edgeFinset.card := by
      have h1 : iso.card + (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card = m :=
        by convert hiso_part
      have h2 : 2 ≤ (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card :=
        by convert h2non
      have h3 : (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card ≤
          2 * Gᶜ.edgeFinset.card := by convert hnon_le
      omega
    have hcert := smallOrderCert_le_six m hm_mem Gᶜ.edgeFinset.card hec_mem hec1
      P.card hp_mem hp2 N.card hq_mem hq2 hpq_le iso.card hiso_mem
      hiso_part'.2.1 hiso_part'.2.2 hc1_lt_q
    exact absurd_of_smallOrderCert hm4 G hE hp2 hq2 hec1 hcert

/-- For every `1 ≤ m ≤ 6` and every finite simple graph `G : SimpleGraph (Fin m)`,
`G.energy = 2 * ((m : ℝ) - 1)` if and only if `G = ⊤`. -/
theorem energy_eq_two_mul_sub_one_iff_of_le_six {m : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    G.energy = 2 * ((m : ℝ) - 1) ↔ G = ⊤ := by
  classical
  let P := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ 0 < G.adjEigenvalues i)
  let N := Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦ G.adjEigenvalues i < 0)
  by_cases hpn : P.card ≤ 1 ∨ N.card ≤ 1
  · exact (energy_le_two_mul_sub_one_of_pos_or_neg_le_one hm1 G hpn).2
  · push Not at hpn
    have hp2 : 2 ≤ P.card := by omega
    have hq2 : 2 ≤ N.card := by omega
    have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_gt h2
    have hpq_le : P.card + N.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa only [Fintype.card_fin] using Finset.card_le_univ (P ∪ N)
    have hm4 : 4 ≤ m := by omega
    constructor
    · intro heq
      exfalso
      have hE : (m : ℝ) - 1 ≤ G.energy / 2 := by linarith
      have hec1 : 1 ≤ Gᶜ.edgeFinset.card := by
        by_contra h0
        have he0 : Gᶜ.edgeFinset.card = 0 := by omega
        have hGtop : G = ⊤ := by
          have hcbot : Gᶜ = ⊥ := by
            rw [← SimpleGraph.edgeFinset_eq_empty]
            convert Finset.card_eq_zero.mp he0
          simpa using congrArg compl hcbot
        have htop_P : (Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦
            0 < (⊤ : SimpleGraph (Fin m)).adjEigenvalues i)).card ≤ 1 := by
          have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
          have hcard_pos : 0 < Fintype.card (Fin m) := by simp; omega
          have hsub : Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦
              0 < (⊤ : SimpleGraph (Fin m)).adjEigenvalues i) ⊆ {⟨0, hcard_pos⟩} := by
            intro j hj
            rw [Finset.mem_singleton]
            by_contra hne
            have hneg : (⊤ : SimpleGraph (Fin m)).adjEigenvalues j = -1 := by
              have hne1 : Polynomial.X - Polynomial.C ((m : ℝ) - 1) ≠ 0 :=
                Polynomial.X_sub_C_ne_zero _
              have hne2 : (Polynomial.X + (1 : Polynomial ℝ)) ^ (m - 1) ≠ 0 :=
                pow_ne_zero _ (by
                  rw [show Polynomial.X + (1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1) by
                    simp [sub_neg_eq_add]]
                  exact Polynomial.X_sub_C_ne_zero _)
              have hroots : ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ).charpoly.roots =
                  ((m : ℝ) - 1) ::ₘ Multiset.replicate (m - 1) (-1) := by
                rw [SimpleGraph.charpoly_adjMatrix_top_real, Fintype.card_fin,
                  Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
                  show Polynomial.X + (1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1) by
                    simp [sub_neg_eq_add],
                  Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
                  Multiset.singleton_add]
              have hj_mem : (⊤ : SimpleGraph (Fin m)).adjEigenvalues j ∈
                  ((m : ℝ) - 1) ::ₘ Multiset.replicate (m - 1) (-1) := by
                rw [← hroots, SimpleGraph.roots_charpoly_adjMatrix_real]
                exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
              rcases Multiset.mem_cons.mp hj_mem with hm1_eq | hrep
              · have hrad : (⊤ : SimpleGraph (Fin m)).adjEigenvalues ⟨0, hcard_pos⟩ =
                    (m : ℝ) - 1 := by
                  simpa only [Fintype.card_fin, SimpleGraph.adjSpectralRadius_top] using
                    ((⊤ : SimpleGraph (Fin m)).adjSpectralRadius_eq_adjEigenvalues_zero).symm
                have h2in : ({⟨0, hcard_pos⟩, j} :
                      Finset (Fin (Fintype.card (Fin m)))).card ≤
                    (Finset.univ.filter (fun a : Fin (Fintype.card (Fin m)) ↦
                      (⊤ : SimpleGraph (Fin m)).adjEigenvalues a = (m : ℝ) - 1)).card :=
                  Finset.card_le_card (by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;>
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩)
                rw [Finset.card_pair (Ne.symm hne)] at h2in
                have hcnt2 : (Finset.univ.filter (fun a : Fin (Fintype.card (Fin m)) ↦
                    (⊤ : SimpleGraph (Fin m)).adjEigenvalues a = (m : ℝ) - 1)).card ≤ 1 := by
                  have heq : (Finset.univ.filter (fun a : Fin (Fintype.card (Fin m)) ↦
                      (⊤ : SimpleGraph (Fin m)).adjEigenvalues a = (m : ℝ) - 1)).card =
                      ((((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ).charpoly.roots).filter
                        (· = (m : ℝ) - 1)).card := by
                    rw [SimpleGraph.roots_charpoly_adjMatrix_real, Multiset.filter_map,
                      Multiset.card_map]; rfl
                  have hfilt0 : (Multiset.replicate (m - 1) (-1 : ℝ)).filter
                      (· = (m : ℝ) - 1) = 0 := by
                    rw [Multiset.filter_eq_nil]
                    intro x hx
                    rw [(Multiset.mem_replicate.mp hx).2]
                    linarith [show (4 : ℝ) ≤ m by exact_mod_cast hm4]
                  rw [heq, hroots, Multiset.filter_cons]
                  simp [hfilt0]
                omega
              · exact (Multiset.mem_replicate.mp hrep).2
            linarith [(Finset.mem_filter.mp hj).2]
          have := Finset.card_le_card hsub
          simp only [Finset.card_singleton] at this
          omega
        have hp2_top : 2 ≤ (Finset.univ.filter (fun i : Fin (Fintype.card (Fin m)) ↦
            0 < (⊤ : SimpleGraph (Fin m)).adjEigenvalues i)).card := by
          subst hGtop; convert hp2
        omega
      have hsum_ec := compl_edge_sum_eq G
      have hec_le : Gᶜ.edgeFinset.card ≤ m * (m - 1) / 2 := by omega
      obtain ⟨hiso_part, h2non, hnon_le, _⟩ := sum_deg_compl_sq_cs G hec1
      let iso := Finset.univ.filter (fun v : Fin m ↦ Gᶜ.degree v = 0)
      have hc1_lt_q : iso.card - 1 < N.card := compl_iso_sub_one_lt_neg_card hm4 G hE hp2
      have hm_mem : m ∈ [4, 5, 6] := by simp only [List.mem_cons]; omega
      have hec_mem : Gᶜ.edgeFinset.card ∈ List.range (m * (m - 1) / 2 + 1) :=
        List.mem_range.mpr (by omega)
      have hp_mem : P.card ∈ List.range m := List.mem_range.mpr (by omega)
      have hq_mem : N.card ∈ List.range m := List.mem_range.mpr (by omega)
      have hiso_mem : iso.card ∈ List.range m := List.mem_range.mpr (by
        have h1 : iso.card + (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card = m :=
          by convert hiso_part
        have h2 : 2 ≤ (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card :=
          by convert h2non
        omega)
      have hiso_part' : 2 ≤ m - iso.card ∧ m - iso.card ≤ 2 * Gᶜ.edgeFinset.card := by
        have h1 : iso.card + (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card = m :=
          by convert hiso_part
        have h2 : 2 ≤ (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card :=
          by convert h2non
        have h3 : (Finset.univ.filter (fun v : Fin m ↦ 0 < Gᶜ.degree v)).card ≤
            2 * Gᶜ.edgeFinset.card := by convert hnon_le
        omega
      have hcert := smallOrderCert_le_six m hm_mem Gᶜ.edgeFinset.card hec_mem hec1
        P.card hp_mem hp2 N.card hq_mem hq2 hpq_le iso.card hiso_mem
        hiso_part'.1 hiso_part'.2 hc1_lt_q
      exact absurd_of_smallOrderCert hm4 G hE hp2 hq2 hec1 hcert
    · intro htop; subst htop
      exact energy_top_fin_of_ge_one hm1

/-- Analytic reduction for `m = 7`: any noncomplete graph `G : SimpleGraph (Fin 7)` with
`12 ≤ G.energy` satisfies `3 ≤ Gᶜ.edgeFinset.card ≤ 8`. -/
theorem compl_edgeFinset_card_bounds_fin7 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hE : 12 ≤ G.energy) (hne : G ≠ ⊤) :
    3 ≤ Gᶜ.edgeFinset.card ∧ Gᶜ.edgeFinset.card ≤ 8 := by
  classical
  have hec1 : 1 ≤ Gᶜ.edgeFinset.card := by
    by_contra h0
    have he0 : Gᶜ.edgeFinset.card = 0 := by omega
    have hcbot : Gᶜ = ⊥ := by
      rw [← SimpleGraph.edgeFinset_eq_empty]
      convert Finset.card_eq_zero.mp he0
    exact hne (by simpa using congrArg compl hcbot)
  have hsum_ec := compl_edge_sum_eq G
  have hec_le : Gᶜ.edgeFinset.card ≤ 21 := by omega
  let P := Finset.univ.filter (fun i : Fin (Fintype.card (Fin 7)) ↦ 0 < G.adjEigenvalues i)
  let N := Finset.univ.filter (fun i : Fin (Fintype.card (Fin 7)) ↦ G.adjEigenvalues i < 0)
  have hpn : ¬ (P.card ≤ 1 ∨ N.card ≤ 1) := by
    intro hle
    have h := energy_le_two_mul_sub_one_of_pos_or_neg_le_one (by omega : 1 ≤ 7) G hle
    norm_num at h
    exact hne (h.2.mp (le_antisymm h.1 hE))
  push Not at hpn
  have hp2 : 2 ≤ P.card := by omega
  have hq2 : 2 ≤ N.card := by omega
  have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_gt h2
  have hpq_le : P.card + N.card ≤ 7 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (P ∪ N)
  obtain ⟨hiso_part, h2non, hnon_le, _⟩ := sum_deg_compl_sq_cs G hec1
  let iso := Finset.univ.filter (fun v : Fin 7 ↦ Gᶜ.degree v = 0)
  have hE6 : (7 : ℝ) - 1 ≤ G.energy / 2 := by linarith
  have hc1_lt_q : iso.card - 1 < N.card :=
    compl_iso_sub_one_lt_neg_card (by omega : 4 ≤ 7) G hE6 hp2
  have hp_mem : P.card ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hq_mem : N.card ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hiso_mem : iso.card ∈ List.range 7 := List.mem_range.mpr (by
    have h1 : iso.card + (Finset.univ.filter (fun v : Fin 7 ↦ 0 < Gᶜ.degree v)).card = 7 :=
      by convert hiso_part
    have h2 : 2 ≤ (Finset.univ.filter (fun v : Fin 7 ↦ 0 < Gᶜ.degree v)).card :=
      by convert h2non
    omega)
  have hiso_part' : 2 ≤ 7 - iso.card ∧ 7 - iso.card ≤ 2 * Gᶜ.edgeFinset.card := by
    have h1 : iso.card + (Finset.univ.filter (fun v : Fin 7 ↦ 0 < Gᶜ.degree v)).card = 7 :=
      by convert hiso_part
    have h2 : 2 ≤ (Finset.univ.filter (fun v : Fin 7 ↦ 0 < Gᶜ.degree v)).card :=
      by convert h2non
    have h3 : (Finset.univ.filter (fun v : Fin 7 ↦ 0 < Gᶜ.degree v)).card ≤
        2 * Gᶜ.edgeFinset.card := by convert hnon_le
    omega
  by_contra hbad
  push Not at hbad
  have hcases : Gᶜ.edgeFinset.card ∈ [1, 2] ∨
      Gᶜ.edgeFinset.card ∈ [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] := by
    by_cases hlt3 : Gᶜ.edgeFinset.card < 3
    · left; simp only [List.mem_cons]; omega
    · right; have := hbad (by omega); simp only [List.mem_cons]; omega
  rcases hcases with hlow | hhigh
  · have hcert := smallOrderCert_fin7_low Gᶜ.edgeFinset.card hlow P.card hp_mem hp2 N.card hq_mem
      hq2 hpq_le iso.card hiso_mem hiso_part'.1 hiso_part'.2 hc1_lt_q
    exact absurd_of_smallOrderCert (by omega : 4 ≤ 7) G hE6 hp2 hq2 hec1 hcert
  · have hcert := smallOrderCert_fin7_high Gᶜ.edgeFinset.card hhigh P.card hp_mem hp2 N.card hq_mem
      hq2 hpq_le iso.card hiso_mem hiso_part'.1 hiso_part'.2 hc1_lt_q
    exact absurd_of_smallOrderCert (by omega : 4 ≤ 7) G hE6 hp2 hq2 hec1 hcert

end SmallOrderReduction

end Papers.arxiv_2306_06860
