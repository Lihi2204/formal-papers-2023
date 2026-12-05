/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Normalized Laplacian
   eigenvalues of hypergraphs", arXiv:2303.13145, https://arxiv.org/abs/2303.13145. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13145.SpectralCharacterization

/-!
# Cheeger Inequality for Uniform Hypergraphs

Cheeger inequalities relating the second smallest normalized Laplacian eigenvalue
`λ_{n-1}(H)` and the Cheeger constant `h(H)` of finite `k`-uniform hypergraphs
(`arXiv:2303.13145v3`, Section 5), together with explicit witnesses on `K_{k+1}^k` for the
historical `v1`/published-version lower bound and `v1` comparison remark acknowledged in `v3`.

## Main declarations

- **Upper Cheeger bound (Lemma 5.1)**:
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_sub_one_le_two_div_cheegerConst`.
- **Coarea inequality and eigenvector truncation**:
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.cheegerConst_mul_sum_sq_le_coDegree_abs_sq_diff`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheeger_rayleigh_truncation`.
- **Lower Cheeger bounds and combined theorem (Theorem 5.1, Lemmas 5.2–5.3)**:
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.one_sub_sqrt_le_normLapEig₁_sub_one`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheegerConst_sq_div_le_one_sub_sqrt`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheegerConst_sq_div_le_normLapEig₁_sub_one`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheeger_inequality`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheeger_inequality_of_isConnected`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheeger_inequality_chain_of_isConnected`,
  `Papers.arxiv_2303_13145.Hypergraph.cheeger_comparison_iff`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheeger_comparison_iff_of_cheegerConst`.
- **Complete `(k+1)`-vertex `k`-uniform family and historical `v1` errata witnesses**:
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin`,
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_isUniform`,
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_degree`,
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_noIsolated`,
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_coDegree`,
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_isConnected`,
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_normLapEig₁`,
  `Papers.arxiv_2303_13145.Hypergraph.completeMinusOneFin_cheegerConst`,
  `Papers.arxiv_2303_13145.Hypergraph.cheeger_lower_bound_paper_counterexample_k8`,
  `Papers.arxiv_2303_13145.Hypergraph.cheeger_comparison_remark_counterexample_k12`.

## Source correspondence

`main.tex` (`arXiv:2303.13145v3`), Section 5:
- Theorem 5.1:
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheeger_inequality`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheeger_inequality_of_isConnected`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheeger_inequality_chain_of_isConnected`.
- Lemma 5.1 (upper Cheeger bound):
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.normLapEig₁_sub_one_le_two_div_cheegerConst`.
- Lemma 5.2 (quadratic lower Cheeger bound, eqs. (6)–(8)):
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheeger_rayleigh_truncation`,
  `Papers.arxiv_2303_13145.Hypergraph.NoIsolated.cheegerConst_mul_sum_sq_le_coDegree_abs_sq_diff`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheegerConst_sq_div_le_one_sub_sqrt`,
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheegerConst_sq_div_le_normLapEig₁_sub_one`.
- Lemma 5.3 (square-root lower Cheeger bound):
  `Papers.arxiv_2303_13145.Hypergraph.IsUniform.one_sub_sqrt_le_normLapEig₁_sub_one`.

## Formalization notes

1. In `arXiv:2303.13145v3` (Section 5), Theorem 5.1 and Lemma 5.2 already state the corrected
   quadratic lower bound `h^2(H) / (2(k - 1)^2) ≤ 1 - √(1 - h^2(H)/(k - 1)^2) ≤ λ_{n-1}(H)`
   and explicitly note that losing a factor `k - 1` in early/published versions led to the
   incorrect denominator `2(k - 1)`. The declaration
   `Papers.arxiv_2303_13145.Hypergraph.cheeger_lower_bound_paper_counterexample_k8` witnesses why
   that historical `v1`/published-version formula fails for `k = 8` on `K_9^8`.
2. The declarations `Papers.arxiv_2303_13145.Hypergraph.cheeger_comparison_iff`,
   `Papers.arxiv_2303_13145.Hypergraph.IsUniform.cheeger_comparison_iff_of_cheegerConst`, and
   `Papers.arxiv_2303_13145.Hypergraph.cheeger_comparison_remark_counterexample_k12` characterize
   and witness (`K_{13}^{12}`) the historical comparison remark from `arXiv:2303.13145v1`
   (which was removed in `arXiv:2303.13145v3`).
-/

@[expose] public section

namespace Papers.arxiv_2303_13145

open scoped Matrix
open Finset _root_.Hypergraph

namespace Hypergraph

/-! ### 1. Upper Cheeger Bound -/

section UpperCheeger

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_coDegree_cross_eq (H : Hypergraph V) (A B : Finset V) (c : ℝ) :
    ∑ u : V, ∑ v : V, (if u ∈ A ∧ v ∈ B then (coDegree H u v : ℝ) * c else 0) =
      (∑ u ∈ A, ∑ v ∈ B, (coDegree H u v : ℝ)) * c := by
  rw [Finset.sum_mul]
  simp_rw [show ∀ u : V, (∑ v : V, if u ∈ A ∧ v ∈ B then (coDegree H u v : ℝ) * c else 0) =
      if u ∈ A then (∑ v ∈ B, (coDegree H u v : ℝ)) * c else 0 from fun u ↦ by
    by_cases huA : u ∈ A
    · simp only [huA, true_and, ↓reduceIte, Finset.sum_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    · simp [huA], ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Upper Cheeger bound: in a `k`-uniform hypergraph (`2 ≤ k`) on a finite nonempty vertex type
with `V(H) = Set.univ` and no isolated vertices,
`normLapEig₁ H (Fintype.card V - 1) ≤ (2 / ((k : ℝ) - 1)) * cheegerConst H`. -/
theorem IsUniform.normLapEig₁_sub_one_le_two_div_cheegerConst [Nonempty V] {H : Hypergraph V}
    {k : ℕ} (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    normLapEig₁ H (Fintype.card V - 1) ≤ (2 / ((k : ℝ) - 1)) * cheegerConst H := by
  have hcard : 2 ≤ Fintype.card V :=
    NoIsolated.two_le_card hno (IsUniform.hasCardGeTwoEdges hu hk) hV
  obtain ⟨S, hSmem, hSeq⟩ := exists_cheegerConst_eq (H := H) hcard
  obtain ⟨hSne, hSuniv, hvol⟩ := mem_cheegerFinsets_iff.mp hSmem
  have hSc_ne : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hSuniv (by
    ext u; simp only [Finset.mem_univ, iff_true]
    by_contra hu'; exact Finset.notMem_empty u (h0 ▸ Finset.mem_compl.mpr hu'))
  have hSpos : (0 : ℝ) < volume H S :=
    Nat.cast_pos.mpr (NoIsolated.volume_pos_of_nonempty hno hV hSne)
  have hSc_pos : (0 : ℝ) < volume H Sᶜ :=
    Nat.cast_pos.mpr (NoIsolated.volume_pos_of_nonempty hno hV hSc_ne)
  let x : V → ℝ := fun u ↦ if u ∈ S then (volume H S : ℝ)⁻¹ else -(volume H Sᶜ : ℝ)⁻¹
  have hx_ne : x ≠ 0 := by
    obtain ⟨u₀, hu₀⟩ := hSne; intro h0
    have hv := congrFun h0 u₀; simp only [x, ite_eq_left hu₀, Pi.zero_apply] at hv
    exact inv_ne_zero hSpos.ne' hv
  have hconst_deg : ∀ (A : Finset V) (f : V → ℝ) (a : ℝ), (∀ u ∈ A, f u = a) →
      ∑ u ∈ A, (H.degree u : ℝ) * f u = (volume H A : ℝ) * a := fun A f a hfa ↦ by
    calc ∑ u ∈ A, (H.degree u : ℝ) * f u
        = ∑ u ∈ A, (H.degree u : ℝ) * a := Finset.sum_congr rfl fun u hu ↦ by rw [hfa u hu]
      _ = (volume H A : ℝ) * a := by rw [← Finset.sum_mul, volume_def, Nat.cast_sum]
  have horth : ∑ u : V, (H.degree u : ℝ) * x u = 0 := by
    rw [← Finset.sum_add_sum_compl S (fun u ↦ (H.degree u : ℝ) * x u),
      hconst_deg S x ((volume H S : ℝ)⁻¹) fun u hu ↦ by simp [x, hu],
      hconst_deg Sᶜ x (-(volume H Sᶜ : ℝ)⁻¹) fun u hu ↦ by simp [x, Finset.mem_compl.mp hu],
      mul_inv_cancel₀ hSpos.ne', mul_neg, mul_inv_cancel₀ hSc_pos.ne', add_neg_cancel]
  have hray :=
    IsUniform.normLapEig₁_sub_one_le_coDegree_rayleigh_of_orth hu hk hno hV hx_ne horth
  let c : ℝ := ((volume H S : ℝ)⁻¹ + (volume H Sᶜ : ℝ)⁻¹) ^ 2
  have hnum : 2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (x u - x v) ^ 2 =
      (boundaryCard H S : ℝ) * c := by
    simp_rw [show ∀ u v : V, (coDegree H u v : ℝ) * (x u - x v) ^ 2 =
        (if u ∈ S ∧ v ∈ Sᶜ then (coDegree H u v : ℝ) * c else 0) +
        (if u ∈ Sᶜ ∧ v ∈ S then (coDegree H u v : ℝ) * c else 0) from fun u v ↦ by
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · simp [x, huS, hvS]
      · simp [x, huS, hvS, Finset.mem_compl.mpr hvS, c]
      · have hsq : (-(volume H Sᶜ : ℝ)⁻¹ - (volume H S : ℝ)⁻¹) ^ 2 = c := by simp only [c]; ring
        simp [x, huS, hvS, Finset.mem_compl.mpr huS, hsq]
      · simp [x, huS, hvS], Finset.sum_add_distrib, sum_coDegree_cross_eq]
    rw [show (∑ u ∈ S, ∑ v ∈ Sᶜ, (coDegree H u v : ℝ)) = (boundaryCard H S : ℝ) from by
        rw [boundaryCard_eq_sum_coDegree H]; push_cast; rfl,
      show (∑ u ∈ Sᶜ, ∑ v ∈ S, (coDegree H u v : ℝ)) = (boundaryCard H S : ℝ) from by
        rw [← boundaryCard_compl H, boundaryCard_eq_sum_coDegree H, compl_compl]; push_cast; rfl]
    ring
  have hden : ∑ u : V, (H.degree u : ℝ) * x u ^ 2 = (volume H S : ℝ)⁻¹ + (volume H Sᶜ : ℝ)⁻¹ := by
    rw [← Finset.sum_add_sum_compl S (fun u ↦ (H.degree u : ℝ) * x u ^ 2),
      hconst_deg S (fun u ↦ x u ^ 2) ((volume H S : ℝ)⁻¹ ^ 2) fun u hu ↦ by simp [x, hu],
      hconst_deg Sᶜ (fun u ↦ x u ^ 2) ((volume H Sᶜ : ℝ)⁻¹ ^ 2) fun u hu ↦ by
        simp [x, Finset.mem_compl.mp hu]]
    field_simp [hSpos.ne', hSc_pos.ne']
  rw [hnum, hden, show c = ((volume H S : ℝ)⁻¹ + (volume H Sᶜ : ℝ)⁻¹) ^ 2 from rfl,
    mul_div_assoc, sq, mul_div_cancel_right₀ _ (by positivity : 0 < (volume H S : ℝ)⁻¹ +
      (volume H Sᶜ : ℝ)⁻¹).ne'] at hray
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hbound : (boundaryCard H S : ℝ) * ((volume H S : ℝ)⁻¹ + (volume H Sᶜ : ℝ)⁻¹) ≤
      2 * cheegerConst H := by
    calc (boundaryCard H S : ℝ) * ((volume H S : ℝ)⁻¹ + (volume H Sᶜ : ℝ)⁻¹)
        ≤ (boundaryCard H S : ℝ) * ((volume H S : ℝ)⁻¹ + (volume H S : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (inv_anti₀ hSpos (by exact_mod_cast hvol))) (Nat.cast_nonneg _)
      _ = 2 * cheegerConst H := by rw [hSeq]; ring
  calc normLapEig₁ H (Fintype.card V - 1)
      ≤ ((k : ℝ) - 1)⁻¹ * ((boundaryCard H S : ℝ) *
          ((volume H S : ℝ)⁻¹ + (volume H Sᶜ : ℝ)⁻¹)) := hray
    _ ≤ ((k : ℝ) - 1)⁻¹ * (2 * cheegerConst H) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hk_pos.le)
    _ = (2 / ((k : ℝ) - 1)) * cheegerConst H := by ring

end UpperCheeger

/-! ### 2. Level-Set Coarea Inequality -/

section Coarea

private lemma list_sum_map_eq_zero {α : Type*} (l : List α) {f : α → ℝ}
    (h : ∀ p ∈ l, f p = 0) : (l.map f).sum = 0 := by
  induction l with | nil => simp | cons a l ih =>
    simp [h a List.mem_cons_self, ih fun p hp ↦ h p (List.mem_cons_of_mem a hp)]

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun p ↦ c * f p).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih]; ring

private lemma list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun p ↦ f p - g p).sum = (l.map f).sum - (l.map g).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih]; ring

private lemma list_sum_map_le_of_forall {α : Type*} (l : List α) {f g : α → ℝ}
    (h : ∀ p ∈ l, f p ≤ g p) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with | nil => simp | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun p hp ↦ h p (List.mem_cons_of_mem a hp))

private lemma list_sum_map_finset_sum {α β : Type*} (l : List α) (s : Finset β) (f : α → β → ℝ) :
    (l.map fun p ↦ ∑ b ∈ s, f p b).sum = ∑ b ∈ s, (l.map fun p ↦ f p b).sum := by
  induction l with | nil => simp | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma list_zip_tail_pairwise_lt {x : ℝ} {xs : List ℝ}
    (hp : (x :: xs).Pairwise (· < ·)) : ∀ p ∈ (x :: xs).zip xs, x ≤ p.1 ∧ p.1 < p.2 := by
  induction xs generalizing x with
  | nil => simp
  | cons y rest ih =>
    have hxy := (List.pairwise_cons.mp hp).1 y List.mem_cons_self
    have hp_tail := (List.pairwise_cons.mp hp).2
    intro p hp_mem; simp only [List.zip_cons_cons, List.mem_cons] at hp_mem
    rcases hp_mem with rfl | hp_tail_mem
    · exact ⟨le_rfl, hxy⟩
    · obtain ⟨hy1, h12⟩ := ih hp_tail p hp_tail_mem; exact ⟨hxy.le.trans hy1, h12⟩

private lemma list_zip_tail_sum_sq_sub {x : ℝ} {xs : List ℝ}
    (hp : (x :: xs).Pairwise (· < ·)) {z : ℝ} (hz : z ∈ x :: xs) :
    (((x :: xs).zip xs).map fun p ↦ if p.2 ≤ z then p.2 ^ 2 - p.1 ^ 2 else 0).sum =
      z ^ 2 - x ^ 2 := by
  induction xs generalizing x with
  | nil => simp only [List.mem_singleton] at hz; subst hz; simp
  | cons y rest ih =>
    have hxy := (List.pairwise_cons.mp hp).1 y List.mem_cons_self
    have hp_tail := (List.pairwise_cons.mp hp).2
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hz with rfl | hz_tail
    · have htail : (((y :: rest).zip rest).map fun p ↦
          if p.2 ≤ z then p.2 ^ 2 - p.1 ^ 2 else 0).sum = 0 :=
        list_sum_map_eq_zero _ fun p hm ↦ by
          obtain ⟨hy1, h12⟩ := list_zip_tail_pairwise_lt hp_tail p hm
          exact ite_eq_right (not_le.mpr (hxy.trans (lt_of_le_of_lt hy1 h12)))
      rw [ite_eq_right (not_le.mpr hxy), htail, add_zero, sub_self]
    · have hyz : y ≤ z := by
        rcases List.mem_cons.mp hz_tail with rfl | hz_rest
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hp_tail).1 z hz_rest).le
      rw [ite_eq_left hyz, ih hp_tail hz_tail]; ring

private lemma list_zip_tail_sum_sq_between {x : ℝ} {xs : List ℝ}
    (hp : (x :: xs).Pairwise (· < ·)) {u v : ℝ} (hu : u ∈ x :: xs) (hv : v ∈ x :: xs) :
    (((x :: xs).zip xs).map fun p ↦
        if p.2 ≤ u ∧ ¬ (p.2 ≤ v) then p.2 ^ 2 - p.1 ^ 2 else 0).sum =
      if v < u then u ^ 2 - v ^ 2 else 0 := by
  by_cases hvu : v < u
  · rw [ite_eq_left hvu]
    simp_rw [show ∀ p : ℝ × ℝ, (if p.2 ≤ u ∧ ¬ (p.2 ≤ v) then p.2 ^ 2 - p.1 ^ 2 else 0) =
        (if p.2 ≤ u then p.2 ^ 2 - p.1 ^ 2 else 0) -
        (if p.2 ≤ v then p.2 ^ 2 - p.1 ^ 2 else 0) from fun p ↦ by
      by_cases hpu : p.2 ≤ u <;> by_cases hpv : p.2 ≤ v
      · simp [hpu, hpv]
      · simp [hpu, hpv]
      · exact absurd (hpv.trans hvu.le) hpu
      · simp [hpu, hpv], list_sum_map_sub, list_zip_tail_sum_sq_sub hp hu,
      list_zip_tail_sum_sq_sub hp hv]; ring
  · rw [ite_eq_right hvu]
    exact list_sum_map_eq_zero _ fun p _ ↦
      ite_eq_right fun ⟨h1, h2⟩ ↦ h2 (h1.trans (le_of_not_gt hvu))

section CoareaTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma coarea_abs_sq_diff_symm (H : Hypergraph V) {y : V → ℝ}
    (hy_nonneg : ∀ u : V, 0 ≤ y u) :
    (∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (if y v < y u then y u ^ 2 - y v ^ 2 else 0)) =
      2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * |y u ^ 2 - y v ^ 2| := by
  have hsymm :
      (∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (if y v < y u then y u ^ 2 - y v ^ 2 else 0)) +
      (∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (if y v < y u then y u ^ 2 - y v ^ 2 else 0)) =
      ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * |y u ^ 2 - y v ^ 2| := by
    conv_rhs => arg 2; ext u; arg 2; ext v; rw [show (coDegree H u v : ℝ) * |y u ^ 2 - y v ^ 2| =
        (coDegree H u v : ℝ) * (if y v < y u then y u ^ 2 - y v ^ 2 else 0) +
        (coDegree H v u : ℝ) * (if y u < y v then y v ^ 2 - y u ^ 2 else 0) from by
      rw [coDegree_comm H u v]
      rcases lt_trichotomy (y v) (y u) with hlt | heq | hgt
      · rw [abs_of_pos (sub_pos.mpr (by nlinarith [hy_nonneg v, hy_nonneg u])),
          ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le)]; ring
      · simp [heq]
      · rw [abs_of_neg (sub_neg.mpr (by nlinarith [hy_nonneg v, hy_nonneg u])),
          ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]; ring]
    simp_rw [Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
  linarith

/-- Level-set coarea inequality: for any `y : V → ℝ` that is nonnegative everywhere and vanishes
outside a subset `W ≠ Finset.univ` with `vol(W) ≤ vol(Wᶜ)`,
`cheegerConst H * ∑ u ∈ W, d_u * y u ^ 2 ≤ 2⁻¹ * ∑ u, ∑ v, e_{uv} * |y u ^ 2 - y v ^ 2|`. -/
theorem NoIsolated.cheegerConst_mul_sum_sq_le_coDegree_abs_sq_diff {H : Hypergraph V}
    (hno : NoIsolated H) (hV : V(H) = Set.univ)
    {W : Finset V} (hW_univ : W ≠ Finset.univ) (hW_vol : volume H W ≤ volume H Wᶜ)
    {y : V → ℝ} (hy_nonneg : ∀ u : V, 0 ≤ y u) (hy_zero : ∀ u ∉ W, y u = 0) :
    cheegerConst H * ∑ u ∈ W, (H.degree u : ℝ) * y u ^ 2 ≤
      2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * |y u ^ 2 - y v ^ 2| := by
  let S : Finset ℝ := insert 0 (Finset.univ.image y)
  let L : List ℝ := S.sort (· ≤ ·)
  have hmem0 : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hL_len : 0 < L.length := by rw [Finset.length_sort]; exact Finset.card_pos.mpr ⟨0, hmem0⟩
  have hL_lt : L.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hL0 : L[0]'hL_len = 0 := by
    rw [Finset.sorted_zero_eq_min']
    refine le_antisymm (Finset.min'_le S 0 hmem0) (Finset.le_min' S _ 0 fun r hr ↦ ?_)
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact le_rfl
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hr_img; exact hy_nonneg u
  cases hL_eq : L with
  | nil => simp [hL_eq] at hL_len
  | cons a ts =>
    have ha0 : a = 0 := by simpa [hL_eq] using hL0
    subst ha0
    have hts_lt : (0 :: ts).Pairwise (· < ·) := hL_eq ▸ hL_lt
    let P : List (ℝ × ℝ) := (0 :: ts).zip ts
    let levelSet : ℝ → Finset V := fun b ↦ Finset.univ.filter fun u ↦ b ≤ y u
    have hstep : ∀ p ∈ P,
        (p.2 ^ 2 - p.1 ^ 2) * (cheegerConst H * (volume H (levelSet p.2) : ℝ)) ≤
          (p.2 ^ 2 - p.1 ^ 2) * (boundaryCard H (levelSet p.2) : ℝ) := fun p hp ↦ by
      obtain ⟨hp1, hp12⟩ := list_zip_tail_pairwise_lt hts_lt p hp
      have hb_pos : 0 < p.2 := lt_of_le_of_lt hp1 hp12
      have hb_mem : p.2 ∈ S := (Finset.mem_sort (· ≤ ·)).mp
        (show p.2 ∈ L from hL_eq ▸ List.mem_cons_of_mem 0 (List.of_mem_zip hp).2)
      obtain ⟨u₀, -, hu₀⟩ := Finset.mem_image.mp
        ((Finset.mem_insert.mp hb_mem).resolve_left hb_pos.ne')
      have hne : (levelSet p.2).Nonempty :=
        ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀ ▸ le_rfl⟩⟩
      have hsub : levelSet p.2 ⊆ W := fun u hu ↦ by
        by_contra huW; linarith [(Finset.mem_filter.mp hu).2, hy_zero u huW]
      have hne_univ : levelSet p.2 ≠ Finset.univ := fun heq ↦
        hW_univ (Finset.eq_univ_iff_forall.mpr fun u ↦ hsub (heq ▸ Finset.mem_univ u))
      have hvol_le : volume H (levelSet p.2) ≤ volume H (levelSet p.2)ᶜ := by
        rw [volume_def, volume_def]
        exact (Finset.sum_le_sum_of_subset hsub).trans (hW_vol.trans (by
          rw [volume_def]; exact Finset.sum_le_sum_of_subset fun u hu ↦
            Finset.mem_compl.mpr fun hm ↦ Finset.mem_compl.mp hu (hsub hm)))
      exact mul_le_mul_of_nonneg_left
        (NoIsolated.cheegerConst_mul_volume_le_boundaryCard hno hV hne hne_univ hvol_le)
        (by nlinarith)
    have hsum_le := list_sum_map_le_of_forall P hstep
    have hy_mem : ∀ u : V, y u ∈ 0 :: ts := fun u ↦ by
      rw [← hL_eq, Finset.mem_sort]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ u))
    have hlhs : (P.map fun p ↦ (p.2 ^ 2 - p.1 ^ 2) *
          (cheegerConst H * (volume H (levelSet p.2) : ℝ))).sum =
        cheegerConst H * ∑ u ∈ W, (H.degree u : ℝ) * y u ^ 2 := by
      simp_rw [show ∀ p : ℝ × ℝ, (p.2 ^ 2 - p.1 ^ 2) *
          (cheegerConst H * (volume H (levelSet p.2) : ℝ)) = ∑ u : V,
          (cheegerConst H * (H.degree u : ℝ)) * (if p.2 ≤ y u then p.2 ^ 2 - p.1 ^ 2 else 0)
        from fun p ↦ by
          rw [volume_def, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
          dsimp only [levelSet]; rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring,
        list_sum_map_finset_sum, list_sum_map_mul_left,
        show ∀ u : V, (P.map fun p ↦ if p.2 ≤ y u then p.2 ^ 2 - p.1 ^ 2 else 0).sum =
          y u ^ 2 from fun u ↦ by rw [list_zip_tail_sum_sq_sub hts_lt (hy_mem u)]; ring,
        mul_assoc, ← Finset.mul_sum]
      congr 1; symm
      exact Finset.sum_subset (Finset.subset_univ W) fun u _ hu ↦ by simp [hy_zero u hu]
    have hrhs : (P.map fun p ↦ (p.2 ^ 2 - p.1 ^ 2) * (boundaryCard H (levelSet p.2) : ℝ)).sum =
        2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * |y u ^ 2 - y v ^ 2| := by
      simp_rw [show ∀ p : ℝ × ℝ, (p.2 ^ 2 - p.1 ^ 2) * (boundaryCard H (levelSet p.2) : ℝ) =
          ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) *
            (if p.2 ≤ y u ∧ ¬ (p.2 ≤ y v) then p.2 ^ 2 - p.1 ^ 2 else 0) from fun p ↦ by
          rw [boundaryCard_eq_sum_coDegree H]; push_cast; rw [Finset.mul_sum, show
            (∑ u ∈ levelSet p.2,
              (p.2 ^ 2 - p.1 ^ 2) * ∑ v ∈ (levelSet p.2)ᶜ, (coDegree H u v : ℝ)) =
            ∑ u : V, if p.2 ≤ y u then
              (p.2 ^ 2 - p.1 ^ 2) * ∑ v ∈ (levelSet p.2)ᶜ, (coDegree H u v : ℝ) else 0 from by
              dsimp only [levelSet]; rw [Finset.sum_filter]]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hu : p.2 ≤ y u
          · rw [ite_eq_left hu, Finset.mul_sum, show (levelSet p.2)ᶜ =
                Finset.univ.filter (fun v ↦ ¬ (p.2 ≤ y v)) from by ext v; simp [levelSet],
              Finset.sum_filter]
            exact Finset.sum_congr rfl fun v _ ↦ by
              by_cases hv : p.2 ≤ y v <;> simp [hu, hv, mul_comm]
          · simp [hu],
        list_sum_map_finset_sum, list_sum_map_mul_left,
        show ∀ u v : V, (P.map fun p ↦ if p.2 ≤ y u ∧ ¬ (p.2 ≤ y v) then
            p.2 ^ 2 - p.1 ^ 2 else 0).sum = if y v < y u then y u ^ 2 - y v ^ 2 else 0 from
          fun u v ↦ list_zip_tail_sum_sq_between hts_lt (hy_mem u) (hy_mem v)]
      exact coarea_abs_sq_diff_symm H hy_nonneg
    linarith

end CoareaTheorem

end Coarea

/-! ### 3. Eigenvector Truncation, Repaired Lower Bounds, and Comparison Equivalence -/

section LowerCheeger

section LowerHelpers

private lemma banerjeeBMatrix_nonneg {V : Type*} (H : Hypergraph V) (u v : V) :
    0 ≤ banerjeeBMatrix H u v := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [banerjeeBMatrix_apply_of_ne H huv]; exact Nat.cast_nonneg _

private lemma banerjeeBMatrix_mul_sub_sq {V : Type*} (H : Hypergraph V) (y : V → ℝ) (u v : V) :
    banerjeeBMatrix H u v * (y u - y v) ^ 2 = (coDegree H u v : ℝ) * (y u - y v) ^ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · simp [banerjeeBMatrix_apply_of_ne H huv]

private lemma sum_deg_mul_sq_pos {V : Type*} [Finite V] {H : Hypergraph V} (hno : NoIsolated H)
    (hV : V(H) = Set.univ) {W : Finset V} (hW : W.Nonempty) {y : V → ℝ}
    (hy : ∀ u ∈ W, 0 < y u) : 0 < ∑ u ∈ W, (H.degree u : ℝ) * y u ^ 2 := by
  obtain ⟨u₀, hu₀⟩ := hW
  exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨u₀, hu₀,
    mul_pos (Nat.cast_pos.mpr (NoIsolated.degree_pos hno hV u₀)) (sq_pos_of_pos (hy u₀ hu₀))⟩

private lemma sum_banerjeeBMatrix_eq_sub_one_mul_degree {V : Type*} [Fintype V] {H : Hypergraph V}
    {k : ℕ} (hu : H.IsUniform k) (hk : 1 ≤ k) (u : V) :
    ∑ v : V, banerjeeBMatrix H u v = ((k : ℝ) - 1) * (H.degree u : ℝ) := by
  classical
  have hsum : ∑ v : V, banerjeeBMatrix H u v =
      ((∑ v : V, if v = u then 0 else coDegree H u v : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvu : v = u
    · subst hvu; simp
    · rw [banerjeeBMatrix_apply_of_ne H (Ne.symm hvu), ite_eq_right hvu]
  rw [hsum, IsUniform.sum_coDegree_ne_eq_mul_degree hu u, Nat.cast_mul, Nat.cast_sub hk,
    Nat.cast_one]

private lemma sum_banerjeeBMatrix_mul_sq_add_sub {V : Type*} [Fintype V] {H : Hypergraph V}
    {k : ℕ} (hu : H.IsUniform k) (hk : 1 ≤ k) (y : V → ℝ) :
    2⁻¹ * ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u + y v) ^ 2 +
      2⁻¹ * ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u - y v) ^ 2 =
      2 * ((k : ℝ) - 1) * ∑ u : V, (H.degree u : ℝ) * y u ^ 2 := by
  have hrow : ∀ u : V, ∑ v : V, banerjeeBMatrix H u v = ((k : ℝ) - 1) * (H.degree u : ℝ) :=
    fun u ↦ sum_banerjeeBMatrix_eq_sub_one_mul_degree hu hk u
  have hcol : ∀ v : V, ∑ u : V, banerjeeBMatrix H u v = ((k : ℝ) - 1) * (H.degree v : ℝ) :=
    fun v ↦ by
      rw [show ∑ u : V, banerjeeBMatrix H u v = ∑ u : V, banerjeeBMatrix H v u from
        Finset.sum_congr rfl fun u _ ↦ by
          by_cases huv : u = v
          · subst huv; simp
          · simp [banerjeeBMatrix_apply_of_ne H huv, banerjeeBMatrix_apply_of_ne H (Ne.symm huv),
              coDegree_comm H], hrow v]
  have hcomb : (∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u + y v) ^ 2) +
        (∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u - y v) ^ 2) =
      2 * ((∑ u : V, (∑ v : V, banerjeeBMatrix H u v) * y u ^ 2) +
        ∑ v : V, (∑ u : V, banerjeeBMatrix H u v) * y v ^ 2) := by
    simp_rw [← Finset.sum_add_distrib, show ∀ u v : V,
        banerjeeBMatrix H u v * (y u + y v) ^ 2 + banerjeeBMatrix H u v * (y u - y v) ^ 2 =
          2 * (banerjeeBMatrix H u v * y u ^ 2) + 2 * (banerjeeBMatrix H u v * y v ^ 2) from
        fun u v ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum, ← mul_add]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_mul]
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by rw [Finset.sum_mul]
  rw [show ∑ u : V, (∑ v : V, banerjeeBMatrix H u v) * y u ^ 2 =
      ((k : ℝ) - 1) * ∑ u : V, (H.degree u : ℝ) * y u ^ 2 from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hrow u]; ring,
    show ∑ v : V, (∑ u : V, banerjeeBMatrix H u v) * y v ^ 2 =
      ((k : ℝ) - 1) * ∑ v : V, (H.degree v : ℝ) * y v ^ 2 from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [hcol v]; ring] at hcomb
  linarith

end LowerHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma choose_eigenvector_pos_half [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    ∃ (x : V → ℝ) (W : Finset V),
      W.Nonempty ∧ W ≠ Finset.univ ∧ volume H W ≤ volume H Wᶜ ∧
      (∀ u : V, u ∈ W ↔ 0 < x u) ∧
      lapMatrix H *ᵥ x = (normLapEig₁ H (Fintype.card V - 1)) • (degMatrix H *ᵥ x) := by
  obtain ⟨z₀, hz₀_ne, hz₀_eig, hz₀_orth⟩ :=
    NoIsolated.exists_eigenvector_normLapEig₁_sub_one hno (IsUniform.hasCardGeTwoEdges hu hk) hV
  let x₀ : V → ℝ := invSqrtDegMatrix H *ᵥ z₀
  let Wpos : Finset V := Finset.univ.filter fun u ↦ 0 < x₀ u
  let Wneg : Finset V := Finset.univ.filter fun u ↦ 0 < -x₀ u
  have hchoose : ∃ (z : V → ℝ) (W : Finset V), z ≠ 0 ∧
      normLapMatrix H *ᵥ z = (normLapEig₁ H (Fintype.card V - 1)) • z ∧
      z ⬝ᵥ sqrtDegVec H = 0 ∧
      W = (Finset.univ.filter fun u ↦ 0 < (invSqrtDegMatrix H *ᵥ z) u) ∧
      volume H W ≤ volume H Wᶜ := by
    by_cases hvol : volume H Wpos ≤ volume H Wposᶜ
    · exact ⟨z₀, Wpos, hz₀_ne, hz₀_eig, hz₀_orth, rfl, hvol⟩
    · refine ⟨-z₀, Wneg, neg_ne_zero.mpr hz₀_ne,
        by rw [Matrix.mulVec_neg, hz₀_eig, smul_neg],
        by rw [neg_dotProduct, hz₀_orth, neg_zero],
        by ext u; simp [Wneg, x₀, Matrix.mulVec_neg], ?_⟩
      rw [volume_def, volume_def]
      exact (Finset.sum_le_sum_of_subset fun u hu ↦ Finset.mem_compl.mpr fun h2 ↦
          by linarith [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp h2).2]).trans
        ((Nat.le_of_not_ge hvol).trans (Finset.sum_le_sum_of_subset fun u hu ↦
          Finset.mem_compl.mpr fun h2 ↦
            by linarith [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp h2).2]))
  obtain ⟨z, W, hz_ne, hz_eig, hz_orth, hW_def, hW_vol⟩ := hchoose
  let x : V → ℝ := invSqrtDegMatrix H *ᵥ z
  have hsqrt_x : sqrtDegMatrix H *ᵥ x = z := by
    ext u; dsimp only [x]
    rw [sqrtDegMatrix_def, Matrix.mulVec_diagonal, invSqrtDegMatrix_def, Matrix.mulVec_diagonal]
    exact mul_inv_cancel_left₀
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NoIsolated.degree_pos hno hV u))).ne' (z u)
  have hx_ne : x ≠ 0 := fun h0 ↦ hz_ne (by rw [← hsqrt_x, h0, Matrix.mulVec_zero])
  have hx_orth : ∑ u : V, (H.degree u : ℝ) * x u = 0 := by
    have hdot : (sqrtDegMatrix H *ᵥ x) ⬝ᵥ sqrtDegVec H = ∑ u : V, (H.degree u : ℝ) * x u := by
      rw [dotProduct]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [sqrtDegMatrix_def, Matrix.mulVec_diagonal, sqrtDegVec_def, mul_right_comm,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [← hdot, hsqrt_x, hz_orth]
  have hW_mem : ∀ u : V, u ∈ W ↔ 0 < x u := fun u ↦ by dsimp only [x]; rw [hW_def]; simp
  have hW_ne : W.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hx_np : ∀ u : V, x u ≤ 0 := fun u ↦ by
      by_contra hp; exact Finset.notMem_empty u (hemp ▸ (hW_mem u).mpr (lt_of_not_ge hp))
    apply hx_ne; ext u; by_contra hu0
    have hterm : ∀ v : V, (H.degree v : ℝ) * x v ≤ 0 :=
      fun v ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hx_np v)
    linarith [hx_orth, Finset.sum_neg' (fun v _ ↦ hterm v) ⟨u, Finset.mem_univ u,
      lt_of_le_of_ne (hterm u)
        (mul_ne_zero (Nat.cast_pos.mpr (NoIsolated.degree_pos hno hV u)).ne' hu0)⟩]
  have hW_univ : W ≠ Finset.univ := fun heq ↦ by
    linarith [hx_orth, Finset.sum_pos (fun u _ ↦
      mul_pos (Nat.cast_pos.mpr (NoIsolated.degree_pos hno hV u))
        ((hW_mem u).mp (heq ▸ Finset.mem_univ u))) Finset.univ_nonempty]
  have hL_eig : lapMatrix H *ᵥ x = (normLapEig₁ H (Fintype.card V - 1)) • (degMatrix H *ᵥ x) := by
    calc lapMatrix H *ᵥ x
        = (sqrtDegMatrix H * normLapMatrix H * sqrtDegMatrix H) *ᵥ x := by
          rw [sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix H]
      _ = sqrtDegMatrix H *ᵥ (normLapMatrix H *ᵥ (sqrtDegMatrix H *ᵥ x)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (normLapEig₁ H (Fintype.card V - 1)) • (degMatrix H *ᵥ x) := by
          rw [hsqrt_x, hz_eig, Matrix.mulVec_smul]; congr 1; ext u
          rw [sqrtDegMatrix_def, degMatrix_def, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
            ← hsqrt_x, sqrtDegMatrix_def, Matrix.mulVec_diagonal, ← mul_assoc,
            Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact ⟨x, W, hW_ne, hW_univ, hW_vol, hW_mem, hL_eig⟩

private lemma truncation_rayleigh_le {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (hk : 2 ≤ k) {x : V → ℝ} {W : Finset V} {lam : ℝ} (hW_mem : ∀ u : V, u ∈ W ↔ 0 < x u)
    (hL_eig : lapMatrix H *ᵥ x = lam • (degMatrix H *ᵥ x)) :
    let y : V → ℝ := fun u ↦ if u ∈ W then x u else 0
    2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2 ≤
      lam * ((k : ℝ) - 1) * ∑ u ∈ W, (H.degree u : ℝ) * y u ^ 2 := by
  intro y
  have hy_pos : ∀ u ∈ W, 0 < y u := fun u huW ↦ by simp [y, huW, (hW_mem u).mp huW]
  have hy_zero : ∀ u ∉ W, y u = 0 := fun u huW ↦ by simp [y, huW]
  have hrow_eq : ∀ u : V, lam * ((k : ℝ) - 1) * ((H.degree u : ℝ) * x u) =
        ∑ v : V, banerjeeBMatrix H u v * (x u - x v) := fun u ↦ by
    have hcoord := congrFun hL_eig u
    simp only [lapMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, degMatrix_def,
      Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
    rw [show lam * ((k : ℝ) - 1) * ((H.degree u : ℝ) * x u) =
        ((k : ℝ) - 1) * ((H.degree u : ℝ) * x u - (banerjeeAdjMatrix H *ᵥ x) u) by
      rw [hcoord]; ring]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, sum_banerjeeBMatrix_eq_sub_one_mul_degree hu (by omega) u,
      show ((k : ℝ) - 1) * (banerjeeAdjMatrix H *ᵥ x) u = ∑ v : V, banerjeeBMatrix H u v * x v from
        by rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
           have hsm :=
             congrFun (congrFun (IsUniform.smul_banerjeeAdjMatrix_eq_banerjeeBMatrix hu hk) u) v
           simp only [Matrix.smul_apply, smul_eq_mul] at hsm; rw [← hsm]; ring]
    ring
  have htrunc_le : ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * y u * (y u - y v) ≤
        ∑ u ∈ W, x u * ∑ v : V, banerjeeBMatrix H u v * (x u - x v) := by
    rw [← Finset.sum_subset (Finset.subset_univ W) fun u _ huW ↦ by simp [hy_zero u huW]]
    refine Finset.sum_le_sum fun u huW ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hyu : y u = x u := by simp [y, huW]
    have hdiff : y u - y v ≤ x u - x v := by
      by_cases hvW : v ∈ W
      · simp [y, huW, hvW]
      · rw [hyu, hy_zero v hvW]; linarith [not_lt.mp ((hW_mem v).not.mp hvW)]
    calc banerjeeBMatrix H u v * y u * (y u - y v)
        ≤ banerjeeBMatrix H u v * y u * (x u - x v) :=
          mul_le_mul_of_nonneg_left hdiff
            (mul_nonneg (banerjeeBMatrix_nonneg H u v) (hy_pos u huW).le)
      _ = x u * (banerjeeBMatrix H u v * (x u - x v)) := by rw [hyu]; ring
  have hsymm_num : ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * y u * (y u - y v) =
        2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2 := by
    have hswap : (∑ u : V, ∑ v : V, banerjeeBMatrix H u v * y v * (y v - y u)) =
          ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * y u * (y u - y v) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases huv : u = v
      · subst huv; simp
      · simp [banerjeeBMatrix_apply_of_ne H huv, banerjeeBMatrix_apply_of_ne H (Ne.symm huv),
          coDegree_comm H]
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
        (banerjeeBMatrix_mul_sub_sq H y u v).symm,
      show ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u - y v) ^ 2 =
          2 * ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * y u * (y u - y v) from by
        simp_rw [show ∀ u v : V, banerjeeBMatrix H u v * (y u - y v) ^ 2 =
            banerjeeBMatrix H u v * y u * (y u - y v) +
              banerjeeBMatrix H u v * y v * (y v - y u) from fun u v ↦ by ring,
          Finset.sum_add_distrib, hswap, two_mul]]; ring
  have hrhs_eq : ∑ u ∈ W, x u * ∑ v : V, banerjeeBMatrix H u v * (x u - x v) =
        lam * ((k : ℝ) - 1) * ∑ u ∈ W, (H.degree u : ℝ) * y u ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u huW ↦ ?_
    rw [← hrow_eq u]; simp [y, huW]; ring
  linarith [htrunc_le, hsymm_num, hrhs_eq]

omit [DecidableEq V] in
private lemma truncation_plus_pos {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k) (hk : 2 ≤ k)
    (hno : NoIsolated H) (hV : V(H) = Set.univ) {W : Finset V} (hW_ne : W.Nonempty)
    {y : V → ℝ} (hy_pos : ∀ u ∈ W, 0 < y u) (hy_nonneg : ∀ u : V, 0 ≤ y u) :
    0 < 2⁻¹ * ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u + y v) ^ 2 := by
  classical
  obtain ⟨u₀, hu₀⟩ := hW_ne
  obtain ⟨e, he⟩ := show (H.incEdgeFinset u₀).Nonempty by
    rw [← Finset.card_pos, H.card_incEdgeFinset]; exact NoIsolated.degree_pos hno hV u₀
  have hu₀e : u₀ ∈ e := (mem_incEdgeFinset.mp he).2
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hu₀e,
      hu.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr (mem_incEdgeFinset.mp he).1)]
    omega : 0 < #(e.erase u₀))
  have hB_pos : 0 < banerjeeBMatrix H u₀ v₀ := by
    rw [banerjeeBMatrix_apply_of_ne H (Ne.symm (Finset.mem_erase.mp hv₀).1),
      ← card_coEdgeFinset H, Nat.cast_pos]
    exact Finset.card_pos.mpr ⟨e, mem_coEdgeFinset.mpr
      ⟨(mem_incEdgeFinset.mp he).1, hu₀e, (Finset.mem_erase.mp hv₀).2⟩⟩
  exact mul_pos (by positivity) (Finset.sum_pos'
    (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (banerjeeBMatrix_nonneg H u v) (sq_nonneg _))
    ⟨u₀, Finset.mem_univ u₀, Finset.sum_pos'
      (fun v _ ↦ mul_nonneg (banerjeeBMatrix_nonneg H u₀ v) (sq_nonneg _))
      ⟨v₀, Finset.mem_univ v₀, mul_pos hB_pos
        (sq_pos_of_pos (add_pos_of_pos_of_nonneg (hy_pos u₀ hu₀) (hy_nonneg v₀)))⟩⟩)

/-- Eigenvector sign selection and truncation: from an eigenvector `z` of `normLapMatrix H` for
`normLapEig₁ H (Fintype.card V - 1)` orthogonal to `sqrtDegVec H`, choose a sign so
`W = {u | x u > 0}` satisfies `vol(W) ≤ vol(Wᶜ)` (with `W.Nonempty` and `W ≠ univ`), and
truncate `y u = if u ∈ W then x u else 0`. The complementary quadratic sum uses
`banerjeeBMatrix H u v` (the off-diagonal co-degree `e_{uv}` for `u ≠ v`) with the `(k - 1)`
degree factor `(2 - M) * (k - 1) * ∑ u ∈ W, d_u * y u ^ 2`. -/
theorem IsUniform.cheeger_rayleigh_truncation [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    ∃ (W : Finset V) (y : V → ℝ) (M : ℝ),
      W.Nonempty ∧ W ≠ Finset.univ ∧ volume H W ≤ volume H Wᶜ ∧
      (∀ u ∈ W, 0 < y u) ∧ (∀ u ∉ W, y u = 0) ∧
      (2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2 ≤
        normLapEig₁ H (Fintype.card V - 1) * ((k : ℝ) - 1) *
          ∑ u ∈ W, (H.degree u : ℝ) * y u ^ 2) ∧
      M = (2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) /
        (((k : ℝ) - 1) * ∑ u ∈ W, (H.degree u : ℝ) * y u ^ 2) ∧
      M ≤ normLapEig₁ H (Fintype.card V - 1) ∧ 0 < 2 - M ∧
      2⁻¹ * ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u + y v) ^ 2 =
        (2 - M) * ((k : ℝ) - 1) * ∑ u ∈ W, (H.degree u : ℝ) * y u ^ 2 := by
  obtain ⟨x, W, hW_ne, hW_univ, hW_vol, hW_mem, hL_eig⟩ := choose_eigenvector_pos_half hu hk hno hV
  let y : V → ℝ := fun u ↦ if u ∈ W then x u else 0
  have hy_pos : ∀ u ∈ W, 0 < y u := fun u huW ↦ by
    simp only [y, ite_eq_left huW]; exact (hW_mem u).mp huW
  have hy_zero : ∀ u ∉ W, y u = 0 := fun u huW ↦ by simp only [y, ite_eq_right huW]
  have hy_nonneg : ∀ u : V, 0 ≤ y u := fun u ↦ by
    by_cases huW : u ∈ W
    · exact (hy_pos u huW).le
    · rw [hy_zero u huW]
  have hnum_le := truncation_rayleigh_le hu hk hW_mem hL_eig
  dsimp only at hnum_le
  let S_den : ℝ := ∑ u ∈ W, (H.degree u : ℝ) * y u ^ 2
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hKS_pos : 0 < ((k : ℝ) - 1) * S_den :=
    mul_pos hk_pos (sum_deg_mul_sq_pos hno hV hW_ne hy_pos)
  let N₁ : ℝ := 2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2
  let M : ℝ := N₁ / (((k : ℝ) - 1) * S_den)
  have hM_le : M ≤ normLapEig₁ H (Fintype.card V - 1) := by
    change N₁ ≤ normLapEig₁ H (Fintype.card V - 1) * ((k : ℝ) - 1) * S_den at hnum_le
    rw [div_le_iff₀ hKS_pos]; linarith [hnum_le, show normLapEig₁ H (Fintype.card V - 1) *
      ((k : ℝ) - 1) * S_den = normLapEig₁ H (Fintype.card V - 1) * (((k : ℝ) - 1) * S_den)
      by ring]
  have hplus_eq :
      2⁻¹ * ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u + y v) ^ 2 =
        (2 - M) * ((k : ℝ) - 1) * S_den := by
    have hsum := sum_banerjeeBMatrix_mul_sq_add_sub hu (by omega) y
    rw [show 2⁻¹ * ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u - y v) ^ 2 = N₁ from by
        dsimp only [N₁]; congr 1
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
          banerjeeBMatrix_mul_sub_sq H y u v,
      show ∑ u : V, (H.degree u : ℝ) * y u ^ 2 = S_den from by
        symm; exact Finset.sum_subset (Finset.subset_univ W) fun u _ huW ↦ by simp [hy_zero u huW]]
      at hsum
    have hN₁ : N₁ = M * (((k : ℝ) - 1) * S_den) := (div_mul_cancel₀ _ hKS_pos.ne').symm
    linarith
  have h2M_pos : 0 < 2 - M := by
    have hpos := truncation_plus_pos hu hk hno hV hW_ne hy_pos hy_nonneg
    rw [hplus_eq, mul_assoc] at hpos; exact pos_of_mul_pos_left hpos hKS_pos.le
  exact ⟨W, y, M, hW_ne, hW_univ, hW_vol, hy_pos, hy_zero, hnum_le, rfl, hM_le, h2M_pos, hplus_eq⟩

omit [DecidableEq V] in
private lemma coDegree_cauchy_schwarz (H : Hypergraph V) (y : V → ℝ) :
    (∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * |y u ^ 2 - y v ^ 2|) ^ 2 ≤
      (∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) *
        (∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u + y v) ^ 2) := by
  let f : V × V → ℝ := fun p ↦ Real.sqrt (banerjeeBMatrix H p.1 p.2) * |y p.1 - y p.2|
  let g : V × V → ℝ := fun p ↦ Real.sqrt (banerjeeBMatrix H p.1 p.2) * |y p.1 + y p.2|
  have hsq_le := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V)) f g
  rw [show ∑ p : V × V, f p * g p =
      ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * |y u ^ 2 - y v ^ 2| from by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl
        fun v _ ↦ ?_
      rw [show f (u, v) * g (u, v) = banerjeeBMatrix H u v * |y u ^ 2 - y v ^ 2| from by
        calc f (u, v) * g (u, v)
            = (Real.sqrt (banerjeeBMatrix H u v) * Real.sqrt (banerjeeBMatrix H u v)) *
                (|y u - y v| * |y u + y v|) := by dsimp only [f, g]; ring
          _ = banerjeeBMatrix H u v * |y u ^ 2 - y v ^ 2| := by
              rw [Real.mul_self_sqrt (banerjeeBMatrix_nonneg H u v), ← abs_mul,
                show (y u - y v) * (y u + y v) = y u ^ 2 - y v ^ 2 by ring]]
      by_cases huv : u = v
      · subst huv; simp
      · simp [banerjeeBMatrix_apply_of_ne H huv],
    show ∑ p : V × V, f p ^ 2 = ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2 from by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl
        fun v _ ↦ ?_
      dsimp only [f]; rw [mul_pow, Real.sq_sqrt (banerjeeBMatrix_nonneg H u v), sq_abs,
        banerjeeBMatrix_mul_sub_sq],
    show ∑ p : V × V, g p ^ 2 = ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u + y v) ^ 2 from by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl
        fun v _ ↦ ?_
      dsimp only [g]; rw [mul_pow, Real.sq_sqrt (banerjeeBMatrix_nonneg H u v), sq_abs]] at hsq_le
  exact hsq_le

/-- Lower Cheeger bound: in a `k`-uniform hypergraph (`2 ≤ k`) on a finite nonempty vertex type
with `V(H) = Set.univ` and no isolated vertices,
`1 - Real.sqrt (1 - cheegerConst H ^ 2 / ((k : ℝ) - 1) ^ 2) ≤ normLapEig₁ H (Fintype.card V - 1)`.
-/
theorem IsUniform.one_sub_sqrt_le_normLapEig₁_sub_one [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    1 - Real.sqrt (1 - cheegerConst H ^ 2 / ((k : ℝ) - 1) ^ 2) ≤
      normLapEig₁ H (Fintype.card V - 1) := by
  obtain ⟨W, y, M, hW_ne, hW_univ, hW_vol, hy_pos, hy_zero, -, hM_eq, hM_le, -, hplus_eq⟩ :=
    IsUniform.cheeger_rayleigh_truncation hu hk hno hV
  have hcoarea :=
    NoIsolated.cheegerConst_mul_sum_sq_le_coDegree_abs_sq_diff hno hV hW_univ hW_vol (fun u ↦ by
      by_cases huW : u ∈ W
      · exact (hy_pos u huW).le
      · rw [hy_zero u huW]) hy_zero
  let S_den : ℝ := ∑ u ∈ W, (H.degree u : ℝ) * y u ^ 2
  have hS_pos : 0 < S_den := sum_deg_mul_sq_pos hno hV hW_ne hy_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hKS_pos : 0 < ((k : ℝ) - 1) * S_den := mul_pos hk_pos hS_pos
  have hN₁ : 2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2 =
      M * (((k : ℝ) - 1) * S_den) := by rw [hM_eq]; exact (div_mul_cancel₀ _ hKS_pos.ne').symm
  have hquad_le :
      (cheegerConst H * S_den) ^ 2 ≤ M * (2 - M) * ((k : ℝ) - 1) ^ 2 * S_den ^ 2 := by
    calc (cheegerConst H * S_den) ^ 2
        ≤ (2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * |y u ^ 2 - y v ^ 2|) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (cheegerConst_nonneg H) hS_pos.le) hcoarea 2
      _ = (2⁻¹) ^ 2 * (∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * |y u ^ 2 - y v ^ 2|) ^ 2 := by
          ring
      _ ≤ (2⁻¹) ^ 2 * ((∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) *
            (∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u + y v) ^ 2)) :=
          mul_le_mul_of_nonneg_left (coDegree_cauchy_schwarz H y) (by positivity)
      _ = (2⁻¹ * ∑ u : V, ∑ v : V, (coDegree H u v : ℝ) * (y u - y v) ^ 2) *
            (2⁻¹ * ∑ u : V, ∑ v : V, banerjeeBMatrix H u v * (y u + y v) ^ 2) := by ring
      _ = M * (2 - M) * ((k : ℝ) - 1) ^ 2 * S_den ^ 2 := by rw [hN₁, hplus_eq]; ring
  have hcheeg_sq : cheegerConst H ^ 2 ≤ M * (2 - M) * ((k : ℝ) - 1) ^ 2 :=
    le_of_mul_le_mul_right (by linarith [hquad_le] :
      cheegerConst H ^ 2 * S_den ^ 2 ≤ (M * (2 - M) * ((k : ℝ) - 1) ^ 2) * S_den ^ 2)
      (sq_pos_of_pos hS_pos)
  have hdiv_le : cheegerConst H ^ 2 / ((k : ℝ) - 1) ^ 2 ≤ M * (2 - M) := by
    rwa [div_le_iff₀ (sq_pos_of_pos hk_pos)]
  linarith [hM_le, Real.le_sqrt_of_sq_le (show (1 - M) ^ 2 ≤ 1 - cheegerConst H ^ 2 /
    ((k : ℝ) - 1) ^ 2 by linarith [show (1 - M) ^ 2 = 1 - M * (2 - M) by ring])]

/-- Algebraic comparison `h ^ 2 / (2 * (k - 1) ^ 2) ≤ 1 - √(1 - h ^ 2 / (k - 1) ^ 2)` for
`2 ≤ k` and `0 ≤ h ≤ k - 1`. -/
theorem IsUniform.cheegerConst_sq_div_le_one_sub_sqrt {k : ℕ} (hk : 2 ≤ k) {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ (k : ℝ) - 1) :
    h ^ 2 / (2 * ((k : ℝ) - 1) ^ 2) ≤ 1 - Real.sqrt (1 - h ^ 2 / ((k : ℝ) - 1) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  let t : ℝ := h ^ 2 / ((k : ℝ) - 1) ^ 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hk_pos)]; exact pow_le_pow_left₀ hh0 hh1 2
  have hsqrt : Real.sqrt (1 - t) ≤ 1 - t / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [show h ^ 2 / (2 * ((k : ℝ) - 1) ^ 2) = t / 2 by dsimp only [t]; field_simp [hk_pos.ne']]
  change t / 2 ≤ 1 - Real.sqrt (1 - t); linarith

/-- Sharp quadratic Cheeger lower bound: in a `k`-uniform hypergraph (`2 ≤ k`) on a finite
nonempty vertex type with `V(H) = Set.univ` and no isolated vertices,
`cheegerConst H ^ 2 / (2 * ((k : ℝ) - 1) ^ 2) ≤ normLapEig₁ H (Fintype.card V - 1)`. -/
theorem IsUniform.cheegerConst_sq_div_le_normLapEig₁_sub_one [Nonempty V] {H : Hypergraph V}
    {k : ℕ} (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    cheegerConst H ^ 2 / (2 * ((k : ℝ) - 1) ^ 2) ≤ normLapEig₁ H (Fintype.card V - 1) := by
  have hcard : 2 ≤ Fintype.card V :=
    NoIsolated.two_le_card hno (IsUniform.hasCardGeTwoEdges hu hk) hV
  have hle : cheegerConst H ≤ (k : ℝ) - 1 := IsUniform.cheegerConst_le_sub_one hu hk hcard hno hV
  exact (IsUniform.cheegerConst_sq_div_le_one_sub_sqrt hk (cheegerConst_nonneg H) hle).trans
    (IsUniform.one_sub_sqrt_le_normLapEig₁_sub_one hu hk hno hV)

/-- Combined Cheeger inequality: in a `k`-uniform hypergraph (`2 ≤ k`) on a finite nonempty vertex
type with `V(H) = Set.univ` and no isolated vertices,
`max (h^2(H)/(2(k-1)^2)) (1 - √(1 - h^2(H)/(k-1)^2)) ≤ λ_{n-1}(H) ≤ (2/(k-1)) h(H)`. -/
theorem IsUniform.cheeger_inequality [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ) :
    max (cheegerConst H ^ 2 / (2 * ((k : ℝ) - 1) ^ 2))
        (1 - Real.sqrt (1 - cheegerConst H ^ 2 / ((k : ℝ) - 1) ^ 2)) ≤
      normLapEig₁ H (Fintype.card V - 1) ∧
      normLapEig₁ H (Fintype.card V - 1) ≤ (2 / ((k : ℝ) - 1)) * cheegerConst H :=
  ⟨max_le (IsUniform.cheegerConst_sq_div_le_normLapEig₁_sub_one hu hk hno hV)
      (IsUniform.one_sub_sqrt_le_normLapEig₁_sub_one hu hk hno hV),
    IsUniform.normLapEig₁_sub_one_le_two_div_cheegerConst hu hk hno hV⟩

/-- Combined Cheeger inequality for connected `k`-uniform hypergraphs (`2 ≤ k`) on at least two
vertices with `V(H) = Set.univ`: derives `NoIsolated H` from connectivity and `2 ≤ Fintype.card V`
and applies `IsUniform.cheeger_inequality`. -/
theorem IsUniform.cheeger_inequality_of_isConnected [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hc : H.IsConnected) (hcard : 2 ≤ Fintype.card V)
    (hV : V(H) = Set.univ) :
    max (cheegerConst H ^ 2 / (2 * ((k : ℝ) - 1) ^ 2))
        (1 - Real.sqrt (1 - cheegerConst H ^ 2 / ((k : ℝ) - 1) ^ 2)) ≤
      normLapEig₁ H (Fintype.card V - 1) ∧
      normLapEig₁ H (Fintype.card V - 1) ≤ (2 / ((k : ℝ) - 1)) * cheegerConst H := by
  have hno : NoIsolated H := by
    rw [noIsolated_iff_forall_degree_pos hV]
    intro u
    obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) u
    have hreach : H.VertReachable u v :=
      ((isConnected_def H).mp hc).2 (hV ▸ Set.mem_univ u) (hV ▸ Set.mem_univ v)
    have hrel : Relation.ReflTransGen H.Adj u v := ((vertReachable_def H u v).mp hreach).2.2
    rcases Relation.ReflTransGen.cases_head hrel with rfl | ⟨w, hadj, -⟩
    · exact absurd rfl hvu
    · obtain ⟨e, he, hue, -⟩ := hadj
      exact H.degree_pos_of_mem_edge (Set.toFinite V(H)) he hue
  exact IsUniform.cheeger_inequality hu hk hno hV

/-- Chain-form Cheeger inequality (Theorem 5.1 of `arXiv:2303.13145v3`): in a connected
`k`-uniform hypergraph (`2 ≤ k`) on at least two vertices with `V(H) = Set.univ`,
`h^2(H) / (2 * (k - 1)^2) ≤ 1 - √(1 - h^2(H) / (k - 1)^2) ≤ λ_{n-1}(H) ≤ (2 / (k - 1)) * h(H)`.
-/
theorem IsUniform.cheeger_inequality_chain_of_isConnected [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hc : H.IsConnected) (hcard : 2 ≤ Fintype.card V)
    (hV : V(H) = Set.univ) :
    cheegerConst H ^ 2 / (2 * ((k : ℝ) - 1) ^ 2) ≤
        1 - Real.sqrt (1 - cheegerConst H ^ 2 / ((k : ℝ) - 1) ^ 2) ∧
      1 - Real.sqrt (1 - cheegerConst H ^ 2 / ((k : ℝ) - 1) ^ 2) ≤
        normLapEig₁ H (Fintype.card V - 1) ∧
      normLapEig₁ H (Fintype.card V - 1) ≤ (2 / ((k : ℝ) - 1)) * cheegerConst H := by
  have hno : NoIsolated H := by
    rw [noIsolated_iff_forall_degree_pos hV]
    intro u
    obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) u
    have hreach : H.VertReachable u v :=
      ((isConnected_def H).mp hc).2 (hV ▸ Set.mem_univ u) (hV ▸ Set.mem_univ v)
    have hrel : Relation.ReflTransGen H.Adj u v := ((vertReachable_def H u v).mp hreach).2.2
    rcases Relation.ReflTransGen.cases_head hrel with rfl | ⟨w, hadj, -⟩
    · exact absurd rfl hvu
    · obtain ⟨e, he, hue, -⟩ := hadj
      exact H.degree_pos_of_mem_edge (Set.toFinite V(H)) he hue
  exact ⟨IsUniform.cheegerConst_sq_div_le_one_sub_sqrt hk (cheegerConst_nonneg H)
      (IsUniform.cheegerConst_le_sub_one hu hk hcard hno hV),
    IsUniform.one_sub_sqrt_le_normLapEig₁_sub_one hu hk hno hV,
    IsUniform.normLapEig₁_sub_one_le_two_div_cheegerConst hu hk hno hV⟩

/-- Exact comparison equivalence: for `2 ≤ k` and `0 < h ≤ k - 1`,
`h ^ 2 / (2 * (k - 1)) ≤ 1 - √(1 - h ^ 2 / (k - 1) ^ 2)` holds if and only if
`k = 2` or `(k = 3 ∧ h = 2)`. -/
theorem cheeger_comparison_iff {k : ℕ} (hk : 2 ≤ k) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h ≤ (k : ℝ) - 1) :
    h ^ 2 / (2 * ((k : ℝ) - 1)) ≤ 1 - Real.sqrt (1 - h ^ 2 / ((k : ℝ) - 1) ^ 2) ↔
      k = 2 ∨ (k = 3 ∧ h = 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hiff_sqrt :
      (h ^ 2 / (2 * ((k : ℝ) - 1)) ≤ 1 - Real.sqrt (1 - h ^ 2 / ((k : ℝ) - 1) ^ 2)) ↔
        Real.sqrt (1 - h ^ 2 / ((k : ℝ) - 1) ^ 2) ≤ 1 - h ^ 2 / (2 * ((k : ℝ) - 1)) := by
    constructor <;> intro hle <;> linarith
  rw [hiff_sqrt, Real.sqrt_le_iff]
  constructor
  · rintro ⟨hnonneg, hsq⟩
    have hmul1 : h ^ 2 ≤ 2 * ((k : ℝ) - 1) := by
      have hdiv : h ^ 2 / (2 * ((k : ℝ) - 1)) ≤ 1 := by linarith
      rwa [div_le_one (by linarith)] at hdiv
    have hquad : 4 * ((k : ℝ) - 2) * h ^ 2 ≤ h ^ 4 := by
      have hclear := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 4 * ((k : ℝ) - 1) ^ 2)
      rw [show (1 - h ^ 2 / ((k : ℝ) - 1) ^ 2) * (4 * ((k : ℝ) - 1) ^ 2) =
          4 * ((k : ℝ) - 1) ^ 2 - 4 * h ^ 2 from by field_simp [hk_pos.ne'],
        show (1 - h ^ 2 / (2 * ((k : ℝ) - 1))) ^ 2 * (4 * ((k : ℝ) - 1) ^ 2) =
          4 * ((k : ℝ) - 1) ^ 2 - 4 * ((k : ℝ) - 1) * h ^ 2 + h ^ 4 from by
          field_simp [hk_pos.ne']; ring] at hclear
      linarith
    have hmul2 : 4 * ((k : ℝ) - 2) ≤ h ^ 2 := by
      have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh0; nlinarith
    rcases Nat.lt_trichotomy k 3 with hklt3 | rfl | hkgt3
    · left; omega
    · right; refine ⟨rfl, ?_⟩
      have h3 : h ^ 2 = 4 := by norm_num at hmul1 hmul2; linarith
      nlinarith
    · exfalso; exact absurd hmul1 (by
        have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hkgt3
        linarith)
  · rintro (rfl | ⟨rfl, rfl⟩)
    · have hh_le : h ≤ 1 := by linarith [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
      norm_num; exact ⟨by nlinarith, by nlinarith⟩
    · norm_num

omit [DecidableEq V] in
/-- Exact comparison equivalence instantiated at `h = cheegerConst H`: in a `k`-uniform
hypergraph (`2 ≤ k`) on a finite nonempty vertex type with `V(H) = Set.univ`, no isolated vertices,
and `0 < cheegerConst H`, `h^2(H) / (2 * (k - 1)) ≤ 1 - √(1 - h^2(H) / (k - 1)^2)` holds if and
only if `k = 2` or `(k = 3 ∧ cheegerConst H = 2)`. -/
theorem IsUniform.cheeger_comparison_iff_of_cheegerConst [Nonempty V] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (hk : 2 ≤ k) (hno : NoIsolated H) (hV : V(H) = Set.univ)
    (hpos : 0 < cheegerConst H) :
    cheegerConst H ^ 2 / (2 * ((k : ℝ) - 1)) ≤
        1 - Real.sqrt (1 - cheegerConst H ^ 2 / ((k : ℝ) - 1) ^ 2) ↔
      k = 2 ∨ (k = 3 ∧ cheegerConst H = 2) := by
  have hcard : 2 ≤ Fintype.card V :=
    NoIsolated.two_le_card hno (IsUniform.hasCardGeTwoEdges hu hk) hV
  exact cheeger_comparison_iff hk hpos (IsUniform.cheegerConst_le_sub_one hu hk hcard hno hV)

end LowerCheeger

/-! ### 4. Complete `(k + 1)`-Vertex `k`-Uniform Family and Counterexamples -/

section Counterexamples

/-- The `(k + 1)`-vertex `k`-uniform complete hypergraph `K_{k+1}^k` on `Fin (k + 1)`, whose
hyperedges are all `k`-element subsets `Finset.univ.erase i` for `i : Fin (k + 1)`. -/
def completeMinusOneFin (k : ℕ) : Hypergraph (Fin (k + 1)) where
  vertexSet := Set.univ
  edgeSet := {(Finset.univ.erase i : Set (Fin (k + 1))) | i : Fin (k + 1)}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `completeMinusOneFin`. -/
lemma completeMinusOneFin_def (k : ℕ) :
    completeMinusOneFin k =
      { vertexSet := Set.univ
        edgeSet := {(Finset.univ.erase i : Set (Fin (k + 1))) | i : Fin (k + 1)}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp]
theorem completeMinusOneFin_vertexSet (k : ℕ) :
    V(completeMinusOneFin k) = Set.univ := rfl

@[simp, grind =]
theorem mem_completeMinusOneFin_edgeSet_iff (k : ℕ) (e : Set (Fin (k + 1))) :
    e ∈ E(completeMinusOneFin k) ↔
      ∃ i : Fin (k + 1), (Finset.univ.erase i : Set (Fin (k + 1))) = e := Iff.rfl

private lemma erase_univ_inj {n : ℕ} :
    Function.Injective (fun i : Fin n ↦ Finset.univ.erase i) := by
  intro i j hij; dsimp only at hij; by_contra hne
  have hi : i ∈ Finset.univ.erase i := by
    rw [hij]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
  exact Finset.notMem_erase i _ hi

/-- `completeMinusOneFin k` is `k`-uniform for every `k : ℕ`. -/
theorem completeMinusOneFin_isUniform (k : ℕ) : (completeMinusOneFin k).IsUniform k := by
  rw [isUniform_def]; rintro e he
  obtain ⟨i, rfl⟩ := (mem_completeMinusOneFin_edgeSet_iff k e).mp he
  exact ⟨(Finset.univ.erase i).finite_toSet, by
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]⟩

private lemma completeMinusOneFin_edgeFinset (k : ℕ) :
    (completeMinusOneFin k).edgeFinset =
      Finset.univ.image (fun i : Fin (k + 1) ↦ Finset.univ.erase i) := by
  ext e
  simp only [mem_edgeFinset, mem_completeMinusOneFin_edgeSet_iff, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, Finset.coe_injective hi⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩

/-- Every vertex of `completeMinusOneFin k` has degree `k`. -/
theorem completeMinusOneFin_degree (k : ℕ) (u : Fin (k + 1)) :
    (completeMinusOneFin k).degree u = k := by
  rw [← card_incEdgeFinset]
  have hinc : (completeMinusOneFin k).incEdgeFinset u =
      (Finset.univ.erase u).image (fun i : Fin (k + 1) ↦ Finset.univ.erase i) := by
    ext e
    simp only [mem_incEdgeFinset, ← mem_edgeFinset, completeMinusOneFin_edgeFinset,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨⟨i, rfl⟩, hu⟩; exact ⟨i, fun h ↦ Finset.notMem_erase u _ (h ▸ hu), rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ u⟩⟩
  rw [hinc, Finset.card_image_of_injective _ erase_univ_inj,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- For `1 ≤ k`, `completeMinusOneFin k` has no isolated vertices. -/
theorem completeMinusOneFin_noIsolated {k : ℕ} (hk : 1 ≤ k) :
    NoIsolated (completeMinusOneFin k) := by
  rw [noIsolated_iff_forall_degree_pos (completeMinusOneFin_vertexSet k)]
  intro u; rw [completeMinusOneFin_degree]; exact hk

/-- Any two distinct vertices `u ≠ v` in `completeMinusOneFin k` have co-degree `k - 1`. -/
theorem completeMinusOneFin_coDegree (k : ℕ) {u v : Fin (k + 1)} (huv : u ≠ v) :
    coDegree (completeMinusOneFin k) u v = k - 1 := by
  rw [← card_coEdgeFinset]
  have hco : coEdgeFinset (completeMinusOneFin k) u v =
      ((Finset.univ.erase u).erase v).image (fun i : Fin (k + 1) ↦ Finset.univ.erase i) := by
    ext e
    simp only [mem_coEdgeFinset, ← mem_edgeFinset, completeMinusOneFin_edgeFinset, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨⟨i, rfl⟩, hu, hv⟩
      exact ⟨i, ⟨fun h ↦ Finset.notMem_erase v _ (h ▸ hv),
        fun h ↦ Finset.notMem_erase u _ (h ▸ hu)⟩, rfl⟩
    · rintro ⟨i, ⟨hv, hu⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, Finset.mem_erase.mpr ⟨Ne.symm hu, Finset.mem_univ u⟩,
        Finset.mem_erase.mpr ⟨Ne.symm hv, Finset.mem_univ v⟩⟩
  rw [hco, Finset.card_image_of_injective _ erase_univ_inj,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- For `2 ≤ k`, `completeMinusOneFin k` is connected. -/
theorem completeMinusOneFin_isConnected {k : ℕ} (hk : 2 ≤ k) :
    (completeMinusOneFin k).IsConnected := by
  rw [isConnected_def, completeMinusOneFin_vertexSet]
  refine ⟨Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact VertReachable.refl (Set.mem_univ u)
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega : 0 < #((Finset.univ.erase u).erase v))
    exact VertReachable.of_mem_edgeSet ((mem_completeMinusOneFin_edgeSet_iff k _).mpr ⟨i, rfl⟩)
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, Finset.mem_univ u⟩))
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨Ne.symm (Finset.mem_erase.mp hi).1, Finset.mem_univ v⟩))

/-- For `2 ≤ k`, the second smallest normalized Laplacian eigenvalue of `completeMinusOneFin k`
equals `(k + 1) / k`. -/
theorem completeMinusOneFin_normLapEig₁ {k : ℕ} (hk : 2 ≤ k) :
    normLapEig₁ (completeMinusOneFin k) k = ((k : ℝ) + 1) / (k : ℝ) := by
  let H := completeMinusOneFin k
  have hu : H.IsUniform k := completeMinusOneFin_isUniform k
  have hno : NoIsolated H := completeMinusOneFin_noIsolated (by omega)
  obtain ⟨y, hy_ne, horth, hy_eq⟩ := (NoIsolated.isLeast_rayleighH_normLapEig₁_sub_one hno
    (IsUniform.hasCardGeTwoEdges hu hk) (completeMinusOneFin_vertexSet k)).1
  rw [show Fintype.card (Fin (k + 1)) - 1 = k by simp] at hy_eq
  rw [← hy_eq, IsUniform.rayleighH_eq_coDegree hu y]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hsum_y : ∑ u : Fin (k + 1), y u = 0 := by
    have h1 : ∑ u : Fin (k + 1), (k : ℝ) * y u = 0 := by
      simpa only [H, completeMinusOneFin_degree] using horth
    rw [← Finset.mul_sum] at h1; exact (mul_eq_zero.mp h1).resolve_left hk_pos.ne'
  have hy_sq_pos : 0 < ∑ u : Fin (k + 1), y u ^ 2 := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨u₀, Finset.mem_univ u₀, sq_pos_of_ne_zero hu₀⟩
  have hden : ∑ u : Fin (k + 1), (H.degree u : ℝ) * y u ^ 2 =
      (k : ℝ) * ∑ u : Fin (k + 1), y u ^ 2 := by
    simp_rw [H, completeMinusOneFin_degree, ← Finset.mul_sum]
  have hnum : 2⁻¹ * ∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
      (coDegree H u v : ℝ) * (y u - y v) ^ 2 =
      ((k : ℝ) - 1) * ((k : ℝ) + 1) * ∑ u : Fin (k + 1), y u ^ 2 := by
    simp_rw [show ∀ u v : Fin (k + 1), (coDegree H u v : ℝ) * (y u - y v) ^ 2 =
        ((k : ℝ) - 1) * (y u - y v) ^ 2 from fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · rw [completeMinusOneFin_coDegree k huv, Nat.cast_sub (by omega), Nat.cast_one],
      ← Finset.mul_sum, show ∀ u v : Fin (k + 1), (y u - y v) ^ 2 =
        y u ^ 2 + y v ^ 2 - 2 * (y u * y v) from fun u v ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [show ∑ u : Fin (k + 1), ∑ _v : Fin (k + 1), y u ^ 2 =
        ((k : ℝ) + 1) * ∑ u : Fin (k + 1), y u ^ 2 from by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum],
      show ∑ _u : Fin (k + 1), ∑ v : Fin (k + 1), y v ^ 2 =
        ((k : ℝ) + 1) * ∑ v : Fin (k + 1), y v ^ 2 from by simp [Finset.sum_const, nsmul_eq_mul],
      show ∑ u : Fin (k + 1), ∑ v : Fin (k + 1), 2 * (y u * y v) = 0 from by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_y, mul_zero]]
    ring
  rw [hnum, hden]; field_simp [hk1_pos.ne', hk_pos.ne', hy_sq_pos.ne']

private lemma completeMinusOneFin_volume (k : ℕ) (S : Finset (Fin (k + 1))) :
    volume (completeMinusOneFin k) S = #S * k := by
  rw [volume_def, Finset.sum_congr rfl fun u _ ↦ completeMinusOneFin_degree k u,
    Finset.sum_const, smul_eq_mul]

private lemma completeMinusOneFin_boundaryCard (k : ℕ) (S : Finset (Fin (k + 1))) :
    boundaryCard (completeMinusOneFin k) S = #S * (k + 1 - #S) * (k - 1) := by
  rw [boundaryCard_eq_sum_coDegree]
  rw [Finset.sum_congr rfl fun u hu ↦ by
    rw [Finset.sum_congr rfl fun v hv ↦ completeMinusOneFin_coDegree k
      (fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hu)), Finset.sum_const, smul_eq_mul,
      Finset.card_compl, Fintype.card_fin],
    Finset.sum_const, smul_eq_mul, mul_assoc]

/-- For `2 ≤ k`, the Cheeger constant of `completeMinusOneFin k` equals
`(k - 1) * (k + 1 - ((k + 1) / 2)) / k`. -/
theorem completeMinusOneFin_cheegerConst {k : ℕ} (hk : 2 ≤ k) :
    cheegerConst (completeMinusOneFin k) =
      ((k : ℝ) - 1) * ((k : ℝ) + 1 - (((k + 1) / 2 : ℕ) : ℝ)) / (k : ℝ) := by
  let H := completeMinusOneFin k
  have hcard : 2 ≤ Fintype.card (Fin (k + 1)) := by rw [Fintype.card_fin]; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let m : ℕ := (k + 1) / 2
  have hm_le : 2 * m ≤ k + 1 := Nat.mul_div_le (k + 1) 2
  have hm_lt : m < k + 1 := by omega
  let S₀ : Finset (Fin (k + 1)) := Finset.univ.filter fun i : Fin (k + 1) ↦ i.1 < m
  have hS₀_card : #S₀ = m := by
    rw [show #S₀ = #(Finset.univ : Finset (Fin m)) from Finset.card_bij
      (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, j.2.trans hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        Fin.ext rfl⟩), Finset.card_univ, Fintype.card_fin]
  have hS₀_mem : S₀ ∈ cheegerFinsets H := by
    rw [mem_cheegerFinsets_iff]
    refine ⟨Finset.card_pos.mp (by rw [hS₀_card]; omega), fun heq ↦ ?_, ?_⟩
    · have hc := congrArg Finset.card heq; rw [hS₀_card, Finset.card_univ, Fintype.card_fin] at hc
      omega
    · rw [completeMinusOneFin_volume, completeMinusOneFin_volume, Finset.card_compl,
        Fintype.card_fin, hS₀_card]
      exact Nat.mul_le_mul_right k (by omega)
  have hratio : ∀ {S : Finset (Fin (k + 1))}, S ∈ cheegerFinsets H →
      (boundaryCard H S : ℝ) / (volume H S : ℝ) =
        ((k : ℝ) - 1) * ((k : ℝ) + 1 - (#S : ℝ)) / (k : ℝ) := fun {S} hS ↦ by
    have hs_pos : (0 : ℝ) < (#S : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (mem_cheegerFinsets_iff.mp hS).1)
    have hs_le : #S ≤ k + 1 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    rw [completeMinusOneFin_boundaryCard, completeMinusOneFin_volume]
    push_cast; rw [Nat.cast_sub hs_le, Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast; field_simp [hs_pos.ne', hk_pos.ne']
  have hS₀_val : (boundaryCard H S₀ : ℝ) / (volume H S₀ : ℝ) =
      ((k : ℝ) - 1) * ((k : ℝ) + 1 - (m : ℝ)) / (k : ℝ) := by rw [hratio hS₀_mem, hS₀_card]
  refine le_antisymm (hS₀_val ▸ cheegerConst_le_div hS₀_mem) ?_
  obtain ⟨S, hSmem, hSeq⟩ := exists_cheegerConst_eq (H := H) hcard
  rw [hSeq, hratio hSmem]
  have hvol := (mem_cheegerFinsets_iff.mp hSmem).2.2
  rw [completeMinusOneFin_volume, completeMinusOneFin_volume, Finset.card_compl,
    Fintype.card_fin] at hvol
  have hle_m : (#S : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by have := Nat.le_of_mul_le_mul_right hvol (by omega : 0 < k); omega : #S ≤ m)
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hk1_nn) hk_pos.le

/-- Counterexample (`K_9^8`) showing that the un-squared denominator `2 * (k - 1)` in the lower
Cheeger bound fails for `k = 8`. -/
theorem cheeger_lower_bound_paper_counterexample_k8 :
    (completeMinusOneFin 8).IsConnected ∧ (completeMinusOneFin 8).IsUniform 8 ∧
      NoIsolated (completeMinusOneFin 8) ∧ V(completeMinusOneFin 8) = Set.univ ∧
      cheegerConst (completeMinusOneFin 8) = 35 / 8 ∧
      normLapEig₁ (completeMinusOneFin 8) 8 = 9 / 8 ∧
      normLapEig₁ (completeMinusOneFin 8) 8 <
        cheegerConst (completeMinusOneFin 8) ^ 2 / (2 * ((8 : ℝ) - 1)) := by
  have hch : cheegerConst (completeMinusOneFin 8) = 35 / 8 := by
    rw [completeMinusOneFin_cheegerConst (by omega)]; norm_num
  have hlam : normLapEig₁ (completeMinusOneFin 8) 8 = 9 / 8 := by
    rw [completeMinusOneFin_normLapEig₁ (by omega)]; norm_num
  refine ⟨completeMinusOneFin_isConnected (by omega), completeMinusOneFin_isUniform 8,
    completeMinusOneFin_noIsolated (by omega), completeMinusOneFin_vertexSet 8, hch, hlam, ?_⟩
  rw [hch, hlam]; norm_num

/-- Counterexample (`K_{13}^{12}`) showing that `4 * (k - 2) ≤ h^2` does not imply
`h^2 / (2 * (k - 1)) ≤ 1 - √(1 - h^2 / (k - 1)^2)` for `k = 12`. -/
theorem cheeger_comparison_remark_counterexample_k12 :
    (completeMinusOneFin 12).IsConnected ∧ (completeMinusOneFin 12).IsUniform 12 ∧
      NoIsolated (completeMinusOneFin 12) ∧ V(completeMinusOneFin 12) = Set.univ ∧
      cheegerConst (completeMinusOneFin 12) = 77 / 12 ∧
      0 < 1 - cheegerConst (completeMinusOneFin 12) ^ 2 / ((12 : ℝ) - 1) ^ 2 ∧
      4 * ((12 : ℝ) - 2) ≤ cheegerConst (completeMinusOneFin 12) ^ 2 ∧
      ¬ (cheegerConst (completeMinusOneFin 12) ^ 2 / (2 * ((12 : ℝ) - 1)) ≤
          1 - Real.sqrt (1 - cheegerConst (completeMinusOneFin 12) ^ 2 / ((12 : ℝ) - 1) ^ 2)) := by
  have hch : cheegerConst (completeMinusOneFin 12) = 77 / 12 := by
    rw [completeMinusOneFin_cheegerConst (by omega)]; norm_num
  refine ⟨completeMinusOneFin_isConnected (by omega), completeMinusOneFin_isUniform 12,
    completeMinusOneFin_noIsolated (by omega), completeMinusOneFin_vertexSet 12, hch, ?_, ?_, ?_⟩
  · rw [hch]; norm_num
  · rw [hch]; norm_num
  · rw [hch]; intro hle
    linarith [Real.sqrt_nonneg (1 - (77 / 12 : ℝ) ^ 2 / ((12 : ℝ) - 1) ^ 2)]

end Counterexamples

end Hypergraph

end Papers.arxiv_2303_13145
