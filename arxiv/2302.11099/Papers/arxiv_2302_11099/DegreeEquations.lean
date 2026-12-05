module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Akbar Ali, Abdulaziz M.
   Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza, "Harmonic-Arithmetic Index of (Molecular) Trees",
   arXiv:2302.11099, https://arxiv.org/abs/2302.11099. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11099.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree Equations and $\Gamma_{HA}$ Lower Bound for Molecular Trees

Formalization under standard Lean axioms of the vertex-degree and edge-degree handshaking
identities (`(MT-Eq-1)`--`(MT-Eq-7)`) and Lemma 2.2 from `arXiv:2302.11099`
("Harmonic-Arithmetic Index of (Molecular) Trees" by A. M. Albalahi, A. Ali, A. M. Alanazi,
A. A. Bhatti, and A. E. Hamza).

## Main declarations

- **General edge-degree handshaking (`(MT-Eq-4)`)**:
  `sum_edgeDegreeCount_erase_add_two_mul_self`, and its molecular tree specializations
  `molecularTree_edgeDegreeCount_one_eq`, `molecularTree_edgeDegreeCount_two_eq`,
  `molecularTree_edgeDegreeCount_three_eq`, `molecularTree_edgeDegreeCount_four_eq`.
- **Molecular tree degree identities (`(MT-Eq-2)`, `(MT-Eq-3)`)**:
  `molecularTree_sum_degreeCount`, `molecularTree_sum_mul_degreeCount`,
  `molecularTree_degreeCount_two_three_four_eq`, `molecularTree_three_mul_degreeCount_one_eq`.
- **Connected pendent-edge vanishing for `n ≥ 3`**: `Connected.edgeDegreeCount_one_one_eq_zero`.
- **Harmonic-arithmetic index decompositions (`(MT-Eq-1)`, `(MT-Eq-5)`, `(MT-Eq-7)`)**:
  `molecularTree_harmonicArithmeticIndex_eq_sum_edgeDegreeCount`,
  `molecularTree_harmonicArithmeticIndex_eq_general`,
  `molecularTree_harmonicArithmeticIndex_eq_add_gammaHA`.
- **Lower bound on $\Gamma_{HA}$**:
  `gammaHA_eq_of_zero_off_terms`,
  `gammaHA_gt_eight_div_225_of_zero_off_terms_and_degreeCount_three_pos`,
  `gammaHA_gt_eight_div_225_of_off_pos_or_deg_three_two`,
  `gammaHA_gt_eight_div_225_of_not_small_deg_two_three`.

## Source correspondence

Corresponds to `CM-Template.tex` (`arXiv:2302.11099`), Section 2:
- Equations `(MT-Eq-1)`--`(MT-Eq-7)` (lines 344--387).
- Lemma 2.2 (, lines 390--414).

## Formalization Notes

None under the standing assumption `n ≥ 6` of Section 2, lines 339--520 (for completeness,
`molecularTree_harmonicArithmeticIndex_eq_general` also retains the `(18 / 25) m_{1,1}` term at
`n = 2`, and `gammaHA_gt_eight_div_225_of_not_small_deg_two_three` covers all complements of
`m_{1,2} = m_{2,2} = n_3 = 0 ∧ n_2 ≤ 2`).
-/

public section

namespace Papers.arxiv_2302_11099

open SimpleGraph
open scoped Finset

/-! ### 1. Edge-Degree-Count Handshaking Equations (`(MT-Eq-4)`) -/

section EdgeDegreeHandshaking

private lemma dart_edge_fiber_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
      {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
  ext ⟨⟨a, b⟩, hab⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · cases h; rfl
    · cases h; exact Sym2.eq_swap

/-- General edge-degree-count handshaking identity: for any finite simple graph `G` with
`G.maxDegree ≤ B` and `1 ≤ t ≤ B`,
`∑_{s ∈ [1, B] \ {t}} m_{s, t}(G) + 2 m_{t, t}(G) = t · n_t(G)`. -/
theorem sum_edgeDegreeCount_erase_add_two_mul_self {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : ℕ} (hB : G.maxDegree ≤ B)
    {t : ℕ} (ht1 : 1 ≤ t) (htB : t ≤ B) :
    (∑ s ∈ (Finset.Icc 1 B).erase t, G.edgeDegreeCount s t) + 2 * G.edgeDegreeCount t t =
      t * G.degreeCount t := by
  classical
  have h_vert :
      (∑ d : G.Dart, (if G.degree d.fst = t then (1 : ℕ) else 0)) = t * G.degreeCount t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ u : V,
        (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = u),
          (if G.degree d.fst = t then (1 : ℕ) else 0)) =
        if G.degree u = t then t else 0 := by
      intro u
      have hconst :
          (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = u),
            (if G.degree d.fst = t then (1 : ℕ) else 0)) =
          ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = u),
            (if G.degree u = t then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
      rw [hconst, Finset.sum_const, G.dart_fst_fiber_card_eq_degree u, smul_eq_mul]
      split_ifs with h
      · rw [h, mul_one]
      · rw [mul_zero]
    simp_rw [hfib]
    rw [← Finset.sum_filter (p := fun u : V ↦ G.degree u = t), Finset.sum_const, smul_eq_mul,
      ← G.degreeCount_def t, mul_comm]
  let w : ℕ → ℕ → ℕ := fun i j ↦ (if i = t then 1 else 0) + (if j = t then 1 else 0)
  have h_edge :
      (∑ d : G.Dart, (if G.degree d.fst = t then (1 : ℕ) else 0)) =
        ∑ e ∈ G.edgeFinset, w (G.edgeOrderedDegrees e).1 (G.edgeOrderedDegrees e).2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
      (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
      rw [dart_edge_fiber_pair huv, Finset.sum_pair hne]
      simp only [edgeOrderedDegrees_mk, w]
      rcases le_total (G.degree u) (G.degree v) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, add_comm]
  rw [h_edge, G.sum_edgeFinset_min_max_degree_eq_sum_Icc hB w] at h_vert
  simp only [smul_eq_mul] at h_vert
  have hsplit :
      (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, G.edgeDegreeCount i j * w i j) =
        (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
          G.edgeDegreeCount i j * (if i = t then 1 else 0)) +
        (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
          G.edgeDegreeCount i j * (if j = t then 1 else 0)) := by
    simp only [w, mul_add, Finset.sum_add_distrib]
  have hs1 :
      (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        G.edgeDegreeCount i j * (if i = t then 1 else 0)) =
      G.edgeDegreeCount t t + ∑ s ∈ Finset.Ioc t B, G.edgeDegreeCount s t := by
    rw [Finset.sum_eq_single t]
    · have hcongr :
          (∑ j ∈ Finset.Icc t B, G.edgeDegreeCount t j * (if t = t then 1 else 0)) =
          ∑ j ∈ Finset.Icc t B, G.edgeDegreeCount j t :=
        Finset.sum_congr rfl fun j _ ↦ by simp [G.edgeDegreeCount_comm]
      have hIcc : Finset.Icc t B = insert t (Finset.Ioc t B) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hcongr, hIcc, Finset.sum_insert (by simp)]
    · intro i _ hit
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hit]
    · intro htmem
      exact absurd (Finset.mem_Icc.mpr ⟨ht1, htB⟩) htmem
  have hs2 :
      (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        G.edgeDegreeCount i j * (if j = t then 1 else 0)) =
      G.edgeDegreeCount t t + ∑ s ∈ Finset.Ico 1 t, G.edgeDegreeCount s t := by
    have hinner : ∀ i ∈ Finset.Icc 1 B,
        (∑ j ∈ Finset.Icc i B, G.edgeDegreeCount i j * (if j = t then 1 else 0)) =
        if i ≤ t then G.edgeDegreeCount i t else 0 := by
      intro i _
      split_ifs with hit
      · rw [Finset.sum_eq_single t]
        · simp
        · intro j _ hjt; simp [hjt]
        · intro htmem; exact absurd (Finset.mem_Icc.mpr ⟨hit, htB⟩) htmem
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hij : i ≤ j := (Finset.mem_Icc.mp hj).1
        simp [show j ≠ t by omega]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 B).filter (fun i ↦ i ≤ t) = Finset.Icc 1 t := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hIcc : Finset.Icc 1 t = insert t (Finset.Ico 1 t) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hfilt, hIcc, Finset.sum_insert (by simp)]
  have hunion :
      Finset.Ico 1 t ∪ Finset.Ioc t B = (Finset.Icc 1 B).erase t := by
    ext s; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_erase,
      Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Ico 1 t) (Finset.Ioc t B) :=
    Finset.disjoint_left.mpr fun s h1 h2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega
  have hsum_erase :
      (∑ s ∈ (Finset.Icc 1 B).erase t, G.edgeDegreeCount s t) =
        (∑ s ∈ Finset.Ico 1 t, G.edgeDegreeCount s t) +
          ∑ s ∈ Finset.Ioc t B, G.edgeDegreeCount s t := by
    rw [← hunion, Finset.sum_union hdisj]
  rw [hsplit, hs1, hs2] at h_vert
  rw [hsum_erase]
  omega

/-- Edge-degree handshaking identity at degree `1` in a molecular tree. -/
theorem molecularTree_edgeDegreeCount_one_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) :
    2 * G.edgeDegreeCount 1 1 + G.edgeDegreeCount 1 2 + G.edgeDegreeCount 1 3 +
      G.edgeDegreeCount 1 4 = G.degreeCount 1 := by
  have h := sum_edgeDegreeCount_erase_add_two_mul_self G hM.maxDegree_le_four
    (t := 1) (by decide) (by decide)
  have hI : (Finset.Icc 1 4).erase 1 = {2, 3, 4} := by decide
  rw [hI] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, one_mul] at h
  rw [G.edgeDegreeCount_comm 2 1, G.edgeDegreeCount_comm 3 1, G.edgeDegreeCount_comm 4 1] at h
  omega

/-- Edge-degree handshaking identity at degree `2` in a molecular tree. -/
theorem molecularTree_edgeDegreeCount_two_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) :
    G.edgeDegreeCount 1 2 + 2 * G.edgeDegreeCount 2 2 + G.edgeDegreeCount 2 3 +
        G.edgeDegreeCount 2 4 = 2 * G.degreeCount 2 := by
  have h := sum_edgeDegreeCount_erase_add_two_mul_self G hM.maxDegree_le_four
    (t := 2) (by decide) (by decide)
  have hI : (Finset.Icc 1 4).erase 2 = {1, 3, 4} := by decide
  rw [hI] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  rw [G.edgeDegreeCount_comm 3 2, G.edgeDegreeCount_comm 4 2] at h
  omega

/-- Edge-degree handshaking identity at degree `3` in a molecular tree. -/
theorem molecularTree_edgeDegreeCount_three_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) :
    G.edgeDegreeCount 1 3 + G.edgeDegreeCount 2 3 + 2 * G.edgeDegreeCount 3 3 +
        G.edgeDegreeCount 3 4 = 3 * G.degreeCount 3 := by
  have h := sum_edgeDegreeCount_erase_add_two_mul_self G hM.maxDegree_le_four
    (t := 3) (by decide) (by decide)
  have hI : (Finset.Icc 1 4).erase 3 = {1, 2, 4} := by decide
  rw [hI] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  rw [G.edgeDegreeCount_comm 4 3] at h
  omega

/-- Edge-degree handshaking identity at degree `4` in a molecular tree. -/
theorem molecularTree_edgeDegreeCount_four_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) :
    G.edgeDegreeCount 1 4 + G.edgeDegreeCount 2 4 + G.edgeDegreeCount 3 4 +
        2 * G.edgeDegreeCount 4 4 = 4 * G.degreeCount 4 := by
  have h := sum_edgeDegreeCount_erase_add_two_mul_self G hM.maxDegree_le_four
    (t := 4) (by decide) (by decide)
  have hI : (Finset.Icc 1 4).erase 4 = {1, 2, 3} := by decide
  rw [hI] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  omega

end EdgeDegreeHandshaking

/-! ### 2. Vertex Degree-Count Equations and Pendent Edges -/

section VertexDegreeEquations

/-- Vertex count partition `n_1 + n_2 + n_3 + n_4 = n` for a nontrivial molecular tree. -/
theorem molecularTree_sum_degreeCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 2 ≤ Fintype.card V) :
    G.degreeCount 1 + G.degreeCount 2 + G.degreeCount 3 + G.degreeCount 4 = Fintype.card V := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h := G.sum_Icc_degreeCount_eq_card hM.isTree.connected hM.maxDegree_le_four
  have hI : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hI] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true] at h
  omega

/-- Vertex-degree handshaking identity `n_1 + 2 n_2 + 3 n_3 + 4 n_4 = 2(n - 1)` for a nontrivial
molecular tree. -/
theorem molecularTree_sum_mul_degreeCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 2 ≤ Fintype.card V) :
    G.degreeCount 1 + 2 * G.degreeCount 2 + 3 * G.degreeCount 3 + 4 * G.degreeCount 4 =
      2 * (Fintype.card V - 1) := by
  have h := G.sum_Icc_mul_degreeCount_eq_twice_card_edges hM.maxDegree_le_four
  have hI : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hI] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, one_mul] at h
  have hcardE : #G.edgeFinset + 1 = Fintype.card V := hM.isTree.card_edgeFinset
  omega

/-- Linear relation `n_2 + 2 n_3 + 3 n_4 = n - 2` obtained by eliminating `n_1` in a nontrivial
molecular tree. -/
theorem molecularTree_degreeCount_two_three_four_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 2 ≤ Fintype.card V) :
    G.degreeCount 2 + 2 * G.degreeCount 3 + 3 * G.degreeCount 4 = Fintype.card V - 2 := by
  have h1 := molecularTree_sum_degreeCount hM hcard
  have h2 := molecularTree_sum_mul_degreeCount hM hcard
  omega

/-- Linear relation `3 n_1 + 2 n_2 + n_3 = 2 n + 2` obtained by eliminating `n_4` in a nontrivial
molecular tree. -/
theorem molecularTree_three_mul_degreeCount_one_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 2 ≤ Fintype.card V) :
    3 * G.degreeCount 1 + 2 * G.degreeCount 2 + G.degreeCount 3 = 2 * Fintype.card V + 2 := by
  have h1 := molecularTree_sum_degreeCount hM hcard
  have h2 := molecularTree_sum_mul_degreeCount hM hcard
  omega

private lemma walk_stay_in_pair_of_degree_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hdu : G.degree u = 1) (hdv : G.degree v = 1) :
    ∀ {x w : V}, G.Walk x w → (x = u ∨ x = v) → (w = u ∨ w = v) := by
  obtain ⟨u', _, hu'⟩ := (G.degree_eq_one_iff_existsUnique_adj).mp hdu
  obtain ⟨v', _, hv'⟩ := (G.degree_eq_one_iff_existsUnique_adj).mp hdv
  have h_u : ∀ y, G.Adj u y → y = v := fun y hy ↦ (hu' y hy).trans (hu' v huv).symm
  have h_v : ∀ y, G.Adj v y → y = u := fun y hy ↦ (hv' y hy).trans (hv' u huv.symm).symm
  intro x w p
  induction p with
  | nil => exact id
  | @cons a b c hab _ ih =>
    intro ha
    rcases ha with rfl | rfl
    · exact ih (Or.inr (h_u b hab))
    · exact ih (Or.inl (h_v b hab))

/-- A connected finite simple graph on at least three vertices has no `(1, 1)`-edges, i.e.,
`m_{1,1}(G) = 0`. -/
theorem Connected.edgeDegreeCount_one_one_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) :
    G.edgeDegreeCount 1 1 = 0 := by
  classical
  rw [G.edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hmap
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    change s(G.degree u, G.degree v) = s(1, 1) at hmap
    rw [Sym2.eq_iff] at hmap
    have ⟨hdu, hdv⟩ : G.degree u = 1 ∧ G.degree v = 1 := by rcases hmap with h | h <;> exact h
    have hpair_lt : ({u, v} : Finset V).card < Fintype.card V :=
      (Finset.card_le_two).trans_lt (by omega)
    obtain ⟨w, hw_univ, hw_not⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (s := {u, v}) (t := Finset.univ) (by simpa)
    obtain ⟨p⟩ := hconn u w
    rcases walk_stay_in_pair_of_degree_one huv hdu hdv p (Or.inl rfl) with rfl | rfl
    · exact hw_not (Finset.mem_insert_self _ _)
    · exact hw_not (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

end VertexDegreeEquations

/-! ### 3. Harmonic-Arithmetic Index Decompositions -/

section HADecomposition

/-- Grouped expansion of `harmonicArithmeticIndex G` for a molecular tree over the ten degree
pairs `1 ≤ s ≤ t ≤ 4`. -/
theorem molecularTree_harmonicArithmeticIndex_eq_sum_edgeDegreeCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G) :
    harmonicArithmeticIndex G =
      (G.edgeDegreeCount 1 1 : ℝ) +
        (8 / 9 : ℝ) * (G.edgeDegreeCount 1 2 : ℝ) +
        (3 / 4 : ℝ) * (G.edgeDegreeCount 1 3 : ℝ) +
        (16 / 25 : ℝ) * (G.edgeDegreeCount 1 4 : ℝ) +
        (G.edgeDegreeCount 2 2 : ℝ) +
        (24 / 25 : ℝ) * (G.edgeDegreeCount 2 3 : ℝ) +
        (8 / 9 : ℝ) * (G.edgeDegreeCount 2 4 : ℝ) +
        (G.edgeDegreeCount 3 3 : ℝ) +
        (48 / 49 : ℝ) * (G.edgeDegreeCount 3 4 : ℝ) +
        (G.edgeDegreeCount 4 4 : ℝ) := by
  rw [harmonicArithmeticIndex_eq_sum_Icc_edgeDegreeCount G hM.maxDegree_le_four]
  have hI14 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hI24 : Finset.Icc 2 4 = {2, 3, 4} := by decide
  have hI34 : Finset.Icc 3 4 = {3, 4} := by decide
  have hI44 : Finset.Icc 4 4 = {4} := by decide
  rw [hI14]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, hI14, hI24, hI34, hI44]
  simp only [harmonicArithmeticWeight_def]
  norm_num
  ring

/-- General HA decomposition valid for all nontrivial molecular trees (`n ≥ 2`), preserving the
`(18 / 25) m_{1,1}` term for `n = 2`. -/
theorem molecularTree_harmonicArithmeticIndex_eq_general {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 2 ≤ Fintype.card V) :
    harmonicArithmeticIndex G =
      (19 * (Fintype.card V : ℝ) - 31) / 25 +
        (18 / 25 : ℝ) * (G.edgeDegreeCount 1 1 : ℝ) + gammaHA G := by
  have heq1 := molecularTree_harmonicArithmeticIndex_eq_sum_edgeDegreeCount hM
  have heq2 : (G.degreeCount 1 : ℝ) + (G.degreeCount 2 : ℝ) + (G.degreeCount 3 : ℝ) +
      (G.degreeCount 4 : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast molecularTree_sum_degreeCount hM hcard
  have heq3 : (G.degreeCount 1 : ℝ) + 2 * (G.degreeCount 2 : ℝ) + 3 * (G.degreeCount 3 : ℝ) +
      4 * (G.degreeCount 4 : ℝ) = 2 * ((Fintype.card V : ℝ) - 1) := by
    have hnat := molecularTree_sum_mul_degreeCount hM hcard
    have h1 : 1 ≤ Fintype.card V := by omega
    have hreal : ((G.degreeCount 1 + 2 * G.degreeCount 2 + 3 * G.degreeCount 3 +
        4 * G.degreeCount 4 : ℕ) : ℝ) = ((2 * (Fintype.card V - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub h1] at hreal
    exact hreal
  have he41 : 2 * (G.edgeDegreeCount 1 1 : ℝ) + (G.edgeDegreeCount 1 2 : ℝ) +
      (G.edgeDegreeCount 1 3 : ℝ) + (G.edgeDegreeCount 1 4 : ℝ) = (G.degreeCount 1 : ℝ) := by
    exact_mod_cast molecularTree_edgeDegreeCount_one_eq hM
  have he42 : (G.edgeDegreeCount 1 2 : ℝ) + 2 * (G.edgeDegreeCount 2 2 : ℝ) +
      (G.edgeDegreeCount 2 3 : ℝ) + (G.edgeDegreeCount 2 4 : ℝ) =
      2 * (G.degreeCount 2 : ℝ) := by
    exact_mod_cast molecularTree_edgeDegreeCount_two_eq hM
  have he43 : (G.edgeDegreeCount 1 3 : ℝ) + (G.edgeDegreeCount 2 3 : ℝ) +
      2 * (G.edgeDegreeCount 3 3 : ℝ) + (G.edgeDegreeCount 3 4 : ℝ) =
      3 * (G.degreeCount 3 : ℝ) := by
    exact_mod_cast molecularTree_edgeDegreeCount_three_eq hM
  have he44 : (G.edgeDegreeCount 1 4 : ℝ) + (G.edgeDegreeCount 2 4 : ℝ) +
      (G.edgeDegreeCount 3 4 : ℝ) + 2 * (G.edgeDegreeCount 4 4 : ℝ) =
      4 * (G.degreeCount 4 : ℝ) := by
    exact_mod_cast molecularTree_edgeDegreeCount_four_eq hM
  rw [heq1, gammaHA_def]
  linarith

/-- Harmonic-arithmetic decomposition for molecular trees of order `n ≥ 3`:
`HA(T) = (19 n - 31) / 25 + Γ_{HA}(T)`. -/
theorem molecularTree_harmonicArithmeticIndex_eq_add_gammaHA {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hcard : 3 ≤ Fintype.card V) :
    harmonicArithmeticIndex G = (19 * (Fintype.card V : ℝ) - 31) / 25 + gammaHA G := by
  have hm11 : G.edgeDegreeCount 1 1 = 0 :=
    Connected.edgeDegreeCount_one_one_eq_zero hM.isTree.connected hcard
  rw [molecularTree_harmonicArithmeticIndex_eq_general hM (by omega), hm11, Nat.cast_zero,
    mul_zero, add_zero]

end HADecomposition

/-! ### 4. Lower Bound on $\Gamma_{HA}$ -/

section GammaHALowerBound

/-- When the five off-terms `m_{1,2} = m_{1,3} = m_{2,2} = m_{2,3} = m_{3,3} = 0`,
`Γ_{HA}(T) = (4 / 225) n_2 + (72 / 1225) n_3`. -/
theorem gammaHA_eq_of_zero_off_terms {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hzero : G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 1 3 = 0 ∧
      G.edgeDegreeCount 2 2 = 0 ∧ G.edgeDegreeCount 2 3 = 0 ∧ G.edgeDegreeCount 3 3 = 0) :
    gammaHA G =
      (4 / 225 : ℝ) * (G.degreeCount 2 : ℝ) + (72 / 1225 : ℝ) * (G.degreeCount 3 : ℝ) := by
  rcases hzero with ⟨hm12, hm13, hm22, hm23, hm33⟩
  have h2 := molecularTree_edgeDegreeCount_two_eq hM
  have h3 := molecularTree_edgeDegreeCount_three_eq hM
  have hm24 : G.edgeDegreeCount 2 4 = 2 * G.degreeCount 2 := by omega
  have hm34 : G.edgeDegreeCount 3 4 = 3 * G.degreeCount 3 := by omega
  rw [gammaHA_def, hm12, hm13, hm22, hm23, hm33, hm24, hm34]
  push_cast
  ring

/-- If `m_{1,2} = m_{1,3} = m_{2,2} = m_{2,3} = m_{3,3} = 0` and `n_3 ≥ 1` in a molecular tree,
then `Γ_{HA}(T) ≥ 72 / 1225 > 8 / 225`. -/
theorem gammaHA_gt_eight_div_225_of_zero_off_terms_and_degreeCount_three_pos
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hM : IsMolecularTree G)
    (hzero : G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 1 3 = 0 ∧
      G.edgeDegreeCount 2 2 = 0 ∧ G.edgeDegreeCount 2 3 = 0 ∧ G.edgeDegreeCount 3 3 = 0)
    (h3 : 1 ≤ G.degreeCount 3) :
    (8 / 225 : ℝ) < gammaHA G := by
  rw [gammaHA_eq_of_zero_off_terms hM hzero]
  have hn2 : (0 : ℝ) ≤ (G.degreeCount 2 : ℝ) := Nat.cast_nonneg _
  have hn3 : (1 : ℝ) ≤ (G.degreeCount 3 : ℝ) := by exact_mod_cast h3
  linarith

/-- For every molecular tree `G`, if either `max{m_{1,2}, m_{1,3}, m_{2,2}, m_{3,3}, m_{2,3}} ≥ 1`
or `(n_3 ≥ 1 ∧ n_2 ≥ 3)`, then `Γ_{HA}(G) > 8 / 225`. -/
theorem gammaHA_gt_eight_div_225_of_off_pos_or_deg_three_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (h : (1 ≤ G.edgeDegreeCount 1 2 ∨ 1 ≤ G.edgeDegreeCount 1 3 ∨
        1 ≤ G.edgeDegreeCount 2 2 ∨ 1 ≤ G.edgeDegreeCount 3 3 ∨
        1 ≤ G.edgeDegreeCount 2 3) ∨
      (1 ≤ G.degreeCount 3 ∧ 3 ≤ G.degreeCount 2)) :
    (8 / 225 : ℝ) < gammaHA G := by
  have hm12 : (0 : ℝ) ≤ (G.edgeDegreeCount 1 2 : ℝ) := Nat.cast_nonneg _
  have hm13 : (0 : ℝ) ≤ (G.edgeDegreeCount 1 3 : ℝ) := Nat.cast_nonneg _
  have hm22 : (0 : ℝ) ≤ (G.edgeDegreeCount 2 2 : ℝ) := Nat.cast_nonneg _
  have hm23 : (0 : ℝ) ≤ (G.edgeDegreeCount 2 3 : ℝ) := Nat.cast_nonneg _
  have hm24 : (0 : ℝ) ≤ (G.edgeDegreeCount 2 4 : ℝ) := Nat.cast_nonneg _
  have hm33 : (0 : ℝ) ≤ (G.edgeDegreeCount 3 3 : ℝ) := Nat.cast_nonneg _
  have hm34 : (0 : ℝ) ≤ (G.edgeDegreeCount 3 4 : ℝ) := Nat.cast_nonneg _
  rcases h with (h12 | h13 | h22 | h33 | h23) | ⟨h3, _⟩
  · have hge : (1 : ℝ) ≤ (G.edgeDegreeCount 1 2 : ℝ) := by exact_mod_cast h12
    rw [gammaHA_def]; linarith
  · have hge : (1 : ℝ) ≤ (G.edgeDegreeCount 1 3 : ℝ) := by exact_mod_cast h13
    rw [gammaHA_def]; linarith
  · have hge : (1 : ℝ) ≤ (G.edgeDegreeCount 2 2 : ℝ) := by exact_mod_cast h22
    rw [gammaHA_def]; linarith
  · have hge : (1 : ℝ) ≤ (G.edgeDegreeCount 3 3 : ℝ) := by exact_mod_cast h33
    rw [gammaHA_def]; linarith
  · have hge : (1 : ℝ) ≤ (G.edgeDegreeCount 2 3 : ℝ) := by exact_mod_cast h23
    rw [gammaHA_def]; linarith
  · by_cases hzero : G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 1 3 = 0 ∧
        G.edgeDegreeCount 2 2 = 0 ∧ G.edgeDegreeCount 2 3 = 0 ∧ G.edgeDegreeCount 3 3 = 0
    · exact gammaHA_gt_eight_div_225_of_zero_off_terms_and_degreeCount_three_pos hM hzero h3
    · have hcases : 1 ≤ G.edgeDegreeCount 1 2 ∨ 1 ≤ G.edgeDegreeCount 1 3 ∨
          1 ≤ G.edgeDegreeCount 2 2 ∨ 1 ≤ G.edgeDegreeCount 2 3 ∨ 1 ≤ G.edgeDegreeCount 3 3 := by
        omega
      rcases hcases with h12 | h13 | h22 | h23 | h33
      · have hge : (1 : ℝ) ≤ (G.edgeDegreeCount 1 2 : ℝ) := by exact_mod_cast h12
        rw [gammaHA_def]; linarith
      · have hge : (1 : ℝ) ≤ (G.edgeDegreeCount 1 3 : ℝ) := by exact_mod_cast h13
        rw [gammaHA_def]; linarith
      · have hge : (1 : ℝ) ≤ (G.edgeDegreeCount 2 2 : ℝ) := by exact_mod_cast h22
        rw [gammaHA_def]; linarith
      · have hge : (1 : ℝ) ≤ (G.edgeDegreeCount 2 3 : ℝ) := by exact_mod_cast h23
        rw [gammaHA_def]; linarith
      · have hge : (1 : ℝ) ≤ (G.edgeDegreeCount 3 3 : ℝ) := by exact_mod_cast h33
        rw [gammaHA_def]; linarith

/-- For every molecular tree `G`, if `¬ (m_{1,2} = 0 ∧ m_{2,2} = 0 ∧ n_3 = 0 ∧ n_2 ≤ 2)`, then
`Γ_{HA}(G) > 8 / 225`. -/
theorem gammaHA_gt_eight_div_225_of_not_small_deg_two_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hM : IsMolecularTree G)
    (hnot : ¬ (G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 2 2 = 0 ∧
      G.degreeCount 3 = 0 ∧ G.degreeCount 2 ≤ 2)) :
    (8 / 225 : ℝ) < gammaHA G := by
  by_cases hoff : 1 ≤ G.edgeDegreeCount 1 2 ∨ 1 ≤ G.edgeDegreeCount 1 3 ∨
      1 ≤ G.edgeDegreeCount 2 2 ∨ 1 ≤ G.edgeDegreeCount 3 3 ∨ 1 ≤ G.edgeDegreeCount 2 3
  · exact gammaHA_gt_eight_div_225_of_off_pos_or_deg_three_two hM (Or.inl hoff)
  · have hzero : G.edgeDegreeCount 1 2 = 0 ∧ G.edgeDegreeCount 1 3 = 0 ∧
        G.edgeDegreeCount 2 2 = 0 ∧ G.edgeDegreeCount 2 3 = 0 ∧ G.edgeDegreeCount 3 3 = 0 := by
      omega
    by_cases h3 : 1 ≤ G.degreeCount 3
    · exact gammaHA_gt_eight_div_225_of_zero_off_terms_and_degreeCount_three_pos hM hzero h3
    · have hn3 : G.degreeCount 3 = 0 := by omega
      have hn2 : 3 ≤ G.degreeCount 2 := by
        rcases hzero with ⟨h12, _, h22, _, _⟩
        omega
      rw [gammaHA_eq_of_zero_off_terms hM hzero, hn3, Nat.cast_zero, mul_zero, add_zero]
      have hn2r : (3 : ℝ) ≤ (G.degreeCount 2 : ℝ) := by exact_mod_cast hn2
      linarith

end GammaHALowerBound

end Papers.arxiv_2302_11099
