module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PathRadial

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Realization of `010`-Avoiding Binary Signatures (Section 3.3)

Proves `exists_hamPath_of_zeroOneZeroAvoiding`: every `010`-avoiding binary sequence `σ` on a
near-collinear point set `ord.toFinset ∪ U` (with `ord` strictly ordered along line `a → b` and
`U` strictly on one open side) is realized by a non-crossing Hamiltonian path visiting `ord` in
left-to-right order with signature `σ`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- **Single-block realization**: Realizes a binary sequence with a single contiguous `false`-block
`replicate p true ++ replicate m false ++ replicate q true` (`1 ≤ m`, `p + q = ord.length`,
`1 ≤ ord.length`). -/
private theorem exists_hamPath_single_block
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {ord : List (EuclideanSpace ℝ (Fin 2))} (hord_pos : 1 ≤ ord.length)
    (hord_line : ∀ x ∈ ord, orient2D a b x = 0)
    (hord_sort : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
      i < j → lineProj a b ord[i] < lineProj a b ord[j])
    {U : Finset (EuclideanSpace ℝ (Fin 2))} (hU : ∀ u ∈ U, 0 < orient2D a b u)
    (p q : ℕ) (hpq : p + q = ord.length) :
    ∃ l : List (EuclideanSpace ℝ (Fin 2)),
      IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
      l.map (fun x ↦ decide (x ∈ ord)) =
        List.replicate p true ++ List.replicate U.card false ++ List.replicate q true ∧
      l.filter (fun x ↦ decide (x ∈ ord)) = ord := by
  classical
  have hord_nd : ord.Nodup :=
    (isNoncrossingPathSeq_iff.mp (isNoncrossingPathSeq_of_line_order hab hord_line hord_sort)).1
  have hdisj_ord_U : Disjoint ord.toFinset U := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have h0 := hord_line x (List.mem_toFinset.mp hx₁)
    have hpos := hU x hx₂; linarith
  have hmap_sub : ∀ (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (m_list : List (EuclideanSpace ℝ (Fin 2))),
      IsHamiltonianPathSeq (A ∪ U) m_list → A ⊆ ord.toFinset →
      (∀ x ∈ m_list, x ∈ ord ↔ x ∈ A) := by
    intro A m_list hm hAsub x hx
    have hxAU : x ∈ A ∪ U :=
      (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hm).2.1).2.1 x hx
    constructor
    · intro hxo
      rcases Finset.mem_union.mp hxAU with h | h
      · exact h
      · exact False.elim (Finset.disjoint_left.mp hdisj_ord_U (List.mem_toFinset.mpr hxo) h)
    · intro hxA; exact List.mem_toFinset.mp (hAsub hxA)
  -- Helper: bridge a pure line prefix `ord.take r` onto a path `l_mid` starting at `ord[r]` inside
  -- `(ord.drop r).toFinset ∪ U`.
  have hbridge_prefix : ∀ (r : ℕ) (hr_pos : 1 ≤ r) (hr_lt : r < ord.length)
      (l_mid : List (EuclideanSpace ℝ (Fin 2))),
      IsHamiltonianPathSeq ((ord.drop r).toFinset ∪ U) l_mid →
      l_mid.head? = some (ord[r]'hr_lt) →
      IsHamiltonianPathSeq (ord.toFinset ∪ U) (ord.take r ++ l_mid) := by
    intro r hr_pos hr_lt l_mid hmid hmid_head
    have hpre_nc : IsNoncrossingPathSeq (ord.take r).toFinset (ord.take r) :=
      isNoncrossingPathSeq_of_line_order hab
        (fun x hx ↦ hord_line x (List.mem_of_mem_take hx))
        (fun i j hi hj hij ↦ by
          rw [List.length_take] at hi hj
          rw [List.getElem_take, List.getElem_take]
          exact hord_sort i j (by omega) (by omega) hij)
    let w₁ := ord[r - 1]'(by omega)
    let w₂ := ord[r]'hr_lt
    have hpre_last : (ord.take r).getLast? = some w₁ := by
      have hne : ord.take r ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take, min_eq_left (by omega)] at this; simp at this; omega
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]
      rw [List.getElem_take]; congr 1; simp; omega
    have hw_lt : lineProj a b w₁ < lineProj a b w₂ :=
      hord_sort (r - 1) r (by omega) hr_lt (by omega)
    have hch1 : ∀ z ∈ convexHull ℝ ((ord.take r).toFinset : Set (EuclideanSpace ℝ (Fin 2))),
        orient2D a b z = 0 ∧ lineProj a b z ≤ lineProj a b w₁ := by
      intro z hz
      have h1 : ∀ z ∈ convexHull ℝ ((ord.take r).toFinset : Set (EuclideanSpace ℝ (Fin 2))),
          orient2D a b z ≤ 0 :=
        convexHull_min (fun x hx ↦ (hord_line x (List.mem_of_mem_take (List.mem_toFinset.mp
          (Finset.mem_coe.mp hx)))).le) (convex_orient2D_nonpos a b)
      have h2 : ∀ z ∈ convexHull ℝ ((ord.take r).toFinset : Set (EuclideanSpace ℝ (Fin 2))),
          0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b z ≤ lineProj a b w₁) :=
        convexHull_min (fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_coe.mp hx))
          rw [List.length_take] at hi; rw [List.getElem_take]
          refine Or.inr ⟨hord_line _ (List.getElem_mem (by omega)), ?_⟩
          rcases lt_or_eq_of_le (show i ≤ r - 1 by omega) with hlt | rfl
          · exact (hord_sort i (r - 1) (by omega) (by omega) hlt).le
          · exact le_rfl)
          (convex_orient2D_nonneg_lineProj_le a b (lineProj a b w₁))
      rcases h2 z hz with hgt | hdone
      · linarith [h1 z hz]
      · exact hdone
    have hch2 : ∀ z ∈ convexHull ℝ (((ord.drop r).toFinset ∪ U : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))),
        0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b w₂ ≤ lineProj a b z) :=
      convexHull_min (fun x hx ↦ by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxD | hxU
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxD)
          rw [List.length_drop] at hi; rw [List.getElem_drop]
          refine Or.inr ⟨hord_line _ (List.getElem_mem (by omega)), ?_⟩
          by_cases hi0 : i = 0
          · subst hi0; simp [w₂]
          · exact (hord_sort r (r + i) hr_lt (by omega) (by omega)).le
        · exact Or.inl (hU x hxU))
        (convex_orient2D_nonneg_lineProj_ge a b (lineProj a b w₂))
    have hdisj_ch : Disjoint (convexHull ℝ ((ord.take r).toFinset : Set _))
        (convexHull ℝ (((ord.drop r).toFinset ∪ U : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      obtain ⟨h0, hle⟩ := hch1 z hz1
      rcases hch2 z hz2 with hpos | ⟨_, hge⟩ <;> linarith
    have hseg1 : segment ℝ w₁ w₂ ∩ convexHull ℝ ((ord.take r).toFinset : Set _) ⊆ {w₁} := by
      intro z ⟨⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩, hz1⟩
      rw [← hcomb] at hz1 ⊢
      obtain ⟨h0, hle⟩ := hch1 _ hz1
      have htw : t₁ * lineProj a b w₁ + t₂ * lineProj a b w₁ = lineProj a b w₁ := by
        linear_combination lineProj a b w₁ * hsum
      have hproj_eq : lineProj a b (t₁ • w₁ + t₂ • w₂) = lineProj a b w₁ := by
        rw [lineProj_combo a b w₁ w₂ hsum] at hle ⊢; nlinarith
      exact Set.mem_singleton_iff.mpr (eq_of_orient2D_zero_of_lineProj_eq hab h0
        (hord_line _ (List.getElem_mem (by omega))) hproj_eq)
    have hseg2 : segment ℝ w₁ w₂ ∩
        convexHull ℝ (((ord.drop r).toFinset ∪ U : Finset _) : Set _) ⊆ {w₂} := by
      intro z ⟨⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩, hz2⟩
      rw [← hcomb] at hz2 ⊢
      have h0 : orient2D a b (t₁ • w₁ + t₂ • w₂) = 0 := by
        rw [orient2D_combo a b w₁ w₂ hsum, hord_line _ (List.getElem_mem (by omega)),
          hord_line _ (List.getElem_mem hr_lt)]; ring
      rcases hch2 _ hz2 with hpos | ⟨_, hge⟩
      · linarith
      · have htw : t₁ * lineProj a b w₂ + t₂ * lineProj a b w₂ = lineProj a b w₂ := by
          linear_combination lineProj a b w₂ * hsum
        have hproj_eq : lineProj a b (t₁ • w₁ + t₂ • w₂) = lineProj a b w₂ := by
          rw [lineProj_combo a b w₁ w₂ hsum] at hge ⊢; nlinarith
        exact Set.mem_singleton_iff.mpr (eq_of_orient2D_zero_of_lineProj_eq hab h0
          (hord_line _ (List.getElem_mem hr_lt)) hproj_eq)
    have hnc_app :=
      isNoncrossingPathSeq_append_bridge hpre_nc (isHamiltonianPathSeq_iff.mp hmid).2.1
        hpre_last hmid_head hdisj_ch hseg1 hseg2
    have hunion : (ord.take r).toFinset ∪ ((ord.drop r).toFinset ∪ U) = ord.toFinset ∪ U := by
      rw [← Finset.union_assoc]
      congr 1; ext x
      simp only [Finset.mem_union, List.mem_toFinset, ← List.mem_append, List.take_append_drop]
    rw [hunion] at hnc_app
    refine isHamiltonianPathSeq_iff.mpr
      ⟨by intro h; simp only [List.append_eq_nil_iff] at h
          exact (isHamiltonianPathSeq_iff.mp hmid).1 h.2, hnc_app, ?_⟩
    rw [List.length_append, (isHamiltonianPathSeq_iff.mp hmid).2.2, List.length_take,
      min_eq_left (by omega)]
    have hcard_disj1 : Disjoint (ord.drop r).toFinset U :=
      hdisj_ord_U.mono_left (fun x hx ↦ List.mem_toFinset.mpr
        (List.mem_of_mem_drop (List.mem_toFinset.mp hx)))
    rw [Finset.card_union_of_disjoint hcard_disj1, Finset.card_union_of_disjoint hdisj_ord_U,
      List.toFinset_card_of_nodup (hord_nd.sublist (List.drop_sublist r ord)),
      List.toFinset_card_of_nodup hord_nd, List.length_drop]
    omega
  -- Symmetric helper: bridge a path `l_mid` in `(ord.take r).toFinset ∪ U` ending at `ord[r - 1]`
  -- onto a pure line suffix `ord.drop r`.
  have hbridge_suffix : ∀ (r : ℕ) (hr_pos : 1 ≤ r) (hr_lt : r < ord.length)
      (l_mid : List (EuclideanSpace ℝ (Fin 2))),
      IsHamiltonianPathSeq ((ord.take r).toFinset ∪ U) l_mid →
      l_mid.getLast? = some (ord[r - 1]'(by omega)) →
      IsHamiltonianPathSeq (ord.toFinset ∪ U) (l_mid ++ ord.drop r) := by
    intro r hr_pos hr_lt l_mid hmid hmid_last
    have hsuf_nc : IsNoncrossingPathSeq (ord.drop r).toFinset (ord.drop r) :=
      isNoncrossingPathSeq_of_line_order hab
        (fun x hx ↦ hord_line x (List.mem_of_mem_drop hx))
        (fun i j hi hj hij ↦ by
          rw [List.length_drop] at hi hj
          rw [List.getElem_drop, List.getElem_drop]
          exact hord_sort (r + i) (r + j) (by omega) (by omega) (by omega))
    let w₁ := ord[r - 1]'(by omega)
    let w₂ := ord[r]'hr_lt
    have hsuf_head : (ord.drop r).head? = some w₂ := by
      have hne : ord.drop r ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
      rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem, List.getElem_drop]
      simp [w₂]
    have hw_lt : lineProj a b w₁ < lineProj a b w₂ :=
      hord_sort (r - 1) r (by omega) hr_lt (by omega)
    have hch1 : ∀ z ∈ convexHull ℝ (((ord.take r).toFinset ∪ U : Finset _) : Set _),
        0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b z ≤ lineProj a b w₁) :=
      convexHull_min (fun x hx ↦ by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxT | hxU
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxT)
          rw [List.length_take] at hi; rw [List.getElem_take]
          refine Or.inr ⟨hord_line _ (List.getElem_mem (by omega)), ?_⟩
          rcases lt_or_eq_of_le (show i ≤ r - 1 by omega) with hlt | rfl
          · exact (hord_sort i (r - 1) (by omega) (by omega) hlt).le
          · exact le_rfl
        · exact Or.inl (hU x hxU))
        (convex_orient2D_nonneg_lineProj_le a b (lineProj a b w₁))
    have hch2 : ∀ z ∈ convexHull ℝ ((ord.drop r).toFinset : Set _),
        orient2D a b z = 0 ∧ lineProj a b w₂ ≤ lineProj a b z := by
      intro z hz
      have h1 : ∀ z ∈ convexHull ℝ ((ord.drop r).toFinset : Set _), orient2D a b z ≤ 0 :=
        convexHull_min (fun x hx ↦ (hord_line x (List.mem_of_mem_drop (List.mem_toFinset.mp
          (Finset.mem_coe.mp hx)))).le) (convex_orient2D_nonpos a b)
      have h2 : ∀ z ∈ convexHull ℝ ((ord.drop r).toFinset : Set _),
          0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b w₂ ≤ lineProj a b z) :=
        convexHull_min (fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_coe.mp hx))
          rw [List.length_drop] at hi; rw [List.getElem_drop]
          refine Or.inr ⟨hord_line _ (List.getElem_mem (by omega)), ?_⟩
          by_cases hi0 : i = 0
          · subst hi0; simp [w₂]
          · exact (hord_sort r (r + i) hr_lt (by omega) (by omega)).le)
          (convex_orient2D_nonneg_lineProj_ge a b (lineProj a b w₂))
      rcases h2 z hz with hgt | hdone
      · linarith [h1 z hz]
      · exact hdone
    have hdisj_ch : Disjoint (convexHull ℝ (((ord.take r).toFinset ∪ U : Finset _) : Set _))
        (convexHull ℝ ((ord.drop r).toFinset : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      obtain ⟨h0, hge⟩ := hch2 z hz2
      rcases hch1 z hz1 with hpos | ⟨_, hle⟩ <;> linarith
    have hseg1 : segment ℝ w₁ w₂ ∩
        convexHull ℝ (((ord.take r).toFinset ∪ U : Finset _) : Set _) ⊆ {w₁} := by
      intro z ⟨⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩, hz1⟩
      rw [← hcomb] at hz1 ⊢
      have h0 : orient2D a b (t₁ • w₁ + t₂ • w₂) = 0 := by
        rw [orient2D_combo a b w₁ w₂ hsum, hord_line _ (List.getElem_mem (by omega)),
          hord_line _ (List.getElem_mem hr_lt)]; ring
      rcases hch1 _ hz1 with hpos | ⟨_, hle⟩
      · linarith
      · have htw : t₁ * lineProj a b w₁ + t₂ * lineProj a b w₁ = lineProj a b w₁ := by
          linear_combination lineProj a b w₁ * hsum
        have hproj_eq : lineProj a b (t₁ • w₁ + t₂ • w₂) = lineProj a b w₁ := by
          rw [lineProj_combo a b w₁ w₂ hsum] at hle ⊢; nlinarith
        exact Set.mem_singleton_iff.mpr (eq_of_orient2D_zero_of_lineProj_eq hab h0
          (hord_line _ (List.getElem_mem (by omega))) hproj_eq)
    have hseg2 : segment ℝ w₁ w₂ ∩ convexHull ℝ ((ord.drop r).toFinset : Set _) ⊆ {w₂} := by
      intro z ⟨⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩, hz2⟩
      rw [← hcomb] at hz2 ⊢
      obtain ⟨h0, hge⟩ := hch2 _ hz2
      have htw : t₁ * lineProj a b w₂ + t₂ * lineProj a b w₂ = lineProj a b w₂ := by
        linear_combination lineProj a b w₂ * hsum
      have hproj_eq : lineProj a b (t₁ • w₁ + t₂ • w₂) = lineProj a b w₂ := by
        rw [lineProj_combo a b w₁ w₂ hsum] at hge ⊢; nlinarith
      exact Set.mem_singleton_iff.mpr (eq_of_orient2D_zero_of_lineProj_eq hab h0
        (hord_line _ (List.getElem_mem hr_lt)) hproj_eq)
    have hnc_app :=
      isNoncrossingPathSeq_append_bridge (isHamiltonianPathSeq_iff.mp hmid).2.1 hsuf_nc
        hmid_last hsuf_head hdisj_ch hseg1 hseg2
    have hunion : ((ord.take r).toFinset ∪ U) ∪ (ord.drop r).toFinset = ord.toFinset ∪ U := by
      ext x; simp only [Finset.mem_union, List.mem_toFinset]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (List.mem_of_mem_take h)
        · exact Or.inr h
        · exact Or.inl (List.mem_of_mem_drop h)
      · rintro (h | h)
        · rw [← List.take_append_drop r ord, List.mem_append] at h
          rcases h with ht | hd
          · exact Or.inl (Or.inl ht)
          · exact Or.inr hd
        · exact Or.inl (Or.inr h)
    rw [hunion] at hnc_app
    refine isHamiltonianPathSeq_iff.mpr
      ⟨by intro h; simp only [List.append_eq_nil_iff] at h
          exact (isHamiltonianPathSeq_iff.mp hmid).1 h.1, hnc_app, ?_⟩
    rw [List.length_append, (isHamiltonianPathSeq_iff.mp hmid).2.2, List.length_drop]
    have hcard_disj1 : Disjoint (ord.take r).toFinset U :=
      hdisj_ord_U.mono_left (fun x hx ↦ List.mem_toFinset.mpr
        (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
    rw [Finset.card_union_of_disjoint hcard_disj1, Finset.card_union_of_disjoint hdisj_ord_U,
      List.toFinset_card_of_nodup (hord_nd.sublist (List.take_sublist r ord)),
      List.toFinset_card_of_nodup hord_nd, List.length_take, min_eq_left (by omega)]
    omega
  -- Now split into the 3 anchor cases: `p = 0`, `q = 0`, or `1 ≤ p ∧ 1 ≤ q`.
  by_cases hp0 : p = 0
  · subst hp0
    have hq_eq : q = ord.length := by omega
    subst hq_eq
    let w := ord[0]'(by omega)
    let T := insert w U
    have hw_hv : w ∈ hullVertices T := mem_hullVertices_of_orient2D_min_lineProj_extreme hab
      (Finset.mem_insert_self w U) (hord_line w (List.getElem_mem (by omega)))
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact (hord_line w (List.getElem_mem (by omega))).ge
        · exact (hU x hxU).le)
      (Or.inl fun x hx hx0 ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact le_rfl
        · linarith [hU x hxU])
    obtain ⟨m, hm_pref, hm_max⟩ :=
      (isVisibleVertexPath_singleton_iff.mpr hw_hv).exists_extend_to_maximal
    have hm_ham := hm_max.isHamiltonianPathSeq ⟨w, Finset.mem_insert_self w U⟩
    have hm_head : m.head? = some w := by
      obtain ⟨t, rfl⟩ := hm_pref; rfl
    let mrev := m.reverse
    have hmrev_ham : IsHamiltonianPathSeq T mrev := isHamiltonianPathSeq_iff.mpr
      ⟨by simp [mrev, (isHamiltonianPathSeq_iff.mp hm_ham).1],
        (isHamiltonianPathSeq_iff.mp hm_ham).2.1.reverse,
        by simp [mrev, (isHamiltonianPathSeq_iff.mp hm_ham).2.2, T]⟩
    have hmrev_last : mrev.getLast? = some w := by
      simp [mrev, List.getLast?_reverse, hm_head]
    have hT_eq : T = (ord.take 1).toFinset ∪ U := by
      ext x
      have htake1 : ord.take 1 = [w] := by
        cases ord with
        | nil => simp at hord_pos
        | cons a t => rfl
      simp [T, htake1]
    have hmrev_map : mrev.map (fun x ↦ decide (x ∈ ord)) =
      List.replicate U.card false ++ [true] := by
      obtain ⟨init, hinit⟩ : ∃ init, mrev = init ++ [w] := by
        cases hm_pref with
        | intro t ht => exact ⟨t.reverse, by simp [mrev, ← ht]⟩
      have hlen_init : init.length = U.card := by
        have hlen := (isHamiltonianPathSeq_iff.mp hmrev_ham).2.2
        have hw_notU : w ∉ U :=
          fun h ↦ by linarith [hord_line w (List.getElem_mem (by omega)), hU w h]
        rw [hinit, List.length_append, List.length_singleton,
          Finset.card_insert_of_notMem hw_notU] at hlen
        omega
      rw [hinit, List.map_append]
      have htail_m : ([w]).map (fun x ↦ decide (x ∈ ord)) = [true] := by
        simp [w, List.getElem_mem]
      rw [htail_m]
      congr 1
      refine List.ext_getElem (by simp [hlen_init]) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_map, List.getElem_replicate]
      have hx_in : init[i]'(by simpa using hi1) ∈ T :=
        (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hmrev_ham).2.1).2.1
          _ (by rw [hinit]; simp)
      have hx_ne : init[i]'(by simpa using hi1) ≠ w := by
        have hnd_m := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hmrev_ham).2.1).1
        rw [hinit, List.nodup_append] at hnd_m
        exact fun h ↦ hnd_m.2.2 _ (List.getElem_mem _) w (by simp) h
      have hxU : init[i]'(by simpa using hi1) ∈ U := (Finset.mem_insert.mp hx_in).resolve_left hx_ne
      exact decide_eq_false fun hxo ↦
        Finset.disjoint_left.mp hdisj_ord_U (List.mem_toFinset.mpr hxo) hxU
    have hmrev_filt : mrev.filter (fun x ↦ decide (x ∈ ord)) = [w] := by
      obtain ⟨init, hinit⟩ : ∃ init, mrev = init ++ [w] := by
        cases hm_pref with
        | intro t ht => exact ⟨t.reverse, by simp [mrev, ← ht]⟩
      rw [hinit, List.filter_append]
      have h1 : init.filter (fun x ↦ decide (x ∈ ord)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hnd_m := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hmrev_ham).2.1).1
        rw [hinit, List.nodup_append] at hnd_m
        have hne : x ≠ w := fun h ↦ hnd_m.2.2 x hx w (by simp) h
        have hxU : x ∈ U :=
          (Finset.mem_insert.mp
            ((isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hmrev_ham).2.1).2.1 x
              (by rw [hinit]; simp [hx]))).resolve_left hne
        exact by
          have hno : x ∉ ord := fun hxo ↦
            Finset.disjoint_left.mp hdisj_ord_U (List.mem_toFinset.mpr hxo) hxU
          simp [hno]
      simp [h1, w, List.getElem_mem]
    by_cases h1 : ord.length = 1
    · have hord1 : ord = [w] := by
        refine List.ext_getElem (by simp [h1]) fun i hi1 hi2 ↦ ?_
        have hi0 : i = 0 := by simp at hi2; omega
        subst hi0; simp [w]
      refine ⟨mrev, ?_, ?_, by rw [hmrev_filt, hord1]⟩
      · have hset : T = ord.toFinset ∪ U := by rw [hT_eq, hord1]; simp
        exact hset ▸ hmrev_ham
      · simp [hmrev_map, h1]
    · have hfull := hbridge_suffix 1 le_rfl (by omega) mrev (hT_eq ▸ hmrev_ham) hmrev_last
      refine ⟨mrev ++ ord.drop 1, hfull, ?_, ?_⟩
      · rw [List.map_append, hmrev_map]
        have hdrop_map : (ord.drop 1).map (fun x ↦ decide (x ∈ ord)) =
            List.replicate (ord.length - 1) true := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
          rw [List.getElem_map, List.getElem_replicate]
          exact decide_eq_true (List.mem_of_mem_drop (List.getElem_mem _))
        rw [hdrop_map, List.replicate_zero, List.nil_append, List.append_assoc]
        congr 1
        have : [true] ++ List.replicate (ord.length - 1) true = List.replicate ord.length true := by
          rw [← List.replicate_one, ← List.replicate_add]; congr 1; omega
        exact this
      · rw [List.filter_append, hmrev_filt]
        have hdrop_filt : (ord.drop 1).filter (fun x ↦ decide (x ∈ ord)) = ord.drop 1 :=
          List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (List.mem_of_mem_drop hx)
        rw [hdrop_filt]
        cases ord with
        | nil => simp at hord_pos
        | cons a t => rfl
  · by_cases hq0 : q = 0
    · subst hq0
      have hp_eq : p = ord.length := by omega
      subst hp_eq
      let w := ord[ord.length - 1]'(by omega)
      let T := insert w U
      have hw_hv : w ∈ hullVertices T := mem_hullVertices_of_orient2D_min_lineProj_extreme hab
        (Finset.mem_insert_self w U) (hord_line w (List.getElem_mem (by omega)))
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hxU
          · exact (hord_line w (List.getElem_mem (by omega))).ge
          · exact (hU x hxU).le)
        (Or.inl fun x hx hx0 ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hxU
          · exact le_rfl
          · linarith [hU x hxU])
      obtain ⟨m, hm_pref, hm_max⟩ :=
        (isVisibleVertexPath_singleton_iff.mpr hw_hv).exists_extend_to_maximal
      have hm_ham := hm_max.isHamiltonianPathSeq ⟨w, Finset.mem_insert_self w U⟩
      obtain ⟨tail, hmtail⟩ := hm_pref
      have hm_head : m.head? = some w := by rw [← hmtail]; rfl
      have hT_eq : T = (ord.drop (ord.length - 1)).toFinset ∪ U := by
        have hdrop1 : ord.drop (ord.length - 1) = [w] := by
          refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0; rw [List.getElem_drop]; simp [w]
        simp [T, hdrop1]
      have hm_map : m.map (fun x ↦ decide (x ∈ ord)) = true :: List.replicate U.card false := by
        rw [← hmtail]
        have hlen_tail : tail.length = U.card := by
          have hlen := (isHamiltonianPathSeq_iff.mp hm_ham).2.2
          have hw_notU : w ∉ U := fun h ↦ by
            linarith [hord_line w (List.getElem_mem (by omega)), hU w h]
          rw [← hmtail, List.length_append, List.length_singleton,
            Finset.card_insert_of_notMem hw_notU] at hlen
          omega
        simp only [List.singleton_append, List.map_cons, List.cons.injEq]
        refine ⟨decide_eq_true (List.getElem_mem (by omega)), ?_⟩
        refine List.ext_getElem (by simp [hlen_tail]) fun i hi1 hi2 ↦ ?_
        rw [List.getElem_map, List.getElem_replicate]
        have hnd_m := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hm_ham).2.1).1
        rw [← hmtail, List.singleton_append, List.nodup_cons] at hnd_m
        have hx_in : tail[i]'(by simpa using hi1) ∈ T :=
          (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hm_ham).2.1).2.1
            _ (by rw [← hmtail]; simp)
        have hne : tail[i]'(by simpa using hi1) ≠ w := fun h ↦ hnd_m.1 (h ▸ List.getElem_mem _)
        have hxU : tail[i]'(by simpa using hi1) ∈ U := (Finset.mem_insert.mp hx_in).resolve_left hne
        exact decide_eq_false fun hxo ↦
          Finset.disjoint_left.mp hdisj_ord_U (List.mem_toFinset.mpr hxo) hxU
      have hm_filt : m.filter (fun x ↦ decide (x ∈ ord)) = [w] := by
        rw [← hmtail, List.singleton_append, List.filter_cons]
        have h1 : decide (w ∈ ord) = true := decide_eq_true (List.getElem_mem (by omega))
        rw [h1]; simp only [↓reduceIte, List.cons.injEq, true_and]
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hnd_m := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hm_ham).2.1).1
        rw [← hmtail, List.singleton_append, List.nodup_cons] at hnd_m
        have hne : x ≠ w := fun h ↦ hnd_m.1 (h ▸ hx)
        have hxU : x ∈ U := (Finset.mem_insert.mp
          ((isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hm_ham).2.1).2.1 x
            (by rw [← hmtail]; simp [hx]))).resolve_left hne
        exact by
          have hno : x ∉ ord := fun hxo ↦
            Finset.disjoint_left.mp hdisj_ord_U (List.mem_toFinset.mpr hxo) hxU
          simp [hno]
      by_cases h1 : ord.length = 1
      · have hord1 : ord = [w] := by
          refine List.ext_getElem (by simp [h1]) fun i hi1 hi2 ↦ ?_
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0; simp [w, h1]
        refine ⟨m, ?_, ?_, by rw [hm_filt, hord1]⟩
        · have hset : T = ord.toFinset ∪ U := by rw [hT_eq, hord1]; simp
          exact hset ▸ hm_ham
        · simp [hm_map, h1]
      · have hfull := hbridge_prefix (ord.length - 1) (by omega) (by omega) m
          (hT_eq ▸ hm_ham) hm_head
        refine ⟨ord.take (ord.length - 1) ++ m, hfull, ?_, ?_⟩
        · rw [List.map_append, hm_map]
          have htake_map : (ord.take (ord.length - 1)).map (fun x ↦ decide (x ∈ ord)) =
              List.replicate (ord.length - 1) true := by
            refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
            rw [List.getElem_map, List.getElem_replicate]
            exact decide_eq_true (List.mem_of_mem_take (List.getElem_mem _))
          rw [htake_map, List.replicate_zero, List.append_nil]
          have : List.replicate (ord.length - 1) true ++ (true :: List.replicate U.card false) =
              List.replicate ord.length true ++ List.replicate U.card false := by
            rw [show true :: List.replicate U.card false = [true] ++ List.replicate U.card false
              from rfl, ← List.append_assoc, ← List.replicate_one, ← List.replicate_add]
            congr 2; omega
          exact this
        · rw [List.filter_append, hm_filt]
          have htake_filt : (ord.take (ord.length - 1)).filter (fun x ↦ decide (x ∈ ord)) =
              ord.take (ord.length - 1) :=
            List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (List.mem_of_mem_take hx)
          rw [htake_filt]
          refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
          by_cases hlt : i < ord.length - 1
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
          · rw [List.getElem_append_right (by simp; omega)]
            have hi_eq : i = ord.length - 1 := by omega
            simp only [List.length_take, min_eq_left (by omega : ord.length - 1 ≤ ord.length),
              show i - (ord.length - 1) = 0 by omega, List.getElem_singleton]
            dsimp only [w]; congr 1; omega
    · -- Both `1 ≤ p` and `1 ≤ q`: apply `lem:2hull` to `{ord[p - 1], ord[p]} ∪ U`!
      let wL := ord[p - 1]'(by omega)
      let wR := ord[p]'(by omega)
      have hwLR_lt : lineProj a b wL < lineProj a b wR :=
        hord_sort (p - 1) p (by omega) (by omega) (by omega)
      have hwLR_ne : wL ≠ wR := fun h ↦ by rw [h] at hwLR_lt; exact lt_irrefl _ hwLR_lt
      let T : Finset (EuclideanSpace ℝ (Fin 2)) := {wL, wR} ∪ U
      have hT_ge : ∀ x ∈ T, 0 ≤ orient2D a b x := by
        intro x hx; rcases Finset.mem_union.mp hx with h | h
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> exact (hord_line _ (List.getElem_mem _)).ge
        · exact (hU x h).le
      have hwL_hv : wL ∈ hullVertices T := mem_hullVertices_of_orient2D_min_lineProj_extreme hab
        (Finset.mem_union_left _ (by simp)) (hord_line _ (List.getElem_mem _)) hT_ge
        (Or.inl fun x hx hx0 ↦ by
          rcases Finset.mem_union.mp hx with h | h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl
            · exact le_rfl
            · exact hwLR_lt.le
          · linarith [hU x h])
      have hwR_hv : wR ∈ hullVertices T := mem_hullVertices_of_orient2D_min_lineProj_extreme hab
        (Finset.mem_union_left _ (by simp)) (hord_line _ (List.getElem_mem _)) hT_ge
        (Or.inr fun x hx hx0 ↦ by
          rcases Finset.mem_union.mp hx with h | h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl
            · exact hwLR_lt.le
            · exact le_rfl
          · linarith [hU x h])
      obtain ⟨m, hm_max, hm_head, hm_last⟩ :=
        exists_hamiltonianPath_endpoints_of_mem_hullVertices hwL_hv hwR_hv hwLR_ne
      have hm_ham := hm_max.isHamiltonianPathSeq ⟨wL, Finset.mem_union_left _ (by simp)⟩
      have hm_len : m.length = U.card + 2 := by
        have hlen := (isHamiltonianPathSeq_iff.mp hm_ham).2.2
        have hdisj_pair : Disjoint ({wL, wR} : Finset _) U :=
          hdisj_ord_U.mono_left (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
        rw [Finset.card_union_of_disjoint hdisj_pair, Finset.card_pair hwLR_ne] at hlen
        omega
      have hm_map : m.map (fun x ↦ decide (x ∈ ord)) =
          [true] ++ List.replicate U.card false ++ [true] := by
        refine List.ext_getElem (by simp [hm_len]) fun i hi1 hi2 ↦ ?_
        rw [List.getElem_map]
        have hi_m : i < m.length := by simpa using hi1
        by_cases hi0 : i = 0
        · subst hi0
          have hm0 : m[0]'hi_m = wL := by
            have := List.head?_eq_some_head (isHamiltonianPathSeq_iff.mp hm_ham).1
            rw [hm_head, Option.some.injEq] at this
            rw [← List.head_eq_getElem]; exact this.symm
          rw [hm0]; simp [wL, List.getElem_mem]
        · by_cases hil : i = m.length - 1
          · have hml : m[i]'hi_m = wR := by
              have := List.getLast?_eq_some_getLast (isHamiltonianPathSeq_iff.mp hm_ham).1
              rw [hm_last, Option.some.injEq] at this
              rw [List.getLast_eq_getElem] at this
              convert this.symm using 1; congr 1
            rw [hml]
            have hidx : i = U.card + 1 := by omega
            simp [hidx, wR, List.getElem_mem]
          · have hmid_rhs : ([true] ++ List.replicate U.card false ++ [true])[i]'hi2 = false := by
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_replicate]
            rw [hmid_rhs]
            have hnd_m := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hm_ham).2.1).1
            have hx_in : m[i]'hi_m ∈ T :=
              (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hm_ham).2.1).2.1
                _ (List.getElem_mem hi_m)
            have hneL : m[i]'hi_m ≠ wL := by
              intro heq
              have hm0 : m[0]'(by omega) = wL := by
                have := List.head?_eq_some_head (isHamiltonianPathSeq_iff.mp hm_ham).1
                rw [hm_head, Option.some.injEq] at this
                rw [← List.head_eq_getElem]; exact this.symm
              have := (List.Nodup.getElem_inj_iff hnd_m).mp (heq.trans hm0.symm); omega
            have hneR : m[i]'hi_m ≠ wR := by
              intro heq
              have hml : m[m.length - 1]'(by omega) = wR := by
                have := List.getLast?_eq_some_getLast (isHamiltonianPathSeq_iff.mp hm_ham).1
                rw [hm_last, Option.some.injEq] at this
                rw [← List.getLast_eq_getElem]; exact this.symm
              have := (List.Nodup.getElem_inj_iff hnd_m).mp (heq.trans hml.symm); omega
            have hxU : m[i]'hi_m ∈ U := by
              rcases Finset.mem_union.mp hx_in with h | h
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with h1 | h2
                · exact False.elim (hneL h1)
                · exact False.elim (hneR h2)
              · exact h
            exact decide_eq_false fun hxo ↦
              Finset.disjoint_left.mp hdisj_ord_U (List.mem_toFinset.mpr hxo) hxU
      have hm_filt : m.filter (fun x ↦ decide (x ∈ ord)) = [wL, wR] := by
        -- `m = wL :: mid ++ [wR]` where no element of `mid` is in `ord`.
        have hnd_m := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hm_ham).2.1).1
        have hfilt_sub : ∀ x ∈ m, (decide (x ∈ ord) = true) ↔ (x = wL ∨ x = wR) := by
          intro x hx
          rw [decide_eq_true_eq]
          constructor
          · intro hxo
            rcases Finset.mem_union.mp
              ((isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hm_ham).2.1).2.1
                x hx) with h | h
            · simpa using h
            · exact False.elim (Finset.disjoint_left.mp hdisj_ord_U (List.mem_toFinset.mpr hxo) h)
          · rintro (rfl | rfl) <;> exact List.getElem_mem _
        -- Extract `m` as `wL :: init` and `init` ending in `wR`.
        cases m with
        | nil => simp at hm_head
        | cons a rest =>
            simp only [List.head?_cons, Option.some.injEq] at hm_head; subst hm_head
            have hrest_ne : rest ≠ [] := by
              intro h; subst h; simp at hm_len
            have hrest_last : rest.getLast? = some wR := by
              cases rest with
              | nil => exact False.elim (hrest_ne rfl)
              | cons b t => simpa using hm_last
            obtain ⟨mid, hmid_eq⟩ : ∃ mid, rest = mid ++ [wR] := by
              refine ⟨rest.dropLast, ?_⟩
              have h := List.dropLast_append_getLast hrest_ne
              have hl := List.getLast?_eq_some_getLast hrest_ne
              rw [hrest_last, Option.some.injEq] at hl
              rw [← hl] at h; exact h.symm
            rw [hmid_eq, List.filter_cons]
            have hwL_ord : wL ∈ ord := List.getElem_mem _
            simp only [hwL_ord, decide_true, ↓reduceIte, List.filter_append]
            have hmid_nil : mid.filter (fun x ↦ decide (x ∈ ord)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              have hnd' := hnd_m
              rw [hmid_eq, List.nodup_cons, List.nodup_append] at hnd'
              have hneL : x ≠ wL := fun h ↦ hnd'.1 (List.mem_append_left _ (h ▸ hx))
              have hneR : x ≠ wR := fun h ↦ hnd'.2.2.2 x hx wR (by simp) h
              by_contra htr
              rcases (hfilt_sub x (by simp [hmid_eq, hx])).mp htr with h | h
              · exact hneL h
              · exact hneR h
            simp [hmid_nil, wR, List.getElem_mem]
      -- Step 1: attach left prefix `ord.take (p - 1)` to `m`.
      let ord_pre := ord.take (p + 1)
      have hord_pre_len : ord_pre.length = p + 1 := by simp [ord_pre]; omega
      have hT_pre : T = (ord_pre.drop (p - 1)).toFinset ∪ U := by
        have hdp : ord_pre.drop (p - 1) = [wL, wR] := by
          refine List.ext_getElem (by simp [hord_pre_len]; omega) fun i hi1 hi2 ↦ ?_
          have hi2' : i < 2 := by simpa using hi2
          rw [List.getElem_drop, List.getElem_take]
          interval_cases i
          · simp [wL]
          · simp [wR]; congr 1; omega
        simp [T, hdp]
      -- Attach prefix `ord.take (p - 1)` and suffix `ord.drop (p + 1)` using bridges!
      have hstep1 : ∃ m1 : List (EuclideanSpace ℝ (Fin 2)),
          IsHamiltonianPathSeq ((ord.take (p + 1)).toFinset ∪ U) m1 ∧
          m1.getLast? = some wR ∧
          m1.map (fun x ↦ decide (x ∈ ord)) =
            List.replicate p true ++ List.replicate U.card false ++ [true] ∧
          m1.filter (fun x ↦ decide (x ∈ ord)) = ord.take (p + 1) := by
        by_cases hp1 : p = 1
        · subst hp1
          have htake2 : ord.take 2 = [wL, wR] := by
            refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
            have hi2' : i < 2 := by simpa using hi2
            rw [List.getElem_take]; interval_cases i <;> rfl
          have hset : T = (ord.take 2).toFinset ∪ U := by simp [T, htake2]
          refine ⟨m, hset ▸ hm_ham, hm_last, by simpa using hm_map, by rw [hm_filt, htake2]⟩
        · -- Bridge `ord.take (p - 1)` onto `m`!
          have hpre_nc : IsNoncrossingPathSeq (ord.take (p - 1)).toFinset (ord.take (p - 1)) :=
            isNoncrossingPathSeq_of_line_order hab
              (fun x hx ↦ hord_line x (List.mem_of_mem_take hx))
              (fun i j hi hj hij ↦ by
                rw [List.length_take] at hi hj; rw [List.getElem_take, List.getElem_take]
                exact hord_sort i j (by omega) (by omega) hij)
          let wP := ord[p - 2]'(by omega)
          have hpre_last : (ord.take (p - 1)).getLast? = some wP := by
            have hne : ord.take (p - 1) ≠ [] := by
              intro h; have := congrArg List.length h
              rw [List.length_take, min_eq_left (by omega)] at this; simp at this; omega
            rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem,
              List.getElem_take]
            congr 1; simp; omega
          have hwPL_lt : lineProj a b wP < lineProj a b wL :=
            hord_sort (p - 2) (p - 1) (by omega) (by omega) (by omega)
          have hch1 : ∀ z ∈ convexHull ℝ ((ord.take (p - 1)).toFinset : Set _),
              orient2D a b z = 0 ∧ lineProj a b z ≤ lineProj a b wP := by
            intro z hz
            have h1 : ∀ z ∈ convexHull ℝ ((ord.take (p - 1)).toFinset : Set _),
                orient2D a b z ≤ 0 :=
              convexHull_min (fun x hx ↦ (hord_line x (List.mem_of_mem_take (List.mem_toFinset.mp
                (Finset.mem_coe.mp hx)))).le) (convex_orient2D_nonpos a b)
            have h2 : ∀ z ∈ convexHull ℝ ((ord.take (p - 1)).toFinset : Set _),
                0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b z ≤ lineProj a b wP) :=
              convexHull_min (fun x hx ↦ by
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem
                  (List.mem_toFinset.mp (Finset.mem_coe.mp hx))
                rw [List.length_take] at hi; rw [List.getElem_take]
                refine Or.inr ⟨hord_line _ (List.getElem_mem (by omega)), ?_⟩
                rcases lt_or_eq_of_le (show i ≤ p - 2 by omega) with hlt | rfl
                · exact (hord_sort i (p - 2) (by omega) (by omega) hlt).le
                · exact le_rfl)
                (convex_orient2D_nonneg_lineProj_le a b (lineProj a b wP))
            rcases h2 z hz with hgt | hdone
            · linarith [h1 z hz]
            · exact hdone
          have hch2 : ∀ z ∈ convexHull ℝ (T : Set _),
              0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b wL ≤ lineProj a b z) :=
            convexHull_min (fun x hx ↦ by
              rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with rfl | rfl
                · exact Or.inr ⟨hord_line _ (List.getElem_mem _), le_rfl⟩
                · exact Or.inr ⟨hord_line _ (List.getElem_mem _), hwLR_lt.le⟩
              · exact Or.inl (hU x h))
              (convex_orient2D_nonneg_lineProj_ge a b (lineProj a b wL))
          have hdisj_ch : Disjoint (convexHull ℝ ((ord.take (p - 1)).toFinset : Set _))
              (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) := by
            rw [Set.disjoint_left]; intro z hz1 hz2
            obtain ⟨h0, hle⟩ := hch1 z hz1
            rcases hch2 z hz2 with hpos | ⟨_, hge⟩ <;> linarith
          have hseg1 : segment ℝ wP wL ∩ convexHull ℝ ((ord.take (p - 1)).toFinset : Set _) ⊆
              {wP} := by
            intro z ⟨⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩, hz1⟩
            rw [← hcomb] at hz1 ⊢
            obtain ⟨h0, hle⟩ := hch1 _ hz1
            have htw : t₁ * lineProj a b wP + t₂ * lineProj a b wP = lineProj a b wP := by
              linear_combination lineProj a b wP * hsum
            have hpeq : lineProj a b (t₁ • wP + t₂ • wL) = lineProj a b wP := by
              rw [lineProj_combo a b wP wL hsum] at hle ⊢; nlinarith
            exact Set.mem_singleton_iff.mpr (eq_of_orient2D_zero_of_lineProj_eq hab h0
              (hord_line _ (List.getElem_mem _)) hpeq)
          have hseg2 : segment ℝ wP wL ∩ convexHull ℝ (T : Set _) ⊆ {wL} := by
            intro z ⟨⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩, hz2⟩
            rw [← hcomb] at hz2 ⊢
            have h0 : orient2D a b (t₁ • wP + t₂ • wL) = 0 := by
              rw [orient2D_combo a b wP wL hsum, hord_line _ (List.getElem_mem _),
                hord_line _ (List.getElem_mem _)]; ring
            rcases hch2 _ hz2 with hpos | ⟨_, hge⟩
            · linarith
            · have htw : t₁ * lineProj a b wL + t₂ * lineProj a b wL = lineProj a b wL := by
                linear_combination lineProj a b wL * hsum
              have hpeq : lineProj a b (t₁ • wP + t₂ • wL) = lineProj a b wL := by
                rw [lineProj_combo a b wP wL hsum] at hge ⊢; nlinarith
              exact Set.mem_singleton_iff.mpr (eq_of_orient2D_zero_of_lineProj_eq hab h0
                (hord_line _ (List.getElem_mem _)) hpeq)
          have hnc1 := isNoncrossingPathSeq_append_bridge hpre_nc
            (isHamiltonianPathSeq_iff.mp hm_ham).2.1 hpre_last hm_head hdisj_ch hseg1 hseg2
          have hunion1 : (ord.take (p - 1)).toFinset ∪ T = (ord.take (p + 1)).toFinset ∪ U := by
            rw [hT_pre, ← Finset.union_assoc]
            congr 1; ext x
            simp only [Finset.mem_union, List.mem_toFinset, ord_pre]
            rw [← List.mem_append]
            have htake_eq : ord.take (p - 1) ++ (ord.take (p + 1)).drop (p - 1) =
                ord.take (p + 1) := by
              have hsub : ord.take (p - 1) = (ord.take (p + 1)).take (p - 1) := by
                rw [List.take_take, min_eq_left (by omega)]
              rw [hsub, List.take_append_drop]
            rw [htake_eq]
          rw [hunion1] at hnc1
          have hlen1 : (ord.take (p - 1) ++ m).length = ((ord.take (p + 1)).toFinset ∪ U).card := by
            rw [List.length_append, List.length_take, min_eq_left (by omega), hm_len]
            have hdisj_t : Disjoint (ord.take (p + 1)).toFinset U :=
              hdisj_ord_U.mono_left (fun x hx ↦ List.mem_toFinset.mpr
                (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
            rw [Finset.card_union_of_disjoint hdisj_t,
              List.toFinset_card_of_nodup (hord_nd.sublist (List.take_sublist _ ord)),
              List.length_take, min_eq_left (by omega)]
            omega
          refine ⟨ord.take (p - 1) ++ m,
            isHamiltonianPathSeq_iff.mpr
              ⟨by simp [(isHamiltonianPathSeq_iff.mp hm_ham).1], hnc1, hlen1⟩, ?_, ?_, ?_⟩
          · rw [List.getLast?_append_of_ne_nil _ (isHamiltonianPathSeq_iff.mp hm_ham).1]
            exact hm_last
          · rw [List.map_append, hm_map]
            have htm : (ord.take (p - 1)).map (fun x ↦ decide (x ∈ ord)) =
                List.replicate (p - 1) true := by
              refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
              rw [List.getElem_map, List.getElem_replicate]
              exact decide_eq_true (List.mem_of_mem_take (List.getElem_mem _))
            rw [htm, ← List.append_assoc, ← List.append_assoc, ← List.replicate_one,
              ← List.replicate_add]
            congr 3; omega
          · rw [List.filter_append, hm_filt]
            have htf : (ord.take (p - 1)).filter (fun x ↦ decide (x ∈ ord)) =
                ord.take (p - 1) :=
              List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (List.mem_of_mem_take hx)
            rw [htf]
            refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
            rw [List.length_take] at hi2
            rw [List.getElem_take]
            by_cases hlt : i < p - 1
            · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            · rw [List.getElem_append_right (by simp; omega)]
              have : i = p - 1 ∨ i = p := by omega
              rcases this with hi_eq | hi_eq
              · simp [hi_eq, min_eq_left (by omega : p - 1 ≤ ord.length), wL]
              · simp [hi_eq, min_eq_left (by omega : p - 1 ≤ ord.length),
                  show p - (p - 1) = 1 by omega, wR]
      obtain ⟨m1, hm1_ham, hm1_last, hm1_map, hm1_filt⟩ := hstep1
      -- Step 2: attach right suffix `ord.drop (p + 1)` if `q ≥ 2`!
      by_cases hq1 : q = 1
      · have htake_all : ord.take (p + 1) = ord := List.take_of_length_le (by omega)
        rw [htake_all] at hm1_ham hm1_filt
        refine ⟨m1, hm1_ham, ?_, hm1_filt⟩
        simpa [hq1] using hm1_map
      · have hfull := hbridge_suffix (p + 1) (by omega) (by omega) m1 hm1_ham
          (by convert hm1_last using 2; congr 1)
        refine ⟨m1 ++ ord.drop (p + 1), hfull, ?_, ?_⟩
        · rw [List.map_append, hm1_map]
          have hdm : (ord.drop (p + 1)).map (fun x ↦ decide (x ∈ ord)) =
              List.replicate (q - 1) true := by
            refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
            rw [List.getElem_map, List.getElem_replicate]
            exact decide_eq_true (List.mem_of_mem_drop (List.getElem_mem _))
          rw [hdm, List.append_assoc]
          congr 1
          rw [← List.replicate_one, ← List.replicate_add]
          congr 1; omega
        · rw [List.filter_append, hm1_filt]
          have hdf : (ord.drop (p + 1)).filter (fun x ↦ decide (x ∈ ord)) = ord.drop (p + 1) :=
            List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (List.mem_of_mem_drop hx)
          rw [hdf, List.take_append_drop]

/-- **Master `010`-Avoiding Realization Theorem** (core of Lemma `lem:1side`):
For any finite point set `ord.toFinset ∪ U` with `ord` strictly ordered along line `a → b`
(`1 ≤ ord.length`) and `U` strictly in the open halfplane `0 < orient2D a b`, every `010`-avoiding
binary sequence `σ` with `σ.count true = ord.length` and `σ.count false = U.card` is realized by a
non-crossing Hamiltonian path sequence `l` visiting `ord` in exact `ord` order with binary
signature `σ`. -/
theorem exists_hamPath_of_zeroOneZeroAvoiding
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {ord : List (EuclideanSpace ℝ (Fin 2))} (hord_pos : 1 ≤ ord.length)
    (hord_line : ∀ x ∈ ord, orient2D a b x = 0)
    (hord_sort : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
      i < j → lineProj a b ord[i] < lineProj a b ord[j])
    {U : Finset (EuclideanSpace ℝ (Fin 2))} (hU : ∀ u ∈ U, 0 < orient2D a b u)
    {σ : List Bool} (hσ : IsZeroOneZeroAvoiding σ)
    (hσ_t : σ.count true = ord.length) (hσ_f : σ.count false = U.card) :
    ∃ l : List (EuclideanSpace ℝ (Fin 2)),
      IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
      l.map (fun x ↦ decide (x ∈ ord)) = σ ∧
      l.filter (fun x ↦ decide (x ∈ ord)) = ord := by
  classical
  -- Strong induction on `m = U.card`.
  suffices h : ∀ (m : ℕ) (ord : List (EuclideanSpace ℝ (Fin 2)))
      (U : Finset (EuclideanSpace ℝ (Fin 2))) (σ : List Bool),
      U.card = m → 1 ≤ ord.length → (∀ x ∈ ord, orient2D a b x = 0) →
      (∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
        i < j → lineProj a b ord[i] < lineProj a b ord[j]) →
      (∀ u ∈ U, 0 < orient2D a b u) → IsZeroOneZeroAvoiding σ →
      σ.count true = ord.length → σ.count false = U.card →
      ∃ l : List (EuclideanSpace ℝ (Fin 2)),
        IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
        l.map (fun x ↦ decide (x ∈ ord)) = σ ∧
        l.filter (fun x ↦ decide (x ∈ ord)) = ord by
    exact h U.card ord U σ rfl hord_pos hord_line hord_sort hU hσ hσ_t hσ_f
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro ord U σ hm hord_pos hord_line hord_sort hU hσ hσ_t hσ_f
      have hσ_len : σ.length = ord.length + U.card := by
        have hlen_bool : ∀ (s : List Bool), s.length = s.count true + s.count false := by
          intro s; induction s with
          | nil => simp
          | cons b t ihs => cases b <;> simp <;> omega
        rw [hlen_bool σ, hσ_t, hσ_f]
      have hord_nd : ord.Nodup :=
        (isNoncrossingPathSeq_iff.mp (isNoncrossingPathSeq_of_line_order hab hord_line hord_sort)).1
      have hdisj_ord_U : Disjoint ord.toFinset U := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        linarith [hord_line x (List.mem_toFinset.mp hx₁), hU x hx₂]
      by_cases hm0 : m = 0
      · -- Case 1: `U = ∅`, so `l = ord`.
        have hU_empty : U = ∅ := Finset.card_eq_zero.mp (hm.trans hm0)
        subst hU_empty
        have hσ_all : σ = List.replicate ord.length true := by
          refine List.ext_getElem (by simp [hσ_len]) fun i hi1 hi2 ↦ ?_
          rw [List.getElem_replicate]
          cases hb : σ[i]'hi1 with
          | true => rfl
          | false =>
              have hmemf : false ∈ σ := hb ▸ List.getElem_mem hi1
              have hpos : 0 < σ.count false := List.count_pos_iff.mpr hmemf
              simp at hσ_f; omega
        refine ⟨ord, isHamiltonianPathSeq_iff.mpr ⟨by intro h; simp [h] at hord_pos,
          by simpa using isNoncrossingPathSeq_of_line_order hab hord_line hord_sort,
          by simp [List.toFinset_card_of_nodup hord_nd]⟩, ?_, ?_⟩
        · rw [hσ_all]
          refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
          rw [List.getElem_map, List.getElem_replicate]
          exact decide_eq_true (List.getElem_mem _)
        · exact List.filter_eq_self.mpr fun x hx ↦ decide_eq_true hx
      · -- `m ≥ 1`: check if `σ` splits at a `false, true, true` transition with a later `false`.
        have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
        -- Find the first index of `false` in `σ` (`i0`), and check if there is a `true` after `i0`
        -- followed by another `false`!
        by_cases hsplit : ∃ (j : ℕ) (hj : j + 1 < σ.length),
            σ[j]'(by omega) = true ∧ σ[j + 1]'hj = true ∧
            0 < (σ.take (j + 1)).count false ∧ 0 < (σ.drop (j + 1)).count false
        · obtain ⟨j, hj, hσj, hσj1, hcf1, hcf2⟩ := hsplit
          let σ₁ := σ.take (j + 1)
          let σ₂ := σ.drop (j + 1)
          have hσ_app : σ₁ ++ σ₂ = σ := List.take_append_drop (j + 1) σ
          have hσ₁_av : IsZeroOneZeroAvoiding σ₁ := by
            rw [isZeroOneZeroAvoiding_iff]
            intro i hi
            rw [List.length_take] at hi
            simp only [σ₁, List.getElem_take]
            exact isZeroOneZeroAvoiding_iff.mp hσ i (by omega)
          have hσ₂_av : IsZeroOneZeroAvoiding σ₂ := by
            rw [isZeroOneZeroAvoiding_iff]
            intro i hi
            rw [List.length_drop] at hi
            simp only [σ₂, List.getElem_drop]
            have := isZeroOneZeroAvoiding_iff.mp hσ (j + 1 + i) (by omega)
            simpa [Nat.add_assoc] using this
          have ht_sum : σ₁.count true + σ₂.count true = ord.length := by
            rw [← List.count_append, hσ_app, hσ_t]
          have hf_sum : σ₁.count false + σ₂.count false = U.card := by
            rw [← List.count_append, hσ_app, hσ_f]
          have ht1_pos : 1 ≤ σ₁.count true := by
            refine List.count_pos_iff.mpr ?_
            rw [← hσj]
            exact List.mem_iff_getElem.mpr ⟨j, by simp [σ₁]; omega, by simp [σ₁]⟩
          have ht2_pos : 1 ≤ σ₂.count true := by
            refine List.count_pos_iff.mpr ?_
            rw [← hσj1]
            exact List.mem_iff_getElem.mpr ⟨0, by simp [σ₂]; omega, by simp [σ₂]⟩
          let c := σ₁.count true
          let ord₁ := ord.take c
          let ord₂ := ord.drop c
          have hc_pos : 1 ≤ c := ht1_pos
          have hc_lt : c < ord.length := by omega
          have hord₁_len : ord₁.length = c := by simp [ord₁]; omega
          have hord₂_len : ord₂.length = ord.length - c := by simp [ord₂]
          let w₁ := ord[c - 1]'(by omega)
          let w₂ := ord[c]'hc_lt
          have hcf1' : 0 < σ₁.count false := hcf1
          have hcf2' : 0 < σ₂.count false := hcf2
          obtain ⟨U₁, U₂, s, y₀, hU12_un, hU12_disj, hU1_card, hy₀_pos, hU1_cut, hU2_cut, _⟩ :=
            exists_radial_split (p := w₁) hab hU hcf1' (by omega)
          have hU2_card : U₂.card = σ₂.count false := by
            have := Finset.card_union_of_disjoint hU12_disj
            rw [hU12_un, hU1_card] at this; omega
          have hU1_lt : U₁.card < m := by omega
          have hU2_lt : U₂.card < m := by omega
          obtain ⟨l₁, hl₁_ham, hl₁_map, hl₁_filt⟩ := ih U₁.card hU1_lt ord₁ U₁ σ₁ rfl
            (by omega) (fun x hx ↦ hord_line x (List.mem_of_mem_take hx))
            (fun i k hi hk hik ↦ by
              rw [List.length_take] at hi hk; rw [List.getElem_take, List.getElem_take]
              exact hord_sort i k (by omega) (by omega) hik)
            (fun u hu ↦ hU u (hU12_un ▸ Finset.mem_union_left _ hu)) hσ₁_av
            (by rw [hord₁_len]) hU1_card.symm
          obtain ⟨l₂, hl₂_ham, hl₂_map, hl₂_filt⟩ := ih U₂.card hU2_lt ord₂ U₂ σ₂ rfl
            (by omega) (fun x hx ↦ hord_line x (List.mem_of_mem_drop hx))
            (fun i k hi hk hik ↦ by
              rw [List.length_drop] at hi hk; rw [List.getElem_drop, List.getElem_drop]
              exact hord_sort (c + i) (c + k) (by omega) (by omega) (by omega))
            (fun u hu ↦ hU u (hU12_un ▸ Finset.mem_union_right _ hu)) hσ₂_av
            (by rw [hord₂_len]; omega) hU2_card.symm
          -- Deduce `l₁.getLast? = some w₁` and `l₂.head? = some w₂` from `map` & `filter`!
          have hl₁_last : l₁.getLast? = some w₁ := by
            have hlast_t : (l₁.map (fun x ↦ decide (x ∈ ord₁))).getLast? = some true := by
              rw [hl₁_map, List.getLast?_eq_some_getLast (by
                intro h
                have hlen0 : σ₁.length = 0 := by rw [h]; rfl
                dsimp only [σ₁] at hlen0
                rw [List.length_take] at hlen0; omega),
                Option.some.injEq, List.getLast_eq_getElem]
              simp only [σ₁, List.length_take, min_eq_left (by omega : j + 1 ≤ σ.length),
                List.getElem_take, Nat.add_sub_cancel]
              exact hσj
            have hlast_in : l₁.getLast (isHamiltonianPathSeq_iff.mp hl₁_ham).1 ∈ ord₁ := by
              have hne_map : l₁.map (fun x ↦ decide (x ∈ ord₁)) ≠ [] := by
                simp [(isHamiltonianPathSeq_iff.mp hl₁_ham).1]
              have := List.getLast?_eq_some_getLast hne_map
              rw [hlast_t, Option.some.injEq, List.getLast_map] at this
              exact of_decide_eq_true this.symm
            have hfilt_last : (l₁.filter (fun x ↦ decide (x ∈ ord₁))).getLast? =
                some (l₁.getLast (isHamiltonianPathSeq_iff.mp hl₁_ham).1) := by
              have hsp := List.dropLast_append_getLast (isHamiltonianPathSeq_iff.mp hl₁_ham).1
              conv_lhs => rw [← hsp, List.filter_append]
              simp [decide_eq_true hlast_in]
            rw [hl₁_filt] at hfilt_last
            have hord₁_last : ord₁.getLast? = some w₁ := by
              have hne : ord₁ ≠ [] := by intro h; simp [h] at hord₁_len; omega
              rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem,
                List.getElem_take]
              dsimp only [w₁]; congr 1; omega
            rw [hord₁_last, Option.some.injEq] at hfilt_last
            rw [List.getLast?_eq_some_getLast (isHamiltonianPathSeq_iff.mp hl₁_ham).1,
              Option.some.injEq, hfilt_last]
          have hl₂_head : l₂.head? = some w₂ := by
            have hhead_t : (l₂.map (fun x ↦ decide (x ∈ ord₂))).head? = some true := by
              rw [hl₂_map, List.head?_eq_some_head (by intro h; simp [σ₂] at h; omega),
                Option.some.injEq, List.head_eq_getElem, List.getElem_drop]
              simpa using hσj1
            have hhead_in : l₂.head (isHamiltonianPathSeq_iff.mp hl₂_ham).1 ∈ ord₂ := by
              have := List.head?_eq_some_head (by simp [(isHamiltonianPathSeq_iff.mp hl₂_ham).1] :
                l₂.map (fun x ↦ decide (x ∈ ord₂)) ≠ [])
              rw [hhead_t, Option.some.injEq, List.head_map] at this
              exact of_decide_eq_true this.symm
            have hfilt_head : (l₂.filter (fun x ↦ decide (x ∈ ord₂))).head? =
                some (l₂.head (isHamiltonianPathSeq_iff.mp hl₂_ham).1) := by
              cases l₂ with
              | nil => exact False.elim ((isHamiltonianPathSeq_iff.mp hl₂_ham).1 rfl)
              | cons a t =>
                  simp only [List.head_cons] at hhead_in
                  simp [hhead_in]
            rw [hl₂_filt] at hfilt_head
            have hord₂_head : ord₂.head? = some w₂ := by
              have hne : ord₂ ≠ [] := by intro h; simp [h] at hord₂_len; omega
              rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem,
                List.getElem_drop]
              simp [w₂]
            rw [hord₂_head, Option.some.injEq] at hfilt_head
            rw [List.head?_eq_some_head (isHamiltonianPathSeq_iff.mp hl₂_ham).1, Option.some.injEq,
              hfilt_head]
          -- Verify the 3 bridge separation conditions via `convex_cutFunc_le/ge` and `lineProj`!
          have hch1_cut : ∀ z ∈ convexHull ℝ ((ord₁.toFinset ∪ U₁ : Finset _) : Set _),
              cutFunc a b w₁ s z < 0 ∨ (cutFunc a b w₁ s z = 0 ∧ orient2D a b z ≤ y₀) :=
            convexHull_min (fun x hx ↦ by
              rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxO | hxU
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxO)
                rw [List.length_take] at hi; rw [List.getElem_take]
                have hor0 : orient2D a b (ord[i]'(by omega)) = 0 :=
                  hord_line _ (List.getElem_mem (by omega))
                change cutFunc a b w₁ s _ < 0 ∨ _
                rw [cutFunc_eq, hor0, mul_zero, sub_zero]
                rcases lt_or_eq_of_le (show i ≤ c - 1 by omega) with hlt | rfl
                · exact Or.inl (sub_neg.mpr (hord_sort i (c - 1) (by omega) (by omega) hlt))
                · exact Or.inr ⟨sub_self _, hy₀_pos.le⟩
              · exact hU1_cut x hxU)
              (convex_cutFunc_le a b w₁ s y₀)
          have hch2_cut : ∀ z ∈ convexHull ℝ ((ord₂.toFinset ∪ U₂ : Finset _) : Set _),
              0 < cutFunc a b w₁ s z ∨ (cutFunc a b w₁ s z = 0 ∧ y₀ < orient2D a b z) :=
            convexHull_min (fun x hx ↦ by
              rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxO | hxU
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxO)
                rw [List.length_drop] at hi; rw [List.getElem_drop]
                have hor0 : orient2D a b (ord[c + i]'(by omega)) = 0 :=
                  hord_line _ (List.getElem_mem (by omega))
                change 0 < cutFunc a b w₁ s _ ∨ _
                rw [cutFunc_eq, hor0, mul_zero, sub_zero]
                exact Or.inl (sub_pos.mpr (hord_sort (c - 1) (c + i) (by omega) (by omega)
                  (by omega)))
              · exact hU2_cut x hxU)
              (convex_cutFunc_ge a b w₁ s y₀)
          have hdisj_ch : Disjoint (convexHull ℝ ((ord₁.toFinset ∪ U₁ : Finset _) : Set _))
              (convexHull ℝ (↑(ord₂.toFinset ∪ U₂) : Set (EuclideanSpace ℝ (Fin 2)))) := by
            rw [Set.disjoint_left]; intro z hz1 hz2
            rcases hch1_cut z hz1 with h1 | ⟨h1, hy1⟩ <;>
            rcases hch2_cut z hz2 with h2 | ⟨h2, hy2⟩ <;> linarith
          have hch1_proj : ∀ z ∈ convexHull ℝ ((ord₁.toFinset ∪ U₁ : Finset _) : Set _),
              0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b z ≤ lineProj a b w₁) :=
            convexHull_min (fun x hx ↦ by
              rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxO | hxU
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxO)
                rw [List.length_take] at hi; rw [List.getElem_take]
                refine Or.inr ⟨hord_line _ (List.getElem_mem (by omega)), ?_⟩
                rcases lt_or_eq_of_le (show i ≤ c - 1 by omega) with hlt | rfl
                · exact (hord_sort i (c - 1) (by omega) (by omega) hlt).le
                · exact le_rfl
              · exact Or.inl (hU x (hU12_un ▸ Finset.mem_union_left _ hxU)))
              (convex_orient2D_nonneg_lineProj_le a b (lineProj a b w₁))
          have hch2_proj : ∀ z ∈ convexHull ℝ ((ord₂.toFinset ∪ U₂ : Finset _) : Set _),
              0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b w₂ ≤ lineProj a b z) :=
            convexHull_min (fun x hx ↦ by
              rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxO | hxU
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxO)
                rw [List.length_drop] at hi; rw [List.getElem_drop]
                refine Or.inr ⟨hord_line _ (List.getElem_mem (by omega)), ?_⟩
                by_cases hi0 : i = 0
                · subst hi0; simp [w₂]
                · exact (hord_sort c (c + i) hc_lt (by omega) (by omega)).le
              · exact Or.inl (hU x (hU12_un ▸ Finset.mem_union_right _ hxU)))
              (convex_orient2D_nonneg_lineProj_ge a b (lineProj a b w₂))
          have hw_lt : lineProj a b w₁ < lineProj a b w₂ :=
            hord_sort (c - 1) c (by omega) hc_lt (by omega)
          have hseg1 : segment ℝ w₁ w₂ ∩
              convexHull ℝ ((ord₁.toFinset ∪ U₁ : Finset _) : Set _) ⊆ {w₁} := by
            intro z ⟨⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩, hz1⟩
            rw [← hcomb] at hz1 ⊢
            have h0 : orient2D a b (t₁ • w₁ + t₂ • w₂) = 0 := by
              rw [orient2D_combo a b w₁ w₂ hsum, hord_line _ (List.getElem_mem _),
                hord_line _ (List.getElem_mem _)]; ring
            rcases hch1_proj _ hz1 with hpos | ⟨_, hle⟩
            · linarith
            · have htw : t₁ * lineProj a b w₁ + t₂ * lineProj a b w₁ = lineProj a b w₁ := by
                linear_combination lineProj a b w₁ * hsum
              have hpeq : lineProj a b (t₁ • w₁ + t₂ • w₂) = lineProj a b w₁ := by
                rw [lineProj_combo a b w₁ w₂ hsum] at hle ⊢; nlinarith
              exact Set.mem_singleton_iff.mpr (eq_of_orient2D_zero_of_lineProj_eq hab h0
                (hord_line _ (List.getElem_mem _)) hpeq)
          have hseg2 : segment ℝ w₁ w₂ ∩
              convexHull ℝ ((ord₂.toFinset ∪ U₂ : Finset _) : Set _) ⊆ {w₂} := by
            intro z ⟨⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩, hz2⟩
            rw [← hcomb] at hz2 ⊢
            have h0 : orient2D a b (t₁ • w₁ + t₂ • w₂) = 0 := by
              rw [orient2D_combo a b w₁ w₂ hsum, hord_line _ (List.getElem_mem _),
                hord_line _ (List.getElem_mem _)]; ring
            rcases hch2_proj _ hz2 with hpos | ⟨_, hge⟩
            · linarith
            · have htw : t₁ * lineProj a b w₂ + t₂ * lineProj a b w₂ = lineProj a b w₂ := by
                linear_combination lineProj a b w₂ * hsum
              have hpeq : lineProj a b (t₁ • w₁ + t₂ • w₂) = lineProj a b w₂ := by
                rw [lineProj_combo a b w₁ w₂ hsum] at hge ⊢; nlinarith
              exact Set.mem_singleton_iff.mpr (eq_of_orient2D_zero_of_lineProj_eq hab h0
                (hord_line _ (List.getElem_mem _)) hpeq)
          have hnc_app :=
            isNoncrossingPathSeq_append_bridge (isHamiltonianPathSeq_iff.mp hl₁_ham).2.1
              (isHamiltonianPathSeq_iff.mp hl₂_ham).2.1 hl₁_last hl₂_head hdisj_ch hseg1 hseg2
          have hunion : (ord₁.toFinset ∪ U₁) ∪ (ord₂.toFinset ∪ U₂) = ord.toFinset ∪ U := by
            rw [← hU12_un]
            ext x; simp only [Finset.mem_union, List.mem_toFinset, ord₁, ord₂]
            constructor
            · rintro ((h | h) | (h | h))
              · exact Or.inl (List.mem_of_mem_take h)
              · exact Or.inr (Or.inl h)
              · exact Or.inl (List.mem_of_mem_drop h)
              · exact Or.inr (Or.inr h)
            · rintro (h | (h | h))
              · rw [← List.take_append_drop c ord, List.mem_append] at h
                rcases h with ht | hd
                · exact Or.inl (Or.inl ht)
                · exact Or.inr (Or.inl hd)
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inr h)
          rw [hunion] at hnc_app
          have hlen_app : (l₁ ++ l₂).length = (ord.toFinset ∪ U).card := by
            rw [List.length_append, (isHamiltonianPathSeq_iff.mp hl₁_ham).2.2,
              (isHamiltonianPathSeq_iff.mp hl₂_ham).2.2]
            have hd1 : Disjoint ord₁.toFinset U₁ := hdisj_ord_U.mono
              (fun x hx ↦ List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
              (hU12_un ▸ Finset.subset_union_left)
            have hd2 : Disjoint ord₂.toFinset U₂ := hdisj_ord_U.mono
              (fun x hx ↦ List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hx)))
              (hU12_un ▸ Finset.subset_union_right)
            rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
              Finset.card_union_of_disjoint hdisj_ord_U,
              List.toFinset_card_of_nodup (hord_nd.sublist (List.take_sublist _ _)),
              List.toFinset_card_of_nodup (hord_nd.sublist (List.drop_sublist _ _)),
              List.toFinset_card_of_nodup hord_nd, hord₁_len, hord₂_len, hU1_card, hU2_card]
            omega
          -- Check `map` and `filter` agree on `l₁` and `l₂` since `U₁, U₂` are disjoint from `ord`.
          have hpred1 : ∀ x ∈ l₁, decide (x ∈ ord) = decide (x ∈ ord₁) := by
            intro x hx
            have hx1 : x ∈ ord₁.toFinset ∪ U₁ :=
              (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl₁_ham).2.1).2.1 x hx
            rcases Finset.mem_union.mp hx1 with h | h
            · have hm1 := List.mem_toFinset.mp h
              rw [decide_eq_true (List.mem_of_mem_take hm1), decide_eq_true hm1]
            · have hnot : x ∉ ord := fun ho ↦ Finset.disjoint_left.mp hdisj_ord_U
                (List.mem_toFinset.mpr ho) (hU12_un ▸ Finset.mem_union_left _ h)
              have hnot1 : x ∉ ord₁ := fun ho ↦ hnot (List.mem_of_mem_take ho)
              rw [decide_eq_false hnot, decide_eq_false hnot1]
          have hpred2 : ∀ x ∈ l₂, decide (x ∈ ord) = decide (x ∈ ord₂) := by
            intro x hx
            have hx2 : x ∈ ord₂.toFinset ∪ U₂ :=
              (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl₂_ham).2.1).2.1 x hx
            rcases Finset.mem_union.mp hx2 with h | h
            · have hm2 := List.mem_toFinset.mp h
              rw [decide_eq_true (List.mem_of_mem_drop hm2), decide_eq_true hm2]
            · have hnot : x ∉ ord := fun ho ↦ Finset.disjoint_left.mp hdisj_ord_U
                (List.mem_toFinset.mpr ho) (hU12_un ▸ Finset.mem_union_right _ h)
              have hnot2 : x ∉ ord₂ := fun ho ↦ hnot (List.mem_of_mem_drop ho)
              rw [decide_eq_false hnot, decide_eq_false hnot2]
          refine ⟨l₁ ++ l₂, isHamiltonianPathSeq_iff.mpr
            ⟨by simp [(isHamiltonianPathSeq_iff.mp hl₁_ham).1], hnc_app, hlen_app⟩, ?_, ?_⟩
          · rw [List.map_append, List.map_congr_left hpred1, List.map_congr_left hpred2,
              hl₁_map, hl₂_map, hσ_app]
          · rw [List.filter_append, List.filter_congr (fun x hx ↦ hpred1 x hx),
              List.filter_congr (fun x hx ↦ hpred2 x hx), hl₁_filt, hl₂_filt,
              List.take_append_drop]
        · -- Case 2: No split exists, so `σ` has a SINGLE contiguous block of `false`s!
          push Not at hsplit
          -- Let `p` be the index of the first `false` in `σ`, and `q = ord.length - p`.
          have hex_f : ∃ i : ℕ, ∃ (hi : i < σ.length), σ[i] = false := by
            have hmemf : false ∈ σ := List.count_pos_iff.mp (by omega)
            obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmemf
            exact ⟨i, hi, heq⟩
          let p := Nat.find hex_f
          have hp_spec : ∃ (hi : p < σ.length), σ[p] = false := Nat.find_spec hex_f
          have hp_lt : p < σ.length := hp_spec.1
          have hp_false : σ[p]'hp_lt = false := hp_spec.2
          have hp_before : ∀ (i : ℕ) (hi : i < p), σ[i]'(by omega) = true := by
            intro i hi
            cases hb : σ[i]'(by omega) with
            | true => rfl
            | false => exact False.elim (Nat.find_min hex_f hi ⟨by omega, hb⟩)
          -- Show NO `true` after `p` can be followed by a `false`!
          have hno_tf : ∀ (r s : ℕ) (hr : p < r) (hrs : r < s) (hs : s < σ.length),
              σ[r]'(by omega) = true → σ[s]'hs ≠ false := by
            intro r s hr hrs hs hσr hσs
            -- Let `j` be the FIRST index `> p` with `σ[j] = true` (so `j ≤ r < s` and `σ[j - 1] =
            -- false`!).
            have hex_t : ∃ k : ℕ, p < k ∧ ∃ (hk : k < σ.length), σ[k] = true :=
              ⟨r, hr, by omega, hσr⟩
            let j := Nat.find hex_t
            obtain ⟨hj_gt, hj_lt, hσj⟩ := Nat.find_spec hex_t
            have hj_le : j ≤ r := Nat.find_min' hex_t ⟨hr, by omega, hσr⟩
            have hprev_f : σ[j - 1]'(by omega) = false := by
              by_cases h1 : j - 1 = p
              · convert hp_false using 1; congr 1
              · cases hb : σ[j - 1]'(by omega) with
                | false => rfl
                | true =>
                    exact False.elim (Nat.find_min hex_t (by omega : j - 1 < j)
                      ⟨by omega, by omega, hb⟩)
            -- By `010`-avoidance, since `j < s < σ.length` and `σ[j - 1] = false, σ[j] = true`,
            -- we MUST have `σ[j + 1] = true`!
            have hj1_lt : j + 1 < σ.length := by omega
            have hσj1 : σ[j + 1]'hj1_lt = true := by
              cases hb : σ[j + 1]'hj1_lt with
              | true => rfl
              | false =>
                  have hbad := isZeroOneZeroAvoiding_iff.mp hσ (j - 1) (by omega)
                  have e1 : σ[j - 1]'(by omega) = false := hprev_f
                  have e2 : σ[j - 1 + 1]'(by omega) = true := by convert hσj using 1; congr 1; omega
                  have e3 : σ[j - 1 + 2]'(by omega) = false := by convert hb using 1; congr 1; omega
                  exact False.elim (hbad ⟨e1, e2, e3⟩)
            have hcf1 : 0 < (σ.take (j + 1)).count false := List.count_pos_iff.mpr
              (List.mem_iff_getElem.mpr ⟨p, by simp; omega, by simp [hp_false]⟩)
            have hcf2 : 0 < (σ.drop (j + 1)).count false := List.count_pos_iff.mpr
              (List.mem_iff_getElem.mpr ⟨s - (j + 1), by simp; omega, by
                rw [List.getElem_drop]
                have hne_s : j + 1 ≠ s := by
                  intro h
                  have heq : σ[j + 1]'hj1_lt = σ[s]'hs := by congr 1
                  rw [hσj1, hσs] at heq; simp at heq
                have : j + 1 + (s - (j + 1)) = s := by omega
                convert hσs using 1; congr 1⟩)
            have hzero := hsplit j hj1_lt hσj hσj1 hcf1
            omega
          -- Therefore `σ = replicate p true ++ replicate U.card false ++ replicate (ord.length - p)
          -- true`!
          have hp_le_ord : p ≤ ord.length := by
            have h1 : p ≤ (σ.take p).count true := by
              have heq : σ.take p = List.replicate p true := by
                refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
                rw [List.getElem_take,
                  List.getElem_replicate]; exact hp_before i (by simp at hi2; omega)
              rw [heq]; simp
            have h2 : (σ.take p).count true ≤ σ.count true := by
              have := List.count_append (a := true) (l₁ := σ.take p) (l₂ := σ.drop p)
              rw [List.take_append_drop] at this; omega
            omega
          have hσ_eq : σ = List.replicate p true ++ List.replicate U.card false ++
              List.replicate (ord.length - p) true := by
            -- First prove `∀ i, p ≤ i → i < p + U.card → σ[i] = false`, then `≥ p + U.card → true`!
            have hfalse_block : ∀ (i : ℕ) (hi : i < σ.length),
                σ[i] = false ↔ p ≤ i ∧ i < p + U.card := by
              -- All `false` indices form a contiguous interval `[p, p + k)`, and its count is
              -- `U.card`.
              let F := (Finset.range σ.length).filter (fun i ↦ σ[i]? = some false)
              have hF_card : F.card = U.card := by
                rw [← hσ_f]
                have hcnt : ∀ (l : List Bool), ((Finset.range l.length).filter
                    (fun i ↦ l[i]? = some false)).card = l.count false := by
                  intro l; induction l with
                  | nil => simp
                  | cons b t ihl =>
                      rw [List.length_cons, List.count_cons]
                      have hsplit_r : Finset.range (t.length + 1) =
                          insert 0 ((Finset.range t.length).image Nat.succ) := by
                        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
                        cases k with
                        | zero => simp
                        | succ k' => simp
                      rw [hsplit_r, Finset.filter_insert]
                      have h0_not : 0 ∉ ((Finset.range t.length).image Nat.succ).filter
                          (fun i ↦ (b :: t)[i]? = some false) := by simp
                      have himg : (((Finset.range t.length).image Nat.succ).filter
                          (fun i ↦ (b :: t)[i]? = some false)).card =
                          ((Finset.range t.length).filter (fun i ↦ t[i]? = some false)).card := by
                        rw [Finset.filter_image,
                          Finset.card_image_of_injective _ Nat.succ_injective]
                        congr 1
                      cases b <;> simp [h0_not, himg, ihl]
                exact hcnt σ
              have hF_sub : F ⊆ Finset.Ico p (p + U.card) := by
                intro i hiF
                have hi_lt : i < σ.length := Finset.mem_range.mp (Finset.mem_filter.mp hiF).1
                have hi_f : σ[i]'hi_lt = false := by
                  have hq := (Finset.mem_filter.mp hiF).2
                  rw [List.getElem?_eq_getElem hi_lt, Option.some.injEq] at hq
                  exact hq
                have hp_le_i : p ≤ i := by
                  by_contra hlt; push Not at hlt
                  have := hp_before i hlt; rw [hi_f] at this; simp at this
                refine Finset.mem_Ico.mpr ⟨hp_le_i, ?_⟩
                by_contra hge; push Not at hge
                -- Every `r` with `p ≤ r ≤ i` has `σ[r] = false` (by `hno_tf`), giving `≥ U.card +
                -- 1` elements in `F`!
                have hIcc_sub : Finset.Icc p i ⊆ F := by
                  intro r hr
                  obtain ⟨hpr, hri⟩ := Finset.mem_Icc.mp hr
                  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
                  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq]
                  by_cases hrp : r = p
                  · subst hrp; exact hp_false
                  · by_cases hri' : r = i
                    · subst hri'; exact hi_f
                    · cases hb : σ[r]'(by omega) with
                      | false => rfl
                      | true => exact False.elim (hno_tf r i (by omega) (by omega) hi_lt hb hi_f)
                have hle := Finset.card_le_card hIcc_sub
                rw [Nat.card_Icc, hF_card] at hle; omega
              have hF_eq : F = Finset.Ico p (p + U.card) :=
                Finset.eq_of_subset_of_card_le hF_sub (by simp [hF_card])
              intro i hi
              have hiff : i ∈ F ↔ σ[i]'hi = false := by
                simp [F, hi]
              rw [← hiff, hF_eq, Finset.mem_Ico]
            refine List.ext_getElem (by simp [hσ_len]; omega) fun i hi1 hi2 ↦ ?_
            by_cases hlt1 : i < p
            · rw [hp_before i hlt1, List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_replicate]
            · by_cases hlt2 : i < p + U.card
              · rw [(hfalse_block i hi1).mpr ⟨by omega, hlt2⟩,
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega), List.getElem_replicate]
              · have htr : σ[i]'hi1 = true := by
                  cases hb : σ[i]'hi1 with
                  | true => rfl
                  | false => exact False.elim (hlt2 ((hfalse_block i hi1).mp hb).2)
                rw [htr, List.getElem_append_right (by simp; omega), List.getElem_replicate]
          rw [hσ_eq]
          exact exists_hamPath_single_block hab hord_pos hord_line hord_sort hU p
            (ord.length - p) (by omega)


end Papers.arxiv_2303_00147
