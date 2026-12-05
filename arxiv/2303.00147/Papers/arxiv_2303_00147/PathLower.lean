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
public import Papers.arxiv_2303_00147.PathUpper
public import Papers.arxiv_2303_00147.PathRadial
public import Papers.arxiv_2303_00147.PathZeroOneZero

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds on Non-Crossing Hamiltonian Paths and Path Equivalence (Sections 3.3–3.4)

Formalizes:
* Prescribed-start `010`-avoiding realization (`exists_hamPath_of_zeroOneZeroAvoiding_start_q`).
* Weak compositions (`weakComps`, `card_weakComps`) and `interleaveZeroBlocks`.
* Lemma `lem:1side` (`choose_le_numNoncrossingHamPaths_of_oneSide`) and its endpoint-pinned
  variants (`choose_le_card_hamPaths_start_leftmost_of_oneSide`,
  `choose_le_card_hamPaths_endpoints_of_oneSide`).
* Lemma `lem:path-lower` (`exists_log_numNoncrossingHamPaths_ge_add_one`,
  `exists_log_numNoncrossingHamPaths_ge`).
* Theorem `thm:path-equivalence` (`exists_numNoncrossingPaths_le_pow`,
  `exists_log_numNoncrossingPaths_le_log_ham`).
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- **Prescribed-start variant of `010`-avoiding realization** (for `lem:nongen` Case 3):
When `2 ≤ ord.length`, `q ∈ U`, `q ∈ hullVertices (ord.toFinset ∪ U)`, and `n₀` is at least the
number of points `u ∈ U` with `0 ≤ orient2D ord[0] q u`, every `010`-avoiding suffix `σ_rest`
starting with `true` (`σ_rest.count true = ord.length - 1`, `σ_rest.count false = U.card - n₀`)
yields a Hamiltonian path of `ord.toFinset ∪ U` **starting at `q`**, with `l.map (· ∈ ord) =
replicate n₀ false ++ (true :: σ_rest)` and `l.filter (· ∈ ord) = ord`. -/
theorem exists_hamPath_of_zeroOneZeroAvoiding_start_q
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {ord : List (EuclideanSpace ℝ (Fin 2))} (hord2 : 2 ≤ ord.length)
    (hord_line : ∀ x ∈ ord, orient2D a b x = 0)
    (hord_sort : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
      i < j → lineProj a b ord[i] < lineProj a b ord[j])
    {U : Finset (EuclideanSpace ℝ (Fin 2))} (hU : ∀ u ∈ U, 0 < orient2D a b u)
    {q : EuclideanSpace ℝ (Fin 2)} (hqU : q ∈ U)
    (hq_hv : q ∈ hullVertices (ord.toFinset ∪ U))
    {n₀ : ℕ}
    (hn₀_ge : (U.filter (fun u ↦ (0 : ℝ) ≤ orient2D (ord[0]'(by omega)) q u)).card ≤ n₀)
    (hn₀_le : n₀ ≤ U.card)
    {σ_rest : List Bool} (hσ_av : IsZeroOneZeroAvoiding σ_rest)
    (hσ_head : σ_rest.head? = some true)
    (hσ_t : σ_rest.count true = ord.length - 1) (hσ_f : σ_rest.count false = U.card - n₀) :
    ∃ l : List (EuclideanSpace ℝ (Fin 2)),
      IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
      l.head? = some q ∧
      l.map (fun x ↦ decide (x ∈ ord)) = List.replicate n₀ false ++ (true :: σ_rest) ∧
      l.filter (fun x ↦ decide (x ∈ ord)) = ord := by
  classical
  let w₁ := ord[0]'(by omega)
  let w₂ := ord[1]'(by omega)
  have hq_in_filt : q ∈ U.filter (fun u ↦ (0 : ℝ) ≤ orient2D w₁ q u) :=
    Finset.mem_filter.mpr ⟨hqU, by simp [orient2D_self_right]⟩
  have hn₀_pos : 1 ≤ n₀ := (Finset.card_pos.mpr ⟨q, hq_in_filt⟩).trans_le hn₀_ge
  obtain ⟨U₁, U₂, s, y₀, hU12_un, hU12_disj, hU1_card, hy₀_pos, hU1_cut, hU2_cut, hU1_compl⟩ :=
    exists_radial_split (p := w₁) hab hU hn₀_pos hn₀_le
  -- Prove `q ∈ U₁`!
  have hqU₁ : q ∈ U₁ := by
    by_contra hqnot
    have hqU₂ : q ∈ U₂ := (Finset.mem_union.mp (hU12_un.symm ▸ hqU)).resolve_left hqnot
    have hD_pos : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
      by_contra hle; push Not at hle
      exact hab (eq_of_coord_eq (by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)])
        (by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)])).symm
    have hU1_sub : U₁ ⊆ (U.filter (fun u ↦ (0 : ℝ) ≤ orient2D w₁ q u)).erase q := by
      intro u hu₁
      have huU : u ∈ U := hU12_un ▸ Finset.mem_union_left _ hu₁
      have huq : u ≠ q := fun h ↦ hqnot (h ▸ hu₁)
      refine Finset.mem_erase.mpr ⟨huq, Finset.mem_filter.mpr ⟨huU, ?_⟩⟩
      have hrel := orient2D_eq_raySlope_sub (hord_line w₁ (List.getElem_mem (by omega)))
        (hU q hqU).ne' (hU u huU).ne'
      have hcu : cutFunc a b w₁ s u = orient2D a b u * (raySlope a b w₁ u - s) := by
        rw [cutFunc_eq, raySlope_eq]; field_simp [(hU u huU).ne']
      have hcq : cutFunc a b w₁ s q = orient2D a b q * (raySlope a b w₁ q - s) := by
        rw [cutFunc_eq, raySlope_eq]; field_simp [(hU q hqU).ne']
      have hsl_le : raySlope a b w₁ u ≤ raySlope a b w₁ q := by
        have h1 : raySlope a b w₁ u ≤ s := by
          rcases hU1_cut u hu₁ with h | ⟨h, _⟩ <;> nlinarith [hU u huU]
        have h2 : s ≤ raySlope a b w₁ q := by
          rcases hU2_cut q hqU₂ with h | ⟨h, _⟩ <;> nlinarith [hU q hqU]
        linarith
      nlinarith [mul_pos (hU q hqU) (hU u huU)]
    have hcard := Finset.card_le_card hU1_sub
    rw [hU1_card, Finset.card_erase_of_mem hq_in_filt] at hcard
    have hpos := Finset.card_pos.mpr ⟨q, hq_in_filt⟩
    have hn₀_ge' : (U.filter (fun u ↦ (0 : ℝ) ≤ orient2D w₁ q u)).card ≤ n₀ := hn₀_ge
    omega
  -- Build `l₁` on `insert w₁ U₁` from `q` to `w₁` via `lem:2hull`!
  let T₁ := insert w₁ U₁
  have hT₁_sub : T₁ ⊆ ord.toFinset ∪ U := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _))
    · exact Finset.mem_union_right _ (hU12_un ▸ Finset.mem_union_left _ hx1)
  have hq_hv1 : q ∈ hullVertices T₁ := mem_hullVertices_of_subset hT₁_sub
    (Finset.mem_insert_of_mem hqU₁) hq_hv
  have hw₁_hv1 : w₁ ∈ hullVertices T₁ := mem_hullVertices_of_orient2D_min_lineProj_extreme hab
    (Finset.mem_insert_self w₁ U₁) (hord_line w₁ (List.getElem_mem _))
    (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact (hord_line w₁ (List.getElem_mem _)).ge
      · exact (hU x (hU12_un ▸ Finset.mem_union_left _ hx1)).le)
    (Or.inl fun x hx hx0 ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact le_rfl
      · linarith [hU x (hU12_un ▸ Finset.mem_union_left _ hx1)])
  have hqw₁ : q ≠ w₁ := fun h ↦ by
    linarith [hU q hqU, h ▸ hord_line w₁ (List.getElem_mem (by omega))]
  obtain ⟨l₁, hl₁_max, hl₁_head, hl₁_last⟩ :=
    exists_hamiltonianPath_endpoints_of_mem_hullVertices hq_hv1 hw₁_hv1 hqw₁
  have hl₁_ham := hl₁_max.isHamiltonianPathSeq ⟨w₁, Finset.mem_insert_self w₁ U₁⟩
  -- Build `l₂` on `(ord.drop 1, U₂, σ_rest)` via `exists_hamPath_of_zeroOneZeroAvoiding`!
  let ord₂ := ord.drop 1
  have hU2_card : U₂.card = U.card - n₀ := by
    have := Finset.card_union_of_disjoint hU12_disj; rw [hU12_un, hU1_card] at this; omega
  obtain ⟨l₂, hl₂_ham, hl₂_map, hl₂_filt⟩ := exists_hamPath_of_zeroOneZeroAvoiding (ord := ord₂) hab
    (by simp only [ord₂, List.length_drop]; omega)
    (fun x hx ↦ hord_line x (List.mem_of_mem_drop hx))
    (fun i j hi hj hij ↦ by
      rw [List.length_drop] at hi hj; rw [List.getElem_drop, List.getElem_drop]
      exact hord_sort (1 + i) (1 + j) (by omega) (by omega) (by omega))
    (fun u hu ↦ hU u (hU12_un ▸ Finset.mem_union_right _ hu)) hσ_av
    (by simp only [ord₂, List.length_drop, hσ_t]) (by rw [hU2_card, hσ_f])
  have hl₂_head : l₂.head? = some w₂ := by
    have hne2 : l₂ ≠ [] := (isHamiltonianPathSeq_iff.mp hl₂_ham).1
    have hhead_t : (l₂.map (fun x ↦ decide (x ∈ ord₂))).head? = some true := by
      rw [hl₂_map]; exact hσ_head
    have hhead_in : l₂.head hne2 ∈ ord₂ := by
      have := List.head?_eq_some_head (mt List.map_eq_nil_iff.mp hne2 :
        l₂.map (fun x ↦ decide (x ∈ ord₂)) ≠ [])
      rw [hhead_t, Option.some.injEq, List.head_map] at this
      exact of_decide_eq_true this.symm
    have hfilt_head : (l₂.filter (fun x ↦ decide (x ∈ ord₂))).head? = some (l₂.head hne2) := by
      cases l₂ with
      | nil => exact False.elim (hne2 rfl)
      | cons a t =>
          simp only [List.head_cons] at hhead_in
          simp [hhead_in]
    rw [hl₂_filt] at hfilt_head
    have hord₂_head : ord₂.head? = some w₂ := by
      have hne : ord₂ ≠ [] := by intro h; have := congrArg List.length h; simp [ord₂] at this; omega
      rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem, List.getElem_drop]
    rw [hord₂_head, Option.some.injEq] at hfilt_head
    rw [List.head?_eq_some_head hne2, Option.some.injEq, hfilt_head]
  -- Bridge `l₁` and `l₂` using `convex_cutFunc_le/ge` and `lineProj`!
  have hch1_cut : ∀ z ∈ convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 2))),
      cutFunc a b w₁ s z < 0 ∨ (cutFunc a b w₁ s z = 0 ∧ orient2D a b z ≤ y₀) :=
    convexHull_min (fun x hx ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx1
      · exact Or.inr ⟨by rw [cutFunc_eq, hord_line _ (List.getElem_mem _)]; ring,
          by linarith [hord_line w₁ (List.getElem_mem (by omega))]⟩
      · exact hU1_cut x hx1)
      (convex_cutFunc_le a b w₁ s y₀)
  have hch2_cut : ∀ z ∈ convexHull ℝ ((ord₂.toFinset ∪ U₂ : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))),
      0 < cutFunc a b w₁ s z ∨ (cutFunc a b w₁ s z = 0 ∧ y₀ < orient2D a b z) :=
    convexHull_min (fun x hx ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxO | hxU
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxO)
        rw [List.length_drop] at hi; rw [List.getElem_drop]
        change 0 < cutFunc a b w₁ s _ ∨ _
        rw [cutFunc_eq, hord_line _ (List.getElem_mem (by omega)), mul_zero, sub_zero]
        exact Or.inl (sub_pos.mpr (hord_sort 0 (1 + i) (by omega) (by omega) (by omega)))
      · exact hU2_cut x hxU)
      (convex_cutFunc_ge a b w₁ s y₀)
  have hdisj_ch : Disjoint (convexHull ℝ (T₁ : Set (EuclideanSpace ℝ (Fin 2))))
      (convexHull ℝ ((ord₂.toFinset ∪ U₂ : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    rcases hch1_cut z hz1 with h1 | ⟨h1, hy1⟩ <;>
    rcases hch2_cut z hz2 with h2 | ⟨h2, hy2⟩ <;> linarith
  have hch1_proj : ∀ z ∈ convexHull ℝ (T₁ : Set _),
      0 < orient2D a b z ∨ (orient2D a b z = 0 ∧ lineProj a b z ≤ lineProj a b w₁) :=
    convexHull_min (fun x hx ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx1
      · exact Or.inr ⟨hord_line _ (List.getElem_mem _), le_rfl⟩
      · exact Or.inl (hU x (hU12_un ▸ Finset.mem_union_left _ hx1)))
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
        · exact (hord_sort 1 (1 + i) (by omega) (by omega) (by omega)).le
      · exact Or.inl (hU x (hU12_un ▸ Finset.mem_union_right _ hxU)))
      (convex_orient2D_nonneg_lineProj_ge a b (lineProj a b w₂))
  have hw_lt : lineProj a b w₁ < lineProj a b w₂ := hord_sort 0 1 (by omega) (by omega) (by omega)
  have hseg1 : segment ℝ w₁ w₂ ∩ convexHull ℝ (T₁ : Set _) ⊆ {w₁} := by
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
  have hseg2 : segment ℝ w₁ w₂ ∩ convexHull ℝ ((ord₂.toFinset ∪ U₂ : Finset _) : Set _) ⊆ {w₂} := by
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
  have hunion : T₁ ∪ (ord₂.toFinset ∪ U₂) = ord.toFinset ∪ U := by
    rw [← hU12_un]
    cases ord with
    | nil => simp at hord2
    | cons a t =>
        ext x; simp [T₁, ord₂, w₁]; tauto
  rw [hunion] at hnc_app
  have hord_nd : ord.Nodup :=
    (isNoncrossingPathSeq_iff.mp (isNoncrossingPathSeq_of_line_order hab hord_line hord_sort)).1
  have hdisj_ord_U : Disjoint ord.toFinset U := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    linarith [hord_line x (List.mem_toFinset.mp hx₁), hU x hx₂]
  have hw₁_notU₁ : w₁ ∉ U₁ := fun h ↦ by
    linarith [hord_line w₁ (List.getElem_mem _), hU w₁ (hU12_un ▸ Finset.mem_union_left _ h)]
  have hlen_app : (l₁ ++ l₂).length = (ord.toFinset ∪ U).card := by
    rw [List.length_append, (isHamiltonianPathSeq_iff.mp hl₁_ham).2.2,
      (isHamiltonianPathSeq_iff.mp hl₂_ham).2.2, Finset.card_insert_of_notMem hw₁_notU₁]
    have hd2 : Disjoint ord₂.toFinset U₂ := hdisj_ord_U.mono
      (fun x hx ↦ List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hx)))
      (hU12_un ▸ Finset.subset_union_right)
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hdisj_ord_U,
      List.toFinset_card_of_nodup (hord_nd.sublist (List.drop_sublist _ _)),
      List.toFinset_card_of_nodup hord_nd, List.length_drop, hU1_card, hU2_card]
    omega
  have hl₁_map : l₁.map (fun x ↦ decide (x ∈ ord)) = List.replicate n₀ false ++ [true] := by
    obtain ⟨init, hinit⟩ : ∃ init, l₁ = init ++ [w₁] := by
      refine ⟨l₁.dropLast, ?_⟩
      have h := List.dropLast_append_getLast (isHamiltonianPathSeq_iff.mp hl₁_ham).1
      have hl := List.getLast?_eq_some_getLast (isHamiltonianPathSeq_iff.mp hl₁_ham).1
      rw [hl₁_last, Option.some.injEq] at hl
      rw [← hl] at h; exact h.symm
    have hinit_len : init.length = n₀ := by
      have h := (isHamiltonianPathSeq_iff.mp hl₁_ham).2.2
      rw [hinit, List.length_append, List.length_singleton,
        Finset.card_insert_of_notMem hw₁_notU₁, hU1_card] at h; omega
    rw [hinit, List.map_append]
    have hw₁_ord : w₁ ∈ ord := List.getElem_mem (by omega)
    simp only [List.map_singleton, decide_eq_true hw₁_ord]
    congr 1
    refine List.ext_getElem (by simp [hinit_len]) fun i hi1 hi2 ↦ ?_
    rw [List.getElem_map, List.getElem_replicate]
    have hnd1 := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl₁_ham).2.1).1
    rw [hinit, List.nodup_append] at hnd1
    have hx_in : init[i]'(by simpa using hi1) ∈ T₁ :=
      (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl₁_ham).2.1).2.1
        _ (by rw [hinit]; simp)
    have hne : init[i]'(by simpa using hi1) ≠ w₁ :=
      fun h ↦ hnd1.2.2 _ (List.getElem_mem _) w₁ (by simp) h
    have hxU : init[i]'(by simpa using hi1) ∈ U :=
      hU12_un ▸ Finset.mem_union_left _ ((Finset.mem_insert.mp hx_in).resolve_left hne)
    exact decide_eq_false fun hxo ↦
      Finset.disjoint_left.mp hdisj_ord_U (List.mem_toFinset.mpr hxo) hxU
  have hl₁_filt : l₁.filter (fun x ↦ decide (x ∈ ord)) = [w₁] := by
    obtain ⟨init, hinit⟩ : ∃ init, l₁ = init ++ [w₁] := by
      refine ⟨l₁.dropLast, ?_⟩
      have h := List.dropLast_append_getLast (isHamiltonianPathSeq_iff.mp hl₁_ham).1
      have hl := List.getLast?_eq_some_getLast (isHamiltonianPathSeq_iff.mp hl₁_ham).1
      rw [hl₁_last, Option.some.injEq] at hl; rw [← hl] at h; exact h.symm
    rw [hinit, List.filter_append]
    have h1 : init.filter (fun x ↦ decide (x ∈ ord)) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      have hnd1 := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl₁_ham).2.1).1
      rw [hinit, List.nodup_append] at hnd1
      have hne : x ≠ w₁ := fun h ↦ hnd1.2.2 x hx w₁ (by simp) h
      have hxU : x ∈ U := hU12_un ▸ Finset.mem_union_left _
        ((Finset.mem_insert.mp
          ((isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl₁_ham).2.1).2.1 x
            (by rw [hinit]; simp [hx]))).resolve_left hne)
      have hno : x ∉ ord := fun ho ↦
        Finset.disjoint_left.mp hdisj_ord_U (List.mem_toFinset.mpr ho) hxU
      simp [hno]
    simp [h1, w₁, List.getElem_mem]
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
    ⟨by simp [(isHamiltonianPathSeq_iff.mp hl₁_ham).1], hnc_app, hlen_app⟩, ?_, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ (isHamiltonianPathSeq_iff.mp hl₁_ham).1]; exact hl₁_head
  · rw [List.map_append, hl₁_map, List.map_congr_left hpred2, hl₂_map, List.append_assoc]; rfl
  · rw [List.filter_append, hl₁_filt, List.filter_congr (fun x hx ↦ hpred2 x hx), hl₂_filt]
    cases ord with
    | nil => simp at hord2
    | cons a t => rfl

/-! ### 4. Weak Compositions, `010`-Avoiding Count, and Lemma `lem:1side` -/

/-- The finset of weak compositions of `m` into `g + 1` non-negative integer parts. -/
def weakComps : ℕ → ℕ → Finset (List ℕ)
  | 0, m => {[m]}
  | g + 1, m =>
      (Finset.range (m + 1)).biUnion fun k ↦
        (weakComps g (m - k)).image (fun rest ↦ k :: rest)

/-- Every element of `weakComps g m` has length `g + 1` and sum `m`. -/
theorem mem_weakComps_spec {g m : ℕ} {cs : List ℕ} (h : cs ∈ weakComps g m) :
    cs.length = g + 1 ∧ cs.sum = m := by
  induction g generalizing m cs with
  | zero =>
      simp only [weakComps, Finset.mem_singleton] at h
      subst h; simp
  | succ g ih =>
      simp only [weakComps, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at h
      obtain ⟨k, hk, rest, hrest, rfl⟩ := h
      obtain ⟨hlen, hsum⟩ := ih hrest
      exact ⟨by simp [hlen], by simp [hsum]; omega⟩

/-- Cardinality of `weakComps g m` is `Nat.choose (m + g) g` (stars and bars). -/
theorem card_weakComps (g m : ℕ) : (weakComps g m).card = Nat.choose (m + g) g := by
  induction g generalizing m with
  | zero => simp [weakComps]
  | succ g ih =>
      simp only [weakComps]
      rw [Finset.card_biUnion]
      · have hterm : ∀ k ∈ Finset.range (m + 1),
            ((weakComps g (m - k)).image (fun rest ↦ k :: rest)).card =
              Nat.choose (m - k + g) g := fun k _ ↦ by
          rw [Finset.card_image_of_injective _ (List.cons_injective), ih]
        rw [Finset.sum_congr rfl hterm]
        -- Reverse summation index `k ↦ m - k` and apply hockey-stick!
        have hrev : ∑ k ∈ Finset.range (m + 1), Nat.choose (m - k + g) g =
            ∑ j ∈ Finset.range (m + 1), Nat.choose (j + g) g := by
          refine Finset.sum_bij (fun k _ ↦ m - k)
            (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
            (fun k₁ hk₁ k₂ hk₂ heq ↦ by
              have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
            (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
              by have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ ↦ rfl)
        rw [hrev]
        clear hrev hterm ih
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, add_comm]
            have h1 : m + 1 + (g + 1) = (m + g + 1) + 1 := by omega
            have h2 : m + 1 + g = m + g + 1 := by omega
            have h3 : m + (g + 1) = m + g + 1 := by omega
            rw [h1, h2, h3, Nat.choose_succ_succ (m + g + 1) g]
      · intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hx₂
        exact hne (List.cons.inj heq).1.symm

/-- Interleave `false`-blocks of lengths `cs` around `true`-blocks of lengths `groups`. -/
def interleaveZeroBlocks : List ℕ → List ℕ → List Bool
  | [], [c] => List.replicate c false
  | s :: gs, c :: cs =>
      List.replicate c false ++ List.replicate s true ++ interleaveZeroBlocks gs cs
  | _, _ => []

/-- `interleaveZeroBlocks` has the expected counts of `true` and `false`. -/
theorem interleaveZeroBlocks_counts (gs cs : List ℕ) (hlen : cs.length = gs.length + 1) :
    (interleaveZeroBlocks gs cs).count true = gs.sum ∧
    (interleaveZeroBlocks gs cs).count false = cs.sum := by
  induction gs generalizing cs with
  | nil =>
      cases cs with
      | nil => simp at hlen
      | cons c rest =>
          cases rest with
          | nil =>
              simp [interleaveZeroBlocks, List.count_replicate]
          | cons _ _ => simp at hlen
  | cons s gs ih =>
      cases cs with
      | nil => simp at hlen
      | cons c cs' =>
          simp only [List.length_cons] at hlen
          obtain ⟨ht, hf⟩ := ih cs' (by omega)
          have hft : (false == true) = false := rfl
          have htf : (true == false) = false := rfl
          simp only [interleaveZeroBlocks, List.count_append, List.count_replicate,
            beq_self_eq_true, hft, htf, Bool.false_eq_true, ↓reduceIte, ht, hf, List.sum_cons]
          omega

/-- `interleaveZeroBlocks` is `010`-avoiding whenever every group size in `gs` is `≥ 2`. -/
theorem isZeroOneZeroAvoiding_interleaveZeroBlocks (gs cs : List ℕ)
    (hgs : ∀ s ∈ gs, 2 ≤ s) (hlen : cs.length = gs.length + 1) :
    IsZeroOneZeroAvoiding (interleaveZeroBlocks gs cs) := by
  induction gs generalizing cs with
  | nil =>
      cases cs with
      | nil => simp at hlen
      | cons c rest =>
          cases rest with
          | nil =>
              rw [isZeroOneZeroAvoiding_iff]; intro i hi
              simp only [interleaveZeroBlocks, List.getElem_replicate]
              rintro ⟨_, h, _⟩; simp at h
          | cons _ _ => simp at hlen
  | cons s gs ih =>
      cases cs with
      | nil => simp at hlen
      | cons c cs' =>
          simp only [List.length_cons] at hlen
          have hs2 : 2 ≤ s := hgs s (by simp)
          have htail := ih cs' (fun x hx ↦ hgs x (by simp [hx])) (by omega)
          rw [isZeroOneZeroAvoiding_iff] at htail ⊢
          intro i hi ⟨h0, h1, h2⟩
          simp only [interleaveZeroBlocks] at hi h0 h1 h2
          by_cases hi1 : i < c
          · by_cases hi2 : i + 1 < c
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_replicate] at h1
              simp at h1
            · -- `i + 1 = c`, so `i + 2 = c + 1 < c + s` (since `2 ≤ s`), hence `σ[i + 2] = true`!
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_replicate] at h2
              simp at h2
          · by_cases hi2 : i < c + s
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega), List.getElem_replicate] at h0
              simp at h0
            · -- `c + s ≤ i`: lies entirely inside `interleaveZeroBlocks gs cs'`!
              rw [List.getElem_append_right (by simp; omega)] at h0 h1 h2
              simp only [List.length_append, List.length_replicate] at hi h0 h1 h2
              have hlt : i - (c + s) + 2 < (interleaveZeroBlocks gs cs').length := by omega
              refine htail (i - (c + s)) hlt ⟨h0, ?_, ?_⟩
              · convert h1 using 1; congr 1; omega
              · convert h2 using 1; congr 1; omega

/-- Prepending `true` preserves `IsZeroOneZeroAvoiding`. -/
theorem isZeroOneZeroAvoiding_cons_true {σ : List Bool} (h : IsZeroOneZeroAvoiding σ) :
    IsZeroOneZeroAvoiding (true :: σ) := by
  rw [isZeroOneZeroAvoiding_iff] at h ⊢
  intro i hi ⟨h0, h1, h2⟩
  cases i with
  | zero => simp at h0
  | succ i' => exact h i' (by simp only [List.length_cons] at hi; omega) ⟨h0, h1, h2⟩

/-- Appending `[true]` preserves `IsZeroOneZeroAvoiding`. -/
theorem isZeroOneZeroAvoiding_append_true {σ : List Bool} (h : IsZeroOneZeroAvoiding σ) :
    IsZeroOneZeroAvoiding (σ ++ [true]) := by
  rw [isZeroOneZeroAvoiding_iff] at h ⊢
  intro i hi ⟨h0, h1, h2⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i + 2 < σ.length
  · rw [List.getElem_append_left (by omega)] at h0
    rw [List.getElem_append_left (by omega)] at h1
    rw [List.getElem_append_left hlt] at h2
    exact h i hlt ⟨h0, h1, h2⟩
  · have heq : i + 2 = σ.length := by omega
    rw [List.getElem_append_right (by omega)] at h2
    simp [show i + 2 - σ.length = 0 by omega] at h2

/-- `interleaveZeroBlocks gs` is injective on `cs` of length `gs.length + 1` when
`∀ s ∈ gs, 1 ≤ s`. -/
theorem interleaveZeroBlocks_injective (gs : List ℕ) (hgs : ∀ s ∈ gs, 1 ≤ s) :
    ∀ {cs₁ cs₂ : List ℕ}, cs₁.length = gs.length + 1 → cs₂.length = gs.length + 1 →
      interleaveZeroBlocks gs cs₁ = interleaveZeroBlocks gs cs₂ → cs₁ = cs₂ := by
  induction gs with
  | nil =>
      intro cs₁ cs₂ h1 h2 heq
      cases cs₁ with
      | nil => simp at h1
      | cons c₁ r₁ =>
          cases r₁ with
          | cons _ _ => simp at h1
          | nil =>
              cases cs₂ with
              | nil => simp at h2
              | cons c₂ r₂ =>
                  cases r₂ with
                  | cons _ _ => simp at h2
                  | nil =>
                      simp only [interleaveZeroBlocks] at heq
                      have := congrArg List.length heq; simp at this; simp [this]
  | cons s gs ih =>
      intro cs₁ cs₂ h1 h2 heq
      cases cs₁ with
      | nil => simp at h1
      | cons c₁ r₁ =>
          cases cs₂ with
          | nil => simp at h2
          | cons c₂ r₂ =>
              have hs1 : 1 ≤ s := hgs s (by simp)
              simp only [interleaveZeroBlocks] at heq
              have hc_eq : c₁ = c₂ := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hidx := congrArg (fun l ↦ l[c₁]?) heq
                  rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_right (by simp), List.length_replicate,
                    Nat.sub_self, List.getElem?_replicate] at hidx
                  rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_replicate] at hidx
                  simp [hlt] at hidx
                · have hidx := congrArg (fun l ↦ l[c₂]?) heq
                  rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_replicate] at hidx
                  rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_right (by simp), List.length_replicate,
                    Nat.sub_self, List.getElem?_replicate] at hidx
                  simp [hgt] at hidx
              subst hc_eq
              have hrest_eq : interleaveZeroBlocks gs r₁ = interleaveZeroBlocks gs r₂ :=
                List.append_cancel_left heq
              exact congrArg (c₁ :: ·) (ih (fun x hx ↦ hgs x (by simp [hx]))
                (by simp at h1; omega) (by simp at h2; omega) hrest_eq)

/-- Partitioning `ℓ ≥ 2` into `ℓ / 2` groups each of size `≥ 2`. -/
theorem exists_pair_groups {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ gs : List ℕ, gs.length = ℓ / 2 ∧ (∀ s ∈ gs, 2 ≤ s) ∧ gs.sum = ℓ := by
  refine ⟨List.replicate (ℓ / 2 - 1) 2 ++ [2 + ℓ % 2], ?_, ?_, ?_⟩
  · simp; omega
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · rw [List.mem_replicate.mp h |>.2]
    · simp at h; omega
  · simp; omega

/-- Every nonempty finite planar point set has at least one non-crossing Hamiltonian path. -/
theorem one_le_numNoncrossingHamPaths_of_nonempty {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) : 1 ≤ numNoncrossingHamPaths S := by
  have hhv : (hullVertices S).Nonempty := hullVertices_nonempty_of_nonempty hS
  obtain ⟨v, hv⟩ := hhv
  obtain ⟨l, _, hmax⟩ := (isVisibleVertexPath_singleton_iff.mpr hv).exists_extend_to_maximal
  have hham := hmax.isHamiltonianPathSeq hS
  rw [numNoncrossingHamPaths_eq]
  exact Nat.card_pos_iff.mpr ⟨⟨NoncrossingHamPath.mk l hham⟩, inferInstance⟩

/-- Realize a weak composition `cs ∈ weakComps g U.card` as a Hamiltonian path sequence with
signature `pref ++ interleaveZeroBlocks gs cs ++ suff`, factoring the shared `lem:1side` core. -/
private theorem exists_hamPath_of_weakComp
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {ord : List (EuclideanSpace ℝ (Fin 2))} (hord2 : 2 ≤ ord.length)
    (hord_line : ∀ x ∈ ord, orient2D a b x = 0)
    (hord_sort : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
      i < j → lineProj a b ord[i] < lineProj a b ord[j])
    {U : Finset (EuclideanSpace ℝ (Fin 2))} (hU : ∀ u ∈ U, 0 < orient2D a b u)
    {g : ℕ} {gs : List ℕ} (hgs_len : gs.length = g)
    {pref suff : List Bool}
    (havoid : ∀ cs : List ℕ, cs.length = gs.length + 1 →
      IsZeroOneZeroAvoiding (pref ++ interleaveZeroBlocks gs cs ++ suff))
    (htrue : pref.count true + gs.sum + suff.count true = ord.length)
    (hfalse : pref.count false + suff.count false = 0)
    {cs : List ℕ} (hcs : cs ∈ weakComps g U.card) :
    ∃ l : List (EuclideanSpace ℝ (Fin 2)),
      IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
      l.map (fun x ↦ decide (x ∈ ord)) = pref ++ interleaveZeroBlocks gs cs ++ suff ∧
      l.filter (fun x ↦ decide (x ∈ ord)) = ord := by
  classical
  obtain ⟨hcs_len, hcs_sum⟩ := mem_weakComps_spec hcs
  have hlen' : cs.length = gs.length + 1 := by omega
  obtain ⟨ht, hf⟩ := interleaveZeroBlocks_counts gs cs hlen'
  exact exists_hamPath_of_zeroOneZeroAvoiding hab (by omega) hord_line hord_sort hU
    (havoid cs hlen')
    (by simp [List.count_append, ht]; omega)
    (by simp [List.count_append, hf, hcs_sum]; omega)

/-- **Lemma `lem:1side`** (Section 3.3, L296–324): Let `S` be a nonempty finite planar point set
of size `n` such that `L_pts` (`|L_pts| = ℓ`) lies on a line `a → b` and all points of `S` lie on
the same closed side `0 ≤ orient2D a b`. Then
`Nat.choose (S.card - (L_pts.card + 1) / 2) (L_pts.card / 2) ≤ numNoncrossingHamPaths S`. -/
theorem choose_le_numNoncrossingHamPaths_of_oneSide
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty)
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hside : ∀ p ∈ S, 0 ≤ orient2D a b p) :
    let L_pts := S.filter (fun p ↦ orient2D a b p = 0)
    Nat.choose (S.card - (L_pts.card + 1) / 2) (L_pts.card / 2) ≤ numNoncrossingHamPaths S := by
  classical
  intro L_pts
  by_cases hℓ2 : L_pts.card < 2
  · have hdiv : L_pts.card / 2 = 0 := by omega
    rw [hdiv, Nat.choose_zero_right]
    exact one_le_numNoncrossingHamPaths_of_nonempty hS
  · push Not at hℓ2
    let U := S \ L_pts
    have hU_pos : ∀ u ∈ U, 0 < orient2D a b u := fun u hu ↦ by
      have huS := (Finset.mem_sdiff.mp hu).1
      have hne0 : orient2D a b u ≠ 0 := fun h0 ↦
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huS, h0⟩)
      exact lt_of_le_of_ne (hside u huS) hne0.symm
    have hL_zero : ∀ p ∈ L_pts, orient2D a b p = 0 := fun p hp ↦ (Finset.mem_filter.mp hp).2
    obtain ⟨ord, hord_nd, hord_mem, hord_sort⟩ := exists_strictly_sorted_line_order hab hL_zero
    have hord_len : ord.length = L_pts.card := by
      have : ord.toFinset = L_pts := by ext x; rw [List.mem_toFinset, hord_mem]
      rw [← List.toFinset_card_of_nodup hord_nd, this]
    have hS_eq : ord.toFinset ∪ U = S := by
      ext x; simp only [Finset.mem_union, List.mem_toFinset, hord_mem, U, Finset.mem_sdiff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact (Finset.mem_filter.mp h).1
        · exact h
      · intro hx; by_cases hL : x ∈ L_pts <;> simp [hx, hL]
    have hU_card : U.card = S.card - L_pts.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    obtain ⟨gs, hgs_len, hgs2, hgs_sum⟩ := exists_pair_groups hℓ2
    let g := L_pts.card / 2
    have hchoose_eq : U.card + g = S.card - (L_pts.card + 1) / 2 := by
      have hL_le : L_pts.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    -- Map each weak composition `cs ∈ weakComps g U.card` to a `NoncrossingHamPath S`.
    have hex_path : ∀ cs ∈ weakComps g U.card,
        ∃ l : List (EuclideanSpace ℝ (Fin 2)),
          IsHamiltonianPathSeq S l ∧
          l.map (fun x ↦ decide (x ∈ ord)) = interleaveZeroBlocks gs cs ∧
          l.filter (fun x ↦ decide (x ∈ ord)) = ord := by
      intro cs hcs
      obtain ⟨l, hham, hmap, hfilt⟩ := exists_hamPath_of_weakComp hab (by omega)
        (fun x hx ↦ hL_zero x ((hord_mem x).mp hx)) hord_sort hU_pos hgs_len
        (pref := []) (suff := [])
        (fun c hc ↦ by simpa using isZeroOneZeroAvoiding_interleaveZeroBlocks gs c hgs2 hc)
        (by simp; omega) (by simp) hcs
      exact ⟨l, hS_eq ▸ hham, by simpa using hmap, hfilt⟩
    -- Inject `weakComps g U.card` into `allH : Finset (NoncrossingHamPath S)`!
    let allH : Finset (NoncrossingHamPath S) :=
      (Set.toFinite (Set.univ : Set (NoncrossingHamPath S))).toFinset
    have hord_ne_rev : ord ≠ ord.reverse := by
      intro hrev
      have h0 := congrArg (fun l ↦ l[0]?) hrev
      have hlen_pos : 0 < ord.length := by omega
      rw [List.getElem?_eq_getElem hlen_pos,
        List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hlen_pos),
        List.getElem_reverse, Option.some.injEq] at h0
      have := (List.Nodup.getElem_inj_iff hord_nd).mp h0
      omega
    have hne_wc : (weakComps g U.card).Nonempty := Finset.card_pos.mp
      (by rw [card_weakComps]; exact Nat.choose_pos (by omega))
    let defP : NoncrossingHamPath S :=
      NoncrossingHamPath.mk (hex_path hne_wc.choose hne_wc.choose_spec).choose
        (hex_path hne_wc.choose hne_wc.choose_spec).choose_spec.1
    have hle_card : (weakComps g U.card).card ≤ allH.card := by
      refine Finset.card_le_card_of_injOn
        (fun cs ↦ if h : cs ∈ weakComps g U.card then
          NoncrossingHamPath.mk (hex_path cs h).choose (hex_path cs h).choose_spec.1
        else defP)
        (fun cs _ ↦ by simp [allH])
        (fun cs₁ h1 cs₂ h2 heq ↦ by
          have h1' : cs₁ ∈ weakComps g U.card := Finset.mem_coe.mp h1
          have h2' : cs₂ ∈ weakComps g U.card := Finset.mem_coe.mp h2
          simp only [h1', h2', ↓reduceDIte] at heq
          have hrel := (NoncrossingHamPath.mk_eq_mk_iff _ _).mp heq
          let l₁ := (hex_path cs₁ h1').choose
          let l₂ := (hex_path cs₂ h2').choose
          have hm1 : l₁.map (fun x ↦ decide (x ∈ ord)) = interleaveZeroBlocks gs cs₁ :=
            (hex_path cs₁ h1').choose_spec.2.1
          have hm2 : l₂.map (fun x ↦ decide (x ∈ ord)) = interleaveZeroBlocks gs cs₂ :=
            (hex_path cs₂ h2').choose_spec.2.1
          have hf1 : l₁.filter (fun x ↦ decide (x ∈ ord)) = ord :=
            (hex_path cs₁ h1').choose_spec.2.2
          have hf2 : l₂.filter (fun x ↦ decide (x ∈ ord)) = ord :=
            (hex_path cs₂ h2').choose_spec.2.2
          rcases hrel with h_eq | h_rev
          · have hsig : interleaveZeroBlocks gs cs₁ = interleaveZeroBlocks gs cs₂ := by
              rw [← hm1, ← hm2]; exact congrArg (List.map (fun x ↦ decide (x ∈ ord))) h_eq
            exact interleaveZeroBlocks_injective gs (fun s hs ↦ by have := hgs2 s hs; omega)
              (by rw [(mem_weakComps_spec h1').1, hgs_len])
              (by rw [(mem_weakComps_spec h2').1, hgs_len]) hsig
          · exfalso
            have hfilt_rev : l₁.filter (fun x ↦ decide (x ∈ ord)) =
                (l₂.filter (fun x ↦ decide (x ∈ ord))).reverse := by
              change (hex_path cs₁ h1').choose.filter _ = _
              rw [h_rev, List.filter_reverse]
            rw [hf1, hf2] at hfilt_rev
            exact hord_ne_rev hfilt_rev)
    rw [card_weakComps, hchoose_eq] at hle_card
    have hallH_eq : allH.card = numNoncrossingHamPaths S := by
      rw [numNoncrossingHamPaths_eq, ← Set.ncard_univ,
        Set.ncard_eq_toFinset_card (Set.univ : Set (NoncrossingHamPath S))
          (Set.toFinite (Set.univ : Set (NoncrossingHamPath S)))]
    exact hallH_eq ▸ hle_card

/-- **Start-pinned variant of `lem:1side`** (used by `lem:path-lower`):
Given `ord` (`3 ≤ ord.length`) on line `a → b` and `U` strictly above `a → b`, there is a finset
of at least `Nat.choose (U.card + (ord.length - 1) / 2) U.card` distinct non-crossing Hamiltonian
path sequences of `ord.toFinset ∪ U`, ALL starting at `ord[0]` and visiting `ord` in exact `ord`
order. -/
theorem choose_le_card_hamPaths_start_leftmost_of_oneSide
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {ord : List (EuclideanSpace ℝ (Fin 2))} (hord3 : 3 ≤ ord.length)
    (hord_line : ∀ x ∈ ord, orient2D a b x = 0)
    (hord_sort : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
      i < j → lineProj a b ord[i] < lineProj a b ord[j])
    {U : Finset (EuclideanSpace ℝ (Fin 2))} (hU : ∀ u ∈ U, 0 < orient2D a b u) :
    ∃ L : Finset (List (EuclideanSpace ℝ (Fin 2))),
      Nat.choose (U.card + (ord.length - 1) / 2) U.card ≤ L.card ∧
      ∀ l ∈ L, IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
        l.head? = some (ord[0]'(by omega)) ∧
        l.filter (fun x ↦ decide (x ∈ ord)) = ord := by
  classical
  let g := (ord.length - 1) / 2
  obtain ⟨gs, hgs_len, hgs2, hgs_sum⟩ := exists_pair_groups (show 2 ≤ ord.length - 1 by omega)
  have hex : ∀ cs ∈ weakComps g U.card,
      ∃ l : List (EuclideanSpace ℝ (Fin 2)),
        IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
        l.map (fun x ↦ decide (x ∈ ord)) = true :: interleaveZeroBlocks gs cs ∧
        l.filter (fun x ↦ decide (x ∈ ord)) = ord := fun cs hcs ↦ by
    simpa using exists_hamPath_of_weakComp hab (by omega) hord_line hord_sort hU hgs_len
      (pref := [true]) (suff := [])
      (fun c hc ↦ by
        simpa using isZeroOneZeroAvoiding_cons_true
          (isZeroOneZeroAvoiding_interleaveZeroBlocks gs c hgs2 hc))
      (by simp; omega) (by simp) hcs
  let f : List ℕ → List (EuclideanSpace ℝ (Fin 2)) := fun cs ↦
    if h : cs ∈ weakComps g U.card then (hex cs h).choose else []
  refine ⟨(weakComps g U.card).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · rw [card_weakComps, Nat.choose_symm_add]
    · intro cs₁ h1 cs₂ h2 heq
      have h1' : cs₁ ∈ weakComps g U.card := Finset.mem_coe.mp h1
      have h2' : cs₂ ∈ weakComps g U.card := Finset.mem_coe.mp h2
      simp only [f, h1', h2', ↓reduceDIte] at heq
      have hsig : true :: interleaveZeroBlocks gs cs₁ = true :: interleaveZeroBlocks gs cs₂ := by
        rw [← (hex cs₁ h1').choose_spec.2.1, ← (hex cs₂ h2').choose_spec.2.1, heq]
      exact interleaveZeroBlocks_injective gs (fun s hs ↦ by have := hgs2 s hs; omega)
        (by rw [(mem_weakComps_spec h1').1, hgs_len])
        (by rw [(mem_weakComps_spec h2').1, hgs_len]) (List.cons.inj hsig).2
  · intro l hl
    obtain ⟨cs, hcs, rfl⟩ := Finset.mem_image.mp hl
    simp only [f, hcs, ↓reduceDIte]
    let l' := (hex cs hcs).choose
    have hham : IsHamiltonianPathSeq (ord.toFinset ∪ U) l' := (hex cs hcs).choose_spec.1
    have hmap : l'.map (fun x ↦ decide (x ∈ ord)) = true :: interleaveZeroBlocks gs cs :=
      (hex cs hcs).choose_spec.2.1
    have hfilt : l'.filter (fun x ↦ decide (x ∈ ord)) = ord := (hex cs hcs).choose_spec.2.2
    have hne' : l' ≠ [] := (isHamiltonianPathSeq_iff.mp hham).1
    refine ⟨hham, ?_, hfilt⟩
    have hhead_in : l'.head hne' ∈ ord := by
      have h1 : (l'.map (fun x ↦ decide (x ∈ ord))).head? = some true := by rw [hmap]; rfl
      have h2 := List.head?_eq_some_head (mt List.map_eq_nil_iff.mp hne' :
        l'.map (fun x ↦ decide (x ∈ ord)) ≠ [])
      rw [h1, Option.some.injEq, List.head_map] at h2
      exact of_decide_eq_true h2.symm
    have hfh : (l'.filter (fun x ↦ decide (x ∈ ord))).head? = some (l'.head hne') := by
      obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hne'
      simp only [hat, List.head_cons] at hhead_in ⊢
      simp [hhead_in]
    rw [hfilt, List.head?_eq_some_head (by intro h; simp [h] at hord3),
      List.head_eq_getElem, Option.some.injEq] at hfh
    rw [List.head?_eq_some_head hne', Option.some.injEq, hfh]

/-- **Both-endpoints-pinned variant of `lem:1side`** (used by `lem:cycle-lower` Case 2):
Given `ord` (`4 ≤ ord.length`) on line `a → b` and `U` strictly above `a → b`, there is a finset
of at least `Nat.choose (U.card + (ord.length - 2) / 2) U.card` distinct non-crossing Hamiltonian
path sequences of `ord.toFinset ∪ U`, ALL starting at `ord[0]`, ending at `ord[ord.length - 1]`,
and visiting `ord` in exact `ord` order. -/
theorem choose_le_card_hamPaths_endpoints_of_oneSide
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {ord : List (EuclideanSpace ℝ (Fin 2))} (hord4 : 4 ≤ ord.length)
    (hord_line : ∀ x ∈ ord, orient2D a b x = 0)
    (hord_sort : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
      i < j → lineProj a b ord[i] < lineProj a b ord[j])
    {U : Finset (EuclideanSpace ℝ (Fin 2))} (hU : ∀ u ∈ U, 0 < orient2D a b u) :
    ∃ L : Finset (List (EuclideanSpace ℝ (Fin 2))),
      Nat.choose (U.card + (ord.length - 2) / 2) U.card ≤ L.card ∧
      ∀ l ∈ L, IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
        l.head? = some (ord[0]'(by omega)) ∧
        l.getLast? = some (ord[ord.length - 1]'(by omega)) ∧
        l.filter (fun x ↦ decide (x ∈ ord)) = ord := by
  classical
  let g := (ord.length - 2) / 2
  obtain ⟨gs, hgs_len, hgs2, hgs_sum⟩ := exists_pair_groups (show 2 ≤ ord.length - 2 by omega)
  have hex : ∀ cs ∈ weakComps g U.card,
      ∃ l : List (EuclideanSpace ℝ (Fin 2)),
        IsHamiltonianPathSeq (ord.toFinset ∪ U) l ∧
        l.map (fun x ↦ decide (x ∈ ord)) = true :: (interleaveZeroBlocks gs cs ++ [true]) ∧
        l.filter (fun x ↦ decide (x ∈ ord)) = ord := fun cs hcs ↦ by
    simpa using exists_hamPath_of_weakComp hab (by omega) hord_line hord_sort hU hgs_len
      (pref := [true]) (suff := [true])
      (fun c hc ↦ by
        simpa using isZeroOneZeroAvoiding_cons_true (isZeroOneZeroAvoiding_append_true
          (isZeroOneZeroAvoiding_interleaveZeroBlocks gs c hgs2 hc)))
      (by simp; omega) (by simp) hcs
  let f : List ℕ → List (EuclideanSpace ℝ (Fin 2)) := fun cs ↦
    if h : cs ∈ weakComps g U.card then (hex cs h).choose else []
  refine ⟨(weakComps g U.card).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · rw [card_weakComps, Nat.choose_symm_add]
    · intro cs₁ h1 cs₂ h2 heq
      have h1' : cs₁ ∈ weakComps g U.card := Finset.mem_coe.mp h1
      have h2' : cs₂ ∈ weakComps g U.card := Finset.mem_coe.mp h2
      simp only [f, h1', h2', ↓reduceDIte] at heq
      have hsig : true :: (interleaveZeroBlocks gs cs₁ ++ [true]) =
          true :: (interleaveZeroBlocks gs cs₂ ++ [true]) := by
        rw [← (hex cs₁ h1').choose_spec.2.1, ← (hex cs₂ h2').choose_spec.2.1, heq]
      have hmid := List.append_cancel_right (List.cons.inj hsig).2
      exact interleaveZeroBlocks_injective gs (fun s hs ↦ by have := hgs2 s hs; omega)
        (by rw [(mem_weakComps_spec h1').1, hgs_len])
        (by rw [(mem_weakComps_spec h2').1, hgs_len]) hmid
  · intro l hl
    obtain ⟨cs, hcs, rfl⟩ := Finset.mem_image.mp hl
    simp only [f, hcs, ↓reduceDIte]
    let l' := (hex cs hcs).choose
    have hham : IsHamiltonianPathSeq (ord.toFinset ∪ U) l' := (hex cs hcs).choose_spec.1
    have hmap : l'.map (fun x ↦ decide (x ∈ ord)) =
      true :: (interleaveZeroBlocks gs cs ++ [true]) :=
      (hex cs hcs).choose_spec.2.1
    have hfilt : l'.filter (fun x ↦ decide (x ∈ ord)) = ord := (hex cs hcs).choose_spec.2.2
    have hne' : l' ≠ [] := (isHamiltonianPathSeq_iff.mp hham).1
    refine ⟨hham, ?_, ?_, hfilt⟩
    · have hhead_in : l'.head hne' ∈ ord := by
        have h1 : (l'.map (fun x ↦ decide (x ∈ ord))).head? = some true := by rw [hmap]; rfl
        have h2 := List.head?_eq_some_head (mt List.map_eq_nil_iff.mp hne' :
          l'.map (fun x ↦ decide (x ∈ ord)) ≠ [])
        rw [h1, Option.some.injEq, List.head_map] at h2
        exact of_decide_eq_true h2.symm
      have hfh : (l'.filter (fun x ↦ decide (x ∈ ord))).head? = some (l'.head hne') := by
        obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hne'
        simp only [hat, List.head_cons] at hhead_in ⊢
        simp [hhead_in]
      rw [hfilt, List.head?_eq_some_head (by intro h; simp [h] at hord4),
        List.head_eq_getElem, Option.some.injEq] at hfh
      rw [List.head?_eq_some_head hne', Option.some.injEq, hfh]
    · have hlast_in : l'.getLast hne' ∈ ord := by
        have h1 : (l'.map (fun x ↦ decide (x ∈ ord))).getLast? = some true := by
          rw [hmap]
          have : (true :: (interleaveZeroBlocks gs cs ++ [true])) =
              (true :: interleaveZeroBlocks gs cs) ++ [true] := rfl
          rw [this, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
        have h2 := List.getLast?_eq_some_getLast (mt List.map_eq_nil_iff.mp hne' :
          l'.map (fun x ↦ decide (x ∈ ord)) ≠ [])
        rw [h1, Option.some.injEq, List.getLast_map] at h2
        exact of_decide_eq_true h2.symm
      have hfl : (l'.filter (fun x ↦ decide (x ∈ ord))).getLast? = some (l'.getLast hne') := by
        have hsp := List.dropLast_append_getLast hne'
        conv_lhs => rw [← hsp, List.filter_append]
        simp [decide_eq_true hlast_in]
      rw [hfilt, List.getLast?_eq_some_getLast (by intro h; simp [h] at hord4),
        List.getLast_eq_getElem, Option.some.injEq] at hfl
      rw [List.getLast?_eq_some_getLast hne', Option.some.injEq, hfl]

/-! ### 5. Lemma `lem:path-lower` and Theorem `thm:path-equivalence` (Section 3.4) -/

/-- **Strengthened Lemma `lem:path-lower`** (Section 3.4, L330–346, retaining `+ 1` so it matches
repaired `lem:path-upper` up to a constant factor even when `offline S` is close to `S.card`):
There exists a universal constant `c_lo > 0` such that for every finite planar point set `S` with
`2 ≤ S.card`,
$$c_{\mathrm{lo}} \cdot \mathrm{offline}(S) \cdot
  \left(\log\frac{|S|}{\mathrm{offline}(S) + 1} + 1\right) \le \log \#\mathrm{ham}(S).$$ -/
theorem exists_log_numNoncrossingHamPaths_ge_add_one :
    ∃ c_lo : ℝ, 0 < c_lo ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ S.card →
      c_lo * ((offline S : ℝ) * (Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1)) + 1)) ≤
        Real.log (numNoncrossingHamPaths S : ℝ) := by
  classical
  refine ⟨Real.log 2 / 40, by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith,
    fun S hS2 ↦ ?_⟩
  let n := S.card
  let k := offline S
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hham1 : 1 ≤ numNoncrossingHamPaths S := one_le_numNoncrossingHamPaths_of_nonempty hS_ne
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hk0 : k = 0
  · change _ ≤ _
    have : (k : ℝ) = 0 := by exact_mod_cast hk0
    have hlog_nn : 0 ≤ Real.log (numNoncrossingHamPaths S : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hham1)
    simpa [k, hk0] using hlog_nn
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := fun hcol ↦ by
      have h0 : offline S ≤ (∅ : Finset _).card :=
        offline_le_card_of_collinear (Finset.empty_subset S) (by simpa using hcol)
      simp at h0; omega
    -- General `lem:count-vv` bound: `log #ham(S) ≥ k * log 2`!
    have hvv : (k : ℝ) * Real.log 2 ≤ Real.log (numNoncrossingHamPaths S : ℝ) := by
      have hnat : 3 * 2 ^ k ≤ 2 * numNoncrossingHamPaths S :=
        three_mul_two_pow_offline_le_two_mul_numNoncrossingHamPaths hnc
      have h2pow : 2 ^ k ≤ numNoncrossingHamPaths S := by omega
      have hreal : ((2 : ℝ) ^ k) ≤ (numNoncrossingHamPaths S : ℝ) := by exact_mod_cast h2pow
      have hlog := Real.log_le_log (by positivity) hreal
      rwa [Real.log_pow] at hlog
    by_cases hbig : n ≤ 3 * k
    · -- Case 1: `k ≥ n / 3`, so `log(n / (k + 1)) + 1 ≤ log 3 + 1 ≤ 4`!
      have hratio_le : (n : ℝ) / ((k : ℝ) + 1) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hbig
        linarith
      have hlog_le : Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 1 ≤ 3 := by
        have h3 : Real.log 3 ≤ 2 := by
          have : (3 : ℝ) ≤ Real.exp 2 := by
            have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith
          calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
            _ = 2 := Real.log_exp 2
        have hle := Real.log_le_log (by positivity) hratio_le
        linarith
      have hkr_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : Real.log 2 / 40 * ((k : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 1)) ≤
          (k : ℝ) * Real.log 2 := by
        have : Real.log 2 / 40 * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 1) ≤ Real.log 2 := by
          nlinarith
        nlinarith
      exact h1.trans hvv
    · -- Case 2: `3 * k < n` (so `n ≥ 4`, `ℓ = n - k ≥ 2 * k + 1 ≥ 3`)!
      push Not at hbig
      obtain ⟨K, hKS, hK_card, hL_col⟩ := exists_subset_card_offline S
      let L_pts := S \ K
      have hL_card : L_pts.card = n - k := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKS, hK_card]
      have hL_ge3 : 3 ≤ L_pts.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < L_pts.card)
      have hL_zero : ∀ p ∈ L_pts, orient2D a b p = 0 := by
        intro p hp
        rw [← collinear_triple_iff_orient2D_eq_zero]
        refine hL_col.subset ?_
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> [exact ha; exact hb; exact hp]
      -- No point of `K` can lie on line `a → b` by minimality of `k = offline S`!
      have hK_nonzero : ∀ p ∈ K, orient2D a b p ≠ 0 := by
        intro p hpK hor0
        have hcol_ins : Collinear ℝ ((S \ K.erase p : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2))) := by
          have heq : S \ (K.erase p) = insert p L_pts := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, L_pts]
            by_cases hxp : x = p
            · subst hxp; simp [hKS hpK]
            · simp [hxp]
          rw [heq, Finset.coe_insert, collinear_iff_forall_orient2D_eq_zero]
          intro x hx y hy z hz
          have hor_all : ∀ w ∈ insert p (L_pts : Set (EuclideanSpace ℝ (Fin 2))),
              orient2D a b w = 0 := by
            intro w hw; rcases Set.mem_insert_iff.mp hw with rfl | hwL
            · exact hor0
            · exact hL_zero w (Finset.mem_coe.mp hwL)
          have hxo := hor_all x hx; have hyo := hor_all y hy; have hzo := hor_all z hz
          rw [orient2D_eq] at hxo hyo hzo ⊢
          by_cases h0 : b 0 - a 0 ≠ 0
          · have hmul : (b 0 - a 0) * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) =
                0 := by
              linear_combination (z 0 - y 0) * hxo + (x 0 - z 0) * hyo + (y 0 - x 0) * hzo
            exact (mul_eq_zero.mp hmul).resolve_left h0
          · push Not at h0
            have h1 : b 1 - a 1 ≠ 0 := fun h1 ↦ hab (eq_of_coord_eq (by linarith) (by linarith))
            have hmul : (b 1 - a 1) * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) =
                0 := by
              linear_combination (z 1 - y 1) * hxo + (x 1 - z 1) * hyo + (y 1 - x 1) * hzo
            exact (mul_eq_zero.mp hmul).resolve_left h1
        have hle := offline_le_card_of_collinear ((Finset.erase_subset p K).trans hKS) hcol_ins
        rw [Finset.card_erase_of_mem hpK, hK_card] at hle
        omega
      let K_pos := K.filter (fun p ↦ 0 < orient2D a b p)
      let K_neg := K.filter (fun p ↦ orient2D a b p < 0)
      have hK_part : K_pos ∪ K_neg = K ∧ Disjoint K_pos K_neg := by
        constructor
        · ext x; simp only [K_pos, K_neg, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hx
            rcases lt_or_gt_of_ne (hK_nonzero x hx) with hlt | hgt
            · exact Or.inr ⟨hx, hlt⟩
            · exact Or.inl ⟨hx, hgt⟩
        · rw [Finset.disjoint_left]; intro x h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hcard_sum : K_pos.card + K_neg.card = k := by
        rw [← Finset.card_union_of_disjoint hK_part.2, hK_part.1, hK_card]
      -- Orient the line `(a', b')` so the larger side `K₁` has `0 < orient2D a' b'` and `K₂` has `<
      -- 0`!
      have hex_orient : ∃ (a' b' : EuclideanSpace ℝ (Fin 2))
          (K₁ K₂ : Finset (EuclideanSpace ℝ (Fin 2))),
          a' ≠ b' ∧ (∀ p ∈ L_pts, orient2D a' b' p = 0) ∧
          (∀ u ∈ K₁, 0 < orient2D a' b' u) ∧ (∀ v ∈ K₂, orient2D a' b' v < 0) ∧
          K₁ ∪ K₂ = K ∧ Disjoint K₁ K₂ ∧ K₂.card ≤ K₁.card := by
        by_cases hge : K_neg.card ≤ K_pos.card
        · exact ⟨a, b, K_pos, K_neg, hab, hL_zero,
            fun u hu ↦ (Finset.mem_filter.mp hu).2, fun v hv ↦ (Finset.mem_filter.mp hv).2,
            hK_part.1, hK_part.2, hge⟩
        · refine ⟨b, a, K_neg, K_pos, hab.symm, fun p hp ↦ by
              rw [orient2D_swap_ab, hL_zero p hp, neg_zero],
            fun u hu ↦ by rw [orient2D_swap_ab]; linarith [(Finset.mem_filter.mp hu).2],
            fun v hv ↦ by rw [orient2D_swap_ab]; linarith [(Finset.mem_filter.mp hv).2],
            by rw [Finset.union_comm]; exact hK_part.1, hK_part.2.symm, by omega⟩
      obtain ⟨a', b', K₁, K₂, hab', hL_zero', hK₁_pos, hK₂_neg, hK12_un, hK12_disj, hK2_le⟩ :=
        hex_orient
      have hk1_sum : K₁.card + K₂.card = k := by
        rw [← Finset.card_union_of_disjoint hK12_disj, hK12_un, hK_card]
      let k' := K₁.card
      have hk'_ge : 1 ≤ k' := by omega
      have hk'_ge2 : k ≤ 2 * k' := by omega
      obtain ⟨ord, hord_nd, hord_mem, hord_sort⟩ := exists_strictly_sorted_line_order hab' hL_zero'
      have hord_toFinset : ord.toFinset = L_pts := by ext x; rw [List.mem_toFinset, hord_mem]
      have hord_len : ord.length = n - k := by
        rw [← List.toFinset_card_of_nodup hord_nd, hord_toFinset, hL_card]
      obtain ⟨L₁, hL₁_card, hL₁_spec⟩ := choose_le_card_hamPaths_start_leftmost_of_oneSide hab'
        (by omega) (fun x hx ↦ hL_zero' x ((hord_mem x).mp hx)) hord_sort hK₁_pos
      let p₀ := ord[0]'(by omega)
      let S₂ := insert p₀ K₂
      have hp₀_hv2 : p₀ ∈ hullVertices S₂ := by
        have hneg_swap : ∀ x ∈ S₂, 0 ≤ orient2D b' a' x := fun x hx ↦ by
          rw [orient2D_swap_ab]
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · rw [hL_zero' p₀ ((hord_mem p₀).mp (List.getElem_mem _))]; linarith
          · linarith [hK₂_neg x hx2]
        exact mem_hullVertices_of_orient2D_min_lineProj_extreme hab'.symm
          (Finset.mem_insert_self p₀ K₂)
          (by rw [orient2D_swap_ab, hL_zero' p₀ ((hord_mem p₀).mp (List.getElem_mem _)),
            neg_zero])
          hneg_swap
          (Or.inl fun x hx hx0 ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact le_rfl
            · rw [orient2D_swap_ab] at hx0; linarith [hK₂_neg x hx2])
      obtain ⟨l₂_raw, hl₂_pref, hl₂_max⟩ :=
        (isVisibleVertexPath_singleton_iff.mpr hp₀_hv2).exists_extend_to_maximal
      have hl₂_ham_raw := hl₂_max.isHamiltonianPathSeq ⟨p₀, Finset.mem_insert_self p₀ K₂⟩
      let l₂ := l₂_raw.reverse
      have hl₂_ham : IsHamiltonianPathSeq S₂ l₂ := isHamiltonianPathSeq_iff.mpr
        ⟨by simp [l₂, (isHamiltonianPathSeq_iff.mp hl₂_ham_raw).1],
          (isHamiltonianPathSeq_iff.mp hl₂_ham_raw).2.1.reverse,
          by simp [l₂, S₂, (isHamiltonianPathSeq_iff.mp hl₂_ham_raw).2.2]⟩
      have hl₂_last : l₂.getLast? = some p₀ := by
        obtain ⟨t, ht⟩ := hl₂_pref
        have hhead : l₂_raw.head? = some p₀ := by rw [← ht]; rfl
        simp [l₂, List.getLast?_reverse, hhead]
      have hinter : convexHull ℝ (S₂ : Set _) ∩
          convexHull ℝ ((ord.toFinset ∪ K₁ : Finset _) : Set _) ⊆ {p₀} := by
        intro z ⟨hz2, hz1⟩
        have hz_le : orient2D a' b' z ≤ 0 := convexHull_min (fun x hx ↦ by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx2
          · exact (hL_zero' p₀ ((hord_mem p₀).mp (List.getElem_mem _))).le
          · exact (hK₂_neg x hx2).le) (convex_orient2D_nonpos a' b') hz2
        have hz_ge : 0 ≤ orient2D a' b' z := convexHull_min (fun x hx ↦ by
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxO | hx1
          · exact (hL_zero' x ((hord_mem x).mp (List.mem_toFinset.mp hxO))).ge
          · exact (hK₁_pos x hx1).le) (convex_orient2D_nonneg a' b') hz1
        have hz0 : orient2D a' b' z = 0 := le_antisymm hz_le hz_ge
        have hch2_min : ∀ w ∈ convexHull ℝ (S₂ : Set _),
            0 < orient2D b' a' w ∨ (orient2D b' a' w = 0 ∧ lineProj b' a' p₀ ≤ lineProj b' a' w) :=
          convexHull_min (fun x hx ↦ by
            change 0 < orient2D b' a' x ∨ _
            rw [orient2D_swap_ab]
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx2
            · exact Or.inr ⟨by rw [hL_zero' p₀ ((hord_mem p₀).mp (List.getElem_mem _))]; ring,
              le_rfl⟩
            · exact Or.inl (by linarith [hK₂_neg x hx2]))
            (convex_orient2D_nonneg_lineProj_ge b' a' (lineProj b' a' p₀))
        have hch2_max : ∀ w ∈ convexHull ℝ (S₂ : Set _),
            0 < orient2D b' a' w ∨ (orient2D b' a' w = 0 ∧ lineProj b' a' w ≤ lineProj b' a' p₀) :=
          convexHull_min (fun x hx ↦ by
            change 0 < orient2D b' a' x ∨ _
            rw [orient2D_swap_ab]
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx2
            · exact Or.inr ⟨by rw [hL_zero' p₀ ((hord_mem p₀).mp (List.getElem_mem _))]; ring,
              le_rfl⟩
            · exact Or.inl (by linarith [hK₂_neg x hx2]))
            (convex_orient2D_nonneg_lineProj_le b' a' (lineProj b' a' p₀))
        have hz0' : orient2D b' a' z = 0 := by rw [orient2D_swap_ab, hz0, neg_zero]
        have hle := (hch2_max z hz2).resolve_left (by linarith) |>.2
        have hge := (hch2_min z hz2).resolve_left (by linarith) |>.2
        exact Set.mem_singleton_iff.mpr (eq_of_orient2D_zero_of_lineProj_eq hab'.symm hz0'
          (by rw [orient2D_swap_ab, hL_zero' p₀ ((hord_mem p₀).mp (List.getElem_mem _)),
            neg_zero])
          (le_antisymm hle hge))
      have hunion_S : S₂ ∪ (ord.toFinset ∪ K₁) = S := by
        rw [hord_toFinset]
        ext x; simp only [S₂, Finset.mem_union, Finset.mem_insert, L_pts, Finset.mem_sdiff]
        constructor
        · rintro ((rfl | hx2) | (⟨hxS, _⟩ | hx1))
          · exact (Finset.mem_sdiff.mp ((hord_mem p₀).mp (List.getElem_mem _))).1
          · exact hKS (hK12_un ▸ Finset.mem_union_right _ hx2)
          · exact hxS
          · exact hKS (hK12_un ▸ Finset.mem_union_left _ hx1)
        · intro hxS
          by_cases hxK : x ∈ K
          · rcases Finset.mem_union.mp (hK12_un.symm ▸ hxK) with h1 | h2
            · exact Or.inr (Or.inr h1)
            · exact Or.inl (Or.inr h2)
          · exact Or.inr (Or.inl ⟨hxS, hxK⟩)
      have hjoin_ham : ∀ l₁ ∈ L₁,
          IsHamiltonianPathSeq S (l₂ ++ l₁.tail) ∧
          (l₂ ++ l₁.tail).filter (fun x ↦ decide (x ∈ ord)) = ord := by
        intro l₁ hl₁
        obtain ⟨hl₁_ham, hl₁_head, hl₁_filt⟩ := hL₁_spec l₁ hl₁
        have hnc_j := isNoncrossingPathSeq_append_join (isHamiltonianPathSeq_iff.mp hl₂_ham).2.1
          (isHamiltonianPathSeq_iff.mp hl₁_ham).2.1 hl₂_last hl₁_head hinter
        rw [hunion_S] at hnc_j
        have hp₀_notK₂ : p₀ ∉ K₂ := fun h ↦ by
          linarith [hL_zero' p₀ ((hord_mem p₀).mp (List.getElem_mem _)), hK₂_neg p₀ h]
        have hdisj_LK1 : Disjoint ord.toFinset K₁ := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          linarith [hL_zero' x ((hord_mem x).mp (List.mem_toFinset.mp h1)), hK₁_pos x h2]
        have hlen_j : (l₂ ++ l₁.tail).length = S.card := by
          rw [List.length_append, List.length_tail, (isHamiltonianPathSeq_iff.mp hl₂_ham).2.2,
            (isHamiltonianPathSeq_iff.mp hl₁_ham).2.2,
            Finset.card_insert_of_notMem hp₀_notK₂, Finset.card_union_of_disjoint hdisj_LK1,
            List.toFinset_card_of_nodup hord_nd, hord_len]
          omega
        refine ⟨isHamiltonianPathSeq_iff.mpr
          ⟨by simp [(isHamiltonianPathSeq_iff.mp hl₂_ham).1], hnc_j, hlen_j⟩, ?_⟩
        obtain ⟨init₂, hinit₂⟩ : ∃ init₂, l₂ = init₂ ++ [p₀] := by
          refine ⟨l₂.dropLast, ?_⟩
          have h := List.dropLast_append_getLast (isHamiltonianPathSeq_iff.mp hl₂_ham).1
          have hl := List.getLast?_eq_some_getLast (isHamiltonianPathSeq_iff.mp hl₂_ham).1
          rw [hl₂_last, Option.some.injEq] at hl; rw [← hl] at h; exact h.symm
        have hinit₂_filt : init₂.filter (fun x ↦ decide (x ∈ ord)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx
          have hnd2 := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl₂_ham).2.1).1
          rw [hinit₂, List.nodup_append] at hnd2
          have hne : x ≠ p₀ := fun h ↦ hnd2.2.2 x hx p₀ (by simp) h
          have hxK₂ : x ∈ K₂ :=
            (Finset.mem_insert.mp
              ((isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hl₂_ham).2.1).2.1
                x (by rw [hinit₂]; simp [hx]))).resolve_left hne
          have hno : x ∉ ord := fun hxo ↦ by
            linarith [hL_zero' x ((hord_mem x).mp hxo), hK₂_neg x hxK₂]
          simp [hno]
        have hl₁_cons : p₀ :: l₁.tail = l₁ := by
          cases l₁ with
          | nil => simp at hl₁_head
          | cons a t =>
              simp only [List.head?_cons, Option.some.injEq] at hl₁_head
              subst hl₁_head; rfl
        rw [hinit₂, List.append_assoc, List.filter_append, hinit₂_filt, List.nil_append]
        simpa [hl₁_cons] using hl₁_filt
      have hord_ne_rev : ord ≠ ord.reverse := by
        intro hrev
        have h0 := congrArg (fun l ↦ l[0]?) hrev
        have hpos : 0 < ord.length := by omega
        rw [List.getElem?_eq_getElem hpos,
          List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hpos),
          List.getElem_reverse, Option.some.injEq] at h0
        have := (List.Nodup.getElem_inj_iff hord_nd).mp h0; omega
      let allH : Finset (NoncrossingHamPath S) :=
        (Set.toFinite (Set.univ : Set (NoncrossingHamPath S))).toFinset
      have hL₁_ne : L₁.Nonempty := Finset.card_pos.mp
        ((Nat.choose_pos (by omega)).trans_le hL₁_card)
      have hL₁_le_H : L₁.card ≤ allH.card := by
        refine Finset.card_le_card_of_injOn
          (fun l₁ ↦ if h : l₁ ∈ L₁ then NoncrossingHamPath.mk (l₂ ++ l₁.tail) (hjoin_ham l₁ h).1
            else NoncrossingHamPath.mk (l₂ ++ hL₁_ne.choose.tail)
              (hjoin_ham _ hL₁_ne.choose_spec).1)
          (fun _ _ ↦ by simp [allH])
          (fun a ha b hb heq ↦ by
            have ha' : a ∈ L₁ := Finset.mem_coe.mp ha
            have hb' : b ∈ L₁ := Finset.mem_coe.mp hb
            simp only [ha', hb', ↓reduceDIte] at heq
            rcases (NoncrossingHamPath.mk_eq_mk_iff _ _).mp heq with h_eq | h_rev
            · have htail_eq : a.tail = b.tail := List.append_cancel_left h_eq
              have ha_head := (hL₁_spec a ha').2.1
              have hb_head := (hL₁_spec b hb').2.1
              cases a with
              | nil => simp at ha_head
              | cons xa ta =>
                  cases b with
                  | nil => simp at hb_head
                  | cons xb tb =>
                      simp only [List.head?_cons, Option.some.injEq, List.tail_cons]
                        at ha_head hb_head htail_eq
                      rw [ha_head, hb_head, htail_eq]
            · exfalso
              have hf1 := (hjoin_ham a ha').2
              have hf2 := (hjoin_ham b hb').2
              have hfr : (l₂ ++ a.tail).filter (fun x ↦ decide (x ∈ ord)) =
                  ((l₂ ++ b.tail).filter (fun x ↦ decide (x ∈ ord))).reverse := by
                rw [h_rev, List.filter_reverse]
              rw [hf1, hf2] at hfr; exact hord_ne_rev hfr)
      have hallH_eq : allH.card = numNoncrossingHamPaths S := by
        rw [numNoncrossingHamPaths_eq, ← Set.ncard_univ,
          Set.ncard_eq_toFinset_card (Set.univ : Set (NoncrossingHamPath S))
            (Set.toFinite (Set.univ : Set (NoncrossingHamPath S)))]
      have hch_le : Nat.choose (k' + (n - k - 1) / 2) k' ≤ numNoncrossingHamPaths S := by
        rw [← hallH_eq]; exact (hord_len ▸ hL₁_card).trans hL₁_le_H
      -- Apply `log_choose_theta`: `2 * k' ≤ k' + (n - k - 1) / 2` since `3 * k < n` and `k' ≤ k`!
      let M := k' + (n - k - 1) / 2
      have h2k'_le_M : 2 * k' ≤ M := by dsimp only [M]; omega
      have hlog_ch := (log_choose_theta h2k'_le_M).1
      have hlog_ham_ge : (k' : ℝ) * Real.log ((M : ℝ) / k') ≤
          Real.log (numNoncrossingHamPaths S : ℝ) := by
        refine hlog_ch.trans (Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega)) ?_)
        exact_mod_cast hch_le
      -- Compare `(k' : ℝ) * log (M / k')` + `hvv` (`k * log 2`) against
      -- `k * (log(n / (k + 1)) + 1)`:
      -- Notice `n / (k + 1) ≤ 8 * (M / k')` since `M ≥ (n - k - 1) / 2 ≥ n / 4` (as `n ≥ 4, 3k <
      -- n`)
      -- and `k' ≤ k < k + 1`, so `log(n / (k + 1)) ≤ log(M / k') + 3 * log 2`!
      have hM_ge : n ≤ 6 * M := by dsimp only [M]; omega
      have hk'_pos : (0 : ℝ) < k' := by exact_mod_cast hk'_ge
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 1 ≤ M by dsimp only [M]; omega)
      have hratio_cmp : (n : ℝ) / ((k : ℝ) + 1) ≤ 6 * ((M : ℝ) / k') := by
        rw [div_le_iff₀ (by positivity)]
        have hk'_le_k1 : (k' : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show k' ≤ k + 1 by omega)
        have hM_r : (n : ℝ) ≤ 6 * (M : ℝ) := by exact_mod_cast hM_ge
        calc (n : ℝ) ≤ 6 * (M : ℝ) := hM_r
          _ = 6 * ((M : ℝ) / k') * k' := by field_simp [hk'_pos.ne']
          _ ≤ 6 * ((M : ℝ) / k') * ((k : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hk'_le_k1 (by positivity)
      have hlog_cmp : Real.log ((n : ℝ) / ((k : ℝ) + 1)) ≤
        Real.log 6 + Real.log ((M : ℝ) / k') := by
        calc Real.log ((n : ℝ) / ((k : ℝ) + 1))
            ≤ Real.log (6 * ((M : ℝ) / k')) := Real.log_le_log (by positivity) hratio_cmp
          _ = Real.log 6 + Real.log ((M : ℝ) / k') :=
              Real.log_mul (by norm_num) (div_pos hM_pos hk'_pos).ne'
      have hlog6_le : Real.log 6 ≤ 3 * Real.log 2 := by
        have h1 : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
        have h2 := Real.log_le_log (by norm_num) h1
        rwa [Real.log_pow] at h2
      have hlogM_nn : 0 ≤ Real.log ((M : ℝ) / k') :=
        Real.log_nonneg ((one_le_div hk'_pos).mpr (by exact_mod_cast (by omega : k' ≤ M)))
      have hk_rle : (k : ℝ) ≤ 2 * (k' : ℝ) := by exact_mod_cast hk'_ge2
      have hk_mul : (k : ℝ) * Real.log ((M : ℝ) / k') ≤
          2 * Real.log (numNoncrossingHamPaths S : ℝ) := by
        calc (k : ℝ) * Real.log ((M : ℝ) / k')
            ≤ (2 * (k' : ℝ)) * Real.log ((M : ℝ) / k') :=
              mul_le_mul_of_nonneg_right hk_rle hlogM_nn
          _ = 2 * ((k' : ℝ) * Real.log ((M : ℝ) / k')) := by ring
          _ ≤ 2 * Real.log (numNoncrossingHamPaths S : ℝ) := by linarith
      -- Combine: `k * (log(n/(k+1)) + 1) ≤ k * (3 * log 2 + 1 + log(M/k'))`
      -- and `1 ≤ 2 * log 2` (`Real.exp (1/2) ≤ 2`), so `3 * log 2 + 1 ≤ 5 * log 2`!
      have h1_le_2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
        have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg] at hneg
        have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by simpa using inv_anti₀ (by norm_num) hneg
        have hlog := Real.log_le_log (Real.exp_pos _) hexp
        rw [Real.log_exp] at hlog; linarith
      have hkr_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hstep : (k : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 1) ≤
          5 * ((k : ℝ) * Real.log 2) + (k : ℝ) * Real.log ((M : ℝ) / k') := by
        have : Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 1 ≤
          5 * Real.log 2 + Real.log ((M : ℝ) / k') := by
          linarith
        nlinarith
      have htotal : (k : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 1) ≤
          7 * Real.log (numNoncrossingHamPaths S : ℝ) := by linarith
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
          _ = 1 := Real.log_exp 1
      have hlogH_nn : 0 ≤ Real.log (numNoncrossingHamPaths S : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hham1)
      nlinarith

/-- **Literal Lemma `lem:path-lower`** (Section 3.4, L330–334): There exists a universal constant
`c_lo > 0` such that for every finite planar point set `S` with `2 ≤ S.card`,
$$c_{\mathrm{lo}} \cdot \mathrm{offline}(S) \cdot \log\frac{|S|}{\mathrm{offline}(S) + 1}
  \le \log \#\mathrm{ham}(S).$$ -/
theorem exists_log_numNoncrossingHamPaths_ge :
    ∃ c_lo : ℝ, 0 < c_lo ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ S.card →
      c_lo * ((offline S : ℝ) * Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1))) ≤
        Real.log (numNoncrossingHamPaths S : ℝ) := by
  obtain ⟨c_lo, hc_pos, hc⟩ := exists_log_numNoncrossingHamPaths_ge_add_one
  refine ⟨c_lo, hc_pos, fun S hS2 ↦ ?_⟩
  have h1 := hc S hS2
  have hk_nn : (0 : ℝ) ≤ (offline S : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Logarithmic form of Theorem `thm:path-equivalence`** (Section 3.4, L357–358):
There exists a universal constant `C_eq > 0` such that for every finite planar point set `S` with
`2 ≤ S.card`, `log #path(S) ≤ C_eq * (log |S| + log #ham(S))`. -/
theorem exists_log_numNoncrossingPaths_le_log_ham :
    ∃ C_eq : ℝ, 0 < C_eq ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ S.card →
      Real.log (numNoncrossingPaths S : ℝ) ≤
        C_eq * (Real.log (S.card : ℝ) + Real.log (numNoncrossingHamPaths S : ℝ)) := by
  obtain ⟨C_up, hCup_pos, hCup⟩ := exists_log_numNoncrossingPaths_le
  obtain ⟨c_lo, hclo_pos, hclo⟩ := exists_log_numNoncrossingHamPaths_ge_add_one
  let C_eq := max C_up (C_up / c_lo)
  have hCeq_pos : 0 < C_eq := lt_of_lt_of_le hCup_pos (le_max_left _ _)
  refine ⟨C_eq, hCeq_pos, fun S hS2 ↦ ?_⟩
  have hup := hCup S hS2
  have hlo := hclo S hS2
  have hlogn_nn : 0 ≤ Real.log (S.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ S.card))
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hlogh_nn : 0 ≤ Real.log (numNoncrossingHamPaths S : ℝ) :=
    Real.log_nonneg (by exact_mod_cast one_le_numNoncrossingHamPaths_of_nonempty hS_ne)
  have h1 : C_up * Real.log (S.card : ℝ) ≤ C_eq * Real.log (S.card : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlogn_nn
  have h2 : C_up * ((offline S : ℝ) * (Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1)) + 1)) ≤
      C_eq * Real.log (numNoncrossingHamPaths S : ℝ) := by
    have hmul : C_up * ((offline S : ℝ) * (Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1)) + 1)) =
        (C_up / c_lo) * (c_lo * ((offline S : ℝ) *
          (Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1)) + 1))) := by
      field_simp [hclo_pos.ne']
    rw [hmul]
    calc (C_up / c_lo) * (c_lo * ((offline S : ℝ) *
            (Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1)) + 1)))
        ≤ (C_up / c_lo) * Real.log (numNoncrossingHamPaths S : ℝ) :=
            mul_le_mul_of_nonneg_left hlo (div_pos hCup_pos hclo_pos).le
      _ ≤ C_eq * Real.log (numNoncrossingHamPaths S : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hlogh_nn
  linarith

/-- **Theorem `thm:path-equivalence`** (Section 3.4, L350–360): There exists a universal integer
exponent `C ≥ 1` such that for EVERY finite planar point set `S`,
$$\#\mathrm{path}(S) \le \bigl(|S| \cdot \#\mathrm{ham}(S)\bigr)^C.$$ -/
theorem exists_numNoncrossingPaths_le_pow :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      numNoncrossingPaths S ≤ (S.card * numNoncrossingHamPaths S) ^ C := by
  obtain ⟨C_eq, hCeq_pos, hCeq⟩ := exists_log_numNoncrossingPaths_le_log_ham
  let C : ℕ := max 1 (Nat.ceil C_eq)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCeq_le : C_eq ≤ (C : ℝ) := (Nat.le_ceil C_eq).trans (by exact_mod_cast le_max_right 1 _)
  refine ⟨C, hC1, fun S ↦ ?_⟩
  by_cases hS0 : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    subst hSe
    have h0 : numNoncrossingPaths ∅ = 0 := by
      rw [numNoncrossingPaths_eq]
      have : IsEmpty (NoncrossingPath ∅) := ⟨fun P ↦ by
        obtain ⟨l, hne, hl, _⟩ := P.exists_rep
        cases l with
        | nil => exact hne rfl
        | cons x _ =>
            exact Finset.notMem_empty x ((isNoncrossingPathSeq_iff.mp hl).2.1 x (by simp))⟩
      exact Nat.card_eq_zero.mpr (Or.inl this)
    rw [h0]; exact Nat.zero_le _
  · by_cases hS1 : S.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
      have hpath1 : numNoncrossingPaths {x} ≤ 1 := by
        let allP : Finset (NoncrossingPath {x}) :=
          (Set.toFinite (Set.univ : Set (NoncrossingPath {x}))).toFinset
        let p_x : NoncrossingPath ({x} : Finset (EuclideanSpace ℝ (Fin 2))) :=
          NoncrossingPath.mk [x] (by simp)
            (isNoncrossingPathSeq_singleton (Finset.mem_singleton_self x))
        have hsub : allP ⊆ {p_x} := by
          intro P _
          rw [Finset.mem_singleton]
          obtain ⟨l, hne, hl, rfl⟩ := P.exists_rep
          rcases isNoncrossingPathSeq_iff.mp hl with ⟨hnd, hmem, _, _⟩
          have hlen_le : l.length ≤ 1 := by
            have hsubf : l.toFinset ⊆ ({x} : Finset _) :=
              fun y hy ↦ hmem y (List.mem_toFinset.mp hy)
            simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_card hsubf
          have hlen1 : l.length = 1 := by
            have := List.length_pos_of_ne_nil hne; omega
          obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen1
          have hyx : y = x := Finset.mem_singleton.mp (hmem y (by simp))
          subst hyx
          exact (NoncrossingPath.mk_eq_mk_iff _ _ _ _).mpr (Or.inl rfl)
        have hle : allP.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        have heq : numNoncrossingPaths {x} = allP.card := by
          rw [numNoncrossingPaths_eq, ← Set.ncard_univ,
            Set.ncard_eq_toFinset_card (Set.univ : Set (NoncrossingPath {x}))
              (Set.toFinite (Set.univ : Set (NoncrossingPath {x})))]
        omega
      have hham1 : 1 ≤ numNoncrossingHamPaths {x} :=
        one_le_numNoncrossingHamPaths_of_nonempty ⟨x, Finset.mem_singleton_self x⟩
      have hrhs : 1 ≤ (({x} : Finset _).card * numNoncrossingHamPaths {x}) ^ C :=
        Nat.one_le_pow C _ (by simp; omega)
      omega
    · have hS2 : 2 ≤ S.card := by omega
      by_cases hp0 : numNoncrossingPaths S = 0
      · rw [hp0]; exact Nat.zero_le _
      · have hp_pos : (0 : ℝ) < (numNoncrossingPaths S : ℝ) :=
          by exact_mod_cast Nat.pos_of_ne_zero hp0
        have hham1 : 1 ≤ numNoncrossingHamPaths S :=
          one_le_numNoncrossingHamPaths_of_nonempty (Finset.card_pos.mp (by omega))
        have hlogn_nn : 0 ≤ Real.log (S.card : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ S.card))
        have hlogh_nn : 0 ≤ Real.log (numNoncrossingHamPaths S : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hham1)
        have hlog_le : Real.log (numNoncrossingPaths S : ℝ) ≤
            Real.log (((S.card * numNoncrossingHamPaths S) ^ C : ℕ) : ℝ) := by
          push_cast
          rw [Real.log_pow,
            Real.log_mul (by exact_mod_cast (by omega : S.card ≠ 0) : (S.card : ℝ) ≠ 0)
              (by exact_mod_cast (by omega : numNoncrossingHamPaths S ≠ 0) :
                (numNoncrossingHamPaths S : ℝ) ≠ 0)]
          exact (hCeq S hS2).trans
            (mul_le_mul_of_nonneg_right hCeq_le (add_nonneg hlogn_nn hlogh_nn))
        have hrhs_pos : (0 : ℝ) < (((S.card * numNoncrossingHamPaths S) ^ C : ℕ) : ℝ) := by
          exact_mod_cast pow_pos (Nat.mul_pos (by omega) hham1) C
        have hreal : (numNoncrossingPaths S : ℝ) ≤
            (((S.card * numNoncrossingHamPaths S) ^ C : ℕ) : ℝ) := by
          rw [← Real.exp_log hp_pos, ← Real.exp_log hrhs_pos]
          exact Real.exp_le_exp.mpr hlog_le
        exact_mod_cast hreal

end Papers.arxiv_2303_00147
