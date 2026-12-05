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
public import Papers.arxiv_2303_00147.HullBoundaryCycle
public import Papers.arxiv_2303_00147.HullArcSeparation
public import Papers.arxiv_2303_00147.PathLower

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.PathRadial

/-!
# Greedy Radial Convex Partition of Hull Arcs (Section 4.4)

Formalizes the greedy radial convex-partition construction used in Lemma `lem:poly-few` of David
Eppstein's *"Non-crossing Hamiltonian Paths and Cycles in Output-Polynomial Time"*
(`arXiv:2303.00147`, Section 4.4, lines 540–549): given `m ≥ 1` disjoint hull edges on one side of
a bisecting chord `C_rot[0] → C_rot[L]`, a subset `I_side` of `k ≥ 1` interior points on the
opposite side, and any weak composition `cs ∈ weakComps (m - 1) k`, partitions `ℝ²` into `m`
pairwise disjoint convex regions `R 0, ..., R (m - 1)` containing the respective hull edges and
assigning exactly `cs[r]` points of `I_side` to `R r`.

## Main results

* `exists_convex_radial_partition_hull_arcs`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

private def midCutLe (a b : EuclideanSpace ℝ (Fin 2)) (s y₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  let w := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  cutFunc a b w s z < 0 ∨ (cutFunc a b w s z = 0 ∧ orient2D a b z ≤ y₀)

private def midCutGt (a b : EuclideanSpace ℝ (Fin 2)) (s y₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  let w := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  0 < cutFunc a b w s z ∨ (cutFunc a b w s z = 0 ∧ y₀ < orient2D a b z)

private theorem midCut_not_both {a b z : EuclideanSpace ℝ (Fin 2)} {s y₀ : ℝ}
    (h1 : midCutLe a b s y₀ z) (h2 : midCutGt a b s y₀ z) : False := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;> linarith

private theorem midCutGt_of_not_midCutLe {a b z : EuclideanSpace ℝ (Fin 2)} {s y₀ : ℝ}
    (h : ¬ midCutLe a b s y₀ z) : midCutGt a b s y₀ z := by
  let w := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  rcases lt_trichotomy (cutFunc a b w s z) 0 with hlt | heq | hgt
  · exact False.elim (h (Or.inl hlt))
  · exact Or.inr ⟨heq, by_contra fun hle ↦ h (Or.inr ⟨heq, by linarith⟩)⟩
  · exact Or.inl hgt

/-- Greedy midpoint-pivot radial partition of `ℝ²` into `m` pairwise disjoint convex regions
`R : Fin m → Set (EuclideanSpace ℝ (Fin 2))` separating the `m` disjoint hull edges
`(C_rot[2r], C_rot[2r + 1])` (`2 * m ≤ L < C_rot.length`) and assigning `cs[r]` points of `I_side`
to `R r` for any weak composition `cs ∈ weakComps (m - 1) k`. -/
theorem exists_convex_radial_partition_hull_arcs {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (rot m L k : ℕ) (hm_pos : 1 ≤ m) (hk_pos : 1 ≤ k) (h2m_L : 2 * m ≤ L)
    (hL : L < ((hullBoundaryCycle S).rotate rot).length)
    {I_side : Finset (EuclideanSpace ℝ (Fin 2))} (hIside_card : I_side.card = k)
    (hIside_spec : ∀ x ∈ I_side, x ∈ interiorPoints S ∧
      (0 : ℝ) ≤ orient2D (((hullBoundaryCycle S).rotate rot)[0]'(by omega))
        (((hullBoundaryCycle S).rotate rot)[L]'hL) x)
    {cs : List ℕ} (hcs : cs ∈ weakComps (m - 1) k) :
    ∃ R : Fin m → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ r, Convex ℝ (R r)) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (R r₁) (R r₂)) ∧
      (∀ z, ∃ r, z ∈ R r) ∧
      (∀ r : Fin m,
        ((hullBoundaryCycle S).rotate rot)[2 * r.1]'(by omega) ∈ R r ∧
        ((hullBoundaryCycle S).rotate rot)[2 * r.1 + 1]'(by omega) ∈ R r) ∧
      (∀ r : Fin m, ∃ F : Finset (EuclideanSpace ℝ (Fin 2)),
        (∀ x, x ∈ F ↔ x ∈ I_side ∧ x ∈ R r) ∧
        F.card = cs[r.1]'(by have := (mem_weakComps_spec hcs).1; omega)) := by
  classical
  let C := hullBoundaryCycle S
  let C_rot := C.rotate rot
  have hCrot_len : C_rot.length = C.length := List.length_rotate C rot
  have hL' : L < C_rot.length := hL
  have hClen3 : 3 ≤ C.length := three_le_length_hullBoundaryCycle hnc
  have hIside_ne : I_side.Nonempty := Finset.card_pos.mp (by omega)
  have hx_ex : ∃ x₀ ∈ interiorPoints S,
      (0 : ℝ) ≤ orient2D (C_rot[0]'(by omega)) (C_rot[L]'hL') x₀ := by
    obtain ⟨x₀, hx₀⟩ := hIside_ne; exact ⟨x₀, hIside_spec x₀ hx₀⟩
  obtain ⟨hcs_len, hcs_sum⟩ := mem_weakComps_spec hcs
  -- Slope window for each midpoint pivot `i < m - 1`.
  have hcut_window : ∀ (i : ℕ) (hi : i + 1 < m),
      let a := C_rot[2 * i + 1]'(by omega)
      let b := C_rot[2 * i + 2]'(by omega)
      let w := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
      ∃ lo hi_val : ℝ,
        a ≠ b ∧
        (∀ x ∈ interiorPoints S, 0 < orient2D a b x) ∧
        (∀ x ∈ I_side, lo < raySlope a b w x ∧ raySlope a b w x < hi_val) ∧
        (∀ s : ℝ, lo < s → s < hi_val →
          (∀ j (hj : j ≤ 2 * i + 1), cutFunc a b w s (C_rot[j]'(by omega)) < 0) ∧
          (∀ j, 2 * i + 2 ≤ j → ∀ (hj2 : j ≤ L), 0 < cutFunc a b w s (C_rot[j]'(by omega)))) := by
    intro i hi; dsimp only
    obtain ⟨hab, hleft, hright⟩ := midpoint_pivot_arc_separation hnc rot (idx := 2 * i + 1)
      (by omega) hL hx_ex
    let a := C_rot[2 * i + 1]'(by omega)
    let b := C_rot[2 * i + 2]'(by omega)
    let w := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hI_pos : ∀ x ∈ interiorPoints S, 0 < orient2D a b x := fun x hx ↦ by
      have ha_eq : a = polyOfList C ⟨(2 * i + 1 + rot) % C.length, Nat.mod_lt _ (by omega)⟩ := by
        rw [polyOfList_apply]; simp only [a, C_rot, List.getElem_rotate]
      have hb_eq : b = polyOfList C
          (finRotate C.length ⟨(2 * i + 1 + rot) % C.length, Nat.mod_lt _ (by omega)⟩) := by
        have hrot : (finRotate C.length ⟨(2 * i + 1 + rot) % C.length,
            Nat.mod_lt _ (by omega)⟩).1 = ((2 * i + 1 + rot) % C.length + 1) % C.length :=
          finRotate_val_eq _
        simp only [polyOfList_apply, hrot, b, C_rot, List.getElem_rotate]
        congr 1; conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [ha_eq, hb_eq]; exact orient2D_hullBoundaryCycle_edge_pos_of_interior hnc _ hx
    let SL := ((Finset.range (2 * i + 2)).filter fun j ↦
      ∃ hj : j < C_rot.length, 0 < orient2D a b (C_rot[j]'hj)).image
      fun j ↦ if hj : j < C_rot.length then raySlope a b w (C_rot[j]'hj) else 0
    let SR := ((Finset.Icc (2 * i + 2) L).filter fun j ↦
      ∃ hj : j < C_rot.length, 0 < orient2D a b (C_rot[j]'hj)).image
      fun j ↦ if hj : j < C_rot.length then raySlope a b w (C_rot[j]'hj) else 0
    let SI := I_side.image (raySlope a b w)
    have hSI_ne : SI.Nonempty := hIside_ne.image _
    let lo := if hSL : SL.Nonempty then SL.max' hSL else SI.min' hSI_ne - 1
    let hi_val := if hSR : SR.Nonempty then SR.min' hSR else SI.max' hSI_ne + 1
    refine ⟨lo, hi_val, hab, hI_pos, ?_, ?_⟩
    · intro x hx
      obtain ⟨hxI, hx_sep⟩ := hIside_spec x hx
      constructor
      · dsimp only [lo]; split_ifs with hSL
        · rw [Finset.max'_lt_iff]
          intro s hs; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨hjR, hj_lt, hj_pos⟩ := Finset.mem_filter.mp hj
          simp only [hj_lt, ↓reduceDIte]
          have hj_le : j ≤ 2 * i + 1 := by have := Finset.mem_range.mp hjR; omega
          rcases hleft j hj_le with ⟨h0, _⟩ | ⟨_, hlt⟩
          · linarith
          · exact hlt x hxI hx_sep
        · linarith [Finset.min'_le SI _ (Finset.mem_image_of_mem _ hx)]
      · dsimp only [hi_val]; split_ifs with hSR
        · rw [Finset.lt_min'_iff]
          intro s hs; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨hjI, hj_lt, hj_pos⟩ := Finset.mem_filter.mp hj
          simp only [hj_lt, ↓reduceDIte]
          obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hjI
          rcases hright j hj1 hj2 with ⟨h0, _⟩ | ⟨_, hlt⟩
          · linarith
          · exact hlt x hxI hx_sep
        · linarith [Finset.le_max' SI _ (Finset.mem_image_of_mem _ hx)]
    · intro s hlo hhi
      constructor
      · intro j hj
        rcases hleft j hj with ⟨h0, hlp⟩ | ⟨hpos, _⟩
        · rw [cutFunc_eq, h0, mul_zero, sub_zero]; linarith
        · have hpos' : 0 < orient2D a b (C_rot[j]'(by omega)) := hpos
          have hj_mem : raySlope a b w (C_rot[j]'(by omega)) ∈ SL := by
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), by omega, hpos'⟩, ?_⟩
            simp [show j < C_rot.length by omega]
          have hSL_ne : SL.Nonempty := ⟨_, hj_mem⟩
          have hle_lo : raySlope a b w (C_rot[j]'(by omega)) ≤ lo := by
            dsimp only [lo]; simp only [hSL_ne, ↓reduceDIte]; exact Finset.le_max' SL _ hj_mem
          have hmul : cutFunc a b w s (C_rot[j]'(by omega)) =
              orient2D a b (C_rot[j]'(by omega)) *
                (raySlope a b w (C_rot[j]'(by omega)) - s) := by
            rw [cutFunc_eq, raySlope_eq, mul_sub, mul_div_cancel₀ _ hpos'.ne', mul_comm]
          rw [hmul]; nlinarith
      · intro j hj1 hj2
        rcases hright j hj1 hj2 with ⟨h0, hlp⟩ | ⟨hpos, _⟩
        · rw [cutFunc_eq, h0, mul_zero, sub_zero]; linarith
        · have hpos' : 0 < orient2D a b (C_rot[j]'(by omega)) := hpos
          have hj_mem : raySlope a b w (C_rot[j]'(by omega)) ∈ SR := by
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, by omega, hpos'⟩, ?_⟩
            simp [show j < C_rot.length by omega]
          have hSR_ne : SR.Nonempty := ⟨_, hj_mem⟩
          have hhi_le : hi_val ≤ raySlope a b w (C_rot[j]'(by omega)) := by
            dsimp only [hi_val]; simp only [hSR_ne, ↓reduceDIte]; exact Finset.min'_le SR _ hj_mem
          have hmul : cutFunc a b w s (C_rot[j]'(by omega)) =
              orient2D a b (C_rot[j]'(by omega)) *
                (raySlope a b w (C_rot[j]'(by omega)) - s) := by
            rw [cutFunc_eq, raySlope_eq, mul_sub, mul_div_cancel₀ _ hpos'.ne', mul_comm]
          rw [hmul]; nlinarith
  -- Single-step radial cut selecting `c` points from `I_rem ⊆ I_side`.
  have hstep_cut : ∀ (i : ℕ) (hi : i + 1 < m) (I_rem : Finset (EuclideanSpace ℝ (Fin 2)))
      (_hIrem : I_rem ⊆ I_side) (c : ℕ) (_hc : c ≤ I_rem.card),
      ∃ (s y₀ : ℝ),
        0 < y₀ ∧
        (∀ j (hj : j ≤ 2 * i + 1),
          midCutLe (C_rot[2 * i + 1]'(by omega)) (C_rot[2 * i + 2]'(by omega)) s y₀
            (C_rot[j]'(by omega))) ∧
        (∀ j, 2 * i + 2 ≤ j → ∀ (hj2 : j ≤ L),
          midCutGt (C_rot[2 * i + 1]'(by omega)) (C_rot[2 * i + 2]'(by omega)) s y₀
            (C_rot[j]'(by omega))) ∧
        (I_rem.filter (midCutLe (C_rot[2 * i + 1]'(by omega))
          (C_rot[2 * i + 2]'(by omega)) s y₀)).card = c := by
    intro i hi I_rem hIrem c hc
    obtain ⟨lo, hi_val, hab, hI_pos, hIside_win, hC_sign⟩ := hcut_window i hi
    let a := C_rot[2 * i + 1]'(by omega)
    let b := C_rot[2 * i + 2]'(by omega)
    let w := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hcut_mul : ∀ x ∈ I_rem, ∀ s : ℝ,
        cutFunc a b w s x = orient2D a b x * (raySlope a b w x - s) := fun x hx s ↦ by
      have hp : 0 < orient2D a b x := hI_pos x (hIside_spec x (hIrem hx)).1
      rw [cutFunc_eq, raySlope_eq, mul_sub, mul_div_cancel₀ _ hp.ne', mul_comm]
    have hlo_lt_hi : lo < hi_val := by
      obtain ⟨x₀, hx₀⟩ := hIside_ne; linarith [hIside_win x₀ hx₀]
    by_cases hc0 : c = 0
    · let s_min := if hne : I_rem.Nonempty then
        (I_rem.image (raySlope a b w)).min' (hne.image _) else hi_val
      have hlo_lt_smin : lo < s_min := by
        dsimp only [s_min]; split_ifs with hne
        · rw [Finset.lt_min'_iff]; intro r hr
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
          exact (hIside_win x (hIrem hx)).1
        · exact hlo_lt_hi
      have hsmin_le_hi : s_min ≤ hi_val := by
        dsimp only [s_min]; split_ifs with hne
        · obtain ⟨x, hx⟩ := hne
          exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)).trans
            (hIside_win x (hIrem hx)).2.le
        · exact le_rfl
      let s := (lo + s_min) / 2
      have hs_eq : s = (lo + s_min) / 2 := rfl
      obtain ⟨h1, h2⟩ := hC_sign s (by linarith) (by linarith)
      refine ⟨s, 1, zero_lt_one, fun j hj ↦ Or.inl (h1 j hj),
        fun j hj1 hj2 ↦ Or.inl (h2 j hj1 hj2), ?_⟩
      rw [hc0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      have hne : I_rem.Nonempty := ⟨x, hx⟩
      have hsmin_le : s_min ≤ raySlope a b w x := by
        dsimp only [s_min]; simp only [hne, ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
      have hcf_pos : 0 < cutFunc a b w s x := by
        rw [hcut_mul x hx s]
        exact mul_pos (hI_pos x (hIside_spec x (hIrem hx)).1) (by linarith)
      rintro (hlt | ⟨heq, _⟩) <;> linarith
    · by_cases hc_all : c = I_rem.card
      · have hne : I_rem.Nonempty := Finset.card_pos.mp (by omega)
        let s_max := (I_rem.image (raySlope a b w)).max' (hne.image _)
        have hlo_lt_smax : lo < s_max := by
          obtain ⟨x, hx⟩ := hne
          exact (hIside_win x (hIrem hx)).1.trans_le
            (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx))
        have hsmax_lt_hi : s_max < hi_val := by
          rw [Finset.max'_lt_iff]; intro r hr
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
          exact (hIside_win x (hIrem hx)).2
        let s := (s_max + hi_val) / 2
        have hs_eq : s = (s_max + hi_val) / 2 := rfl
        obtain ⟨h1, h2⟩ := hC_sign s (by linarith) (by linarith)
        refine ⟨s, 1, zero_lt_one, fun j hj ↦ Or.inl (h1 j hj),
          fun j hj1 hj2 ↦ Or.inl (h2 j hj1 hj2), ?_⟩
        rw [hc_all, Finset.filter_true_of_mem]
        intro x hx
        have hle_smax : raySlope a b w x ≤ s_max :=
          Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)
        left; rw [hcut_mul x hx s]
        exact mul_neg_of_pos_of_neg (hI_pos x (hIside_spec x (hIrem hx)).1) (by linarith)
      · obtain ⟨U₁, U₂, s, y₀, hU12_un, hU12_disj, hU1_card, hy₀_pos, hU1_cut, hU2_cut,
          hU1_compl⟩ := exists_radial_split (p := w) hab
          (fun x hx ↦ hI_pos x (hIside_spec x (hIrem hx)).1) (by omega) hc
        have hU1_ne : U₁.Nonempty := Finset.card_pos.mp (by omega)
        have hU2_ne : U₂.Nonempty := by
          have := Finset.card_union_of_disjoint hU12_disj
          rw [hU12_un, hU1_card] at this
          exact Finset.card_pos.mp (by omega)
        obtain ⟨x₁, hx₁⟩ := hU1_ne
        obtain ⟨x₂, hx₂⟩ := hU2_ne
        have hx₁_rem : x₁ ∈ I_rem := hU12_un ▸ Finset.mem_union_left _ hx₁
        have hx₂_rem : x₂ ∈ I_rem := hU12_un ▸ Finset.mem_union_right _ hx₂
        have hs_lo : lo < s := by
          have hcf := hU1_cut x₁ hx₁
          have hle : raySlope a b w x₁ ≤ s := by
            rw [hcut_mul x₁ hx₁_rem s] at hcf
            have hp : 0 < orient2D a b x₁ := hI_pos x₁ (hIside_spec x₁ (hIrem hx₁_rem)).1
            rcases hcf with h | ⟨h, _⟩ <;> nlinarith
          exact (hIside_win x₁ (hIrem hx₁_rem)).1.trans_le hle
        have hs_hi : s < hi_val := by
          have hcf := hU2_cut x₂ hx₂
          have hge : s ≤ raySlope a b w x₂ := by
            rw [hcut_mul x₂ hx₂_rem s] at hcf
            have hp : 0 < orient2D a b x₂ := hI_pos x₂ (hIside_spec x₂ (hIrem hx₂_rem)).1
            rcases hcf with h | ⟨h, _⟩ <;> nlinarith
          exact hge.trans_lt (hIside_win x₂ (hIrem hx₂_rem)).2
        obtain ⟨h1, h2⟩ := hC_sign s hs_lo hs_hi
        refine ⟨s, y₀, hy₀_pos, fun j hj ↦ Or.inl (h1 j hj),
          fun j hj1 hj2 ↦ Or.inl (h2 j hj1 hj2), ?_⟩
        have hfilt_eq : I_rem.filter (midCutLe a b s y₀) = U₁ := by
          ext x; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxR, hcond⟩; exact hU1_compl x hxR hcond
          · intro hx1; exact ⟨hU12_un ▸ Finset.mem_union_left _ hx1, hU1_cut x hx1⟩
        rw [hfilt_eq, hU1_card]
  -- Build the `m - 1` cuts inductively on `t ≤ m - 1`.
  have hseq : ∀ t (ht : t ≤ m - 1),
      ∃ (sv yv : Fin t → ℝ),
        (∀ i : Fin t, 0 < yv i) ∧
        (∀ i : Fin t, ∀ j (hj : j ≤ 2 * i.1 + 1),
          midCutLe (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
            (sv i) (yv i) (C_rot[j]'(by omega))) ∧
        (∀ i : Fin t, ∀ j, 2 * i.1 + 2 ≤ j → ∀ (hj2 : j ≤ L),
          midCutGt (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
            (sv i) (yv i) (C_rot[j]'(by omega))) ∧
        (∀ r : Fin t,
          (I_side.filter (fun x ↦
            (∀ i : Fin t, i.1 < r.1 →
              midCutGt (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
                (sv i) (yv i) x) ∧
            midCutLe (C_rot[2 * r.1 + 1]'(by omega)) (C_rot[2 * r.1 + 2]'(by omega))
              (sv r) (yv r) x)).card = cs[r.1]'(by omega)) ∧
        (I_side.filter (fun x ↦ ∀ i : Fin t,
          midCutGt (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
            (sv i) (yv i) x)).card = k - (cs.take t).sum := by
    intro t; induction t with
    | zero =>
        intro _
        refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
          fun r ↦ r.elim0, ?_⟩
        simp [hIside_card]
    | succ t ih =>
        intro ht
        obtain ⟨sv, yv, hy_pos, hHm, hHp, hcard_r, hcard_rem⟩ := ih (by omega)
        let I_rem := I_side.filter (fun x ↦ ∀ i : Fin t,
          midCutGt (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
            (sv i) (yv i) x)
        have hsum_le : (cs.take t).sum + cs[t]'(by omega) ≤ k := by
          have h1 : (cs.take (t + 1)).sum = (cs.take t).sum + cs[t]'(by omega) := by
            rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
          rw [← h1, ← hcs_sum]
          have h2 : cs = cs.take (t + 1) ++ cs.drop (t + 1) := (List.take_append_drop _ _).symm
          conv_rhs => rw [h2, List.sum_append]
          exact Nat.le_add_right _ _
        have hc_le : cs[t]'(by omega) ≤ I_rem.card := by
          dsimp only [I_rem]; rw [hcard_rem]; omega
        obtain ⟨s_new, y_new, hy_new, hC_neg, hC_pos, hfilt_new⟩ :=
          hstep_cut t (by omega) I_rem (Finset.filter_subset _ _) (cs[t]'(by omega)) hc_le
        let sv' : Fin (t + 1) → ℝ := Fin.snoc sv s_new
        let yv' : Fin (t + 1) → ℝ := Fin.snoc yv y_new
        have hsv_cast : ∀ i : Fin t, sv' i.castSucc = sv i := fun i ↦ Fin.snoc_castSucc _ _ i
        have hyv_cast : ∀ i : Fin t, yv' i.castSucc = yv i := fun i ↦ Fin.snoc_castSucc _ _ i
        have hsv_last : sv' (Fin.last t) = s_new := Fin.snoc_last _ _
        have hyv_last : yv' (Fin.last t) = y_new := Fin.snoc_last _ _
        refine ⟨sv', yv', ?_, ?_, ?_, ?_, ?_⟩
        · intro i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · rw [hyv_last]; exact hy_new
          · rw [hyv_cast]; exact hy_pos i'
        · intro i j hj; refine Fin.lastCases (fun hj' ↦ ?_) (fun i' hj' ↦ ?_) i hj
          · simp only [hsv_last, hyv_last, Fin.val_last]; exact hC_neg j hj'
          · simp only [hsv_cast, hyv_cast, Fin.val_castSucc]; exact hHm i' j hj'
        · intro i j hj1 hj2
          refine Fin.lastCases (fun hj1' ↦ ?_) (fun i' hj1' ↦ ?_) i hj1
          · simp only [hsv_last, hyv_last, Fin.val_last]; exact hC_pos j hj1' hj2
          · simp only [hsv_cast, hyv_cast, Fin.val_castSucc]; exact hHp i' j hj1' hj2
        · intro r; refine Fin.lastCases ?_ (fun r' ↦ ?_) r
          · have hfeq : I_side.filter (fun x ↦
                (∀ i : Fin (t + 1), i.1 < (Fin.last t).1 →
                  midCutGt (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
                    (sv' i) (yv' i) x) ∧
                midCutLe (C_rot[2 * (Fin.last t).1 + 1]'(by omega))
                  (C_rot[2 * (Fin.last t).1 + 2]'(by omega))
                  (sv' (Fin.last t)) (yv' (Fin.last t)) x) =
              I_rem.filter (midCutLe (C_rot[2 * t + 1]'(by omega))
                (C_rot[2 * t + 2]'(by omega)) s_new y_new) := by
              ext x; simp only [I_rem, Finset.mem_filter, hsv_last, hyv_last, Fin.val_last]
              constructor
              · rintro ⟨hx, hprev, hlast⟩
                refine ⟨⟨hx, fun i ↦ ?_⟩, hlast⟩
                simpa only [hsv_cast, hyv_cast, Fin.val_castSucc] using hprev i.castSucc i.isLt
              · rintro ⟨⟨hx, hprev⟩, hlast⟩
                refine ⟨hx, fun i hi ↦ ?_, hlast⟩
                have hi_eq : i = (⟨i.1, hi⟩ : Fin t).castSucc := Fin.ext rfl
                rw [hi_eq]; simpa only [hsv_cast, hyv_cast, Fin.val_castSucc] using hprev ⟨i.1, hi⟩
            rw [hfeq]; simpa only [Fin.val_last] using hfilt_new
          · have hfeq : I_side.filter (fun x ↦
                (∀ i : Fin (t + 1), i.1 < r'.castSucc.1 →
                  midCutGt (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
                    (sv' i) (yv' i) x) ∧
                midCutLe (C_rot[2 * r'.castSucc.1 + 1]'(by omega))
                  (C_rot[2 * r'.castSucc.1 + 2]'(by omega))
                  (sv' r'.castSucc) (yv' r'.castSucc) x) =
              I_side.filter (fun x ↦
                (∀ i : Fin t, i.1 < r'.1 →
                  midCutGt (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
                    (sv i) (yv i) x) ∧
                midCutLe (C_rot[2 * r'.1 + 1]'(by omega)) (C_rot[2 * r'.1 + 2]'(by omega))
                  (sv r') (yv r') x) := by
              ext x; simp only [Finset.mem_filter, hsv_cast, hyv_cast, Fin.val_castSucc]
              refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
                ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
              · simpa only [hsv_cast, hyv_cast, Fin.val_castSucc] using h i.castSucc hi
              · have hi_lt : i.1 < t := lt_trans hi r'.isLt
                have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin t).castSucc := Fin.ext rfl
                rw [hi_eq]
                simpa only [hsv_cast, hyv_cast, Fin.val_castSucc] using h ⟨i.1, hi_lt⟩ hi
            rw [hfeq]; simpa only [Fin.val_castSucc] using hcard_r r'
        · have hrem_eq : I_side.filter (fun x ↦ ∀ i : Fin (t + 1),
              midCutGt (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
                (sv' i) (yv' i) x) =
              I_rem.filter (fun x ↦ ¬ midCutLe (C_rot[2 * t + 1]'(by omega))
                (C_rot[2 * t + 2]'(by omega)) s_new y_new x) := by
            ext x; simp only [I_rem, Finset.mem_filter]
            constructor
            · rintro ⟨hx, hall⟩
              refine ⟨⟨hx, fun i ↦ by
                simpa only [hsv_cast, hyv_cast, Fin.val_castSucc] using hall i.castSucc⟩, ?_⟩
              have hl := hall (Fin.last t)
              simp only [hsv_last, hyv_last, Fin.val_last] at hl
              exact fun hle ↦ midCut_not_both hle hl
            · rintro ⟨⟨hx, hprev⟩, hnot⟩
              refine ⟨hx, fun i ↦ Fin.lastCases ?_ (fun i' ↦ ?_) i⟩
              · simp only [hsv_last, hyv_last, Fin.val_last]
                exact midCutGt_of_not_midCutLe hnot
              · simp only [hsv_cast, hyv_cast, Fin.val_castSucc]; exact hprev i'
          rw [hrem_eq]
          have hadd := Finset.card_filter_add_card_filter_not (s := I_rem)
            (p := midCutLe (C_rot[2 * t + 1]'(by omega))
              (C_rot[2 * t + 2]'(by omega)) s_new y_new)
          rw [hfilt_new, hcard_rem] at hadd
          rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
          omega
  obtain ⟨sv, yv, _, hHm, hHp, hcard_r, hcard_rem⟩ := hseq (m - 1) le_rfl
  let R (r : Fin m) : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | (∀ i : Fin (m - 1), i.1 < r.1 →
          midCutGt (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
            (sv i) (yv i) z) ∧
        ∀ hi : r.1 < m - 1,
          midCutLe (C_rot[2 * r.1 + 1]'(by omega)) (C_rot[2 * r.1 + 2]'(by omega))
            (sv ⟨r.1, hi⟩) (yv ⟨r.1, hi⟩) z}
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · intro r x hx y hy t₁ t₂ ht₁ ht₂ hsum
    refine ⟨fun i hi ↦ convex_cutFunc_ge _ _ _ (sv i) (yv i) (hx.1 i hi) (hy.1 i hi)
        ht₁ ht₂ hsum,
      fun hr ↦ convex_cutFunc_le _ _ _ (sv ⟨r.1, hr⟩) (yv ⟨r.1, hr⟩) (hx.2 hr) (hy.2 hr)
        ht₁ ht₂ hsum⟩
  · intro r₁ r₂ hne
    rw [Set.disjoint_left]; intro z hz1 hz2
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · exact midCut_not_both (hz1.2 (by omega)) (hz2.1 ⟨r₁.1, by omega⟩ hlt)
    · exact midCut_not_both (hz2.2 (by omega)) (hz1.1 ⟨r₂.1, by omega⟩ hgt)
  · intro z
    by_cases hex : ∃ i : Fin (m - 1),
        midCutLe (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega)) (sv i) (yv i) z
    · let S_i := Finset.univ.filter (fun i : Fin (m - 1) ↦
        midCutLe (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega)) (sv i) (yv i) z)
      have hne : S_i.Nonempty := by
        obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i_min := S_i.min' hne
      have hi_mem := (Finset.mem_filter.mp (Finset.min'_mem S_i hne)).2
      refine ⟨⟨i_min.1, by omega⟩, fun i hi ↦ ?_, fun _ ↦ hi_mem⟩
      have hnot : ¬ midCutLe (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
          (sv i) (yv i) z := fun hm ↦
        not_le_of_gt hi (Finset.min'_le S_i i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩))
      exact midCutGt_of_not_midCutLe hnot
    · push Not at hex
      refine ⟨⟨m - 1, by omega⟩, fun i _ ↦ midCutGt_of_not_midCutLe (hex i),
        fun hi ↦ False.elim (by dsimp only at hi; omega)⟩
  · intro r
    exact ⟨⟨fun i hi ↦ hHp i (2 * r.1) (by omega) (by omega),
        fun hr ↦ hHm ⟨r.1, hr⟩ (2 * r.1) (by dsimp only; omega)⟩,
      ⟨fun i hi ↦ hHp i (2 * r.1 + 1) (by omega) (by omega),
        fun hr ↦ hHm ⟨r.1, hr⟩ (2 * r.1 + 1) (by dsimp only; omega)⟩⟩
  · intro r
    refine ⟨I_side.filter (fun x ↦ x ∈ R r), fun x ↦ Finset.mem_filter, ?_⟩
    by_cases hr : r.1 < m - 1
    · have hfeq : I_side.filter (fun x ↦ x ∈ R r) =
          I_side.filter (fun x ↦
            (∀ i : Fin (m - 1), i.1 < r.1 →
              midCutGt (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
                (sv i) (yv i) x) ∧
            midCutLe (C_rot[2 * r.1 + 1]'(by omega)) (C_rot[2 * r.1 + 2]'(by omega))
              (sv ⟨r.1, hr⟩) (yv ⟨r.1, hr⟩) x) := by
        ext x; simp only [Finset.mem_filter]
        exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
          ⟨fun h ↦ h hr, fun h _ ↦ h⟩
      rw [hfeq]; exact hcard_r ⟨r.1, hr⟩
    · have hr_last : r.1 = m - 1 := by omega
      have hfeq : I_side.filter (fun x ↦ x ∈ R r) =
          I_side.filter (fun x ↦ ∀ i : Fin (m - 1),
            midCutGt (C_rot[2 * i.1 + 1]'(by omega)) (C_rot[2 * i.1 + 2]'(by omega))
              (sv i) (yv i) x) := by
        ext x; simp only [Finset.mem_filter]
        exact and_congr_right fun _ ↦
          ⟨fun h i ↦ h.1 i (hr_last.symm ▸ i.isLt),
            fun h ↦ ⟨fun i _ ↦ h i, fun hlt ↦ False.elim (by omega)⟩⟩
      rw [hfeq, hcard_rem]; simp only [hr_last]
      have hsplit : cs = cs.take (m - 1) ++ [cs[m - 1]'(by omega)] := by
        have h1 := List.take_succ_eq_append_getElem (l := cs) (i := m - 1) (by omega)
        rwa [show m - 1 + 1 = cs.length by omega, List.take_length] at h1
      have hsum_eq := congrArg List.sum hsplit
      rw [hcs_sum, List.sum_append, List.sum_singleton] at hsum_eq; omega

end Papers.arxiv_2303_00147
