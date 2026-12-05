module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "Short Flip Sequences to Untangle Segments in the Plane", arXiv:2307.00853,
   https://arxiv.org/abs/2307.00853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00853.InsertionChoice
public import Papers.arxiv_2307_00853.RemovalTwoHelpers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Linear Convex RI and Separated by Two Parallel Lines (RI)

This module formalizes:
1. `untangleRI_convex_linear`: self-contained `≤ n` removal-and-insertion-choice untangling for
   any valid multigraph on a convex point set `C`.
2. **Theorem 4.1 (`thm:separatedRI`)**: untangling a multigraph on `P = C ∪ T₁ ∪ T₂` separated by
   two horizontal lines in at most `n + t * |P|` flips using removal and insertion choices.
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### Linear-Time Convex Removal-and-Insertion Untangling -/

/-- Any valid multigraph `S` on a convex point set `C` can be untangled in at most `S.card` flips
using removal and insertion choices. -/
theorem untangleRI_convex_linear {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph C S) :
    UntangleRI S S.card := by
  classical
  obtain ⟨e, he_inj, he_img, hccw⟩ := exists_convex_ccw_order hconv hv.generalPosition
  have hmem_e : ∀ p ∈ C, ∃ i : Fin C.card, e i = p := fun p hp ↦ by
    rw [← he_img, Finset.mem_image] at hp
    obtain ⟨i, _, hi⟩ := hp; exact ⟨i, hi⟩
  have he_mem : ∀ i : Fin C.card, e i ∈ C := fun i ↦ by
    rw [← he_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ i)
  -- Helper: any segment `s ∈ M` (`IsValidMultigraph C M`) has a unique ordered index pair `a < b`.
  have hidx_of_seg : ∀ {M : Multiset (Sym2 Point)}, IsValidMultigraph C M → ∀ s ∈ M,
      ∃ a b : Fin C.card, a < b ∧ s = s(e a, e b) := by
    intro M hvM s hs
    induction s using Sym2.ind with | _ x y =>
    obtain ⟨i, rfl⟩ := hmem_e x (hvM.mem_endpoints hs (by simp))
    obtain ⟨j, rfl⟩ := hmem_e y (hvM.mem_endpoints hs (by simp))
    have hij : i ≠ j := fun h ↦
      Sym2.mk_isDiag_iff.not.mp (hvM.not_isDiag hs) (congrArg e h)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, rfl⟩
    · exact ⟨j, i, hgt, Sym2.eq_swap⟩
  -- Strong induction on `n = M.card`!
  suffices hind : ∀ (n : ℕ) (M : Multiset (Sym2 Point)),
      M.card ≤ n → IsValidMultigraph C M → UntangleRI M M.card by
    exact hind S.card S le_rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hMcard hvM
    by_cases hcf : CrossingFree M
    · exact (ReachableRI.done hcf).mono_budget (Nat.zero_le _)
    -- `M` has at least one crossing pair!
    have hex_cr : ∃ s ∈ M, ∃ r ∈ M, SegCross s r := by
      by_contra hno; push Not at hno; apply hcf
      rw [crossingFree_iff]; exact hno
    -- Define the chord span `b.val - a.val` for each valid segment `s = s(e a, e b)` (`a < b`).
    let crSet : Finset (Sym2 Point) := M.toFinset.filter (fun s ↦ ∃ r ∈ M, SegCross s r)
    have hcr_ne : crSet.Nonempty := by
      obtain ⟨s, hs, r, hr, hcr⟩ := hex_cr
      exact ⟨s, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hs, r, hr, hcr⟩⟩
    let spanVal : Sym2 Point → ℕ := fun s ↦
      if h : ∃ a b : Fin C.card, a < b ∧ s = s(e a, e b) then
        h.choose_spec.choose.val - h.choose.val
      else 0
    have hspan_eq : ∀ {a b : Fin C.card}, a < b → spanVal s(e a, e b) = b.val - a.val := by
      intro a b hab
      have hex : ∃ i j : Fin C.card, i < j ∧ s(e a, e b) = s(e i, e j) := ⟨a, b, hab, rfl⟩
      simp only [spanVal, hex, ↓reduceDIte]
      have hspec := hex.choose_spec.choose_spec
      rcases Sym2.eq_iff.mp hspec.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' := congrArg Fin.val (he_inj h1)
        have h2' := congrArg Fin.val (he_inj h2)
        omega
      · have h1' := he_inj h1; have h2' := he_inj h2; exfalso; omega
    obtain ⟨s₁, hs₁_cr, hs₁_min⟩ := crSet.exists_min_image spanVal hcr_ne
    have hs₁M : s₁ ∈ M := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hs₁_cr).1
    have hs₁_has : ∃ r ∈ M, SegCross s₁ r := (Finset.mem_filter.mp hs₁_cr).2
    obtain ⟨a, b, hab, rfl⟩ := hidx_of_seg hvM s₁ hs₁M
    -- Among all `r ∈ M` crossing `s(e a, e b)`, pick one minimizing its endpoint `u ∈ (a, b)`!
    let crossS1 : Finset (Sym2 Point) := M.toFinset.filter (fun r ↦ SegCross s(e a, e b) r)
    have hcs1_ne : crossS1.Nonempty := by
      obtain ⟨r, hr, hcr⟩ := hs₁_has
      exact ⟨r, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hcr⟩⟩
    let innerPt : Sym2 Point → ℕ := fun r ↦
      if h : ∃ c d : Fin C.card, c < d ∧ r = s(e c, e d) then
        let c := h.choose
        let d := h.choose_spec.choose
        if a < c ∧ c < b then c.val else d.val
      else 0
    have hinner_spec : ∀ {c d : Fin C.card}, c < d → SegCross s(e a, e b) s(e c, e d) →
        ((a < c ∧ c < b ∧ b < d ∧ innerPt s(e c, e d) = c.val) ∨
         (c < a ∧ a < d ∧ d < b ∧ innerPt s(e c, e d) = d.val)) := by
      intro c d hcd hcr
      have hex : ∃ i j : Fin C.card, i < j ∧ s(e c, e d) = s(e i, e j) := ⟨c, d, hcd, rfl⟩
      have hspec := hex.choose_spec.choose_spec
      have hc_eq : hex.choose = c ∧ hex.choose_spec.choose = d := by
        rcases Sym2.eq_iff.mp hspec.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(he_inj h1).symm, (he_inj h2).symm⟩
        · have h1' := he_inj h1; have h2' := he_inj h2; exfalso; omega
      have hinter := (segCross_convex_iff hccw hab hcd).mp hcr
      simp only [innerPt, hex, ↓reduceDIte]
      have hc1 : hex.choose = c := hc_eq.1
      have hd1 : hex.choose_spec.choose = d := hc_eq.2
      generalize hex.choose_spec.choose = d' at hd1 ⊢
      generalize hex.choose = c' at hc1 ⊢
      subst c'; subst d'
      rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; exact ⟨h1, h2, h3, by simp [h1, h2]⟩
      · right; refine ⟨h1, h2, h3, ?_⟩
        have hnot : ¬ (a < c ∧ c < b) := fun h ↦ by omega
        simp [hnot]
    obtain ⟨s₂, hs₂_cs1, hs₂_min⟩ := crossS1.exists_min_image innerPt hcs1_ne
    have hs₂M : s₂ ∈ M := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hs₂_cs1).1
    have hcr12 : SegCross s(e a, e b) s₂ := (Finset.mem_filter.mp hs₂_cs1).2
    obtain ⟨c, d, hcd, rfl⟩ := hidx_of_seg hvM s₂ hs₂M
    have hs₁_ne_s₂ : s(e a, e b) ≠ s(e c, e d) := fun h ↦ not_segCross_self _ (h ▸ hcr12)
    -- Extract `u ∈ (a, b)` and `v ∉ [a, b]` with `s(e c, e d) = s(e u, e v)`!
    obtain ⟨u, v, hau, hub, hv_out, huv_eq, hu_min⟩ :
        ∃ u v : Fin C.card, a < u ∧ u < b ∧ (v < a ∨ b < v) ∧
          s(e c, e d) = s(e u, e v) ∧
          ∀ r ∈ M, ∀ x y : Fin C.card, x < y → r = s(e x, e y) →
            SegCross s(e a, e b) r →
            (a < x ∧ x < b → u ≤ x) ∧ (a < y ∧ y < b → u ≤ y) := by
      rcases hinner_spec hcd hcr12 with ⟨h1, h2, h3, hval⟩ | ⟨h1, h2, h3, hval⟩
      · refine ⟨c, d, h1, h2, Or.inr h3, rfl, fun r hr x y hxy hreq hcr_r ↦ ?_⟩
        have hr_in : r ∈ crossS1 := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hcr_r⟩
        have hle := hs₂_min r hr_in
        rw [hval, hreq] at hle
        rcases hinner_spec hxy (hreq ▸ hcr_r) with ⟨hx1, hx2, _, hxval⟩ | ⟨_, hy2, hy3, hyval⟩
        · rw [hxval] at hle; exact ⟨fun _ ↦ hle, fun h ↦ by omega⟩
        · rw [hyval] at hle; exact ⟨fun h ↦ by omega, fun _ ↦ hle⟩
      · refine ⟨d, c, h2, h3, Or.inl h1, Sym2.eq_swap, fun r hr x y hxy hreq hcr_r ↦ ?_⟩
        have hr_in : r ∈ crossS1 := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hcr_r⟩
        have hle := hs₂_min r hr_in
        rw [hval, hreq] at hle
        rcases hinner_spec hxy (hreq ▸ hcr_r) with ⟨hx1, hx2, _, hxval⟩ | ⟨_, hy2, hy3, hyval⟩
        · rw [hxval] at hle; exact ⟨fun _ ↦ hle, fun h ↦ by omega⟩
        · rw [hyval] at hle; exact ⟨fun h ↦ by omega, fun _ ↦ hle⟩
    -- Perform 1 flip: `s(e a, e b) × s(e u, e v) → {s(e a, e u), s(e b, e v)}`!
    set R := (M.erase s(e a, e b)).erase s(e c, e d)
    have hs₂_er : s(e c, e d) ∈ M.erase s(e a, e b) :=
      (Multiset.mem_erase_of_ne hs₁_ne_s₂.symm).mpr hs₂M
    have hM_eq : M = s(e a, e b) ::ₘ s(e c, e d) ::ₘ R := by
      rw [Multiset.cons_erase hs₂_er, Multiset.cons_erase hs₁M]
    have hM_card_eq : M.card = (R.card + 1) + 1 := by
      rw [hM_eq, Multiset.card_cons, Multiset.card_cons]
    have hflip : IsFlipOutcome s(e a, e b) s(e c, e d) s(e a, e u) s(e b, e v) := by
      rw [isFlipOutcome_iff]
      refine ⟨hcr12, e a, e b, e u, e v, rfl, huv_eq, Or.inl rfl⟩
    rw [hM_card_eq]
    refine ReachableRI.step (flipStep_iff.mpr ⟨R, s(e a, e b), s(e c, e d), s(e a, e u),
      s(e b, e v), hM_eq, rfl, hflip⟩) ?_
    -- Show `s(e a, e u)` crosses ZERO segments of `R' := s(e b, e v) ::ₘ R`!
    set R' := s(e b, e v) ::ₘ R
    have hR'_valid : IsValidMultigraph C R' := by
      rw [isValidMultigraph_iff]
      refine ⟨hvM.generalPosition, fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hsR
      · refine ⟨Sym2.mk_isDiag_iff.not.mpr (fun h ↦ by
          have := he_inj h; rcases hv_out with h1 | h2 <;> omega), fun z hz ↦ ?_⟩
        simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> exact he_mem _
      · have hsM : s ∈ M := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hsR)
        exact ⟨hvM.not_isDiag hsM, fun z hz ↦ hvM.mem_endpoints hsM hz⟩
    have hno_au : ∀ r ∈ R', ¬ SegCross s(e a, e u) r := by
      intro r hr hcr_au
      rcases Multiset.mem_cons.mp hr with rfl | hrR
      · rcases hv_out with hv_lt | hv_gt
        · rw [Sym2.eq_swap (a := e b) (b := e v),
            segCross_convex_iff hccw hau (by omega)] at hcr_au
          rcases hcr_au with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
        · rw [segCross_convex_iff hccw hau hv_gt] at hcr_au
          rcases hcr_au with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · have hrM : r ∈ M := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hrR)
        obtain ⟨x, y, hxy, rfl⟩ := hidx_of_seg hvM r hrM
        rw [segCross_convex_iff hccw hau hxy] at hcr_au
        rcases hcr_au with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · -- `a < x < u < y`: either `y > b` (contradicts `hu_min`) or `y ≤ b` (crosses `s₂`,
          -- contradicting `hs₁_min`)!
          by_cases hyb : b < y
          · have hcr_s1 : SegCross s(e a, e b) s(e x, e y) :=
              (segCross_convex_iff hccw hab hxy).mpr (Or.inl ⟨h1, by omega, hyb⟩)
            have hle := (hu_min s(e x, e y) hrM x y hxy rfl hcr_s1).1 ⟨h1, by omega⟩
            omega
          · push Not at hyb
            have hcr_s2 : SegCross s(e x, e y) s(e c, e d) := by
              rw [huv_eq]
              rcases hv_out with hv_lt | hv_gt
              · rw [Sym2.eq_swap (a := e u) (b := e v),
                  segCross_convex_iff hccw hxy (by omega)]
                exact Or.inr ⟨by omega, by omega, by omega⟩
              · rw [segCross_convex_iff hccw hxy (by omega)]
                exact Or.inl ⟨by omega, by omega, by omega⟩
            have hr_crSet : s(e x, e y) ∈ crSet :=
              Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrM, s(e c, e d), hs₂M, hcr_s2⟩
            have hmin := hs₁_min s(e x, e y) hr_crSet
            rw [hspan_eq hab, hspan_eq hxy] at hmin
            omega
        · -- `x < a < y < u`: crosses `s₁` with `y < u`, contradicting `hu_min`!
          have hcr_s1 : SegCross s(e a, e b) s(e x, e y) :=
            (segCross_convex_iff hccw hab hxy).mpr (Or.inr ⟨h1, h2, by omega⟩)
          have hle := (hu_min s(e x, e y) hrM x y hxy rfl hcr_s1).2 ⟨h2, by omega⟩
          omega
    -- `lineThrough (e a) (e u)` crosses ZERO segments of `R'`!
    have hea_ne_eu : e a ≠ e u := fun h ↦ absurd (he_inj h) (ne_of_lt hau)
    obtain ⟨v₀, hv₀_ne, c₀, hnorm₀⟩ := (isLine_lineThrough hea_ne_eu).exists_normal
    let R₁ := R'.filter (fun s ↦ ∀ p ∈ s, inner ℝ v₀ p ≤ c₀)
    let R₂ := R'.filter (fun s ↦ ¬ ∀ p ∈ s, inner ℝ v₀ p ≤ c₀)
    have hR'_sp : R' = R₁ + R₂ := (Multiset.filter_add_not _ R').symm
    let C₁ := C.filter (fun p ↦ inner ℝ v₀ p ≤ c₀)
    let C₂ := C.filter (fun p ↦ c₀ ≤ inner ℝ v₀ p)
    have hind_12 : IndepSubsets C₁ C₂ :=
      indepSubsets_of_line hv₀_ne c₀ (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
        (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
    have hR₂_ge : ∀ s ∈ R₂, ∀ p ∈ s, c₀ ≤ inner ℝ v₀ p := by
      intro s hs p hp
      have hsR' := (Multiset.mem_filter.mp hs).1
      have hnotle := (Multiset.mem_filter.mp hs).2
      push Not at hnotle
      obtain ⟨y, hys, hygt⟩ := hnotle
      induction s using Sym2.ind with | _ x w =>
      have hno_lc : ¬ LineCrossSeg (lineThrough (e a) (e u)) s(x, w) := by
        rw [lineCrossSeg_lineThrough_iff_segCross_of_convex hconv hvM.generalPosition
          (he_mem a) (he_mem u) (hR'_valid.mem_endpoints hsR' (by simp : x ∈ s(x, w)))
          (hR'_valid.mem_endpoints hsR' (by simp : w ∈ s(x, w))) hea_ne_eu]
        exact hno_au s(x, w) hsR'
      have hprod : 0 ≤ (inner ℝ v₀ x - c₀) * (inner ℝ v₀ w - c₀) := by
        by_contra hlt; push Not at hlt
        exact hno_lc ((lineCrossSeg_iff_of_normal hnorm₀ x w).mpr hlt)
      simp only [Sym2.mem_iff] at hys hp
      rcases hys with rfl | rfl <;> rcases hp with rfl | rfl <;> nlinarith
    have hea_eq : inner ℝ v₀ (e a) = c₀ :=
      (hnorm₀ (e a)).mp ((mem_lineThrough_iff_orient_eq_zero hea_ne_eu).mpr (orient_self_left _ _))
    have heu_eq : inner ℝ v₀ (e u) = c₀ :=
      (hnorm₀ (e u)).mp ((mem_lineThrough_iff_orient_eq_zero hea_ne_eu).mpr (orient_self_right _ _))
    have hv_R₁ : IsValidMultigraph C₁ R₁ := by
      rw [isValidMultigraph_iff]
      exact ⟨hvM.generalPosition.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
        fun s hs ↦ ⟨hR'_valid.not_isDiag (Multiset.mem_filter.mp hs).1, fun z hz ↦
          Finset.mem_filter.mpr ⟨hR'_valid.mem_endpoints (Multiset.mem_filter.mp hs).1 hz,
            (Multiset.mem_filter.mp hs).2 z hz⟩⟩⟩
    have hv_R₂ : IsValidMultigraph C₂ R₂ := by
      rw [isValidMultigraph_iff]
      exact ⟨hvM.generalPosition.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
        fun s hs ↦ ⟨hR'_valid.not_isDiag (Multiset.mem_filter.mp hs).1, fun z hz ↦
          Finset.mem_filter.mpr ⟨hR'_valid.mem_endpoints (Multiset.mem_filter.mp hs).1 hz,
            hR₂_ge s hs z hz⟩⟩⟩
    have hv_R₁_C : IsValidMultigraph C R₁ := by
      rw [isValidMultigraph_iff]
      exact ⟨hvM.generalPosition, fun s hs ↦ ⟨hv_R₁.not_isDiag hs, fun z hz ↦
        Finset.filter_subset _ C (hv_R₁.mem_endpoints hs hz)⟩⟩
    have hv_R₂_C : IsValidMultigraph C R₂ := by
      rw [isValidMultigraph_iff]
      exact ⟨hvM.generalPosition, fun s hs ↦ ⟨hv_R₂.not_isDiag hs, fun z hz ↦
        Finset.filter_subset _ C (hv_R₂.mem_endpoints hs hz)⟩⟩
    -- Notice `s(e a, e u)` is uncrossable in `C₁` (both endpoints have `inner v₀ = c₀`,
    -- while all of `C₁` has `≤ c₀`)!
    have hunc_au : IsUncrossable C₁ s(e a, e u) := by
      rw [isUncrossable_iff]
      intro x hx y hy hcr
      have hxle := (Finset.mem_filter.mp hx).2
      have hyle := (Finset.mem_filter.mp hy).2
      have hcr' : ProperCross (e a) (e u) x y := (segCross_mk ..).mp hcr
      have hlc : LineCrossSeg (lineThrough (e a) (e u)) s(x, y) :=
        (lineCrossSeg_lineThrough_iff hea_ne_eu x y).mpr hcr'.left_lt
      have hlt := (lineCrossSeg_iff_of_normal hnorm₀ x y).mp hlc
      nlinarith
    have hR'_card_eq : R'.card = R.card + 1 := Multiset.card_cons _ _
    have hR₁_lt : R₁.card < n := by
      have : R₁.card ≤ R'.card := Multiset.card_le_card (Multiset.filter_le _ R'); omega
    have hR₂_lt : R₂.card < n := by
      have : R₂.card ≤ R'.card := Multiset.card_le_card (Multiset.filter_le _ R'); omega
    have hu1 := ih R₁.card hR₁_lt R₁ le_rfl hv_R₁_C
    have hu2 := ih R₂.card hR₂_lt R₂ le_rfl hv_R₂_C
    -- Attach `s(e a, e u)` to `R₁` (zero extra flips since `IsUncrossable C₁ s(e a, e u)`)!
    have hu1_cons : UntangleRI (s(e a, e u) ::ₘ R₁) R₁.card := by
      have h1 := (hu1.and_valid hv_R₁).add_right (U := {s(e a, e u)})
      rw [add_comm, Multiset.singleton_add] at h1
      refine h1.mono_pred (fun W hW ↦ ?_)
      rcases hW with ⟨W₁, rfl, hcfW₁, hvW₁⟩
      rw [add_comm, Multiset.singleton_add, crossingFree_iff]
      intro x hx y hy
      rcases Multiset.mem_cons.mp hx with rfl | hx' <;>
        rcases Multiset.mem_cons.mp hy with rfl | hy'
      · exact not_segCross_self _
      · induction y using Sym2.ind with | _ c₁ c₂ =>
        exact (isUncrossable_iff ..).mp hunc_au c₁ (hvW₁.mem_endpoints hy' (by simp))
          c₂ (hvW₁.mem_endpoints hy' (by simp))
      · induction x using Sym2.ind with | _ c₁ c₂ =>
        exact fun hc ↦ (isUncrossable_iff ..).mp hunc_au c₁ (hvW₁.mem_endpoints hx' (by simp))
          c₂ (hvW₁.mem_endpoints hx' (by simp)) hc.symm
      · exact crossingFree_iff.mp hcfW₁ x hx' y hy'
    have hv_cons₁ : IsValidMultigraph C₁ (s(e a, e u) ::ₘ R₁) := by
      rw [isValidMultigraph_iff]
      refine ⟨hv_R₁.generalPosition, fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs'
      · refine ⟨Sym2.mk_isDiag_iff.not.mpr hea_ne_eu, fun z hz ↦ ?_⟩
        simp only [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨he_mem a, hea_eq.le⟩
        · exact Finset.mem_filter.mpr ⟨he_mem u, heu_eq.le⟩
      · exact ⟨hv_R₁.not_isDiag hs', fun z hz ↦ hv_R₁.mem_endpoints hs' hz⟩
    have hcomb := untangleRI_add_of_indep hind_12 hv_cons₁ hv_R₂ hu1_cons hu2
    have hrew : (s(e a, e u) ::ₘ R₁) + R₂ = s(e a, e u) ::ₘ s(e b, e v) ::ₘ R := by
      rw [Multiset.cons_add, ← hR'_sp]
    rw [hrew] at hcomb
    have hsum_card : R₁.card + R₂.card = R.card + 1 := by
      rw [← Multiset.card_add, ← hR'_sp, hR'_card_eq]
    rwa [hsum_card] at hcomb

/-! ### Theorem 4.1 (`thm:separatedRI`): Separated by Two Parallel Lines (RI) -/

/-- **Theorem 4.1 (`thm:separatedRI`)**: Given a valid multigraph `(P, S)` with `P = C ∪ T₁ ∪ T₂`,
`C` in convex position, and `T₁, C, T₂` separated by two horizontal lines, there exists an
untangle sequence of length at most `S.card + tSegCount (T₁ ∪ T₂) S * P.card` using removal and
insertion choices. -/
theorem thm_separatedRI {T₁ C T₂ P : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hP : P = C ∪ T₁ ∪ T₂)
    (hsep : HorizontallySeparated T₁ C T₂)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S) :
    UntangleRI S (S.card + tSegCount (T₁ ∪ T₂) S * P.card) := by
  classical
  obtain ⟨p, hpinj, hpimg, hpord⟩ := exists_vert_order P
  set T := T₁ ∪ T₂
  -- Phase 1: eliminate all crossings involving a `T`-segment by strictly decreasing `etaT p T`!
  have hPh1 : ∀ (k : ℕ) (M : Multiset (Sym2 Point)),
      etaT p T M ≤ k → IsValidMultigraph P M →
      ReachableRI
        (fun W ↦ IsValidMultigraph P W ∧ W.card = M.card ∧
          ∀ s₁ ∈ W, ∀ s₂ ∈ W, ((∃ q ∈ T, q ∈ s₁) ∨ (∃ q ∈ T, q ∈ s₂)) → ¬ SegCross s₁ s₂)
        M k := by
    intro k
    induction k with
    | zero =>
      intro M hk hvM
      refine ReachableRI.done ⟨hvM, rfl, ?_⟩
      intro s₁ hs₁ s₂ hs₂ hTtouch hcr
      have hs₁_ne_s₂ : s₁ ≠ s₂ := fun h ↦ not_segCross_self _ (h ▸ hcr)
      have hs₂_er : s₂ ∈ M.erase s₁ := (Multiset.mem_erase_of_ne hs₁_ne_s₂.symm).mpr hs₂
      have hEq : M = s₁ ::ₘ s₂ ::ₘ (M.erase s₁).erase s₂ := by
        rw [Multiset.cons_erase hs₂_er, Multiset.cons_erase hs₁]
      obtain ⟨t₁, t₂, _, hlt, _⟩ :=
        exists_flip_etaT_lt hP hsep hpinj hpimg hpord hvM hEq hcr hTtouch
      dsimp only [T] at hk; omega
    | succ k ih =>
      intro M hk hvM
      by_cases hdone : ∀ s₁ ∈ M, ∀ s₂ ∈ M,
          ((∃ q ∈ T, q ∈ s₁) ∨ (∃ q ∈ T, q ∈ s₂)) → ¬ SegCross s₁ s₂
      · exact (ReachableRI.done ⟨hvM, rfl, hdone⟩).mono_budget (Nat.zero_le _)
      · push Not at hdone
        obtain ⟨s₁, hs₁, s₂, hs₂, hTtouch, hcr⟩ := hdone
        have hs₁_ne_s₂ : s₁ ≠ s₂ := fun h ↦ not_segCross_self _ (h ▸ hcr)
        have hs₂_er : s₂ ∈ M.erase s₁ := (Multiset.mem_erase_of_ne hs₁_ne_s₂.symm).mpr hs₂
        set R := (M.erase s₁).erase s₂
        have hEq : M = s₁ ::ₘ s₂ ::ₘ R := by
          rw [Multiset.cons_erase hs₂_er, Multiset.cons_erase hs₁]
        obtain ⟨t₁, t₂, hf, hlt, _⟩ :=
          exists_flip_etaT_lt hP hsep hpinj hpimg hpord hvM hEq hcr hTtouch
        have hv' : IsValidMultigraph P (t₁ ::ₘ t₂ ::ₘ R) := hf.validMultigraph (hEq ▸ hvM)
        refine ReachableRI.step (flipStep_iff.mpr ⟨R, s₁, s₂, t₁, t₂, hEq, rfl, hf⟩)
          ((ih (t₁ ::ₘ t₂ ::ₘ R) (by dsimp only [T] at hk ⊢; omega) hv').mono_pred ?_)
        rintro W ⟨hvW, hcardW, hnoW⟩
        refine ⟨hvW, ?_, hnoW⟩
        rw [hcardW, hEq, Multiset.card_cons, Multiset.card_cons,
          Multiset.card_cons, Multiset.card_cons]
  have hrun1 := hPh1 (etaT p T S) S le_rfl hv
  have heta_le : etaT p T S ≤ tSegCount T S * P.card := etaT_le p T S
  rw [add_comm]
  refine (hrun1.mono_budget heta_le).trans (fun W₁ hW₁ ↦ ?_)
  rcases hW₁ with ⟨hvW₁, hcardW₁, hnoT⟩
  -- Phase 2: split `W₁ = W_CC + W_T`, untangle `W_CC` in `≤ W_CC.card ≤ S.card` flips!
  let W_CC := W₁.filter (fun s ↦ ¬ ∃ q ∈ T, q ∈ s)
  let W_T := W₁.filter (fun s ↦ ∃ q ∈ T, q ∈ s)
  have hW₁_sp : W₁ = W_CC + W_T := by
    rw [add_comm]; exact (Multiset.filter_add_not _ W₁).symm
  have hT_out : ∀ q ∈ T, q ∉ convexHull ℝ (C : Set Point) := by
    intro q hq hqin
    obtain ⟨y₁, y₂, hy12, hT1, hC, hT2⟩ := horizontallySeparated_iff.mp hsep
    rcases Finset.mem_union.mp hq with hq1 | hq2
    · have hle : ∀ z ∈ convexHull ℝ (C : Set Point), z 1 ≤ y₁ := by
        let H : Set Point := {z | z 1 ≤ y₁}
        have hconvH : Convex ℝ H := by
          intro a ha b hb c₁ c₂ hc₁ hc₂ hsum
          change a 1 ≤ y₁ at ha; change b 1 ≤ y₁ at hb
          change ((c₁ • a + c₂ • b) : Point) 1 ≤ y₁
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have h1 : c₁ * y₁ + c₂ * y₁ = y₁ := by linear_combination y₁ * hsum
          nlinarith [mul_le_mul_of_nonneg_left ha hc₁, mul_le_mul_of_nonneg_left hb hc₂]
        exact convexHull_min (fun z hz ↦ (hC z (Finset.mem_coe.mp hz)).2.le) hconvH
      linarith [hT1 q hq1, hle q hqin]
    · have hge : ∀ z ∈ convexHull ℝ (C : Set Point), y₂ ≤ z 1 := by
        let H : Set Point := {z | y₂ ≤ z 1}
        have hconvH : Convex ℝ H := by
          intro a ha b hb c₁ c₂ hc₁ hc₂ hsum
          change y₂ ≤ a 1 at ha; change y₂ ≤ b 1 at hb
          change y₂ ≤ ((c₁ • a + c₂ • b) : Point) 1
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have h1 : c₁ * y₂ + c₂ * y₂ = y₂ := by linear_combination y₂ * hsum
          nlinarith [mul_le_mul_of_nonneg_left ha hc₁, mul_le_mul_of_nonneg_left hb hc₂]
        exact convexHull_min (fun z hz ↦ (hC z (Finset.mem_coe.mp hz)).1.le) hconvH
      linarith [hT2 q hq2, hge q hqin]
  have hvCC : IsValidMultigraph C W_CC := by
    rw [isValidMultigraph_iff]
    refine ⟨hvW₁.generalPosition.subset (Finset.coe_subset.mpr (by
      rw [hP]; exact Finset.subset_union_left.trans Finset.subset_union_left)), fun s hs ↦ ?_⟩
    have hsW := (Multiset.mem_filter.mp hs).1
    have hno := (Multiset.mem_filter.mp hs).2
    refine ⟨hvW₁.not_isDiag hsW, fun z hz ↦ ?_⟩
    have hzP : z ∈ C ∪ T₁ ∪ T₂ := hP ▸ hvW₁.mem_endpoints hsW hz
    rcases Finset.mem_union.mp hzP with hz1 | hz2
    · rcases Finset.mem_union.mp hz1 with hzC | hzT1
      · exact hzC
      · exact absurd ⟨z, Finset.mem_union_left _ hzT1, hz⟩ hno
    · exact absurd ⟨z, Finset.mem_union_right _ hz2, hz⟩ hno
  -- Golden Geometric Lemma preservation across `untangleRI_convex_linear`:
  have hPh2_raw := untangleRI_convex_linear hconv hvCC
  have hPh2_pres : ∀ {Q_pred : Multiset (Sym2 Point) → Prop} {M : Multiset (Sym2 Point)} {k : ℕ},
      IsValidMultigraph C M → (∀ s ∈ W_T, ∀ r ∈ M, ¬ SegCross s r) →
      ReachableRI Q_pred M k →
      ReachableRI (fun W ↦ Q_pred W ∧ ∀ s ∈ W_T, ∀ r ∈ W, ¬ SegCross s r) M k := by
    intro Q_pred M k hvM hnoM hrun
    induction hrun with
    | done hQ => exact ReachableRI.done ⟨hQ, hnoM⟩
    | @step S_a S_a' k_a hfs _ ih =>
      obtain ⟨R_a, s₁, s₂, t₁, t₂, hS, rfl, hf⟩ := flipStep_iff.mp hfs
      refine ReachableRI.step hfs (ih (hf.validMultigraph (hS ▸ hvM)) ?_)
      intro s hs r hr
      have hno₁ : ¬ SegCross s s₁ := hnoM s hs s₁ (by rw [hS]; simp)
      have hno₂ : ¬ SegCross s s₂ := hnoM s hs s₂ (by rw [hS]; simp)
      have hnot_int : ∀ a b c d : Point, s₁ = s(a, b) → s₂ = s(c, d) →
          ∀ x ∈ s, x ∉ interior (convexHull ℝ ({a, b, c, d} : Set Point)) := by
        intro a b c d h1 h2 x hx hint
        have hsub : ({a, b, c, d} : Set Point) ⊆ (C : Set Point) := by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact Finset.mem_coe.mpr
              (hvM.mem_endpoints (s := s₁) (by rw [hS]; simp) (by rw [h1]; simp))
          · exact Finset.mem_coe.mpr
              (hvM.mem_endpoints (s := s₁) (by rw [hS]; simp) (by rw [h1]; simp))
          · exact Finset.mem_coe.mpr
              (hvM.mem_endpoints (s := s₂) (by rw [hS]; simp) (by rw [h2]; simp))
          · exact Finset.mem_coe.mpr
              (hvM.mem_endpoints (s := s₂) (by rw [hS]; simp) (by rw [h2]; simp))
        have hintC : x ∈ interior (convexHull ℝ (C : Set Point)) :=
          interior_mono (convexHull_mono hsub) hint
        have hxP : x ∈ C ∪ T₁ ∪ T₂ := hP ▸ hvW₁.mem_endpoints (Multiset.mem_filter.mp hs).1 hx
        rcases Finset.mem_union.mp hxP with hx1 | hx2
        · rcases Finset.mem_union.mp hx1 with hxC | hxT1
          · exact notMem_interior_convexHull_of_isInConvexPosition hconv Set.Subset.rfl hxC hintC
          · exact hT_out x (Finset.mem_union_left _ hxT1) (interior_subset hintC)
        · exact hT_out x (Finset.mem_union_right _ hx2) (interior_subset hintC)
      have ⟨ht₁, ht₂⟩ := hf.not_segCross_of_not_mem_interior hno₁ hno₂ hnot_int
      rcases Multiset.mem_cons.mp hr with rfl | hr'
      · exact ht₁
      · rcases Multiset.mem_cons.mp hr' with rfl | hrR
        · exact ht₂
        · exact hnoM s hs r (by
            rw [hS]
            exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hrR))
  have hno_init : ∀ s ∈ W_T, ∀ r ∈ W_CC, ¬ SegCross s r := fun s hs r hr ↦
    hnoT s (Multiset.mem_filter.mp hs).1 r (Multiset.mem_filter.mp hr).1
      (Or.inl (Multiset.mem_filter.mp hs).2)
  have hPh2 := (hPh2_pres hvCC hno_init hPh2_raw).add_right (U := W_T)
  rw [← hW₁_sp] at hPh2
  have hWCC_le : W_CC.card ≤ S.card :=
    (Multiset.card_le_card (Multiset.filter_le (fun s ↦ ¬ ∃ q ∈ T, q ∈ s) W₁)).trans_eq hcardW₁
  refine (hPh2.mono_pred (fun W hW ↦ ?_)).mono_budget hWCC_le
  rcases hW with ⟨W_CC', rfl, hcf', hno'⟩
  rw [crossingFree_iff]; intro a ha b hb
  rcases Multiset.mem_add.mp ha with haC | haT <;> rcases Multiset.mem_add.mp hb with hbC | hbT
  · exact crossingFree_iff.mp hcf' a haC b hbC
  · exact fun hc ↦ hno' b hbT a haC hc.symm
  · exact hno' a haT b hbC
  · exact hnoT a (Multiset.mem_filter.mp haT).1 b (Multiset.mem_filter.mp hbT).1
      (Or.inl (Multiset.mem_filter.mp haT).2)

/-- **Theorem 4.1 (`thm:separatedRI`, `O(t n)` form)**: Restricting `P` to `activeVertices S` gives
a removal-and-insertion-choice untangle sequence of length
`≤ S.card + tSegCount (T₁ ∪ T₂) S * (2 * S.card) = O(t n)`. -/
theorem thm_separatedRI_tn {T₁ C T₂ P : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    (hP : P = C ∪ T₁ ∪ T₂)
    (hsep : HorizontallySeparated T₁ C T₂)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S) :
    UntangleRI S (S.card + tSegCount (T₁ ∪ T₂) S * (2 * S.card)) := by
  classical
  let P' := activeVertices S
  let C' := C ∩ P'
  let T₁' := T₁ ∩ P'
  let T₂' := T₂ ∩ P'
  have hP'_eq : P' = C' ∪ T₁' ∪ T₂' := by
    ext x
    simp only [C', T₁', T₂', Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hxP : x ∈ C ∪ T₁ ∪ T₂ := hP ▸ activeVertices_subset hv hx
      simp only [Finset.mem_union] at hxP
      tauto
    · rintro ((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨_, hx⟩) <;> exact hx
  have hconv' : EuclideanGeometry.IsInConvexPosition C' := hconv.subset Finset.inter_subset_left
  have hsep' : HorizontallySeparated T₁' C' T₂' := by
    obtain ⟨y₁, y₂, hy, h1, h2, h3⟩ := horizontallySeparated_iff.mp hsep
    exact horizontallySeparated_iff.mpr ⟨y₁, y₂, hy,
      fun p hp ↦ h1 p (Finset.mem_inter.mp hp).1,
      fun p hp ↦ h2 p (Finset.mem_inter.mp hp).1,
      fun p hp ↦ h3 p (Finset.mem_inter.mp hp).1⟩
  have hmain := thm_separatedRI hconv' hP'_eq hsep' hv.on_activeVertices
  have hP'_le : P'.card ≤ 2 * S.card := card_activeVertices_le S
  have ht_le : tSegCount (T₁' ∪ T₂') S ≤ tSegCount (T₁ ∪ T₂) S :=
    tSegCount_mono_left
      (Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left) S
  exact hmain.mono_budget (Nat.add_le_add_left (Nat.mul_le_mul ht_le hP'_le) S.card)

end Papers.arxiv_2307_00853
