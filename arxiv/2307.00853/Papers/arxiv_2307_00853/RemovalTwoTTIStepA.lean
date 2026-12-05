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

public import Papers.arxiv_2307_00853.RemovalTwoHelpers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 3.4 (`TTI` Case): `TT` Insertion and Step A Loop

This module proves `untangleR_TT_cons_of_TTI` and `stepA_cc_loop_outside`.
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### `TTI` Case: Untangling `s(q, q') ::ₘ S₁` and `Step A` (`CC` Farthest-First) -/

/-- Untangling `s(q, q') ::ₘ S₁` in `TTI'` when `S₁` is already crossing-free takes at most
`S₁.card` flips (even `≤ S₁.card`, matching `≤ n`). -/
theorem untangleR_TT_cons_of_TTI {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hq'_out : q' ∉ convexHull ℝ (C : Set Point))
    (hqq' : q ≠ q')
    (hTTI : (openSegment ℝ q q' ∩ convexHull ℝ (C : Set Point)).Nonempty)
    {P : Finset Point} (hP : P = insert q (insert q' C)) :
    ∀ (m : ℕ) (S₁ : Multiset (Sym2 Point)),
      S₁.card ≤ m → IsValidMultigraph P (s(q, q') ::ₘ S₁) → CrossingFree S₁ →
      UntangleR (s(q, q') ::ₘ S₁) m := by
  classical
  intro m
  induction m with
  | zero =>
    intro S₁ hcard _ _
    have hS0 : S₁ = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hS0
    exact ReachableR.done (by
      rw [crossingFree_iff]; intro a ha b hb
      rw [Multiset.mem_singleton.mp ha, Multiset.mem_singleton.mp hb]; exact not_segCross_self _)
  | succ m ih =>
    intro S₁ hcard hv hcfS₁
    have hvS₁ : IsValidMultigraph P S₁ := by
      rw [isValidMultigraph_iff]
      exact ⟨hv.generalPosition, fun s hs ↦
        ⟨hv.not_isDiag (Multiset.mem_cons_of_mem hs),
          fun x hx ↦ hv.mem_endpoints (Multiset.mem_cons_of_mem hs) hx⟩⟩
    -- 1. If `s(q, q') ::ₘ S₁` is already crossing-free, done!
    by_cases hcf_all : CrossingFree (s(q, q') ::ₘ S₁)
    · exact ReachableR.done hcf_all
    -- 2. If `s(q, q') ∈ S₁`, then `s(q, q')` crosses nothing in `S₁`, contradicting `¬ hcf_all`!
    have hno_TT : s(q, q') ∉ S₁ := by
      intro hmem; apply hcf_all; rw [crossingFree_iff]
      intro a ha b hb
      rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
        rcases Multiset.mem_cons.mp hb with rfl | hb'
      · exact not_segCross_self _
      · exact crossingFree_iff.mp hcfS₁ _ hmem _ hb'
      · exact crossingFree_iff.mp hcfS₁ _ ha' _ hmem
      · exact crossingFree_iff.mp hcfS₁ _ ha' _ hb'
    -- 3. If `S₁` has a `CTO'`-segment, strip it (uncrossable!) and apply `ih`!
    by_cases hCTO : ∃ s ∈ S₁, ∃ qa ∈ ({q, q'} : Finset Point), ∃ x ∈ C, s = s(qa, x) ∧
        Disjoint (openSegment ℝ qa x) (convexHull ℝ (C : Set Point))
    · obtain ⟨s, hsS₁, qa, hqa, x, hxC, rfl, hdisj⟩ := hCTO
      have hunc : IsUncrossable P s(qa, x) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqa
        rcases hqa with rfl | rfl
        · exact isUncrossable_CTO_of_TTI hP hTTI hdisj
        · have hP' : P = insert qa (insert q C) := by rw [hP, Finset.insert_comm]
          have hTTI' : (openSegment ℝ qa q ∩ convexHull ℝ (C : Set Point)).Nonempty := by
            rw [openSegment_symm]; exact hTTI
          exact isUncrossable_CTO_of_TTI hP' hTTI' hdisj
      set R := S₁.erase s(qa, x)
      have hS₁_eq : S₁ = s(qa, x) ::ₘ R := (Multiset.cons_erase hsS₁).symm
      have hR_card : R.card ≤ m := by
        have := congrArg Multiset.card hS₁_eq; rw [Multiset.card_cons] at this; omega
      have hvR : IsValidMultigraph P (s(q, q') ::ₘ R) := by
        rw [isValidMultigraph_iff]
        exact ⟨hv.generalPosition, fun r hr ↦ by
          have hr' : r ∈ s(q, q') ::ₘ S₁ := by
            rcases Multiset.mem_cons.mp hr with rfl | hrR
            · exact Multiset.mem_cons_self _ _
            · exact Multiset.mem_cons_of_mem (Multiset.mem_of_mem_erase hrR)
          exact ⟨hv.not_isDiag hr', fun z hz ↦ hv.mem_endpoints hr' hz⟩⟩
      have hcfR : CrossingFree R := by
        rw [crossingFree_iff]; intro a ha b hb
        exact crossingFree_iff.mp hcfS₁ a (Multiset.mem_of_mem_erase ha) b
          (Multiset.mem_of_mem_erase hb)
      have hsub := ih R hR_card hvR hcfR
      have hrew : s(q, q') ::ₘ S₁ = s(qa, x) ::ₘ (s(q, q') ::ₘ R) := by
        rw [hS₁_eq, Multiset.cons_swap]
      rw [hrew]
      exact (untangleR_cons_of_uncrossable hvR hunc hsub).mono_budget (Nat.le_succ m)
    · push Not at hCTO
      have hno_CTO : ∀ s ∈ S₁, ∀ qa ∈ ({q, q'} : Finset Point), ∀ x ∈ C, s = s(qa, x) →
          (openSegment ℝ qa x ∩ convexHull ℝ (C : Set Point)).Nonempty := by
        intro s hs qa hqa x hxC hseq
        exact Set.not_disjoint_iff_nonempty_inter.mp (hCTO s hs qa hqa x hxC hseq)
      -- 4. Check if `S₁` contains ANY `CT`-segment!
      by_cases hCT : ∃ s ∈ S₁, ∃ qa ∈ ({q, q'} : Finset Point), ∃ x ∈ C, s = s(qa, x)
      · obtain ⟨s₀, hs₀S₁, qa₀, hqa₀, x₀, hx₀C, hs₀_eq⟩ := hCT
        -- `x₀ ∉ lineThrough q q'` by general position!
        have hor₀_ne : orient q q' x₀ ≠ 0 := by
          have hqP : q ∈ P := by rw [hP]; simp
          have hq'P : q' ∈ P := by rw [hP]; simp
          have hx₀P : x₀ ∈ P := by
            rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx₀C)
          have hq_ne_x₀ : q ≠ x₀ := fun h ↦ by
            subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx₀C))
          have hq'_ne_x₀ : q' ≠ x₀ := fun h ↦ by
            subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx₀C))
          exact orient_ne_zero_of_inAffineGeneralPosition hv.generalPosition
            (Finset.mem_coe.mpr hqP) (Finset.mem_coe.mpr hq'P) (Finset.mem_coe.mpr hx₀P)
            hqq' hq_ne_x₀ hq'_ne_x₀
        set sgn : ℝ := if 0 < orient q q' x₀ then 1 else -1
        have hx₀_pos : 0 < sgn * orient q q' x₀ := by
          dsimp only [sgn]; split_ifs with h
          · linarith
          · have : orient q q' x₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hor₀_ne
            linarith
        -- Maximize `sgn * orient q q' x` over all `x ∈ C` that are endpoints of a `CT`-segment in
        -- `S₁` on the `sgn`-side!
        let candC : Finset Point := C.filter (fun x ↦
          0 < sgn * orient q q' x ∧ (s(q, x) ∈ S₁ ∨ s(q', x) ∈ S₁))
        have hcand_ne : candC.Nonempty := by
          refine ⟨x₀, Finset.mem_filter.mpr ⟨hx₀C, hx₀_pos, ?_⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqa₀
          rcases hqa₀ with rfl | rfl <;> [left; right] <;> rwa [← hs₀_eq]
        obtain ⟨x_max, hx_max_mem, hx_max_ge⟩ :=
          candC.exists_max_image (fun x ↦ sgn * orient q q' x) hcand_ne
        have hx_maxC : x_max ∈ C := (Finset.mem_filter.mp hx_max_mem).1
        have hx_max_pos : 0 < sgn * orient q q' x_max := (Finset.mem_filter.mp hx_max_mem).2.1
        have hx_max_S₁ : s(q, x_max) ∈ S₁ ∨ s(q', x_max) ∈ S₁ :=
          (Finset.mem_filter.mp hx_max_mem).2.2
        have hmax_all : ∀ s ∈ S₁, ∀ qa ∈ ({q, q'} : Finset Point), ∀ y ∈ C, s = s(qa, y) →
            0 < sgn * orient q q' y → sgn * orient q q' y ≤ sgn * orient q q' x_max := by
          intro s hs qa hqa y hyC hseq hypos
          refine hx_max_ge y (Finset.mem_filter.mpr ⟨hyC, hypos, ?_⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqa
          rcases hqa with rfl | rfl <;> [left; right] <;> rwa [← hseq]
        -- Pick `q_a ∈ {q, q'}` with `s(q_a, x_max) ∈ S₁`!
        obtain ⟨q_a, hqa_or, hs_max_mem⟩ : ∃ q_a, (q_a = q ∨ q_a = q') ∧ s(q_a, x_max) ∈ S₁ := by
          rcases hx_max_S₁ with h1 | h2
          · exact ⟨q, Or.inl rfl, h1⟩
          · exact ⟨q', Or.inr rfl, h2⟩
        have hlp0 : linePotential (lineThrough q_a x_max) S₁ = 0 :=
          linePotential_zero_of_max_TTI hconv hq_out hq'_out hTTI hP hvS₁ hcfS₁ hno_TT hno_CTO
            hqa_or hx_maxC hs_max_mem sgn hx_max_pos hmax_all
        -- Split `s(q, q') ::ₘ S₁` along `lineThrough q_a x_max`!
        -- `s(q, q')` has `q_a` on `lineThrough q_a x_max` and the other point `q_b` strictly on one
        -- side!
        have hqa_out : q_a ∉ convexHull ℝ (C : Set Point) := by
          rcases hqa_or with rfl | rfl <;> assumption
        have hqa_ne_x : q_a ≠ x_max := fun h ↦ by
          subst h; exact hqa_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx_maxC))
        set q_b : Point := if q_a = q then q' else q
        have hqb_ne0 : orient q_a x_max q_b ≠ 0 := by
          rcases hqa_or with hqa_eq | hqa_eq
          · dsimp only [q_b]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqa_eq h), hqa_eq]
            intro h0
            have : orient q q' x_max = 0 := by rw [orient_swap_right]; linarith
            rw [this, mul_zero] at hx_max_pos; exact lt_irrefl 0 hx_max_pos
          · dsimp only [q_b]
            have hne : q_a ≠ q := hqa_eq ▸ hqq'.symm
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hqa_eq]
            intro h0
            have : orient q q' x_max = 0 := by
              rw [orient_cycle, orient_cycle]; exact h0
            rw [this, mul_zero] at hx_max_pos; exact lt_irrefl 0 hx_max_pos
        -- Define oriented normal `v` of `lineThrough q_a x_max` so `inner v q_b > c`!
        obtain ⟨v₀, hv₀_ne, c₀, hnorm₀⟩ := (isLine_lineThrough hqa_ne_x).exists_normal
        have hqb_val_ne : inner ℝ v₀ q_b ≠ c₀ := fun heq ↦
          hqb_ne0 ((mem_lineThrough_iff_orient_eq_zero hqa_ne_x).mp ((hnorm₀ q_b).mpr heq))
        set eps : ℝ := if c₀ < inner ℝ v₀ q_b then 1 else -1
        have heps_ne : eps ≠ 0 := by dsimp only [eps]; split_ifs <;> norm_num
        set v : Point := eps • v₀
        set c : ℝ := eps * c₀
        have hv_ne : v ≠ 0 := smul_ne_zero heps_ne hv₀_ne
        have hnorm : ∀ x : Point, x ∈ lineThrough q_a x_max ↔ inner ℝ v x = c := fun x ↦ by
          dsimp only [v, c]; rw [real_inner_smul_left, mul_right_inj' heps_ne]; exact hnorm₀ x
        have hqb_gt : c < inner ℝ v q_b := by
          dsimp only [v, c, eps]; rw [real_inner_smul_left]
          split_ifs with h
          · linarith
          · have : inner ℝ v₀ q_b < c₀ := lt_of_le_of_ne (not_lt.mp h) hqb_val_ne
            linarith
        have hqa_eq : inner ℝ v q_a = c :=
          (hnorm q_a).mp ((mem_lineThrough_iff_orient_eq_zero hqa_ne_x).mpr (orient_self_left _ _))
        have hxmax_eq : inner ℝ v x_max = c :=
          (hnorm x_max).mp
            ((mem_lineThrough_iff_orient_eq_zero hqa_ne_x).mpr (orient_self_right _ _))
        -- Partition `S₁` into `S_le` (all endpoints `≤ c`, contains `s(q_a, x_max)`!) and `S_gt`
        -- (at least one endpoint `> c`)!
        let S_le := S₁.filter (fun s ↦ ∀ p ∈ s, inner ℝ v p ≤ c)
        let S_gt := S₁.filter (fun s ↦ ¬ ∀ p ∈ s, inner ℝ v p ≤ c)
        have hS₁_split : S₁ = S_le + S_gt := (Multiset.filter_add_not _ S₁).symm
        have hs_max_le : s(q_a, x_max) ∈ S_le := by
          refine Multiset.mem_filter.mpr ⟨hs_max_mem, fun p hp ↦ ?_⟩
          simp only [Sym2.mem_iff] at hp
          rcases hp with rfl | rfl <;> linarith
        have hSgt_card : S_gt.card ≤ m := by
          have h1 : S₁.card = S_le.card + S_gt.card := by rw [hS₁_split, Multiset.card_add]
          have h2 : 1 ≤ S_le.card := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hs_max_le⟩
          omega
        let P₁ := P.filter (fun p ↦ inner ℝ v p ≤ c)
        let P₂ := P.filter (fun p ↦ c ≤ inner ℝ v p)
        have hind : IndepSubsets P₁ P₂ :=
          indepSubsets_of_line hv_ne c (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
            (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
        have hv_Sle : IsValidMultigraph P₁ S_le := by
          rw [isValidMultigraph_iff]
          refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
            fun s hs ↦ ?_⟩
          have hsS₁ := (Multiset.mem_filter.mp hs).1
          exact ⟨hvS₁.not_isDiag hsS₁, fun x hx ↦
            Finset.mem_filter.mpr ⟨hvS₁.mem_endpoints hsS₁ hx, (Multiset.mem_filter.mp hs).2 x hx⟩⟩
        have hv_Sgt : IsValidMultigraph P₂ (s(q, q') ::ₘ S_gt) := by
          rw [isValidMultigraph_iff]
          refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
            fun s hs ↦ ?_⟩
          rcases Multiset.mem_cons.mp hs with rfl | hs'
          · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqq', fun x hx ↦ ?_⟩
            refine Finset.mem_filter.mpr ⟨hv.mem_endpoints (Multiset.mem_cons_self _ _) hx, ?_⟩
            simp only [Sym2.mem_iff] at hx
            rcases hqa_or with rfl | rfl
            · dsimp only [q_b] at hqb_gt; simp only [↓reduceIte] at hqb_gt
              rcases hx with rfl | rfl <;> linarith
            · dsimp only [q_b] at hqb_gt
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqq'.symm)] at hqb_gt
              rcases hx with rfl | rfl <;> linarith
          · have hsS₁ := (Multiset.mem_filter.mp hs').1
            refine ⟨hvS₁.not_isDiag hsS₁, fun x hx ↦ ?_⟩
            refine Finset.mem_filter.mpr ⟨hvS₁.mem_endpoints hsS₁ hx, ?_⟩
            have hnotle := (Multiset.mem_filter.mp hs').2
            push Not at hnotle
            obtain ⟨y, hys, hygt⟩ := hnotle
            induction s using Sym2.ind with | _ a b =>
            have hno_lc := (linePotential_eq_zero_iff ..).mp hlp0 s(a, b) hsS₁
            have hprod : 0 ≤ (inner ℝ v a - c) * (inner ℝ v b - c) := by
              by_contra hlt; push Not at hlt
              apply hno_lc
              rw [lineCrossSeg_iff_of_normal hnorm a b]
              exact hlt
            simp only [Sym2.mem_iff] at hys hx
            rcases hys with rfl | rfl <;> rcases hx with rfl | rfl <;> nlinarith
        have hcf_Sle : CrossingFree S_le := by
          rw [crossingFree_iff]; intro a ha b hb
          exact crossingFree_iff.mp hcfS₁ a (Multiset.mem_filter.mp ha).1 b
            (Multiset.mem_filter.mp hb).1
        have hcf_Sgt : CrossingFree S_gt := by
          rw [crossingFree_iff]; intro a ha b hb
          exact crossingFree_iff.mp hcfS₁ a (Multiset.mem_filter.mp ha).1 b
            (Multiset.mem_filter.mp hb).1
        have hv_Sgt_P : IsValidMultigraph P (s(q, q') ::ₘ S_gt) := by
          rw [isValidMultigraph_iff]
          exact ⟨hv.generalPosition, fun s hs ↦
            ⟨hv_Sgt.not_isDiag hs, fun x hx ↦
              Finset.filter_subset _ P (hv_Sgt.mem_endpoints hs hx)⟩⟩
        have hIH := ih S_gt hSgt_card hv_Sgt_P hcf_Sgt
        have hcomb := untangleR_add_of_indep hind hv_Sle hv_Sgt
          (ReachableR.done hcf_Sle : UntangleR S_le 0) hIH
        rw [zero_add] at hcomb
        have hrew : S_le + (s(q, q') ::ₘ S_gt) = s(q, q') ::ₘ S₁ := by
          rw [Multiset.add_cons, ← hS₁_split]
        rw [hrew] at hcomb
        exact hcomb.mono_budget (Nat.le_succ m)
      · -- 5. `S₁` has NO `CT`-segments and NO `s(q, q')` → `S₁` is pure `CC`!
        push Not at hCT
        have hvS₁_C : IsValidMultigraph C S₁ := by
          rw [isValidMultigraph_iff]
          refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (by
            rw [hP]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _))),
            fun s hs ↦ ⟨hvS₁.not_isDiag hs, fun x hx ↦ ?_⟩⟩
          induction s using Sym2.ind with | _ a b =>
          have haP := hvS₁.mem_endpoints hs (by simp : a ∈ s(a, b))
          have hbP := hvS₁.mem_endpoints hs (by simp : b ∈ s(a, b))
          have hne_ab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hvS₁.not_isDiag hs)
          have hmemC : ∀ u v : Point, s(u, v) ∈ S₁ → u ≠ v → u ∈ P → v ∈ P → u ∈ C := by
            intro u v huv hne huP hvP
            rw [hP] at huP hvP
            rcases Finset.mem_insert.mp huP with hu_q | huP'
            · rcases Finset.mem_insert.mp hvP with hv_q | hvP'
              · exact absurd (hu_q.trans hv_q.symm) hne
              · rcases Finset.mem_insert.mp hvP' with hv_q' | hvC
                · rw [hu_q, hv_q'] at huv; exact absurd huv hno_TT
                · rw [hu_q] at huv; exact absurd rfl (hCT s(q, v) huv q (by simp) v hvC)
            · rcases Finset.mem_insert.mp huP' with hu_q' | huC
              · rcases Finset.mem_insert.mp hvP with hv_q | hvP'
                · rw [hu_q', hv_q, Sym2.eq_swap] at huv; exact absurd huv hno_TT
                · rcases Finset.mem_insert.mp hvP' with hv_q' | hvC
                  · exact absurd (hu_q'.trans hv_q'.symm) hne
                  · rw [hu_q'] at huv; exact absurd rfl (hCT s(q', v) huv q' (by simp) v hvC)
              · exact huC
          simp only [Sym2.mem_iff] at hx
          rcases hx with hxa | hxb
          · rw [hxa]; exact hmemC a b hs hne_ab haP hbP
          · rw [hxb]; rw [Sym2.eq_swap] at hs
            exact hmemC b a hs hne_ab.symm hbP haP
        -- Since `¬ CrossingFree (s(q, q') ::ₘ S₁)` and `CrossingFree S₁`, `s(q, q')` crosses some
        -- `s(p₁, p₂) ∈ S₁`!
        have hex_cr : ∃ s ∈ S₁, SegCross s(q, q') s := by
          by_contra hno; push Not at hno; apply hcf_all
          rw [crossingFree_iff]; intro a ha b hb
          rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
        rcases Multiset.mem_cons.mp hb with rfl | hb'
          · exact not_segCross_self _
          · exact hno b hb'
          · exact fun hc ↦ hno a ha' hc.symm
          · exact crossingFree_iff.mp hcfS₁ a ha' b hb'
        obtain ⟨s_cr, hs_cr_S₁, hcr_seg⟩ := hex_cr
        induction s_cr using Sym2.ind with | _ p₁ p₂ =>
        have hp₁C : p₁ ∈ C := hvS₁_C.mem_endpoints hs_cr_S₁ (by simp)
        have hp₂C : p₂ ∈ C := hvS₁_C.mem_endpoints hs_cr_S₁ (by simp)
        have hp₁₂ : p₁ ≠ p₂ := Sym2.mk_isDiag_iff.not.mp (hvS₁_C.not_isDiag hs_cr_S₁)
        set R := S₁.erase s(p₁, p₂)
        have hS₁_eq : S₁ = s(p₁, p₂) ::ₘ R := (Multiset.cons_erase hs_cr_S₁).symm
        have hR_card : R.card ≤ m := by
          have := congrArg Multiset.card hS₁_eq; rw [Multiset.card_cons] at this; omega
        have hStep_eq : s(q, q') ::ₘ S₁ = s(q, q') ::ₘ s(p₁, p₂) ::ₘ R := by rw [hS₁_eq]
        refine ReachableR.step hStep_eq hcr_seg (fun t₁ t₂ hf ↦ ?_)
        -- `lineThrough p₁ p₂` crosses ZERO segments of `R` (convex `C` + `CrossingFree S₁`)
        -- and separates `q` and `q'` strictly!
        obtain ⟨v₀, hv₀_ne, c₀, hnorm₀⟩ := (isLine_lineThrough hp₁₂).exists_normal
        have hcr_pp : ProperCross q q' p₁ p₂ := (segCross_mk ..).mp hcr_seg
        have hqq'_sep : (inner ℝ v₀ q - c₀) * (inner ℝ v₀ q' - c₀) < 0 := by
          have hlc : LineCrossSeg (lineThrough p₁ p₂) s(q, q') :=
            (lineCrossSeg_lineThrough_iff hp₁₂ q q').mpr hcr_pp.right_lt
          exact (lineCrossSeg_iff_of_normal hnorm₀ q q').mp hlc
        set eps : ℝ := if inner ℝ v₀ q < c₀ then 1 else -1
        have heps_ne : eps ≠ 0 := by dsimp only [eps]; split_ifs <;> norm_num
        set v : Point := eps • v₀
        set c : ℝ := eps * c₀
        have hv_ne : v ≠ 0 := smul_ne_zero heps_ne hv₀_ne
        have hnorm : ∀ x : Point, x ∈ lineThrough p₁ p₂ ↔ inner ℝ v x = c := fun x ↦ by
          dsimp only [v, c]; rw [real_inner_smul_left, mul_right_inj' heps_ne]; exact hnorm₀ x
        have hq_lt : inner ℝ v q < c := by
          dsimp only [v, c, eps]; rw [real_inner_smul_left]
          split_ifs with h
          · linarith
          · have hq_ne : inner ℝ v₀ q ≠ c₀ := fun heq ↦ by
              rw [heq, sub_self, zero_mul] at hqq'_sep; exact lt_irrefl 0 hqq'_sep
            have : c₀ < inner ℝ v₀ q := lt_of_le_of_ne (not_lt.mp h) hq_ne.symm
            linarith
        have hq'_gt : c < inner ℝ v q' := by
          have hmul : (inner ℝ v q - c) * (inner ℝ v q' - c) < 0 := by
            dsimp only [v, c]; rw [real_inner_smul_left, real_inner_smul_left]
            have hsq : eps * eps = 1 := by dsimp only [eps]; split_ifs <;> ring
            calc (eps * inner ℝ v₀ q - eps * c₀) * (eps * inner ℝ v₀ q' - eps * c₀)
                = (eps * eps) * ((inner ℝ v₀ q - c₀) * (inner ℝ v₀ q' - c₀)) := by ring
              _ = (inner ℝ v₀ q - c₀) * (inner ℝ v₀ q' - c₀) := by rw [hsq, one_mul]
              _ < 0 := hqq'_sep
          nlinarith
        have hp₁_eq : inner ℝ v p₁ = c :=
          (hnorm p₁).mp ((mem_lineThrough_iff_orient_eq_zero hp₁₂).mpr (orient_self_left _ _))
        have hp₂_eq : inner ℝ v p₂ = c :=
          (hnorm p₂).mp ((mem_lineThrough_iff_orient_eq_zero hp₁₂).mpr (orient_self_right _ _))
        -- Split `R` along `lineThrough p₁ p₂` into `R₁` (`≤ c`) and `R₂` (`≥ c`)!
        let R₁ := R.filter (fun s ↦ ∀ p ∈ s, inner ℝ v p ≤ c)
        let R₂ := R.filter (fun s ↦ ¬ ∀ p ∈ s, inner ℝ v p ≤ c)
        have hR_split : R = R₁ + R₂ := (Multiset.filter_add_not _ R).symm
        let P₁ := P.filter (fun p ↦ inner ℝ v p ≤ c)
        let P₂ := P.filter (fun p ↦ c ≤ inner ℝ v p)
        have hind : IndepSubsets P₁ P₂ :=
          indepSubsets_of_line hv_ne c (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
            (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
        have hR_no_lc : ∀ s ∈ R, ¬ LineCrossSeg (lineThrough p₁ p₂) s := by
          intro s hs
          have hsS₁ : s ∈ S₁ := Multiset.mem_of_mem_erase hs
          induction s using Sym2.ind with | _ a b =>
          rw [lineCrossSeg_lineThrough_iff_segCross_of_convex hconv hvS₁_C.generalPosition hp₁C hp₂C
            (hvS₁_C.mem_endpoints hsS₁ (by simp : a ∈ s(a, b)))
            (hvS₁_C.mem_endpoints hsS₁ (by simp : b ∈ s(a, b))) hp₁₂]
          exact crossingFree_iff.mp hcfS₁ _ hs_cr_S₁ _ hsS₁
        have hR₂_ge : ∀ s ∈ R₂, ∀ p ∈ s, c ≤ inner ℝ v p := by
          intro s hs p hp
          have hsR := (Multiset.mem_filter.mp hs).1
          have hnotle := (Multiset.mem_filter.mp hs).2
          push Not at hnotle
          obtain ⟨y, hys, hygt⟩ := hnotle
          induction s using Sym2.ind with | _ a b =>
          have hno_lc := hR_no_lc s(a, b) hsR
          have hprod : 0 ≤ (inner ℝ v a - c) * (inner ℝ v b - c) := by
            by_contra hlt; push Not at hlt
            exact hno_lc ((lineCrossSeg_iff_of_normal hnorm a b).mpr hlt)
          simp only [Sym2.mem_iff] at hys hp
          rcases hys with rfl | rfl <;> rcases hp with rfl | rfl <;> nlinarith
        have hbranch : ∀ pa pb : Point, (pa = p₁ ∧ pb = p₂) ∨ (pa = p₂ ∧ pb = p₁) →
            ({t₁, t₂} : Multiset (Sym2 Point)) = {s(q, pa), s(q', pb)} →
            UntangleR (t₁ ::ₘ t₂ ::ₘ R) m := by
          intro pa pb hpab hout
          have hpaC : pa ∈ C := by rcases hpab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hpbC : pb ∈ C := by rcases hpab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hpa_eq : inner ℝ v pa = c := by
            rcases hpab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hpb_eq : inner ℝ v pb = c := by
            rcases hpab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hqpa_ne : q ≠ pa := fun h ↦ by
            subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpaC))
          have hq'pb_ne : q' ≠ pb := fun h ↦ by
            subst h; exact hq'_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpbC))
          have hpair : (t₁ ::ₘ t₂ ::ₘ 0 : Multiset (Sym2 Point)) =
              s(q, pa) ::ₘ s(q', pb) ::ₘ 0 := hout
          have hW_eq : t₁ ::ₘ t₂ ::ₘ R = (s(q, pa) ::ₘ R₁) + (s(q', pb) ::ₘ R₂) := by
            have h1 : t₁ ::ₘ t₂ ::ₘ R = (t₁ ::ₘ t₂ ::ₘ 0) + R := by
              rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
            rw [h1, hpair, hR_split, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add,
              Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]
          rw [hW_eq]
          have hvR₁_C : IsValidMultigraph C R₁ := by
            rw [isValidMultigraph_iff]
            exact ⟨hvS₁_C.generalPosition, fun s hs ↦
              ⟨hvS₁_C.not_isDiag (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hs).1),
                fun x hx ↦ hvS₁_C.mem_endpoints
                  (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hs).1) hx⟩⟩
          have hvR₂_C : IsValidMultigraph C R₂ := by
            rw [isValidMultigraph_iff]
            exact ⟨hvS₁_C.generalPosition, fun s hs ↦
              ⟨hvS₁_C.not_isDiag (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hs).1),
                fun x hx ↦ hvS₁_C.mem_endpoints
                  (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hs).1) hx⟩⟩
          have hcfR₁ : CrossingFree R₁ := by
            rw [crossingFree_iff]; intro a ha b hb
            exact crossingFree_iff.mp hcfS₁ a
              (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp ha).1) b
              (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hb).1)
          have hcfR₂ : CrossingFree R₂ := by
            rw [crossingFree_iff]; intro a ha b hb
            exact crossingFree_iff.mp hcfS₁ a
              (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp ha).1) b
              (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hb).1)
          have hv1_P₁ : IsValidMultigraph P₁ (s(q, pa) ::ₘ R₁) := by
            rw [isValidMultigraph_iff]
            refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
              fun s hs ↦ ?_⟩
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqpa_ne, fun x hx ↦ ?_⟩
              simp only [Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨by rw [hP]; simp, hq_lt.le⟩
              · exact Finset.mem_filter.mpr
                  ⟨by rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpaC),
                    hpa_eq.le⟩
            · exact ⟨hvR₁_C.not_isDiag hs', fun x hx ↦
                Finset.mem_filter.mpr ⟨by
                  rw [hP]
                  exact Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (hvR₁_C.mem_endpoints hs' hx)),
                  (Multiset.mem_filter.mp hs').2 x hx⟩⟩
          have hv2_P₂ : IsValidMultigraph P₂ (s(q', pb) ::ₘ R₂) := by
            rw [isValidMultigraph_iff]
            refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
              fun s hs ↦ ?_⟩
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · refine ⟨Sym2.mk_isDiag_iff.not.mpr hq'pb_ne, fun x hx ↦ ?_⟩
              simp only [Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨by rw [hP]; simp, hq'_gt.le⟩
              · exact Finset.mem_filter.mpr
                  ⟨by rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpbC),
                    hpb_eq.ge⟩
            · exact ⟨hvR₂_C.not_isDiag hs', fun x hx ↦
                Finset.mem_filter.mpr ⟨by
                  rw [hP]
                  exact Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (hvR₂_C.mem_endpoints hs' hx)),
                  hR₂_ge s hs' x hx⟩⟩
          have hgen_q :
              EuclideanSpace.InAffineGeneralPosition ((insert q C : Finset Point) : Set Point) :=
            hv.generalPosition.subset (Finset.coe_subset.mpr (by
              rw [hP]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxC
              · simp
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxC)))
          have hgen_q' :
              EuclideanSpace.InAffineGeneralPosition ((insert q' C : Finset Point) : Set Point) :=
            hv.generalPosition.subset (Finset.coe_subset.mpr (by
              rw [hP]; exact Finset.subset_insert _ _))
          have hu1 := lem_farthestFirst hconv hgen_q hpaC hqpa_ne hvR₁_C hcfR₁
          have hu2 := lem_farthestFirst hconv hgen_q' hpbC hq'pb_ne hvR₂_C hcfR₂
          have hcomb := untangleR_add_of_indep hind hv1_P₁ hv2_P₂ hu1 hu2
          refine hcomb.mono_budget ?_
          have hsum_card : R₁.card + R₂.card = R.card := by rw [← Multiset.card_add, ← hR_split]
          omega
        rcases isFlipOutcome_pair_eq hf with h1 | h2
        · exact hbranch p₁ p₂ (Or.inl ⟨rfl, rfl⟩) h1
        · exact hbranch p₂ p₁ (Or.inr ⟨rfl, rfl⟩) h2

/-- Step A (`CC` farthest-first loop) in `TTI'` (and also reusable in `TTO'`!): given a
crossing-free valid multigraph `S₁` on `P = insert q (insert q' C)` (`q, q' ∉ convexHull ℝ C`, `C`
convex), starting from `s(q, p₁) ::ₘ S₁`, repeatedly flipping `s(q, p)` with the farthest crossing
segment in `S₁` whenever that segment is a `CC`-segment takes at most `S_CC.card ≤ S₁.card` flips
and reaches a state `s(q, p') ::ₘ S₁'` where `S₁'` is crossing-free, has the exact same non-`CC`
segments as `S₁`, has `S₁'.card = S₁.card`, and either `s(q, p')` crosses zero segments of `S₁'`
or the farthest crossing segment of `s(q, p')` in `S₁'` is a `q'`-segment (hence `s(q, p')`
crosses at least one `q'`-segment in `S₁'`). -/
theorem stepA_cc_loop_outside {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hq'_out : q' ∉ convexHull ℝ (C : Set Point))
    (hqq' : q ≠ q')
    {P : Finset Point} (hP : P = insert q (insert q' C))
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point)) :
    ∀ (m : ℕ) (S_CC S_T : Multiset (Sym2 Point)) (p₁ : Point),
      S_CC.card ≤ m → p₁ ∈ C →
      IsValidMultigraph C S_CC →
      IsValidMultigraph P S_T →
      (∀ s ∈ S_T, q ∈ s ∨ q' ∈ s) →
      CrossingFree (S_CC + S_T) →
      ReachableR
        (fun W ↦ ∃ (p' : Point) (S_CC' : Multiset (Sym2 Point)),
          W = s(q, p') ::ₘ (S_CC' + S_T) ∧ p' ∈ C ∧
          IsValidMultigraph C S_CC' ∧ S_CC'.card = S_CC.card ∧
          CrossingFree (S_CC' + S_T) ∧
          ((∀ s ∈ S_CC' + S_T, ¬ SegCross s(q, p') s) ∨
            ∃ r ∈ C, s(q', r) ∈ S_T ∧ SegCross s(q, p') s(q', r)))
        (s(q, p₁) ::ₘ (S_CC + S_T)) m := by
  classical
  -- Strengthen with an active/inactive split `S_CC = S_act + S_inact` where `S_inact` never crosses
  -- `s(q, p₁)` or any future `s(q, p')` (separated by previously created chords `lineThrough p
  -- pa`!).
  -- Actually, even cleaner: induct on `m` with `S_act` on the `q`-side of a set of convex chords!
  -- Wait: use `S_CC = S_act + S_inact` with a finite list of half-plane barriers? No — JUST split
  -- `S_CC` by `P_act ⊆ C` with `q` and `p₁` inside the half-plane intersection!
  suffices hstrong : ∀ (m : ℕ) (C_act : Finset Point) (S_act S_inact S_T : Multiset (Sym2 Point))
      (p₁ : Point),
      S_act.card ≤ m → C_act ⊆ C → p₁ ∈ C_act →
      IsValidMultigraph C_act S_act →
      IsValidMultigraph C S_inact →
      IsValidMultigraph P S_T →
      (∀ s ∈ S_T, q ∈ s ∨ q' ∈ s) →
      CrossingFree (S_act + S_inact + S_T) →
      (∀ s ∈ S_inact, ∀ p ∈ C_act, ¬ SegCross s(q, p) s) →
      (∀ a ∈ C_act, ∀ b ∈ C_act, ∀ s ∈ S_inact, ¬ SegCross s(a, b) s) →
      ReachableR
        (fun W ↦ ∃ (p' : Point) (S_act' : Multiset (Sym2 Point)),
          W = s(q, p') ::ₘ (S_act' + S_inact + S_T) ∧ p' ∈ C_act ∧
          IsValidMultigraph C_act S_act' ∧ S_act'.card = S_act.card ∧
          CrossingFree (S_act' + S_inact + S_T) ∧
          ((∀ s ∈ S_act' + S_inact + S_T, ¬ SegCross s(q, p') s) ∨
            ∃ r ∈ C, s(q', r) ∈ S_T ∧ SegCross s(q, p') s(q', r)))
        (s(q, p₁) ::ₘ (S_act + S_inact + S_T)) m by
    intro m S_CC S_T p₁ hcard hp₁ hvCC hvT hT_inc hcf
    have h0 := hstrong m C S_CC 0 S_T p₁ hcard (Finset.Subset.refl C) hp₁ hvCC
      (by rw [isValidMultigraph_iff]; exact ⟨hvCC.generalPosition,
        fun _ h ↦ absurd h (Multiset.notMem_zero _)⟩)
      hvT hT_inc (by simpa using hcf)
      (fun _ h ↦ absurd h (Multiset.notMem_zero _))
      (fun _ _ _ _ _ h ↦ absurd h (Multiset.notMem_zero _))
    simp only [add_zero] at h0
    refine h0.mono_pred (fun W hW ↦ ?_)
    rcases hW with ⟨p', S_act', rfl, hp', hv', hcard', hcf', hterm⟩
    exact ⟨p', S_act', rfl, hp', hv', hcard', hcf', hterm⟩
  intro m
  induction m with
  | zero =>
    intro C_act S_act S_inact S_T p₁ hcard hCsub hp₁ hvAct hvInact hvT hT_inc hcf hInact_q _
    have hAct0 : S_act = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hAct0
    refine ReachableR.done ⟨p₁, 0, rfl, hp₁, hvAct, rfl, hcf, ?_⟩
    by_cases hcrT : ∃ s ∈ S_T, SegCross s(q, p₁) s
    · right
      obtain ⟨s, hsT, hcrs⟩ := hcrT
      induction s using Sym2.ind with | _ a b =>
      have ha_ne_q : a ≠ q := fun h ↦ by
        subst h; exact not_segCross_of_shared_endpoint (p := a) (by simp) (by simp) hcrs
      have hb_ne_q : b ≠ q := fun h ↦ by
        subst h; exact not_segCross_of_shared_endpoint (p := b) (by simp) (by simp) hcrs
      have hq's : q' ∈ s(a, b) := (hT_inc s(a, b) hsT).resolve_left (by
        simp only [Sym2.mem_iff]; push Not; exact ⟨ha_ne_q.symm, hb_ne_q.symm⟩)
      have hne_ab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hvT.not_isDiag hsT)
      simp only [Sym2.mem_iff] at hq's
      rcases hq's with rfl | rfl
      · have hbP : b ∈ insert q (insert q' C) := hP ▸ hvT.mem_endpoints hsT (by simp)
        rcases Finset.mem_insert.mp hbP with rfl | hbP'
        · exact absurd rfl hb_ne_q
        · rcases Finset.mem_insert.mp hbP' with rfl | hbC
          · exact absurd rfl hne_ab
          · exact ⟨b, hbC, hsT, hcrs⟩
      · have haP : a ∈ insert q (insert q' C) := hP ▸ hvT.mem_endpoints hsT (by simp)
        rcases Finset.mem_insert.mp haP with rfl | haP'
        · exact absurd rfl ha_ne_q
        · rcases Finset.mem_insert.mp haP' with rfl | haC
          · exact absurd rfl hne_ab
          · rw [Sym2.eq_swap (a := a) (b := q')] at hsT hcrs
            exact ⟨a, haC, hsT, hcrs⟩
    · left; push Not at hcrT
      intro s hs
      rw [zero_add] at hs
      rcases Multiset.mem_add.mp hs with hIn | hT
      · exact hInact_q s hIn p₁ hp₁
      · exact hcrT s hT
  | succ m ih =>
    intro C_act S_act S_inact S_T p₁ hcard hCsub hp₁ hvAct hvInact hvT hT_inc hcf hInact_q hInact_cc
    have hp₁C : p₁ ∈ C := hCsub hp₁
    have hqp₁ : q ≠ p₁ := fun h ↦ by
      subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp₁C))
    -- If `s(q, p₁)` already crosses a `q'`-segment in `S_T`, wait — we want to check whether the
    -- FARTHEST crossing in `S_act + S_inact + S_T` is in `S_act` or in `S_T`!
    -- Even better: if `s(q, p₁)` crosses ANY `s(q', r) ∈ S_T`, the postcondition ALREADY HOLDS!
    by_cases hcrT : ∃ s ∈ S_T, SegCross s(q, p₁) s
    · refine ReachableR.done ⟨p₁, S_act, rfl, hp₁, hvAct, rfl, hcf, Or.inr ?_⟩
      obtain ⟨s, hsT, hcrs⟩ := hcrT
      induction s using Sym2.ind with | _ a b =>
      have ha_ne_q : a ≠ q := fun h ↦ by
        subst h; exact not_segCross_of_shared_endpoint (p := a) (by simp) (by simp) hcrs
      have hb_ne_q : b ≠ q := fun h ↦ by
        subst h; exact not_segCross_of_shared_endpoint (p := b) (by simp) (by simp) hcrs
      have hq's : q' ∈ s(a, b) := (hT_inc s(a, b) hsT).resolve_left (by
        simp only [Sym2.mem_iff]; push Not; exact ⟨ha_ne_q.symm, hb_ne_q.symm⟩)
      have hne_ab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hvT.not_isDiag hsT)
      simp only [Sym2.mem_iff] at hq's
      rcases hq's with rfl | rfl
      · have hbP : b ∈ insert q (insert q' C) := hP ▸ hvT.mem_endpoints hsT (by simp)
        rcases Finset.mem_insert.mp hbP with rfl | hbP'
        · exact absurd rfl hb_ne_q
        · rcases Finset.mem_insert.mp hbP' with rfl | hbC
          · exact absurd rfl hne_ab
          · exact ⟨b, hbC, hsT, hcrs⟩
      · have haP : a ∈ insert q (insert q' C) := hP ▸ hvT.mem_endpoints hsT (by simp)
        rcases Finset.mem_insert.mp haP with rfl | haP'
        · exact absurd rfl ha_ne_q
        · rcases Finset.mem_insert.mp haP' with rfl | haC
          · exact absurd rfl hne_ab
          · rw [Sym2.eq_swap (a := a) (b := q')] at hsT hcrs
            exact ⟨a, haC, hsT, hcrs⟩
    · push Not at hcrT
      by_cases hcrAct : ∃ s ∈ S_act, SegCross s(q, p₁) s
      · -- `s(q, p₁)` crosses ONLY `S_act` (ZERO segments of `S_inact` and ZERO segments of `S_T`!)
        -- Pick the farthest crossing `s(p₂, p₃) ∈ S_act` along `s(q, p₁)`!
        let crossFinset : Finset (Sym2 Point) :=
          S_act.toFinset.filter (fun s ↦ SegCross s(q, p₁) s)
        have hcf_ne : crossFinset.Nonempty := by
          obtain ⟨s, hs, hcr⟩ := hcrAct
          exact ⟨s, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hs, hcr⟩⟩
        let tParam : Sym2 Point → ℝ := fun r ↦
          if h : SegCross s(q, p₁) r then
            let a := r.out.1
            let b := r.out.2
            have hab : s(a, b) = r := Quot.out_eq r
            have hpc : ProperCross q p₁ a b := (segCross_mk ..).mp (hab.symm ▸ h)
            hpc.exists_inter_params.choose
          else 0
        have htParam_spec : ∀ r, (h : SegCross s(q, p₁) r) →
            ∃ u : ℝ, 0 < tParam r ∧ tParam r < 1 ∧ 0 < u ∧ u < 1 ∧
              (1 - tParam r) • q + tParam r • p₁ = (1 - u) • r.out.1 + u • r.out.2 := by
          intro r h
          dsimp only [tParam]; split_ifs
          have hab : s(r.out.1, r.out.2) = r := Quot.out_eq r
          have hpc : ProperCross q p₁ r.out.1 r.out.2 := (segCross_mk ..).mp (hab.symm ▸ h)
          exact hpc.exists_inter_params.choose_spec
        obtain ⟨sStar, hsStar_cf, hsStar_max⟩ := crossFinset.exists_max_image tParam hcf_ne
        have hsStar_act : sStar ∈ S_act :=
          Multiset.mem_toFinset.mp (Finset.mem_filter.mp hsStar_cf).1
        have hsStar_cr : SegCross s(q, p₁) sStar := (Finset.mem_filter.mp hsStar_cf).2
        set p₂ := sStar.out.1
        set p₃ := sStar.out.2
        have hsStar_eq : s(p₂, p₃) = sStar := Quot.out_eq sStar
        have hsStar_mem : s(p₂, p₃) ∈ S_act := hsStar_eq.symm ▸ hsStar_act
        have hcr_star_seg : SegCross s(q, p₁) s(p₂, p₃) := hsStar_eq.symm ▸ hsStar_cr
        have hcr_star : ProperCross q p₁ p₂ p₃ := (segCross_mk ..).mp hcr_star_seg
        have hp₂_act : p₂ ∈ C_act := hvAct.mem_endpoints hsStar_mem (by simp)
        have hp₃_act : p₃ ∈ C_act := hvAct.mem_endpoints hsStar_mem (by simp)
        obtain ⟨uStar, ht0, ht1, hu0, hu1, hx_eq⟩ := htParam_spec sStar hsStar_cr
        set tStar := tParam sStar
        have hvAll : IsValidMultigraph P (S_act + S_inact + S_T) := by
          rw [isValidMultigraph_iff]
          refine ⟨hgen, fun s hs ↦ ?_⟩
          rcases Multiset.mem_add.mp hs with hs1 | hsT
          · rcases Multiset.mem_add.mp hs1 with hsA | hsI
            · exact ⟨hvAct.not_isDiag hsA, fun x hx ↦ by
                rw [hP]; exact Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (hCsub (hvAct.mem_endpoints hsA hx)))⟩
            · exact ⟨hvInact.not_isDiag hsI, fun x hx ↦ by
                rw [hP]; exact Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (hvInact.mem_endpoints hsI hx))⟩
          · exact ⟨hvT.not_isDiag hsT, fun x hx ↦ hvT.mem_endpoints hsT hx⟩
        have hparam_uniq : ∀ {r a b : Point} {t₁ t₂ u₁ u₂ : ℝ},
            ProperCross q p₁ a b →
            (1 - t₁) • q + t₁ • p₁ = (1 - u₁) • a + u₁ • b →
            (1 - t₂) • q + t₂ • p₁ = (1 - u₂) • a + u₂ • b → t₁ = t₂ := by
          intro _ a b t₁ t₂ u₁ u₂ hpc h1 h2
          have hor1 := congrArg (fun pt ↦ orient a b pt) h1
          have hor2 := congrArg (fun pt ↦ orient a b pt) h2
          rw [orient_affine_comb, orient_affine_comb, orient_self_left,
            orient_self_right] at hor1 hor2
          have hsub : (t₁ - t₂) * (orient a b p₁ - orient a b q) = 0 := by linarith
          have hne : orient a b p₁ - orient a b q ≠ 0 := fun hz ↦ by
            have heq : orient a b p₁ = orient a b q := sub_eq_zero.mp hz
            have hlt := hpc.right_lt; rw [heq] at hlt; nlinarith [sq_nonneg (orient a b q)]
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)
        have hmax_all : ∀ r ∈ S_act + S_inact + S_T, ∀ a b : Point, r = s(a, b) →
            ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
              (1 - t) • q + t • p₁ = (1 - u) • a + u • b → t ≤ tStar := by
          intro r hr a b hab t u ht0' ht1' hu0' hu1' hxeq'
          have hs_qp1_not_mem : s(q, p₁) ∉ S_act + S_inact + S_T := fun hmem ↦
            crossingFree_iff.mp hcf _ hmem _
              (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hsStar_mem))))
              hcr_star_seg
          have hqP : q ∈ (P : Set Point) := Finset.mem_coe.mpr (by rw [hP]; simp)
          have hp₁P : p₁ ∈ (P : Set Point) := Finset.mem_coe.mpr (by
            rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp₁C))
          have haP : a ∈ (P : Set Point) :=
            Finset.mem_coe.mpr (hvAll.mem_endpoints (hab ▸ hr) (by simp))
          have hbP : b ∈ (P : Set Point) :=
            Finset.mem_coe.mpr (hvAll.mem_endpoints (hab ▸ hr) (by simp))
          have hab_ne : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hvAll.not_isDiag (hab ▸ hr))
          have hcr_r : SegCross s(q, p₁) r := by
            rw [hab]
            exact segCross_of_inter_params_gen hgen hqP hp₁P haP hbP hqp₁ hab_ne
              (fun h ↦ hs_qp1_not_mem (h ▸ hab ▸ hr)) ht0' ht1' hu0' hu1' hxeq'
          have hr_act : r ∈ S_act := by
            rcases Multiset.mem_add.mp hr with hr1 | hrT
            · rcases Multiset.mem_add.mp hr1 with hrA | hrIn
              · exact hrA
              · exact absurd hcr_r (hInact_q r hrIn p₁ hp₁)
            · exact absurd hcr_r (hcrT r hrT)
          have hr_cf : r ∈ crossFinset :=
            Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr_act, hcr_r⟩
          obtain ⟨u'', _, _, _, _, hxeq''⟩ := htParam_spec r hcr_r
          have hab_eq : (a = r.out.1 ∧ b = r.out.2) ∨ (a = r.out.2 ∧ b = r.out.1) :=
            Sym2.eq_iff.mp (hab.symm.trans (Quot.out_eq r).symm)
          have hcr_ab : ProperCross q p₁ a b := (segCross_mk ..).mp (hab ▸ hcr_r)
          have heq_t : t = tParam r := by
            rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hparam_uniq (r := r.out.1) hcr_ab hxeq' hxeq''
            · refine hparam_uniq (r := r.out.1) hcr_ab hxeq' (u₂ := 1 - u'') ?_
              rw [hxeq'']; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [heq_t]
          exact hsStar_max r hr_cf
        set R := S_act.erase s(p₂, p₃)
        have hAct_eq : S_act = s(p₂, p₃) ::ₘ R := (Multiset.cons_erase hsStar_mem).symm
        have hR_card : R.card ≤ m := by
          have := congrArg Multiset.card hAct_eq; rw [Multiset.card_cons] at this; omega
        have hStep_eq : s(q, p₁) ::ₘ (S_act + S_inact + S_T) =
            s(q, p₁) ::ₘ s(p₂, p₃) ::ₘ (R + S_inact + S_T) := by
          rw [hAct_eq, Multiset.cons_add, Multiset.cons_add]
        refine ReachableR.step hStep_eq hcr_star_seg (fun t₁ t₂ hf ↦ ?_)
        have hcfAct : CrossingFree S_act := by
          rw [crossingFree_iff]; intro a ha b hb
          exact crossingFree_iff.mp hcf a
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl ha)))) b
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hb))))
        have hbranch : ∀ (pa pb : Point) (u' : ℝ),
            (pa = p₂ ∧ pb = p₃ ∧ u' = uStar) ∨ (pa = p₃ ∧ pb = p₂ ∧ u' = 1 - uStar) →
            ({t₁, t₂} : Multiset (Sym2 Point)) = {s(p₁, pa), s(q, pb)} →
            ReachableR
              (fun W ↦ ∃ (p' : Point) (S_act' : Multiset (Sym2 Point)),
                W = s(q, p') ::ₘ (S_act' + S_inact + S_T) ∧ p' ∈ C_act ∧
                IsValidMultigraph C_act S_act' ∧ S_act'.card = S_act.card ∧
                CrossingFree (S_act' + S_inact + S_T) ∧
                ((∀ s ∈ S_act' + S_inact + S_T, ¬ SegCross s(q, p') s) ∨
                  ∃ r ∈ C, s(q', r) ∈ S_T ∧ SegCross s(q, p') s(q', r)))
              (t₁ ::ₘ t₂ ::ₘ (R + S_inact + S_T)) m := by
          intro pa pb u' hpab hout
          have hpa_act : pa ∈ C_act := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have hpb_act : pb ∈ C_act := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have hcr_ab : ProperCross q p₁ pa pb := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact hcr_star
            · exact hcr_star.swap_right
          have h_ab_act : s(pa, pb) ∈ S_act := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact hsStar_mem
            · rwa [Sym2.eq_swap]
          have h_ab_all : s(pa, pb) ∈ S_act + S_inact + S_T :=
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h_ab_act)))
          have hu'0 : 0 < u' := by rcases hpab with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
          have hu'1 : u' < 1 := by rcases hpab with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
          have hx'_eq : (1 - tStar) • q + tStar • p₁ = (1 - u') • pa + u' • pb := by
            rcases hpab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact hx_eq
            · rw [hx_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          -- 1. `s(p₁, pa)` crosses ZERO segments of `(S_act + S_inact + S_T).erase s(pa, pb)`!
          have hno_new_cc : ∀ r ∈ R + S_inact + S_T, ¬ SegCross s(p₁, pa) r := by
            intro r hr
            have hrew_er : R + S_inact + S_T = (S_act + S_inact + S_T).erase s(pa, pb) := by
              have h1 : S_act = s(pa, pb) ::ₘ R := by
                rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
                · exact hAct_eq
                · rw [Sym2.eq_swap]; exact hAct_eq
              rw [h1, Multiset.cons_add, Multiset.cons_add, Multiset.erase_cons_head]
            rw [hrew_er] at hr
            exact not_segCross_new_cc_of_farthest_outside hconv hq_out hq'_out hp₁C (hCsub hpa_act)
              (hCsub hpb_act) hP hvAll hcf h_ab_all ht0 ht1 hu'0 hu'1 hx'_eq hcr_ab hmax_all r hr
          -- 2. By `farthestFirst_flip_step`, `lineThrough p₁ pa` crosses ZERO segments of `S_act`,
          --    and `q, pb` are strictly on the same side of `lineThrough p₁ pa`!
          have hmax_act : ∀ r ∈ S_act, ∀ a b : Point, r = s(a, b) →
              ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
                (1 - t) • q + t • p₁ = (1 - u) • a + u • b → t ≤ tStar := fun r hr ↦
            hmax_all r (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hr))))
          obtain ⟨hno_line, hsame_qb⟩ := farthestFirst_flip_step (hconv.subset hCsub) hp₁ hpa_act
            hpb_act hvAct hcfAct h_ab_act ht0 ht1 hu'0 hu'1 hx'_eq hcr_ab hmax_act
          have hpa_ne : p₁ ≠ pa := fun h ↦ by
            subst h; have := hcr_ab.left_lt; rw [orient_self_right, zero_mul] at this
            exact lt_irrefl 0 this
          -- Build the oriented normal `v` of `lineThrough p₁ pa` with `inner v q > c`, `inner v pb
          -- > c`!
          obtain ⟨v₀, hv₀_ne, c₀, hnorm₀⟩ := (isLine_lineThrough hpa_ne).exists_normal
          have hq_ne_c : inner ℝ v₀ q ≠ c₀ := fun heq ↦ by
            have h0 := (mem_lineThrough_iff_orient_eq_zero hpa_ne).mp ((hnorm₀ q).mpr heq)
            rw [h0, zero_mul] at hsame_qb; exact lt_irrefl 0 hsame_qb
          set eps : ℝ := if c₀ < inner ℝ v₀ q then 1 else -1
          have heps_ne : eps ≠ 0 := by dsimp only [eps]; split_ifs <;> norm_num
          set v : Point := eps • v₀
          set c : ℝ := eps * c₀
          have hv_ne : v ≠ 0 := smul_ne_zero heps_ne hv₀_ne
          have hnorm : ∀ x : Point, x ∈ lineThrough p₁ pa ↔ inner ℝ v x = c := fun x ↦ by
            dsimp only [v, c]; rw [real_inner_smul_left, mul_right_inj' heps_ne]; exact hnorm₀ x
          have hq_gt : c < inner ℝ v q := by
            dsimp only [v, c, eps]; rw [real_inner_smul_left]
            split_ifs with h
            · linarith
            · have : inner ℝ v₀ q < c₀ := lt_of_le_of_ne (not_lt.mp h) hq_ne_c
              linarith
          have hpb_gt : c < inner ℝ v pb := by
            have hlc_not : ¬ LineCrossSeg (lineThrough p₁ pa) s(q, pb) := by
              rw [lineCrossSeg_lineThrough_iff hpa_ne]; linarith
            have hprod : 0 ≤ (inner ℝ v q - c) * (inner ℝ v pb - c) := by
              by_contra hlt; push Not at hlt
              exact hlc_not ((lineCrossSeg_iff_of_normal hnorm q pb).mpr hlt)
            have hpb_ne : inner ℝ v pb ≠ c := fun heq ↦ by
              have h0 := (mem_lineThrough_iff_orient_eq_zero hpa_ne).mp ((hnorm pb).mpr heq)
              rw [h0, mul_zero] at hsame_qb; exact lt_irrefl 0 hsame_qb
            have hpb_ge : c ≤ inner ℝ v pb := by nlinarith
            exact lt_of_le_of_ne hpb_ge hpb_ne.symm
          have hp₁_eq : inner ℝ v p₁ = c :=
            (hnorm p₁).mp ((mem_lineThrough_iff_orient_eq_zero hpa_ne).mpr (orient_self_left _ _))
          have hpa_eq : inner ℝ v pa = c :=
            (hnorm pa).mp ((mem_lineThrough_iff_orient_eq_zero hpa_ne).mpr (orient_self_right _ _))
          -- Split `R` into `R₁` (`≤ c`) and `R₂` (`≥ c`, with at least one endpoint `> c`)!
          let R₁ := R.filter (fun s ↦ ∀ p ∈ s, inner ℝ v p ≤ c)
          let R₂ := R.filter (fun s ↦ ¬ ∀ p ∈ s, inner ℝ v p ≤ c)
          have hR_split : R = R₁ + R₂ := (Multiset.filter_add_not _ R).symm
          let C_act' := C_act.filter (fun p ↦ c ≤ inner ℝ v p)
          have hC'_sub : C_act' ⊆ C_act := Finset.filter_subset _ _
          have hpb_C' : pb ∈ C_act' := Finset.mem_filter.mpr ⟨hpb_act, hpb_gt.le⟩
          have hR₂_card : R₂.card ≤ m :=
            (Multiset.card_le_card (Multiset.filter_le _ R)).trans hR_card
          have hR_sub : R ≤ S_act := by rw [hAct_eq]; exact Multiset.le_cons_self _ _
          have hR₂_ge : ∀ s ∈ R₂, ∀ p ∈ s, c ≤ inner ℝ v p := by
            intro s hs p hp
            have hsR := (Multiset.mem_filter.mp hs).1
            have hnotle := (Multiset.mem_filter.mp hs).2
            push Not at hnotle
            obtain ⟨y, hys, hygt⟩ := hnotle
            induction s using Sym2.ind with | _ a b =>
            have hno_lc := hno_line s(a, b) (Multiset.mem_of_le hR_sub hsR)
            have hprod : 0 ≤ (inner ℝ v a - c) * (inner ℝ v b - c) := by
              by_contra hlt; push Not at hlt
              exact hno_lc ((lineCrossSeg_iff_of_normal hnorm a b).mpr hlt)
            simp only [Sym2.mem_iff] at hys hp
            rcases hys with rfl | rfl <;> rcases hp with rfl | rfl <;> nlinarith
          have hvR₂ : IsValidMultigraph C_act' R₂ := by
            rw [isValidMultigraph_iff]
            exact ⟨hvAct.generalPosition.subset (Finset.coe_subset.mpr hC'_sub), fun s hs ↦
              ⟨hvAct.not_isDiag (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hs).1),
                fun x hx ↦ Finset.mem_filter.mpr
                  ⟨hvAct.mem_endpoints (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hs).1) hx,
                    hR₂_ge s hs x hx⟩⟩⟩
          let S_inact' := s(p₁, pa) ::ₘ (R₁ + S_inact)
          have hvInact' : IsValidMultigraph C S_inact' := by
            rw [isValidMultigraph_iff]
            refine ⟨hvInact.generalPosition, fun s hs ↦ ?_⟩
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · refine ⟨Sym2.mk_isDiag_iff.not.mpr hpa_ne, fun x hx ↦ ?_⟩
              simp only [Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact hp₁C
              · exact hCsub hpa_act
            · rcases Multiset.mem_add.mp hs' with hsR₁ | hsIn
              · exact ⟨hvAct.not_isDiag (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1),
                  fun x hx ↦ hCsub (hvAct.mem_endpoints
                    (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1) hx)⟩
              · exact ⟨hvInact.not_isDiag hsIn, fun x hx ↦ hvInact.mem_endpoints hsIn hx⟩
          have hcf_next : CrossingFree (R₂ + S_inact' + S_T) := by
            have hrew : R₂ + S_inact' + S_T = s(p₁, pa) ::ₘ (R + S_inact + S_T) := by
              dsimp only [S_inact']
              rw [hR_split, Multiset.add_cons, Multiset.cons_add]
              congr 1; ac_rfl
            rw [hrew, crossingFree_iff]
            intro a ha b hb
            rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
              rcases Multiset.mem_cons.mp hb with rfl | hb'
            · exact not_segCross_self _
            · exact hno_new_cc b hb'
            · exact fun hc ↦ hno_new_cc a ha' hc.symm
            · have hle_all : R + S_inact + S_T ≤ S_act + S_inact + S_T := by
                rw [hAct_eq, Multiset.cons_add, Multiset.cons_add]; exact Multiset.le_cons_self _ _
              exact crossingFree_iff.mp hcf a (Multiset.mem_of_le hle_all ha') b
                (Multiset.mem_of_le hle_all hb')
          -- Check separation: `S_inact'` does not cross any `s(q, p)` or `s(a, b)` with `p, a, b ∈
          -- C_act'`!
          let P₁_l := C.filter (fun x ↦ inner ℝ v x ≤ c)
          let P₂_l := insert q C_act'
          have hind_line := indepSubsets_of_line hv_ne c
            (P₁ := P₁_l) (P₂ := P₂_l)
            (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
            (fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hq_gt.le
              · exact (Finset.mem_filter.mp hx').2)
          have hsep_line : ∀ a ∈ P₁_l, ∀ b ∈ P₁_l, ∀ d ∈ P₂_l, ∀ e ∈ P₂_l,
              ¬ SegCross s(a, b) s(d, e) := by
            intro a ha b hb d hd e he hcr
            have hv1 : IsValidMultigraph P₁_l {s(a, b)} := by
              rw [isValidMultigraph_iff]
              refine ⟨hvInact.generalPosition.subset
                (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
              rw [Multiset.mem_singleton.mp hs]
              refine ⟨hcr.not_isDiag_left, fun z hz ↦ ?_⟩
              simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
            have hv2 : IsValidMultigraph P₂_l {s(d, e)} := by
              rw [isValidMultigraph_iff]
              refine ⟨hgen.subset (Finset.coe_subset.mpr (fun x hx ↦ by
                rw [hP]
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · simp
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (hCsub (hC'_sub hx'))))),
                fun s hs ↦ ?_⟩
              rw [Multiset.mem_singleton.mp hs]
              refine ⟨hcr.not_isDiag_right, fun z hz ↦ ?_⟩
              simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
            exact hind_line.not_segCross hv1 hv2 (Multiset.mem_singleton_self _)
              (Multiset.mem_singleton_self _) hcr
          have hInact'_q : ∀ s ∈ S_inact', ∀ p ∈ C_act', ¬ SegCross s(q, p) s := by
            intro s hs p hp
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · exact fun hc ↦ hsep_line
                p₁ (Finset.mem_filter.mpr ⟨hp₁C, hp₁_eq.le⟩)
                pa (Finset.mem_filter.mpr ⟨hCsub hpa_act, hpa_eq.le⟩)
                q (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) hc.symm
            · rcases Multiset.mem_add.mp hs' with hsR₁ | hsIn
              · induction s using Sym2.ind with | _ a b =>
                have haC := hCsub (hvAct.mem_endpoints
                  (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1) (by simp : a ∈ s(a,
                    b)))
                have hbC := hCsub (hvAct.mem_endpoints
                  (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1) (by simp : b ∈ s(a,
                    b)))
                exact fun hc ↦ hsep_line
                  a (Finset.mem_filter.mpr ⟨haC, (Multiset.mem_filter.mp hsR₁).2 a (by simp)⟩)
                  b (Finset.mem_filter.mpr ⟨hbC, (Multiset.mem_filter.mp hsR₁).2 b (by simp)⟩)
                  q (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp) hc.symm
              · exact hInact_q s hsIn p (hC'_sub hp)
          have hInact'_cc : ∀ a ∈ C_act', ∀ b ∈ C_act', ∀ s ∈ S_inact', ¬ SegCross s(a, b) s := by
            intro a ha b hb s hs
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · exact fun hc ↦ hsep_line
                p₁ (Finset.mem_filter.mpr ⟨hp₁C, hp₁_eq.le⟩)
                pa (Finset.mem_filter.mpr ⟨hCsub hpa_act, hpa_eq.le⟩)
                a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hc.symm
            · rcases Multiset.mem_add.mp hs' with hsR₁ | hsIn
              · induction s using Sym2.ind with | _ u v' =>
                have huC := hCsub (hvAct.mem_endpoints
                  (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1) (by simp : u ∈ s(u,
                    v')))
                have hvC := hCsub (hvAct.mem_endpoints
                  (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp hsR₁).1) (by simp : v' ∈ s(u,
                    v')))
                exact fun hc ↦ hsep_line
                  u (Finset.mem_filter.mpr ⟨huC, (Multiset.mem_filter.mp hsR₁).2 u (by simp)⟩)
                  v' (Finset.mem_filter.mpr ⟨hvC, (Multiset.mem_filter.mp hsR₁).2 v' (by simp)⟩)
                  a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hc.symm
              · exact hInact_cc a (hC'_sub ha) b (hC'_sub hb) s hsIn
          have hpair : (t₁ ::ₘ t₂ ::ₘ 0 : Multiset (Sym2 Point)) =
              s(q, pb) ::ₘ s(p₁, pa) ::ₘ 0 := hout.trans (Multiset.pair_comm s(p₁, pa) s(q, pb))
          have hW_rew : t₁ ::ₘ t₂ ::ₘ (R + S_inact + S_T) =
              s(q, pb) ::ₘ (R₂ + S_inact' + S_T) := by
            have h1 : t₁ ::ₘ t₂ ::ₘ (R + S_inact + S_T) =
              (t₁ ::ₘ t₂ ::ₘ 0) + (R + S_inact + S_T) := by
              rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
            rw [h1, hpair]
            dsimp only [S_inact']
            rw [hR_split, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add,
              Multiset.add_cons, Multiset.cons_add]
            congr 1; congr 1; ac_rfl
          rw [hW_rew]
          refine (ih C_act' R₂ S_inact' S_T pb hR₂_card (hC'_sub.trans hCsub) hpb_C'
            hvR₂ hvInact' hvT hT_inc hcf_next hInact'_q hInact'_cc).mono_pred (fun W hW ↦ ?_)
          rcases hW with ⟨p', R₂', rfl, hp'C', hvR₂', hcardR₂', hcfR₂', hterm⟩
          have hrew' : R₂' + (s(p₁, pa) ::ₘ R₁) + S_inact + S_T = R₂' + S_inact' + S_T := by
            dsimp only [S_inact']
            rw [Multiset.add_cons, Multiset.cons_add, Multiset.cons_add, Multiset.add_cons,
              Multiset.cons_add]
            congr 1; ac_rfl
          refine ⟨p', R₂' + (s(p₁, pa) ::ₘ R₁), ?_, hC'_sub hp'C', ?_, ?_, ?_, ?_⟩
          · rw [hrew']
          · rw [isValidMultigraph_iff]
            refine ⟨hvAct.generalPosition, fun s hs ↦ ?_⟩
            rcases Multiset.mem_add.mp hs with h1 | h2
            · exact ⟨hvR₂'.not_isDiag h1, fun x hx ↦ hC'_sub (hvR₂'.mem_endpoints h1 hx)⟩
            · rcases Multiset.mem_cons.mp h2 with rfl | h2'
              · refine ⟨Sym2.mk_isDiag_iff.not.mpr hpa_ne, fun x hx ↦ ?_⟩
                simp only [Sym2.mem_iff] at hx
                rcases hx with rfl | rfl <;> assumption
              · exact ⟨hvAct.not_isDiag (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp h2').1),
                  fun x hx ↦ hvAct.mem_endpoints
                    (Multiset.mem_of_le hR_sub (Multiset.mem_filter.mp h2').1) hx⟩
          · rw [Multiset.card_add, Multiset.card_cons, hcardR₂', hAct_eq, Multiset.card_cons,
              hR_split, Multiset.card_add]
            omega
          · rwa [hrew']
          · rwa [hrew']
        rcases isFlipOutcome_pair_eq hf with h1 | h2
        · exact hbranch p₃ p₂ (1 - uStar) (Or.inr ⟨rfl, rfl, rfl⟩)
            (h1.trans (Multiset.pair_comm _ _))
        · exact hbranch p₂ p₃ uStar (Or.inl ⟨rfl, rfl, rfl⟩)
            (h2.trans (Multiset.pair_comm _ _))
      · -- `s(q, p₁)` crosses ZERO segments of `S_act`, `S_inact`, `S_T` → DONE!
        push Not at hcrAct
        refine ReachableR.done ⟨p₁, S_act, rfl, hp₁, hvAct, rfl, hcf, Or.inl ?_⟩
        intro s hs
        rcases Multiset.mem_add.mp hs with hs1 | hsT
        · rcases Multiset.mem_add.mp hs1 with hsA | hsI
          · exact hcrAct s hsA
          · exact hInact_q s hsI p₁ hp₁
        · exact hcrT s hsT

end Papers.arxiv_2307_00853
