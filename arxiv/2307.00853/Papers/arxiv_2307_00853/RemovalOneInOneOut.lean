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

public import Papers.arxiv_2307_00853.RemovalOneInOneOutLemma

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 3.7 (`thm:1Inside1OutsideR`): One Point Inside and One Outside

This module proves Phase 4 (`untangleR_TT_cons_oneInOneOut`) and
**Theorem 3.7 (`thm_1Inside1OutsideR_deg` and `thm_1Inside1OutsideR`)**.
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### Phase 4 Helper and Theorem 3.7 (`thm:1Inside1OutsideR`) -/

/-- Phase 4 single-copy untangling: given `s(q, q') ::ₘ S₁` on `P = insert q (insert q' C)` with
`CrossingFree S₁`, untangles `s(q, q') ::ₘ S₁` in at most `S₁.card` flips. -/
theorem untangleR_TT_cons_oneInOneOut {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hq'_notC : q' ∉ C)
    {P : Finset Point} (hP : P = insert q (insert q' C))
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point))
    {S₁ : Multiset (Sym2 Point)} (hvS₁ : IsValidMultigraph P S₁) (hcfS₁ : CrossingFree S₁) :
    UntangleR (s(q, q') ::ₘ S₁) S₁.card := by
  classical
  have hqq' : q ≠ q' := fun h ↦ by subst h; exact hq_out hq'_in
  have hqP : q ∈ (P : Set Point) := Finset.mem_coe.mpr (by rw [hP]; simp)
  have hq'P : q' ∈ (P : Set Point) := Finset.mem_coe.mpr (by rw [hP]; simp)
  by_cases hcr_ex : ∃ s ∈ S₁, SegCross s(q, q') s
  swap
  · push Not at hcr_ex
    refine (ReachableR.done ?_).mono_budget (Nat.zero_le _)
    rw [crossingFree_iff]; intro a ha b hb
    rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
      rcases Multiset.mem_cons.mp hb with rfl | hb'
    · exact not_segCross_self _
    · exact hcr_ex b hb'
    · exact fun hc ↦ hcr_ex a ha' hc.symm
    · exact crossingFree_iff.mp hcfS₁ a ha' b hb'
  -- Pick the crossing segment `s(u₀, v₀) ∈ S₁` maximizing `tStar` along `s(q, q')` (closest to
  -- `q'`)!
  let crossFinset : Finset (Sym2 Point) := S₁.toFinset.filter (fun s ↦ SegCross s(q, q') s)
  have hcf_ne : crossFinset.Nonempty := by
    obtain ⟨s, hs, hcr⟩ := hcr_ex
    exact ⟨s, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hs, hcr⟩⟩
  let tParam : Sym2 Point → ℝ := fun r ↦
    if h : SegCross s(q, q') r then
      have hab : s(r.out.1, r.out.2) = r := Quot.out_eq r
      have hpc : ProperCross q q' r.out.1 r.out.2 := (segCross_mk ..).mp (hab.symm ▸ h)
      hpc.exists_inter_params.choose
    else 0
  have htParam_spec : ∀ r, (h : SegCross s(q, q') r) →
      ∃ u : ℝ, 0 < tParam r ∧ tParam r < 1 ∧ 0 < u ∧ u < 1 ∧
        (1 - tParam r) • q + tParam r • q' = (1 - u) • r.out.1 + u • r.out.2 := by
    intro r h
    dsimp only [tParam]; split_ifs
    have hab : s(r.out.1, r.out.2) = r := Quot.out_eq r
    have hpc : ProperCross q q' r.out.1 r.out.2 := (segCross_mk ..).mp (hab.symm ▸ h)
    exact hpc.exists_inter_params.choose_spec
  obtain ⟨sStar, hsStar_cf, hsStar_max⟩ := crossFinset.exists_max_image tParam hcf_ne
  have hsStar_S₁ : sStar ∈ S₁ := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hsStar_cf).1
  have hsStar_cr : SegCross s(q, q') sStar := (Finset.mem_filter.mp hsStar_cf).2
  set u₀ := sStar.out.1
  set v₀ := sStar.out.2
  have hsStar_eq : s(u₀, v₀) = sStar := Quot.out_eq sStar
  have hsStar_mem : s(u₀, v₀) ∈ S₁ := hsStar_eq.symm ▸ hsStar_S₁
  have hcr_star_seg : SegCross s(q, q') s(u₀, v₀) := hsStar_eq.symm ▸ hsStar_cr
  have hcr_star : ProperCross q q' u₀ v₀ := (segCross_mk ..).mp hcr_star_seg
  obtain ⟨uStar, ht0, ht1, hu0, hu1, hx_eq⟩ := htParam_spec sStar hsStar_cr
  set tStar := tParam sStar
  have hu₀v₀ : u₀ ≠ v₀ := Sym2.mk_isDiag_iff.not.mp (hvS₁.not_isDiag hsStar_mem)
  have hu₀C : u₀ ∈ C := by
    have h1 : u₀ ∈ insert q (insert q' C) := hP ▸ hvS₁.mem_endpoints hsStar_mem (by simp)
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · exact absurd hcr_star_seg (not_segCross_of_shared_endpoint (p := u₀) (by simp) (by simp))
    · rcases Finset.mem_insert.mp h1' with rfl | hC
      · exact absurd hcr_star_seg (not_segCross_of_shared_endpoint (p := u₀) (by simp) (by simp))
      · exact hC
  have hv₀C : v₀ ∈ C := by
    have h1 : v₀ ∈ insert q (insert q' C) := hP ▸ hvS₁.mem_endpoints hsStar_mem (by simp)
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · exact absurd hcr_star_seg (not_segCross_of_shared_endpoint (p := v₀) (by simp) (by simp))
    · rcases Finset.mem_insert.mp h1' with rfl | hC
      · exact absurd hcr_star_seg (not_segCross_of_shared_endpoint (p := v₀) (by simp) (by simp))
      · exact hC
  have hnoTT_S₁ : s(q, q') ∉ S₁ := fun hmem ↦
    crossingFree_iff.mp hcfS₁ _ hmem _ hsStar_mem hcr_star_seg
  have hparam_uniq : ∀ {a b : Point} {t₁ t₂ u₁ u₂ : ℝ},
      ProperCross q q' a b →
      (1 - t₁) • q + t₁ • q' = (1 - u₁) • a + u₁ • b →
      (1 - t₂) • q + t₂ • q' = (1 - u₂) • a + u₂ • b → t₁ = t₂ := by
    intro a b t₁ t₂ u₁ u₂ hpc h1 h2
    have hor1 := congrArg (fun pt ↦ orient a b pt) h1
    have hor2 := congrArg (fun pt ↦ orient a b pt) h2
    rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right] at hor1 hor2
    have hsub : (t₁ - t₂) * (orient a b q' - orient a b q) = 0 := by linarith
    have hne : orient a b q' - orient a b q ≠ 0 := fun hz ↦ by
      have heq : orient a b q' = orient a b q := sub_eq_zero.mp hz
      have hlt := hpc.right_lt; rw [heq] at hlt; nlinarith [sq_nonneg (orient a b q)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)
  have hmax_S₁ : ∀ r ∈ S₁, ∀ c d : Point, r = s(c, d) →
      ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
        (1 - t) • q + t • q' = (1 - u) • c + u • d → t ≤ tStar := by
    intro r hr c d hcd t u ht0' ht1' hu0' hu1' hxeq'
    have hcP : c ∈ (P : Set Point) := Finset.mem_coe.mpr (hvS₁.mem_endpoints (hcd ▸ hr) (by simp))
    have hdP : d ∈ (P : Set Point) := Finset.mem_coe.mpr (hvS₁.mem_endpoints (hcd ▸ hr) (by simp))
    have hcd_ne : c ≠ d := Sym2.mk_isDiag_iff.not.mp (hvS₁.not_isDiag (hcd ▸ hr))
    have hcr_r : SegCross s(q, q') r := by
      rw [hcd]
      exact segCross_of_inter_params_gen hgen hqP hq'P hcP hdP hqq' hcd_ne
        (fun h ↦ hnoTT_S₁ (h ▸ hcd ▸ hr)) ht0' ht1' hu0' hu1' hxeq'
    have hr_cf : r ∈ crossFinset := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hcr_r⟩
    obtain ⟨u'', _, _, _, _, hxeq''⟩ := htParam_spec r hcr_r
    have hcd_eq : (c = r.out.1 ∧ d = r.out.2) ∨ (c = r.out.2 ∧ d = r.out.1) :=
      Sym2.eq_iff.mp (hcd.symm.trans (Quot.out_eq r).symm)
    have hcr_cd : ProperCross q q' c d := (segCross_mk ..).mp (hcd ▸ hcr_r)
    have heq_t : t = tParam r := by
      rcases hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hparam_uniq hcr_cd hxeq' hxeq''
      · refine hparam_uniq hcr_cd hxeq' (u₂ := 1 - u'') ?_
        rw [hxeq'']; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq_t]; exact hsStar_max r hr_cf
  set R := S₁.erase s(u₀, v₀)
  have hS₁_eq : S₁ = s(u₀, v₀) ::ₘ R := (Multiset.cons_erase hsStar_mem).symm
  have hS₁_card_eq : S₁.card = R.card + 1 := by rw [hS₁_eq, Multiset.card_cons]
  have hStep_eq : s(q, q') ::ₘ S₁ = s(q, q') ::ₘ s(u₀, v₀) ::ₘ R := by rw [hS₁_eq]
  rw [hS₁_card_eq]
  refine ReachableR.step hStep_eq hcr_star_seg (fun t₁ t₂ hf ↦ ?_)
  -- Separate `R` into `R_q` (`q`-segments) and `R_nq` (non-`q` segments, valid on `insert q' C`),
  -- then split `R_nq` across `lineThrough u₀ v₀`!
  let R_q := R.filter (fun s ↦ q ∈ s)
  let R_nq := R.filter (fun s ↦ q ∉ s)
  have hR_q_sp : R = R_q + R_nq := (Multiset.filter_add_not _ R).symm
  obtain ⟨v₀_n, hv₀_ne, c₀, hnorm₀⟩ := (isLine_lineThrough hu₀v₀).exists_normal
  have hqq'_sep : (inner ℝ v₀_n q - c₀) * (inner ℝ v₀_n q' - c₀) < 0 :=
    (lineCrossSeg_iff_of_normal hnorm₀ q q').mp
      ((lineCrossSeg_lineThrough_iff hu₀v₀ q q').mpr hcr_star.right_lt)
  set eps : ℝ := if inner ℝ v₀_n q < c₀ then 1 else -1
  have heps_ne : eps ≠ 0 := by dsimp only [eps]; split_ifs <;> norm_num
  set v : Point := eps • v₀_n
  set c : ℝ := eps * c₀
  have hv_ne : v ≠ 0 := smul_ne_zero heps_ne hv₀_ne
  have hnorm : ∀ x : Point, x ∈ lineThrough u₀ v₀ ↔ inner ℝ v x = c := fun x ↦ by
    dsimp only [v, c]; rw [real_inner_smul_left, mul_right_inj' heps_ne]; exact hnorm₀ x
  have hq_lt : inner ℝ v q < c := by
    dsimp only [v, c, eps]; rw [real_inner_smul_left]
    split_ifs with h
    · linarith
    · have hne : inner ℝ v₀_n q ≠ c₀ := fun heq ↦ by
        rw [heq, sub_self, zero_mul] at hqq'_sep; exact lt_irrefl 0 hqq'_sep
      have : c₀ < inner ℝ v₀_n q := lt_of_le_of_ne (not_lt.mp h) hne.symm
      linarith
  have hq'_gt : c < inner ℝ v q' := by
    have hmul : (inner ℝ v q - c) * (inner ℝ v q' - c) < 0 :=
      (lineCrossSeg_iff_of_normal hnorm q q').mp
        ((lineCrossSeg_lineThrough_iff hu₀v₀ q q').mpr hcr_star.right_lt)
    nlinarith
  have hu₀_eq : inner ℝ v u₀ = c :=
    (hnorm u₀).mp ((mem_lineThrough_iff_orient_eq_zero hu₀v₀).mpr (orient_self_left _ _))
  have hv₀_eq : inner ℝ v v₀ = c :=
    (hnorm v₀).mp ((mem_lineThrough_iff_orient_eq_zero hu₀v₀).mpr (orient_self_right _ _))
  have hR_nq_valid : IsValidMultigraph (insert q' C) R_nq := by
    rw [isValidMultigraph_iff]
    refine ⟨hgen.subset (Finset.coe_subset.mpr (by rw [hP]; exact Finset.subset_insert _ _)),
      fun s hs ↦ ?_⟩
    have hsR := (Multiset.mem_filter.mp hs).1
    have hnq := (Multiset.mem_filter.mp hs).2
    refine ⟨hvS₁.not_isDiag (Multiset.mem_of_mem_erase hsR), fun z hz ↦ ?_⟩
    exact (Finset.mem_insert.mp
      (hP ▸ hvS₁.mem_endpoints (Multiset.mem_of_mem_erase hsR) hz)).resolve_left
      (fun h ↦ hnq (by rwa [← h]))
  have hno_lc_nq : ∀ s ∈ R_nq, ¬ LineCrossSeg (lineThrough u₀ v₀) s := by
    intro s hs
    have hsS₁ : s ∈ S₁ := Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hs).1
    induction s using Sym2.ind with | _ a b =>
    exact not_lineCross_of_crossingFree_insert_in hconv hq'_in hq'_notC hu₀C hv₀C hu₀v₀
      (hR_nq_valid.mem_endpoints hs (by simp)) (hR_nq_valid.mem_endpoints hs (by simp))
      (crossingFree_iff.mp hcfS₁ _ hsStar_mem _ hsS₁)
  let R_bot := R_nq.filter (fun s ↦ ∀ x ∈ s, inner ℝ v x ≤ c)
  let R_top := R_nq.filter (fun s ↦ ¬ ∀ x ∈ s, inner ℝ v x ≤ c)
  have hR_nq_sp : R_nq = R_bot + R_top := (Multiset.filter_add_not _ R_nq).symm
  have hR_top_ge : ∀ s ∈ R_top, ∀ x ∈ s, c ≤ inner ℝ v x := by
    intro s hs x hx
    have hsNq := (Multiset.mem_filter.mp hs).1
    have hnotle := (Multiset.mem_filter.mp hs).2
    push Not at hnotle
    obtain ⟨y, hys, hygt⟩ := hnotle
    induction s using Sym2.ind with | _ a b =>
    have hno_lc := hno_lc_nq s(a, b) hsNq
    have hprod : 0 ≤ (inner ℝ v a - c) * (inner ℝ v b - c) := by
      by_contra hlt; push Not at hlt
      exact hno_lc ((lineCrossSeg_iff_of_normal hnorm a b).mpr hlt)
    simp only [Sym2.mem_iff] at hys hx
    rcases hys with rfl | rfl <;> rcases hx with rfl | rfl <;> nlinarith
  let Q_pts : Finset Point := C.filter (fun w ↦ s(q, w) ∈ R_q)
  have hQ_sub : Q_pts ⊆ C := Finset.filter_subset _ _
  have hRq_form : ∀ s ∈ R_q, ∃ w ∈ Q_pts, s = s(q, w) := by
    intro s hs
    have hsR := (Multiset.mem_filter.mp hs).1
    have hqs := (Multiset.mem_filter.mp hs).2
    have hsS₁ := Multiset.mem_of_mem_erase hsR
    induction s using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hvS₁.not_isDiag hsS₁)
    simp only [Sym2.mem_iff] at hqs
    rcases hqs with rfl | rfl
    · have hbP : b ∈ insert q (insert q' C) := hP ▸ hvS₁.mem_endpoints hsS₁ (by simp)
      rcases Finset.mem_insert.mp hbP with rfl | hbP'
      · exact absurd rfl hab
      · rcases Finset.mem_insert.mp hbP' with rfl | hbC
        · exact absurd hsS₁ hnoTT_S₁
        · exact ⟨b, Finset.mem_filter.mpr ⟨hbC, hs⟩, rfl⟩
    · have haP : a ∈ insert q (insert q' C) := hP ▸ hvS₁.mem_endpoints hsS₁ (by simp)
      rcases Finset.mem_insert.mp haP with rfl | haP'
      · exact absurd rfl hab
      · rcases Finset.mem_insert.mp haP' with rfl | haC
        · rw [Sym2.eq_swap] at hsS₁; exact absurd hsS₁ hnoTT_S₁
        · rw [Sym2.eq_swap] at hs
          exact ⟨a, Finset.mem_filter.mpr ⟨haC, hs⟩, Sym2.eq_swap⟩
  let P₁ := P.filter (fun x ↦ inner ℝ v x ≤ c)
  let P₂ := P.filter (fun x ↦ c ≤ inner ℝ v x)
  have hind : IndepSubsets P₁ P₂ :=
    indepSubsets_of_line hv_ne c (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
  have hbranch : ∀ (ua va : Point) (u' : ℝ),
      (ua = u₀ ∧ va = v₀ ∧ u' = uStar) ∨ (ua = v₀ ∧ va = u₀ ∧ u' = 1 - uStar) →
      ({t₁, t₂} : Multiset (Sym2 Point)) = {s(q, ua), s(q', va)} →
      UntangleR (t₁ ::ₘ t₂ ::ₘ R) R.card := by
    intro ua va u' huv hout
    have huaC : ua ∈ C := by rcases huv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    have hvaC : va ∈ C := by rcases huv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    have hua_eq : inner ℝ v ua = c := by
      rcases huv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    have hva_eq : inner ℝ v va = c := by
      rcases huv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
    have hcr_vu : ProperCross q q' va ua := by
      rcases huv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact hcr_star.swap_right
      · exact hcr_star
    have hu'0 : 0 < u' := by rcases huv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
    have hu'1 : u' < 1 := by rcases huv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
    have hx_vu : (1 - tStar) • q + tStar • q' = (1 - (1 - u')) • va + (1 - u') • ua := by
      rcases huv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [hx_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · rw [hx_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hs_vu_S₁ : s(va, ua) ∈ S₁ := by
      rcases huv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rwa [Sym2.eq_swap]
      · exact hsStar_mem
    have hR_eq_vu : R = S₁.erase s(va, ua) := by
      rcases huv with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [Sym2.eq_swap]
      · rfl
    -- 1. `s(q', va)` crosses ZERO segments of `R`!
    have hno_q'va : ∀ e ∈ R, ¬ SegCross s(q', va) e := by
      intro e he
      by_cases hqe : q ∈ e
      · have he_Rq : e ∈ R_q := Multiset.mem_filter.mpr ⟨he, hqe⟩
        obtain ⟨w, hwQ, rfl⟩ := hRq_form e he_Rq
        have hno_w := not_segCross_flip_q_any hcr_star
          (crossingFree_iff.mp hcfS₁ _ (Multiset.mem_of_mem_erase
            (Multiset.mem_filter.mp (Finset.mem_filter.mp hwQ).2).1) _ hsStar_mem) hf
        have hmem : s(q', va) ∈ ({t₁, t₂} : Multiset (Sym2 Point)) := by rw [hout]; simp
        rcases Multiset.mem_cons.mp hmem with h1 | h2
        · exact fun hc ↦ hno_w.1 (h1 ▸ hc.symm)
        · exact fun hc ↦ hno_w.2 ((Multiset.mem_singleton.mp h2) ▸ hc.symm)
      · by_cases hq'e : q' ∈ e
        · exact not_segCross_of_shared_endpoint (p := q') (by simp) hq'e
        · have he_nq : e ∈ R_nq := Multiset.mem_filter.mpr ⟨he, hqe⟩
          induction e using Sym2.ind with | _ a b =>
          have haC : a ∈ C :=
            (Finset.mem_insert.mp (hR_nq_valid.mem_endpoints he_nq (by simp))).resolve_left
            (fun h ↦ hq'e (by rw [h]; simp))
          have hbC : b ∈ C :=
            (Finset.mem_insert.mp (hR_nq_valid.mem_endpoints he_nq (by simp))).resolve_left
            (fun h ↦ hq'e (by rw [h]; simp))
          set xStar : Point := (1 - tStar) • q + tStar • q'
          have hq'va_x_ne : orient q' va xStar ≠ 0 := by
            intro hz
            have h1 : orient q' va xStar = (1 - tStar) * orient q' va q := by
              dsimp only [xStar]; rw [orient_affine_comb, orient_self_left]; ring
            have hq0 : orient q' va q = 0 :=
              (mul_eq_zero.mp (h1.symm.trans hz)).resolve_left (by linarith)
            have hqp' : orient q q' va = 0 := by rw [orient_cycle, orient_cycle]; exact hq0
            have := hcr_vu.left_lt; rw [hqp', zero_mul] at this; exact lt_irrefl 0 this
          have htri_C : ∀ z ∈ C, z ≠ q' → z ≠ va →
              z ∉ convexHull ℝ ({q', va, xStar} : Set Point) := by
            intro z hzC hzq' hzva
            by_cases hzua : z = ua
            · subst hzua
              exact notMem_tri_other_endpoint (by linarith) (by linarith) hx_vu hq'va_x_ne
            · have hsub : convexHull ℝ ({q', va, xStar} : Set Point) ⊆
                  convexHull ℝ ({va, ua, q'} : Set Point) := by
                apply convexHull_min _ (convex_convexHull ℝ _)
                intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
                rcases hw with rfl | rfl | rfl
                · exact subset_convexHull ℝ _ (by simp)
                · exact subset_convexHull ℝ _ (by simp)
                · rw [hx_vu]
                  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
                    (subset_convexHull ℝ _ (by simp)) (by linarith) (by linarith) (by ring)
              intro hz_tri
              exact notMem_tri_of_convex_and_hull_pt hconv hvaC huaC hq'_in hzC hzva hzua hzq'
                (hsub hz_tri)
          exact not_segCross_triangle_exit hcfS₁ hs_vu_S₁ (hR_eq_vu ▸ he) ht0 ht1 (by linarith)
            (by linarith) hx_vu hcr_vu hmax_S₁ (htri_C a haC) (htri_C b hbC)
    -- 2. Run `farthestFirst_reachableR` on `s(q, ua) ::ₘ R_bot`!
    have hR_bot_C : IsValidMultigraph C R_bot := by
      rw [isValidMultigraph_iff]
      refine ⟨hgen.subset (Finset.coe_subset.mpr (by
        rw [hP]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _))),
        fun s hs ↦ ?_⟩
      have hsNq := (Multiset.mem_filter.mp hs).1
      refine ⟨hR_nq_valid.not_isDiag hsNq, fun z hz ↦ ?_⟩
      exact (Finset.mem_insert.mp (hR_nq_valid.mem_endpoints hsNq hz)).resolve_left (fun h ↦ by
        have := (Multiset.mem_filter.mp hs).2 z hz; rw [h] at this; linarith)
    have hcf_bot : CrossingFree R_bot := by
      rw [crossingFree_iff]; intro a ha b hb
      exact crossingFree_iff.mp hcfS₁ a
        (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp (Multiset.mem_filter.mp ha).1).1) b
        (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb).1).1)
    have hqua_ne : q ≠ ua := fun h ↦ by subst h; linarith
    have hq'va_ne : q' ≠ va := fun h ↦ hq'_notC (h ▸ hvaC)
    have hv1_P₁ : IsValidMultigraph P₁ (s(q, ua) ::ₘ R_bot) := by
      rw [isValidMultigraph_iff]
      refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs'
      · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqua_ne, fun z hz ↦ ?_⟩
        simp only [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨by rw [hP]; simp, hq_lt.le⟩
        · exact Finset.mem_filter.mpr ⟨by
            rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huaC), hua_eq.le⟩
      · exact ⟨hR_bot_C.not_isDiag hs', fun z hz ↦
          Finset.mem_filter.mpr ⟨by
            rw [hP]; exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (hR_bot_C.mem_endpoints hs' hz)),
            (Multiset.mem_filter.mp hs').2 z hz⟩⟩
    have hv2_P₂ : IsValidMultigraph P₂ (s(q', va) ::ₘ R_top) := by
      rw [isValidMultigraph_iff]
      refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs'
      · refine ⟨Sym2.mk_isDiag_iff.not.mpr hq'va_ne, fun z hz ↦ ?_⟩
        simp only [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨by rw [hP]; simp, hq'_gt.le⟩
        · exact Finset.mem_filter.mpr ⟨by
            rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvaC), hva_eq.ge⟩
      · exact ⟨hR_nq_valid.not_isDiag (Multiset.mem_filter.mp hs').1, fun z hz ↦
          Finset.mem_filter.mpr ⟨by
            rw [hP]; exact Finset.mem_insert_of_mem
              (hR_nq_valid.mem_endpoints (Multiset.mem_filter.mp hs').1 hz),
            hR_top_ge s hs' z hz⟩⟩
    have hgen_qC : EuclideanSpace.InAffineGeneralPosition ((insert q C : Finset Point) : Set Point)
      :=
      hgen.subset (Finset.coe_subset.mpr (by
        rw [hP]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxC
        · simp
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxC)))
    have hQ_bot : ∀ w ∈ Q_pts, ∀ r ∈ R_bot, ¬ SegCross s(q, w) r := fun w hw r hr ↦
      crossingFree_iff.mp hcfS₁ _
        (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp (Finset.mem_filter.mp hw).2).1) _
        (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp (Multiset.mem_filter.mp hr).1).1)
    have hff := ((farthestFirst_reachableR hconv hgen_qC Q_pts hQ_sub R_bot.card R_bot ua le_rfl
      huaC hqua_ne hR_bot_C hcf_bot hQ_bot).and_valid hv1_P₁).add_right
      (U := (s(q', va) ::ₘ R_top) + R_q)
    have hpair : (t₁ ::ₘ t₂ ::ₘ 0 : Multiset (Sym2 Point)) = s(q, ua) ::ₘ s(q', va) ::ₘ 0 := hout
    have hW_rew : t₁ ::ₘ t₂ ::ₘ R = (s(q, ua) ::ₘ R_bot) + ((s(q', va) ::ₘ R_top) + R_q) := by
      have h1 : t₁ ::ₘ t₂ ::ₘ R = (t₁ ::ₘ t₂ ::ₘ 0) + R := by
        rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
      rw [h1, hpair, hR_q_sp, hR_nq_sp, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add,
        Multiset.cons_add, Multiset.cons_add, Multiset.add_cons]
      congr 1; congr 1; ac_rfl
    rw [hW_rew]
    refine (hff.mono_pred (fun W hW ↦ ?_)).mono_budget ?_
    · rcases hW with ⟨W₁, rfl, ⟨⟨p', R_bot', rfl, _, _, _, _, hcf_b', hqcf_b', hQ_b'⟩, hvW₁_P₁⟩⟩
      have hcf_W₁ : CrossingFree (s(q, p') ::ₘ R_bot') := by
        rw [crossingFree_iff]; intro a ha b hb
        rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
          rcases Multiset.mem_cons.mp hb with rfl | hb'
        · exact not_segCross_self _
        · exact hqcf_b' b hb'
        · exact fun hc ↦ hqcf_b' a ha' hc.symm
        · exact crossingFree_iff.mp hcf_b' a ha' b hb'
      have hcf_W₂ : CrossingFree (s(q', va) ::ₘ R_top) := by
        rw [crossingFree_iff]; intro a ha b hb
        rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
          rcases Multiset.mem_cons.mp hb with rfl | hb'
        · exact not_segCross_self _
        · exact hno_q'va b (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb').1).1
        · exact fun hc ↦
            hno_q'va a (Multiset.mem_filter.mp (Multiset.mem_filter.mp ha').1).1 hc.symm
        · exact crossingFree_iff.mp hcfS₁ a
            (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp (Multiset.mem_filter.mp ha').1).1) b
            (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb').1).1)
      have hcf_12 := crossingFree_add_of_indep hind hvW₁_P₁ hv2_P₂ hcf_W₁ hcf_W₂
      have hW_assoc : (s(q, p') ::ₘ R_bot') + ((s(q', va) ::ₘ R_top) + R_q) =
          ((s(q, p') ::ₘ R_bot') + (s(q', va) ::ₘ R_top)) + R_q := by ac_rfl
      rw [hW_assoc, crossingFree_iff]
      have hno_12_Rq : ∀ a ∈ (s(q, p') ::ₘ R_bot') + (s(q', va) ::ₘ R_top), ∀ b ∈ R_q,
          ¬ SegCross a b := by
        intro a ha b hb
        obtain ⟨w, hwQ, rfl⟩ := hRq_form b hb
        rcases Multiset.mem_add.mp ha with ha1 | ha2
        · rcases Multiset.mem_cons.mp ha1 with rfl | ha_b
          · exact not_segCross_of_shared_endpoint (p := q) (by simp) (by simp)
          · exact fun hc ↦ hQ_b' w hwQ a ha_b hc.symm
        · rcases Multiset.mem_cons.mp ha2 with rfl | ha_t
          · exact hno_q'va s(q, w) (Multiset.mem_filter.mp hb).1
          · exact crossingFree_iff.mp hcfS₁ a
              (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp (Multiset.mem_filter.mp ha_t).1).1)
              s(q, w) (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hb).1)
      intro a ha b hb
      rcases Multiset.mem_add.mp ha with ha12 | haq <;>
        rcases Multiset.mem_add.mp hb with hb12 | hbq
      · exact crossingFree_iff.mp hcf_12 a ha12 b hb12
      · exact hno_12_Rq a ha12 b hbq
      · exact fun hc ↦ hno_12_Rq b hb12 a haq hc.symm
      · obtain ⟨w₁, _, rfl⟩ := hRq_form a haq
        obtain ⟨w₂, _, rfl⟩ := hRq_form b hbq
        exact not_segCross_of_shared_endpoint (p := q) (by simp) (by simp)
    · have h1 : R_bot.card ≤ R_nq.card := Multiset.card_le_card (Multiset.filter_le _ R_nq)
      have h2 : R_nq.card ≤ R.card := Multiset.card_le_card (Multiset.filter_le _ R)
      omega
  rcases isFlipOutcome_pair_eq hf with h1 | h2
  · exact hbranch u₀ v₀ uStar (Or.inl ⟨rfl, rfl, rfl⟩) h1
  · exact hbranch v₀ u₀ (1 - uStar) (Or.inr ⟨rfl, rfl, rfl⟩) h2

private theorem reachableR_and_card_deg {Q : Multiset (Sym2 Point) → Prop}
    {M : Multiset (Sym2 Point)} {k : ℕ} (v : Point) (h : ReachableR Q M k) :
    ReachableR (fun W ↦ Q W ∧ W.card = M.card ∧ vertexDegree W v = vertexDegree M v) M k := by
  induction h with
  | done hQ => exact ReachableR.done ⟨hQ, rfl, rfl⟩
  | @step S_a R_a s₁ s₂ k_a hS hcr _ ih =>
    refine ReachableR.step hS hcr (fun t₁ t₂ hf ↦ ?_)
    refine (ih t₁ t₂ hf).mono_pred (fun W ⟨h1, h2, h3⟩ ↦ ⟨h1, ?_, ?_⟩)
    · rw [h2, hS, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons]
    · rw [h3, hS]; exact hf.vertexDegree_eq R_a v

/-- **Theorem 3.7 (`thm:1Inside1OutsideR`, degree-parameterized form)**: Given a valid multigraph
`(P, S)` with `P = C ∪ {q, q'}`, `C` in convex position, `q ∉ convexHull ℝ C`, and
`q' ∈ convexHull ℝ C`, there exists a removal-choice untangle sequence of length at most
`d S.card + (vertexDegree S q * vertexDegree S q' + 2 * vertexDegree S q +
  vertexDegree S q') * S.card`. -/
theorem thm_1Inside1OutsideR_deg {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point))
    {P : Finset Point} (hP : P = C ∪ {q, q'})
    {d : ℕ → ℕ} (hd : IsConvexUntangleBoundR d)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S) :
    UntangleR S
      (d S.card +
        (vertexDegree S q * vertexDegree S q' + 2 * vertexDegree S q + vertexDegree S q') *
          S.card) := by
  classical
  have hqq' : q ≠ q' := fun h ↦ by subst h; exact hq_out hq'_in
  have hP_ins : P = insert q (insert q' C) := by
    rw [hP]; ext x; simp [Finset.mem_insert]
  -- Degenerate case `q' ∈ C`: `P = C ∪ {q}`, solved directly by Phase 1 + `thm_1InsideOutsideR`!
  by_cases hq'C : q' ∈ C
  · have hP_q : P = C ∪ {q} := by
      rw [hP_ins, Finset.insert_eq_of_mem hq'C]; ext x; simp
    let S_CC := S.filter (fun s ↦ q ∉ s)
    let S_q := S.filter (fun s ↦ q ∈ s)
    have hS_sp : S = S_CC + S_q := by rw [add_comm]; exact (Multiset.filter_add_not _ S).symm
    have hvCC : IsValidMultigraph C S_CC := by
      rw [isValidMultigraph_iff]
      refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (by
        rw [hP_q]; exact Finset.subset_union_left)),
        fun s hs ↦ ?_⟩
      have hsS := (Multiset.mem_filter.mp hs).1
      have hnq := (Multiset.mem_filter.mp hs).2
      refine ⟨hv.not_isDiag hsS, fun z hz ↦ ?_⟩
      have hzP : z ∈ C ∪ {q} := hP_q ▸ hv.mem_endpoints hsS hz
      rcases Finset.mem_union.mp hzP with hzC | hzq
      · exact hzC
      · rw [Finset.mem_singleton.mp hzq] at hz; exact absurd hz hnq
    have hCC_card : S_CC.card ≤ S.card := Multiset.card_le_card (Multiset.filter_le _ S)
    have hPh1 : ReachableR (fun W ↦ CrossingFree W ∧ IsValidMultigraph C W ∧ W.card = S_CC.card)
        S_CC (d S.card) :=
      (reachableR_and_card_deg q ((hd.untangleR hconv hvCC hCC_card).and_valid hvCC)).mono_pred
        (fun _ ⟨⟨h1, h2⟩, h3, _⟩ ↦ ⟨h1, h2, h3⟩)
    have hPh1' := hPh1.add_right (U := S_q)
    rw [← hS_sp] at hPh1'
    refine (hPh1'.trans (k₂ := (vertexDegree S q * vertexDegree S q' + 2 * vertexDegree S q +
        vertexDegree S q') * S.card) (fun W hW ↦ ?_)).mono_budget (by omega)
    rcases hW with ⟨W_CC, rfl, ⟨hcfCC, hvWCC, hcardCC⟩⟩
    have hvW : IsValidMultigraph P (W_CC + S_q) := by
      rw [isValidMultigraph_iff]
      refine ⟨hv.generalPosition, fun s hs ↦ ?_⟩
      rcases Multiset.mem_add.mp hs with h1 | h2
      · exact ⟨hvWCC.not_isDiag h1, fun z hz ↦ by
          rw [hP_q]; exact Finset.mem_union_left _ (hvWCC.mem_endpoints h1 hz)⟩
      · exact ⟨hv.not_isDiag (Multiset.mem_filter.mp h2).1,
          fun z hz ↦ hv.mem_endpoints (Multiset.mem_filter.mp h2).1 hz⟩
    have hfilt_eq : (W_CC + S_q).filter (fun s ↦ q ∉ s) = W_CC := by
      have h1 : W_CC.filter (fun s ↦ q ∉ s) = W_CC :=
        Multiset.filter_eq_self.mpr (fun s hs hqs ↦
          hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvWCC.mem_endpoints hs hqs))))
      have h2 : S_q.filter (fun s ↦ q ∉ s) = 0 :=
        Multiset.filter_eq_nil.mpr (fun s hs hnq ↦ hnq (Multiset.mem_filter.mp hs).2)
      rw [Multiset.filter_add, h1, h2, add_zero]
    have htW : tSegCount {q} (W_CC + S_q) = vertexDegree S q := by
      have h1 : W_CC.filter (fun s ↦ q ∈ s) = 0 :=
        Multiset.filter_eq_nil.mpr (fun s hs hqs ↦
          hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hvWCC.mem_endpoints hs hqs))))
      have h2 : S_q.filter (fun s ↦ q ∈ s) = S_q :=
        Multiset.filter_eq_self.mpr (fun s hs ↦ (Multiset.mem_filter.mp hs).2)
      rw [tSegCount_singleton, vertexDegree_eq_card_filter, Multiset.filter_add, h1, h2,
        zero_add, vertexDegree_eq_card_filter]
    have hcardW : (W_CC + S_q).card = S.card := by
      rw [Multiset.card_add, hcardCC, ← Multiset.card_add, ← hS_sp]
    have hu := thm_1InsideOutsideR hconv hP_q hvW (by rwa [hfilt_eq])
    rw [htW, hcardW] at hu
    exact hu.mono_budget (Nat.mul_le_mul_right _ (by omega))
  -- Main case `q' ∉ C`: execute the 4 phases!
  set n := S.card
  set dq := vertexDegree S q
  set dq' := vertexDegree S q'
  -- Partition `S` into `S_CC` (no `q`, no `q'`), `S_q'` (`q' ∈ s, q ∉ s`), `S_q` (`q ∈ s, q' ∉ s`),
  -- and `S_TT` (`s = s(q, q')`).
  let S_nq := S.filter (fun s ↦ q ∉ s)
  let S_hasq := S.filter (fun s ↦ q ∈ s)
  have hS_sp0 : S = S_nq + S_hasq := by rw [add_comm]; exact (Multiset.filter_add_not _ S).symm
  let S_CC := S_nq.filter (fun s ↦ q' ∉ s)
  let S_q' := S_nq.filter (fun s ↦ q' ∈ s)
  have hSnq_sp : S_nq = S_CC + S_q' := by
    rw [add_comm]; exact (Multiset.filter_add_not _ S_nq).symm
  let S_TT := S_hasq.filter (fun s ↦ q' ∈ s)
  let S_Cq := S_hasq.filter (fun s ↦ q' ∉ s)
  have hShasq_sp : S_hasq = S_TT + S_Cq := (Multiset.filter_add_not _ S_hasq).symm
  have hvCC : IsValidMultigraph C S_CC := by
    rw [isValidMultigraph_iff]
    refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (by
      rw [hP_ins]; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _))),
      fun s hs ↦ ?_⟩
    have hs1 := (Multiset.mem_filter.mp hs).1
    have hnq' := (Multiset.mem_filter.mp hs).2
    have hsS := (Multiset.mem_filter.mp hs1).1
    have hnq := (Multiset.mem_filter.mp hs1).2
    refine ⟨hv.not_isDiag hsS, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp (hP_ins ▸ hv.mem_endpoints hsS hz) with rfl | hz'
    · exact absurd hz hnq
    · rcases Finset.mem_insert.mp hz' with rfl | hzC
      · exact absurd hz hnq'
      · exact hzC
  have hvSnq : IsValidMultigraph (insert q' C) S_nq := by
    rw [isValidMultigraph_iff]
    refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (by
      rw [hP_ins]; exact Finset.subset_insert _ _)),
      fun s hs ↦ ?_⟩
    have hsS := (Multiset.mem_filter.mp hs).1
    have hnq := (Multiset.mem_filter.mp hs).2
    refine ⟨hv.not_isDiag hsS, fun z hz ↦ ?_⟩
    exact (Finset.mem_insert.mp (hP_ins ▸ hv.mem_endpoints hsS hz)).resolve_left
      (fun h ↦ hnq (by rw [← h]; exact hz))
  -- Phase 1 (`CC × CC`): untangle `S_CC` in `d n` flips!
  have hCC_card : S_CC.card ≤ n :=
    (Multiset.card_le_card (Multiset.filter_le _ S_nq)).trans
      (Multiset.card_le_card (Multiset.filter_le _ S))
  have hPh1 : ReachableR (fun W ↦ CrossingFree W ∧ IsValidMultigraph C W ∧ W.card = S_CC.card)
      S_CC (d n) :=
    (reachableR_and_card_deg q ((hd.untangleR hconv hvCC hCC_card).and_valid hvCC)).mono_pred
      (fun _ ⟨⟨h1, h2⟩, h3, _⟩ ↦ ⟨h1, h2, h3⟩)
  have hPh1' := hPh1.add_right (U := S_q' + S_hasq)
  have hrew1 : S_CC + (S_q' + S_hasq) = S := by rw [← add_assoc, ← hSnq_sp, ← hS_sp0]
  rw [hrew1] at hPh1'
  -- Phase 1 + (Phase 2 + Phase 3 + Phase 4):
  refine (hPh1'.trans (k₂ := (dq * dq' + 2 * dq + dq') * n) (fun W₁ hW₁ ↦ ?_)).mono_budget
    (by omega)
  rcases hW₁ with ⟨W_CC, rfl, ⟨hcfCC, hvWCC, hcardCC⟩⟩
  -- Phase 2 (`Cq' × CC`): untangle `W_CC + S_q'` on `insert q' C` via `thm_1InsideOutsideR` in `dq'
  -- * n`!
  have hP_q'C : insert q' C = C ∪ {q'} := by ext x; simp
  have hv2_in : IsValidMultigraph (insert q' C) (W_CC + S_q') := by
    rw [isValidMultigraph_iff]
    refine ⟨hvSnq.generalPosition, fun s hs ↦ ?_⟩
    rcases Multiset.mem_add.mp hs with h1 | h2
    · exact ⟨hvWCC.not_isDiag h1, fun z hz ↦ Finset.mem_insert_of_mem (hvWCC.mem_endpoints h1 hz)⟩
    · exact ⟨hvSnq.not_isDiag (Multiset.mem_filter.mp h2).1,
        fun z hz ↦ hvSnq.mem_endpoints (Multiset.mem_filter.mp h2).1 hz⟩
  have hfilt2 : (W_CC + S_q').filter (fun s ↦ q' ∉ s) = W_CC := by
    have h1 : W_CC.filter (fun s ↦ q' ∉ s) = W_CC :=
      Multiset.filter_eq_self.mpr (fun s hs hq's ↦ hq'C (hvWCC.mem_endpoints hs hq's))
    have h2 : S_q'.filter (fun s ↦ q' ∉ s) = 0 :=
      Multiset.filter_eq_nil.mpr (fun s hs hnq' ↦ hnq' (Multiset.mem_filter.mp hs).2)
    rw [Multiset.filter_add, h1, h2, add_zero]
  have hPh2 : ReachableR
      (fun W ↦ CrossingFree W ∧ IsValidMultigraph (insert q' C) W ∧
        W.card = (W_CC + S_q').card ∧ vertexDegree W q' = vertexDegree (W_CC + S_q') q')
      (W_CC + S_q') (tSegCount {q'} (W_CC + S_q') * (W_CC + S_q').card) :=
    (reachableR_and_card_deg q'
      ((thm_1InsideOutsideR hconv hP_q'C hv2_in (by rwa [hfilt2])).and_valid hv2_in)).mono_pred
      (fun _ ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩)
  have hdeg2_le : vertexDegree (W_CC + S_q') q' ≤ dq' := by
    have h1 : W_CC.filter (fun s ↦ q' ∈ s) = 0 :=
      Multiset.filter_eq_nil.mpr (fun s hs hq's ↦ hq'C (hvWCC.mem_endpoints hs hq's))
    dsimp only [dq']
    rw [vertexDegree_add, vertexDegree_eq_card_filter, h1, Multiset.card_zero, zero_add,
      vertexDegree_eq_card_filter, vertexDegree_eq_card_filter]
    exact Multiset.card_le_card (Multiset.filter_le_filter (fun s ↦ q' ∈ s)
      ((Multiset.filter_le (fun s ↦ q' ∈ s) S_nq).trans (Multiset.filter_le (fun s ↦ q ∉ s) S)))
  have hcard2_le : (W_CC + S_q').card ≤ n := by
    rw [Multiset.card_add, hcardCC, ← Multiset.card_add, ← hSnq_sp]
    exact Multiset.card_le_card (Multiset.filter_le _ S)
  have hPh2_bud : tSegCount {q'} (W_CC + S_q') * (W_CC + S_q').card ≤ dq' * n := by
    rw [tSegCount_singleton]; exact Nat.mul_le_mul hdeg2_le hcard2_le
  have hPh2' := (hPh2.mono_budget hPh2_bud).add_right (U := S_hasq)
  have hrew2 : W_CC + (S_q' + S_hasq) = (W_CC + S_q') + S_hasq := (add_assoc _ _ _).symm
  rw [hrew2]
  have hbud_rem : (dq * dq' + 2 * dq + dq') * n =
      dq' * n + (dq * (dq' + 1) * n + dq * n) := by ring
  rw [hbud_rem]
  refine hPh2'.trans (fun W₂ hW₂ ↦ ?_)
  rcases hW₂ with ⟨M₀, rfl, ⟨hcfM₀, hvM₀, hcardM₀, hdegM₀⟩⟩
  -- Phase 3 (`Cq` loop): process every `s(q, p) ∈ S_Cq` via `lem_1Inside1OutsideR_protected`!
  have hSCq_form : ∀ s ∈ S_Cq, ∃ p ∈ C, s = s(q, p) := by
    intro s hs
    have hs1 := (Multiset.mem_filter.mp hs).1
    have hnq' := (Multiset.mem_filter.mp hs).2
    have hsS := (Multiset.mem_filter.mp hs1).1
    have hqs := (Multiset.mem_filter.mp hs1).2
    induction s using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hv.not_isDiag hsS)
    simp only [Sym2.mem_iff] at hqs
    rcases hqs with rfl | rfl
    · have hbP : b ∈ insert q (insert q' C) := hP_ins ▸ hv.mem_endpoints hsS (by simp)
      rcases Finset.mem_insert.mp hbP with rfl | hbP'
      · exact absurd rfl hab
      · rcases Finset.mem_insert.mp hbP' with rfl | hbC
        · exact absurd (by simp) hnq'
        · exact ⟨b, hbC, rfl⟩
    · have haP : a ∈ insert q (insert q' C) := hP_ins ▸ hv.mem_endpoints hsS (by simp)
      rcases Finset.mem_insert.mp haP with rfl | haP'
      · exact absurd rfl hab
      · rcases Finset.mem_insert.mp haP' with rfl | haC
        · exact absurd (by simp) hnq'
        · exact ⟨a, haC, Sym2.eq_swap⟩
  have hSTT_form : ∀ s ∈ S_TT, s = s(q, q') := by
    intro s hs
    have hs1 := (Multiset.mem_filter.mp hs).1
    have hq's := (Multiset.mem_filter.mp hs).2
    have hqs := (Multiset.mem_filter.mp hs1).2
    induction s using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff] at hqs hq's
    rcases hqs with rfl | rfl <;> rcases hq's with rfl | rfl
    · exact absurd rfl hqq'
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hqq'
  -- Phase 3 inductive loop over `L` (remaining `Cq`-segments), accumulating `D` (finished `Cq`)
  -- and `T_acc` (copies of `s(q, q')`)!
  have hPh3_loop : ∀ (L D T_acc M : Multiset (Sym2 Point)),
      (∀ s ∈ L, ∃ p ∈ C, s = s(q, p)) →
      (∀ s ∈ D, ∃ w ∈ C, s = s(q, w)) →
      (∀ s ∈ T_acc, s = s(q, q')) →
      IsValidMultigraph (insert q' C) M → CrossingFree M →
      (∀ d_s ∈ D, ∀ r ∈ M, ¬ SegCross d_s r) →
      M.card + L.card + D.card + T_acc.card = n →
      vertexDegree M q' ≤ dq' →
      ReachableR
        (fun W ↦ ∃ (D' T_acc' M' : Multiset (Sym2 Point)),
          W = M' + D' + T_acc' ∧
          (∀ s ∈ D', ∃ w ∈ C, s = s(q, w)) ∧
          (∀ s ∈ T_acc', s = s(q, q')) ∧
          IsValidMultigraph (insert q' C) M' ∧ CrossingFree M' ∧
          (∀ d_s ∈ D', ∀ r ∈ M', ¬ SegCross d_s r) ∧
          M'.card + D'.card + T_acc'.card = n ∧
          T_acc'.card ≤ T_acc.card + L.card)
        (M + L + D + T_acc) (L.card * ((dq' + 1) * n)) := by
    intro L
    induction L using Multiset.induction_on with
    | empty =>
      intro D T_acc M _ hD hT hvM hcfM hDM hcard_sum _
      rw [Multiset.card_zero, zero_mul]
      exact ReachableR.done ⟨D, T_acc, M, by rw [add_zero], hD, hT, hvM, hcfM, hDM,
        by simpa using hcard_sum, by simp⟩
    | @cons s L' ihL =>
      intro D T_acc M hL hD hT hvM hcfM hDM hcard_sum hdegM
      obtain ⟨p, hpC, rfl⟩ := hL s (Multiset.mem_cons_self _ _)
      have hL' : ∀ r ∈ L', ∃ p' ∈ C, r = s(q, p') := fun r hr ↦ hL r (Multiset.mem_cons_of_mem hr)
      let Q_pts : Finset Point := C.filter (fun w ↦ s(q, w) ∈ D)
      have hQsub : Q_pts ⊆ C := Finset.filter_subset _ _
      have hQM : ∀ w ∈ Q_pts, ∀ r ∈ M, ¬ SegCross s(q, w) r := fun w hw r hr ↦
        hDM s(q, w) (Finset.mem_filter.mp hw).2 r hr
      have hprot := lem_1Inside1OutsideR_protected hconv hq_out hq'_in hq'C hP_ins
        hv.generalPosition Q_pts hQsub M.card M p le_rfl hpC hvM hcfM hQM
      have hprot_bud : (vertexDegree M q' + 1) * M.card + vertexDegree M q' ≤ (dq' + 1) * n := by
        have hM_lt : M.card + 1 ≤ n := by rw [Multiset.card_cons] at hcard_sum; omega
        nlinarith
      have hstep := (hprot.mono_budget hprot_bud).add_right (U := L' + D + T_acc)
      have hrew_s : (s(q, p) ::ₘ M) + (L' + D + T_acc) = M + (s(q, p) ::ₘ L') + D + T_acc := by
        rw [Multiset.cons_add, Multiset.add_cons, Multiset.cons_add, Multiset.cons_add]
        congr 1; ac_rfl
      rw [hrew_s] at hstep
      have hmul_s : (s(q, p) ::ₘ L').card * ((dq' + 1) * n) =
          (dq' + 1) * n + L'.card * ((dq' + 1) * n) := by rw [Multiset.card_cons]; ring
      rw [hmul_s]
      refine hstep.trans (fun W hW ↦ ?_)
      rcases hW with ⟨W₀, rfl, hres⟩
      rcases hres with ⟨p', M', rfl, hp'C, hvM', hcardM', hdegM', hcf_cons', hQ'⟩ |
          ⟨M', rfl, hvM', hcardM', hdegM', hcfM', hQ'⟩
      · have hrew_1 : (s(q, p') ::ₘ M') + (L' + D + T_acc) =
            M' + L' + (s(q, p') ::ₘ D) + T_acc := by
          rw [Multiset.cons_add, Multiset.add_cons, Multiset.cons_add]
          congr 1; ac_rfl
        rw [hrew_1]
        have hcfM' : CrossingFree M' := by
          rw [crossingFree_iff]; intro a ha b hb
          exact crossingFree_iff.mp hcf_cons' a (Multiset.mem_cons_of_mem ha) b
            (Multiset.mem_cons_of_mem hb)
        refine (ihL (s(q,
          p') ::ₘ D) T_acc M' hL' (fun r hr ↦ ?_) hT hvM' hcfM' (fun d_s hd r hr ↦ ?_)
          (by rw [Multiset.card_cons] at hcard_sum ⊢; omega) (by omega)).mono_pred (fun W' hW' ↦ ?_)
        · rcases Multiset.mem_cons.mp hr with rfl | hrD
          · exact ⟨p', hp'C, rfl⟩
          · exact hD r hrD
        · rcases Multiset.mem_cons.mp hd with rfl | hdD
          · exact crossingFree_iff.mp hcf_cons' _ (Multiset.mem_cons_self _ _) r
              (Multiset.mem_cons_of_mem hr)
          · obtain ⟨w, hwC, rfl⟩ := hD d_s hdD
            exact hQ' w (Finset.mem_filter.mpr ⟨hwC, hdD⟩) r hr
        · rcases hW' with ⟨D', T_acc', M'', hEq, h1, h2, h3, h4, h5, h6, h7⟩
          exact ⟨D', T_acc', M'', hEq, h1, h2, h3, h4, h5, h6,
            by rw [Multiset.card_cons]; omega⟩
      · have hrew_2 : (s(q, q') ::ₘ M') + (L' + D + T_acc) =
            M' + L' + D + (s(q, q') ::ₘ T_acc) := by
          rw [Multiset.cons_add, Multiset.add_cons]
          congr 1; ac_rfl
        rw [hrew_2]
        refine (ihL D (s(q,
          q') ::ₘ T_acc) M' hL' hD (fun r hr ↦ ?_) hvM' hcfM' (fun d_s hd r hr ↦ ?_)
          (by rw [Multiset.card_cons] at hcard_sum ⊢; omega) (by omega)).mono_pred (fun W' hW' ↦ ?_)
        · rcases Multiset.mem_cons.mp hr with rfl | hrT
          · rfl
          · exact hT r hrT
        · obtain ⟨w, hwC, rfl⟩ := hD d_s hd
          exact hQ' w (Finset.mem_filter.mpr ⟨hwC, hd⟩) r hr
        · rcases hW' with ⟨D', T_acc', M'', hEq, h1, h2, h3, h4, h5, h6, h7⟩
          exact ⟨D', T_acc', M'', hEq, h1, h2, h3, h4, h5, h6,
            by rw [Multiset.card_cons] at h7 ⊢; omega⟩
  -- Phase 4 loop over `T_acc'` (all copies of `s(q, q')`), untangling each in `≤ n` flips!
  have hPh4_loop : ∀ (L_TT W_cf : Multiset (Sym2 Point)),
      (∀ s ∈ L_TT, s = s(q, q')) →
      IsValidMultigraph P W_cf → CrossingFree W_cf →
      L_TT.card + W_cf.card = n →
      UntangleR (L_TT + W_cf) (L_TT.card * n) := by
    intro L_TT
    induction L_TT using Multiset.induction_on with
    | empty =>
      intro W_cf _ _ hcfW _
      rw [Multiset.zero_add, Multiset.card_zero, zero_mul]
      exact ReachableR.done hcfW
    | @cons s L' ihT =>
      intro W_cf hL hvW hcfW hsum_card
      have hs_eq : s = s(q, q') := hL s (Multiset.mem_cons_self _ _)
      subst hs_eq
      have hL' : ∀ r ∈ L', r = s(q, q') := fun r hr ↦ hL r (Multiset.mem_cons_of_mem hr)
      have hv_cons : IsValidMultigraph P (s(q, q') ::ₘ W_cf) := by
        rw [isValidMultigraph_iff]
        refine ⟨hv.generalPosition, fun r hr ↦ ?_⟩
        rcases Multiset.mem_cons.mp hr with rfl | hr'
        · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqq', fun z hz ↦ ?_⟩
          simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> (rw [hP_ins]; simp)
        · exact ⟨hvW.not_isDiag hr', fun z hz ↦ hvW.mem_endpoints hr' hz⟩
      have hstep_raw := (untangleR_TT_cons_oneInOneOut hconv hq_out hq'_in hq'C hP_ins
        hv.generalPosition hvW hcfW).and_valid hv_cons
      have hstep : ReachableR
          (fun W ↦ CrossingFree W ∧ IsValidMultigraph P W ∧ W.card = (s(q, q') ::ₘ W_cf).card)
          (s(q, q') ::ₘ W_cf) n :=
        ((reachableR_and_card_deg q hstep_raw).mono_pred
          (fun _ ⟨⟨h1, h2⟩, h3, _⟩ ↦ ⟨h1, h2, h3⟩)).mono_budget
          (by rw [Multiset.card_cons] at hsum_card; omega)
      have hstep' := hstep.add_right (U := L')
      have hrew_t : (s(q, q') ::ₘ W_cf) + L' = (s(q, q') ::ₘ L') + W_cf := by
        rw [Multiset.cons_add, Multiset.cons_add]; congr 1; exact add_comm _ _
      rw [hrew_t] at hstep'
      have hmul_t : (s(q, q') ::ₘ L').card * n = n + L'.card * n := by
        rw [Multiset.card_cons]; ring
      rw [hmul_t]
      refine hstep'.trans (fun W hW ↦ ?_)
      rcases hW with ⟨W', rfl, ⟨hcfW', hvW', hcardW'⟩⟩
      rw [add_comm]
      exact ihT W' hL' hvW' hcfW' (by
        rw [Multiset.card_cons] at hsum_card hcardW'; omega)
  -- Wire Phase 3 and Phase 4 together!
  have hShasq_card : S_hasq.card = dq := by
    dsimp only [dq]; rw [vertexDegree_eq_card_filter]
  have hTT_Cq_sum : S_TT.card + S_Cq.card = dq := by
    rw [← Multiset.card_add, ← hShasq_sp, hShasq_card]
  have hPh3 := hPh3_loop S_Cq 0 S_TT M₀ hSCq_form (fun _ h ↦ absurd h (Multiset.notMem_zero _))
    hSTT_form hvM₀ hcfM₀ (fun _ h ↦ absurd h (Multiset.notMem_zero _))
    (by
      rw [hcardM₀, Multiset.card_add, hcardCC, Multiset.card_zero, add_zero]
      have h1 : S.card = S_CC.card + S_q'.card + (S_TT.card + S_Cq.card) := by
        rw [hS_sp0, hSnq_sp, hShasq_sp, Multiset.card_add, Multiset.card_add, Multiset.card_add]
      omega)
    (by omega)
  have hrew3 : M₀ + S_hasq = M₀ + S_Cq + 0 + S_TT := by
    rw [hShasq_sp, add_zero]; ac_rfl
  rw [hrew3]
  have hSCq_le : S_Cq.card ≤ dq := by omega
  rw [mul_assoc]
  refine (hPh3.mono_budget (Nat.mul_le_mul_right _ hSCq_le)).trans (k₂ := dq * n)
    (fun W₃ hW₃ ↦ ?_)
  rcases hW₃ with ⟨D', T_acc', M', rfl, hD', hT', hvM', hcfM', hDM', hcard3, hTcard⟩
  have hcf_MD : CrossingFree (M' + D') := by
    rw [crossingFree_iff]; intro a ha b hb
    rcases Multiset.mem_add.mp ha with haM | haD <;> rcases Multiset.mem_add.mp hb with hbM | hbD
    · exact crossingFree_iff.mp hcfM' a haM b hbM
    · exact fun hc ↦ hDM' b hbD a haM hc.symm
    · exact hDM' a haD b hbM
    · obtain ⟨w₁, _, rfl⟩ := hD' a haD
      obtain ⟨w₂, _, rfl⟩ := hD' b hbD
      exact not_segCross_of_shared_endpoint (p := q) (by simp) (by simp)
  have hv_MD : IsValidMultigraph P (M' + D') := by
    rw [isValidMultigraph_iff]
    refine ⟨hv.generalPosition, fun s hs ↦ ?_⟩
    rcases Multiset.mem_add.mp hs with hM | hD
    · exact ⟨hvM'.not_isDiag hM, fun z hz ↦ by
        rw [hP_ins]; exact Finset.mem_insert_of_mem (hvM'.mem_endpoints hM hz)⟩
    · obtain ⟨w, hwC, rfl⟩ := hD' s hD
      have hqw : q ≠ w := fun h ↦ by
        subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hwC))
      refine ⟨Sym2.mk_isDiag_iff.not.mpr hqw, fun z hz ↦ ?_⟩
      simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · rw [hP_ins]; simp
      · rw [hP_ins]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwC)
  rw [add_comm (M' + D') T_acc']
  refine (hPh4_loop T_acc' (M' + D') hT' hv_MD hcf_MD
    (by rw [Multiset.card_add]; omega)).mono_budget ?_
  exact Nat.mul_le_mul_right n (by omega)

/-- **Theorem 3.7 (`thm:1Inside1OutsideR`)**: Given a valid multigraph `(P, S)` with
`P = C ∪ {q, q'}`, `C` in convex position, `q ∉ convexHull ℝ C`, and `q' ∈ convexHull ℝ C`, there
exists a removal-choice untangle sequence of length at most
`d S.card + 4 * (tSegCount {q, q'} S) ^ 2 * S.card`. -/
theorem thm_1Inside1OutsideR {C : Finset Point} (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point))
    {P : Finset Point} (hP : P = C ∪ {q, q'})
    {d : ℕ → ℕ} (hd : IsConvexUntangleBoundR d)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S) :
    UntangleR S (d S.card + 4 * (tSegCount ({q, q'} : Finset Point) S) ^ 2 * S.card) := by
  classical
  have hle_q : vertexDegree S q ≤ tSegCount ({q, q'} : Finset Point) S := by
    rw [vertexDegree_eq_card_filter, tSegCount_eq_card_filter]
    apply Multiset.card_le_card
    rw [Multiset.le_iff_count]; intro s
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨q, by simp, h1⟩ h2
    · exact Nat.zero_le _
    · exact le_rfl
  have hle_q' : vertexDegree S q' ≤ tSegCount ({q, q'} : Finset Point) S := by
    rw [vertexDegree_eq_card_filter, tSegCount_eq_card_filter]
    apply Multiset.card_le_card
    rw [Multiset.le_iff_count]; intro s
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨q', by simp, h1⟩ h2
    · exact Nat.zero_le _
    · exact le_rfl
  refine (thm_1Inside1OutsideR_deg hconv hq_out hq'_in hP hd hv).mono_budget ?_
  set t := tSegCount ({q, q'} : Finset Point) S
  have hcoef : vertexDegree S q * vertexDegree S q' + 2 * vertexDegree S q + vertexDegree S q' ≤
      4 * t ^ 2 := by
    by_cases ht0 : t = 0
    · have h1 : vertexDegree S q = 0 := by omega
      have h2 : vertexDegree S q' = 0 := by omega
      rw [ht0, h1, h2]; norm_num
    · have ht1 : 1 ≤ t := by omega
      have ht_le : t ≤ t ^ 2 := by nlinarith
      nlinarith
  exact Nat.add_le_add_left (Nat.mul_le_mul_right S.card hcoef) (d S.card)

end Papers.arxiv_2307_00853
