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

public import Papers.arxiv_2307_00853.RemovalOneInOneOutHelpers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 3.6 (`lem:1Inside1OutsideR`): One Point Inside and One Outside

This module proves the `Q_pts`-protected form `lem_1Inside1OutsideR_protected` and
**Lemma 3.6 (`lem_1Inside1OutsideR`)**.
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### Lemma 3.6 (`lem:1Inside1OutsideR`) with `Q_pts` Protection -/

/-- Strong `Q_pts`-protected form of Lemma 3.6: untangles `s(q, p) ::ₘ S₁` (with `CrossingFree S₁`
on `insert q' C` and `Q_pts ⊆ C` protected `q`-segments) in at most `(d' + 1) * S₁.card + d'`
flips (`d' = vertexDegree S₁ q'`), ending either completely crossing-free or with `s(q, q') ::ₘ S₁'`
where `CrossingFree S₁'`, preserving `Q_pts`-protection throughout. -/
theorem lem_1Inside1OutsideR_protected {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hq'_notC : q' ∉ C)
    {P : Finset Point} (hP : P = insert q (insert q' C))
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set Point))
    (Q_pts : Finset Point) (hQsub : Q_pts ⊆ C) :
    ∀ (m : ℕ) (S₁ : Multiset (Sym2 Point)) (p : Point),
      S₁.card ≤ m → p ∈ C →
      IsValidMultigraph (insert q' C) S₁ → CrossingFree S₁ →
      (∀ w ∈ Q_pts, ∀ r ∈ S₁, ¬ SegCross s(q, w) r) →
      ReachableR
        (fun W ↦
          (∃ (p' : Point) (S₁' : Multiset (Sym2 Point)),
            W = s(q, p') ::ₘ S₁' ∧ p' ∈ C ∧
            IsValidMultigraph (insert q' C) S₁' ∧
            S₁'.card = S₁.card ∧ vertexDegree S₁' q' = vertexDegree S₁ q' ∧
            CrossingFree (s(q, p') ::ₘ S₁') ∧
            ∀ w ∈ Q_pts, ∀ r ∈ S₁', ¬ SegCross s(q, w) r) ∨
          (∃ S₁' : Multiset (Sym2 Point),
            W = s(q, q') ::ₘ S₁' ∧
            IsValidMultigraph (insert q' C) S₁' ∧
            S₁'.card = S₁.card ∧ vertexDegree S₁' q' + 1 = vertexDegree S₁ q' ∧
            CrossingFree S₁' ∧
            ∀ w ∈ Q_pts, ∀ r ∈ S₁', ¬ SegCross s(q, w) r))
        (s(q, p) ::ₘ S₁) ((vertexDegree S₁ q' + 1) * m + vertexDegree S₁ q') := by
  classical
  have hqq' : q ≠ q' := fun h ↦ by subst h; exact hq_out hq'_in
  -- Define cotangent score for `x` on the `sgn`-side of `lineThrough q q'`:
  let cotScore : ℝ → Point → ℝ := fun sgn x ↦
    inner ℝ (q' - q) (x - q) / (sgn * orient q q' x)
  let remQ' : Multiset (Sym2 Point) → Point → ℕ := fun S₁ p ↦
    let sgn : ℝ := if 0 < orient q q' p then 1 else -1
    (S₁.filter (fun s ↦ ∃ y ∈ C, s = s(q', y) ∧ 0 < sgn * orient q q' y ∧
      cotScore sgn y < cotScore sgn p)).card
  have hremQ'_le : ∀ (S₁ : Multiset (Sym2 Point)) (p : Point),
      remQ' S₁ p ≤ vertexDegree S₁ q' := by
    intro S₁ p
    dsimp only [remQ']
    set sgn : ℝ := if 0 < orient q q' p then 1 else -1
    rw [vertexDegree_eq_card_filter]
    apply Multiset.card_le_card
    rw [Multiset.le_iff_count]
    intro s
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with h1 h2
    · exact le_rfl
    · rcases h1 with ⟨y, _, rfl, _⟩; exact absurd (by simp : q' ∈ s(q', y)) h2
    · exact Nat.zero_le _
    · exact le_rfl
  -- Strengthen statement to budget `(vertexDegree S₁ q' + 1) * m + remQ' S₁ p`!
  suffices hstrong : ∀ (m : ℕ) (k : ℕ) (S₁ : Multiset (Sym2 Point)) (p : Point),
      S₁.card ≤ m → remQ' S₁ p ≤ k → p ∈ C →
      IsValidMultigraph (insert q' C) S₁ → CrossingFree S₁ →
      (∀ w ∈ Q_pts, ∀ r ∈ S₁, ¬ SegCross s(q, w) r) →
      ReachableR
        (fun W ↦
          (∃ (p' : Point) (S₁' : Multiset (Sym2 Point)),
            W = s(q, p') ::ₘ S₁' ∧ p' ∈ C ∧
            IsValidMultigraph (insert q' C) S₁' ∧
            S₁'.card = S₁.card ∧ vertexDegree S₁' q' = vertexDegree S₁ q' ∧
            CrossingFree (s(q, p') ::ₘ S₁') ∧
            ∀ w ∈ Q_pts, ∀ r ∈ S₁', ¬ SegCross s(q, w) r) ∨
          (∃ S₁' : Multiset (Sym2 Point),
            W = s(q, q') ::ₘ S₁' ∧
            IsValidMultigraph (insert q' C) S₁' ∧
            S₁'.card = S₁.card ∧ vertexDegree S₁' q' + 1 = vertexDegree S₁ q' ∧
            CrossingFree S₁' ∧
            ∀ w ∈ Q_pts, ∀ r ∈ S₁', ¬ SegCross s(q, w) r))
        (s(q, p) ::ₘ S₁) ((vertexDegree S₁ q' + 1) * m + k) by
    intro m S₁ p hm hp hv hcf hno
    exact hstrong m (vertexDegree S₁ q') S₁ p hm (hremQ'_le S₁ p) hp hv hcf hno
  intro m
  induction m with
  | zero =>
    intro k S₁ p hm _ hp hv _ hno
    have h0 : S₁ = 0 := Multiset.card_eq_zero.mp (by omega)
    subst h0
    refine (ReachableR.done (Or.inl ⟨p, 0, rfl, hp, hv, rfl, rfl, ?_, hno⟩)).mono_budget
      (Nat.zero_le _)
    rw [crossingFree_iff]; intro a ha b hb
    rw [Multiset.mem_singleton.mp ha, Multiset.mem_singleton.mp hb]; exact not_segCross_self _
  | succ m ihm =>
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro S₁ p hm hk hpC hvS₁ hcfS₁ hno
      have hqp : q ≠ p := fun h ↦ by
        subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC))
      have hqP : q ∈ (P : Set Point) := Finset.mem_coe.mpr (by rw [hP]; simp)
      have hq'P : q' ∈ (P : Set Point) := Finset.mem_coe.mpr (by rw [hP]; simp)
      have hpP : p ∈ (P : Set Point) := Finset.mem_coe.mpr
        (by rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpC))
      -- If `s(q, p)` crosses nothing in `S₁`, DONE in `0` flips!
      by_cases hcr_ex : ∃ s ∈ S₁, SegCross s(q, p) s
      swap
      · push Not at hcr_ex
        refine (ReachableR.done (Or.inl ⟨p, S₁, rfl, hpC, hvS₁, rfl, rfl, ?_, hno⟩)).mono_budget
          (Nat.zero_le _)
        rw [crossingFree_iff]; intro a ha b hb
        rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
          rcases Multiset.mem_cons.mp hb with rfl | hb'
        · exact not_segCross_self _
        · exact hcr_ex b hb'
        · exact fun hc ↦ hcr_ex a ha' hc.symm
        · exact crossingFree_iff.mp hcfS₁ a ha' b hb'
      -- Otherwise pick the farthest crossing `sStar ∈ S₁` along `s(q, p)`!
      let crossFinset : Finset (Sym2 Point) := S₁.toFinset.filter (fun s ↦ SegCross s(q, p) s)
      have hcf_ne : crossFinset.Nonempty := by
        obtain ⟨s, hs, hcr⟩ := hcr_ex
        exact ⟨s, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hs, hcr⟩⟩
      let tParam : Sym2 Point → ℝ := fun r ↦
        if h : SegCross s(q, p) r then
          have hab : s(r.out.1, r.out.2) = r := Quot.out_eq r
          have hpc : ProperCross q p r.out.1 r.out.2 := (segCross_mk ..).mp (hab.symm ▸ h)
          hpc.exists_inter_params.choose
        else 0
      have htParam_spec : ∀ r, (h : SegCross s(q, p) r) →
          ∃ u : ℝ, 0 < tParam r ∧ tParam r < 1 ∧ 0 < u ∧ u < 1 ∧
            (1 - tParam r) • q + tParam r • p = (1 - u) • r.out.1 + u • r.out.2 := by
        intro r h
        dsimp only [tParam]; split_ifs
        have hab : s(r.out.1, r.out.2) = r := Quot.out_eq r
        have hpc : ProperCross q p r.out.1 r.out.2 := (segCross_mk ..).mp (hab.symm ▸ h)
        exact hpc.exists_inter_params.choose_spec
      obtain ⟨sStar, hsStar_cf, hsStar_max⟩ := crossFinset.exists_max_image tParam hcf_ne
      have hsStar_S₁ : sStar ∈ S₁ := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hsStar_cf).1
      have hsStar_cr : SegCross s(q, p) sStar := (Finset.mem_filter.mp hsStar_cf).2
      set a₀ := sStar.out.1
      set b₀ := sStar.out.2
      have hsStar_eq : s(a₀, b₀) = sStar := Quot.out_eq sStar
      have hsStar_mem : s(a₀, b₀) ∈ S₁ := hsStar_eq.symm ▸ hsStar_S₁
      have hcr_star_seg : SegCross s(q, p) s(a₀, b₀) := hsStar_eq.symm ▸ hsStar_cr
      have hcr_star : ProperCross q p a₀ b₀ := (segCross_mk ..).mp hcr_star_seg
      obtain ⟨uStar, ht0, ht1, hu0, hu1, hx_eq⟩ := htParam_spec sStar hsStar_cr
      set tStar := tParam sStar
      have hparam_uniq : ∀ {a b : Point} {t₁ t₂ u₁ u₂ : ℝ},
          ProperCross q p a b →
          (1 - t₁) • q + t₁ • p = (1 - u₁) • a + u₁ • b →
          (1 - t₂) • q + t₂ • p = (1 - u₂) • a + u₂ • b → t₁ = t₂ := by
        intro a b t₁ t₂ u₁ u₂ hpc h1 h2
        have hor1 := congrArg (fun pt ↦ orient a b pt) h1
        have hor2 := congrArg (fun pt ↦ orient a b pt) h2
        rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right]
          at hor1 hor2
        have hsub : (t₁ - t₂) * (orient a b p - orient a b q) = 0 := by linarith
        have hne : orient a b p - orient a b q ≠ 0 := fun hz ↦ by
          have heq : orient a b p = orient a b q := sub_eq_zero.mp hz
          have hlt := hpc.right_lt; rw [heq] at hlt; nlinarith [sq_nonneg (orient a b q)]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)
      have hmax_S₁ : ∀ r ∈ S₁, ∀ c d : Point, r = s(c, d) →
          ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
            (1 - t) • q + t • p = (1 - u) • c + u • d → t ≤ tStar := by
        intro r hr c d hcd t u ht0' ht1' hu0' hu1' hxeq'
        have hcP : c ∈ (P : Set Point) := Finset.mem_coe.mpr (by
          rw [hP]; exact Finset.mem_insert_of_mem (hvS₁.mem_endpoints (hcd ▸ hr) (by simp)))
        have hdP : d ∈ (P : Set Point) := Finset.mem_coe.mpr (by
          rw [hP]; exact Finset.mem_insert_of_mem (hvS₁.mem_endpoints (hcd ▸ hr) (by simp)))
        have hcd_ne : c ≠ d := Sym2.mk_isDiag_iff.not.mp (hvS₁.not_isDiag (hcd ▸ hr))
        have hqp_ne_r : s(q, p) ≠ s(c, d) := fun heq ↦ by
          have hq_mem : q ∈ insert q' C := hvS₁.mem_endpoints (heq ▸ hcd ▸ hr) (by simp)
          rcases Finset.mem_insert.mp hq_mem with h1 | h2
          · exact hqq' h1
          · exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr h2))
        have hcr_r : SegCross s(q, p) r := by
          rw [hcd]
          exact segCross_of_inter_params_gen hgen hqP hpP hcP hdP hqp hcd_ne hqp_ne_r
            ht0' ht1' hu0' hu1' hxeq'
        have hr_cf : r ∈ crossFinset :=
          Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hcr_r⟩
        obtain ⟨u'', _, _, _, _, hxeq''⟩ := htParam_spec r hcr_r
        have hcd_eq : (c = r.out.1 ∧ d = r.out.2) ∨ (c = r.out.2 ∧ d = r.out.1) :=
          Sym2.eq_iff.mp (hcd.symm.trans (Quot.out_eq r).symm)
        have hcr_cd : ProperCross q p c d := (segCross_mk ..).mp (hcd ▸ hcr_r)
        have heq_t : t = tParam r := by
          rcases hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hparam_uniq hcr_cd hxeq' hxeq''
          · refine hparam_uniq hcr_cd hxeq' (u₂ := 1 - u'') ?_
            rw [hxeq'']; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [heq_t]; exact hsStar_max r hr_cf
      set R := S₁.erase s(a₀, b₀)
      have hS₁_eq : S₁ = s(a₀, b₀) ::ₘ R := (Multiset.cons_erase hsStar_mem).symm
      have hR_card : R.card ≤ m := by
        have := congrArg Multiset.card hS₁_eq; rw [Multiset.card_cons] at this; omega
      have hStep_eq : s(q, p) ::ₘ S₁ = s(q, p) ::ₘ s(a₀, b₀) ::ₘ R := by rw [hS₁_eq]
      have hvR : IsValidMultigraph (insert q' C) R := by
        rw [isValidMultigraph_iff]
        exact ⟨hvS₁.generalPosition, fun s hs ↦
          ⟨hvS₁.not_isDiag (Multiset.mem_of_mem_erase hs),
            fun z hz ↦ hvS₁.mem_endpoints (Multiset.mem_of_mem_erase hs) hz⟩⟩
      have hcfR : CrossingFree R := by
        rw [crossingFree_iff]; intro x hx y hy
        exact crossingFree_iff.mp hcfS₁ x (Multiset.mem_of_mem_erase hx) y
          (Multiset.mem_of_mem_erase hy)
      have ha₀_mem : a₀ ∈ insert q' C := hvS₁.mem_endpoints hsStar_mem (by simp)
      have hb₀_mem : b₀ ∈ insert q' C := hvS₁.mem_endpoints hsStar_mem (by simp)
      have ha₀b₀ : a₀ ≠ b₀ := Sym2.mk_isDiag_iff.not.mp (hvS₁.not_isDiag hsStar_mem)
      -- Split on whether `s(a₀, b₀)` is a `CC`-segment (Case 1) or a `Cq'`-segment (Cases 2 & 3)!
      by_cases hq'_in_star : q' ∈ s(a₀, b₀)
      · -- Cases 2 & 3: `s(a₀, b₀) = s(q', r)` with `r ∈ C`!
        obtain ⟨r, hrC, u_r, hu_r0, hu_r1, hstar_eq_q'r, hcr_q'r, hx_q'r⟩ :
            ∃ r ∈ C, ∃ u_r : ℝ, 0 < u_r ∧ u_r < 1 ∧ s(a₀, b₀) = s(q', r) ∧
              ProperCross q p q' r ∧ (1 - tStar) • q + tStar • p = (1 - u_r) • q' + u_r • r := by
          simp only [Sym2.mem_iff] at hq'_in_star
          rcases hq'_in_star with h1 | h2
          · subst h1
            have hbC : b₀ ∈ C := (Finset.mem_insert.mp hb₀_mem).resolve_left ha₀b₀.symm
            exact ⟨b₀, hbC, uStar, hu0, hu1, rfl, hcr_star, hx_eq⟩
          · subst h2
            have haC : a₀ ∈ C := (Finset.mem_insert.mp ha₀_mem).resolve_left ha₀b₀
            refine ⟨a₀, haC, 1 - uStar, by linarith, by linarith, Sym2.eq_swap,
              hcr_star.swap_right, ?_⟩
            rw [hx_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hS₁_q'r : s(q', r) ∈ S₁ := hstar_eq_q'r ▸ hsStar_mem
        have hR_eq_q'r : R = S₁.erase s(q', r) := by dsimp only [R]; rw [hstar_eq_q'r]
        have hS₁_cons_q'r : S₁ = s(q', r) ::ₘ R := by rw [hS₁_eq, hstar_eq_q'r]
        have hStep_q'r : s(q, p) ::ₘ S₁ = s(q, p) ::ₘ s(q', r) ::ₘ R := by
          rw [hStep_eq, hstar_eq_q'r]
        have hcr_q'r_seg : SegCross s(q, p) s(q', r) := (segCross_mk ..).mpr hcr_q'r
        -- Notice `s(q', r)` is counted in `remQ' S₁ p`, so `remQ' S₁ p ≥ 1`, hence `k ≥ 1`!
        have hp_or_ne : orient q q' p ≠ 0 :=
          orient_ne_zero_of_inAffineGeneralPosition hgen hqP hq'P hpP hqq' hqp
            (fun h ↦ hq'_notC (h ▸ hpC))
        set sgn : ℝ := if 0 < orient q q' p then 1 else -1
        have hp_pos : 0 < sgn * orient q q' p := by
          dsimp only [sgn]; split_ifs with h
          · linarith
          · have : orient q q' p < 0 := lt_of_le_of_ne (not_lt.mp h) hp_or_ne
            linarith
        have ⟨hr_pos, hcot_lt⟩ := cot_q_lt_of_properCross hcr_q'r hp_pos
        have hq'r_in_rem : s(q', r) ∈ S₁.filter (fun s ↦ ∃ y ∈ C, s = s(q', y) ∧
            0 < sgn * orient q q' y ∧ cotScore sgn y < cotScore sgn p) :=
          Multiset.mem_filter.mpr ⟨hS₁_q'r, r, hrC, rfl, hr_pos, hcot_lt⟩
        have hk_pos : 1 ≤ k := by
          have h1 : 1 ≤ remQ' S₁ p := by
            dsimp only [remQ']
            exact Multiset.card_pos_iff_exists_mem.mpr ⟨s(q', r), hq'r_in_rem⟩
          omega
        have hbudget_sub : (vertexDegree S₁ q' + 1) * (m + 1) + k =
            ((vertexDegree S₁ q' + 1) * (m + 1) + (k - 1)) + 1 := by omega
        rw [hbudget_sub]
        refine ReachableR.step hStep_q'r hcr_q'r_seg (fun t₁ t₂ hf ↦ ?_)
        have hQ_t₁₂ : ∀ w ∈ Q_pts, ¬ SegCross s(q, w) t₁ ∧ ¬ SegCross s(q, w) t₂ := fun w hw ↦
          not_segCross_flip_q_any hcr_q'r (hno w hw s(q', r) hS₁_q'r) hf
        set xStar : Point := (1 - tStar) • q + tStar • p
        have hxStar_q'r : xStar = (1 - u_r) • q' + u_r • r := hx_q'r
        have hxStar_rq' : xStar = (1 - (1 - u_r)) • r + (1 - u_r) • q' := by
          rw [hxStar_q'r]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hpr_ne : p ≠ r := fun h ↦ by
          subst h; exact not_segCross_of_shared_endpoint (p := p) (by simp) (by simp) hcr_q'r_seg
        rcases isFlipOutcome_pair_eq hf with hout2 | hout3
        · -- Case 2: `{s(q, q'), s(p, r)}`!
          have hpair2 : (t₁ ::ₘ t₂ ::ₘ 0 : Multiset (Sym2 Point)) =
              s(q, q') ::ₘ s(p, r) ::ₘ 0 := hout2
          have hW_eq : t₁ ::ₘ t₂ ::ₘ R = s(q, q') ::ₘ (s(p, r) ::ₘ R) := by
            have h1 : t₁ ::ₘ t₂ ::ₘ R = (t₁ ::ₘ t₂ ::ₘ 0) + R := by
              rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
            rw [h1, hpair2, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
          -- Show `s(p, r)` crosses ZERO segments of `R` via `not_segCross_triangle_exit`!
          have hpr_xStar_ne : orient p r xStar ≠ 0 := by
            intro hz
            have h1 : orient p r xStar = (1 - tStar) * orient p r q := by
              dsimp only [xStar]; rw [orient_affine_comb, orient_self_left]; ring
            have hq0 : orient p r q = 0 :=
              (mul_eq_zero.mp (h1.symm.trans hz)).resolve_left (by linarith)
            have hqp' : orient q p r = 0 := by rw [orient_cycle, orient_cycle]; exact hq0
            have := hcr_q'r.left_lt; rw [hqp', mul_zero] at this; exact lt_irrefl 0 this
          have hno_pr : ∀ e ∈ R, ¬ SegCross s(p, r) e := by
            intro e he
            induction e using Sym2.ind with | _ u v =>
            have htri_out : ∀ z ∈ insert q' C, z ≠ p → z ≠ r →
                z ∉ convexHull ℝ ({p, r, xStar} : Set Point) := by
              intro z hz hzp hzr
              rcases Finset.mem_insert.mp hz with rfl | hzC
              · exact notMem_tri_other_endpoint (by linarith) (by linarith) hxStar_rq' hpr_xStar_ne
              · have hxStar_hull : xStar ∈ convexHull ℝ (C : Set Point) := by
                  rw [hxStar_q'r]
                  exact convex_convexHull ℝ _ hq'_in
                    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hrC))
                      (by linarith) hu_r0.le (by ring)
                have hzx : z ≠ xStar := fun heq ↦ by
                  exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hzC hq'_in
                    (fun h ↦ hq'_notC (h ▸ hzC))
                    (subset_convexHull ℝ ((C : Set Point) \ {z}) ⟨Finset.mem_coe.mpr hrC, hzr.symm⟩)
                    ⟨1 - u_r, u_r, by linarith, hu_r0, by ring, (heq.trans hxStar_q'r).symm⟩
                exact notMem_tri_of_convex_and_hull_pt hconv hpC hrC hxStar_hull hzC hzp hzr hzx
            have hs_rq' : s(r, q') ∈ S₁ := by rwa [Sym2.eq_swap]
            have huv_er : s(u, v) ∈ S₁.erase s(r, q') := by
              rw [Sym2.eq_swap]; exact hR_eq_q'r ▸ he
            exact not_segCross_triangle_exit hcfS₁ hs_rq' huv_er ht0 ht1 (by linarith)
              (by linarith) hxStar_rq' hcr_q'r.swap_right hmax_S₁
              (htri_out u (hvR.mem_endpoints he (by simp)))
              (htri_out v (hvR.mem_endpoints he (by simp)))
          have hv_next : IsValidMultigraph (insert q' C) (s(p, r) ::ₘ R) := by
            rw [isValidMultigraph_iff]
            refine ⟨hvS₁.generalPosition, fun s hs ↦ ?_⟩
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · refine ⟨Sym2.mk_isDiag_iff.not.mpr hpr_ne, fun z hz ↦ ?_⟩
              simp only [Sym2.mem_iff] at hz
              rcases hz with rfl | rfl <;> exact Finset.mem_insert_of_mem ‹_›
            · exact ⟨hvR.not_isDiag hs', fun z hz ↦ hvR.mem_endpoints hs' hz⟩
          have hcf_next : CrossingFree (s(p, r) ::ₘ R) := by
            rw [crossingFree_iff]; intro a ha b hb
            rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
              rcases Multiset.mem_cons.mp hb with rfl | hb'
            · exact not_segCross_self _
            · exact hno_pr b hb'
            · exact fun hc ↦ hno_pr a ha' hc.symm
            · exact crossingFree_iff.mp hcfR a ha' b hb'
          have hdeg_next : vertexDegree (s(p, r) ::ₘ R) q' + 1 = vertexDegree S₁ q' := by
            rw [hS₁_cons_q'r, vertexDegree_cons, vertexDegree_cons]
            have hq'p : q' ≠ p := fun h ↦ hq'_notC (h ▸ hpC)
            have hq'r : q' ≠ r := fun h ↦ hq'_notC (h ▸ hrC)
            simp [Sym2.mem_iff, hq'p, hq'r]; omega
          have hno_next : ∀ w ∈ Q_pts, ∀ e ∈ s(p, r) ::ₘ R, ¬ SegCross s(q, w) e := by
            intro w hw e he
            rcases Multiset.mem_cons.mp he with rfl | he'
            · have hpr_mem : s(p, r) ∈ ({t₁, t₂} : Multiset (Sym2 Point)) := by
                rw [hout2]; simp
              rcases Multiset.mem_cons.mp hpr_mem with h1 | h2
              · exact h1 ▸ (hQ_t₁₂ w hw).1
              · exact (Multiset.mem_singleton.mp h2) ▸ (hQ_t₁₂ w hw).2
            · exact hno w hw e (Multiset.mem_of_mem_erase he')
          rw [hW_eq]
          exact (ReachableR.done (Or.inr ⟨s(p, r) ::ₘ R, rfl, hv_next,
            by rw [hS₁_cons_q'r, Multiset.card_cons, Multiset.card_cons],
            hdeg_next, hcf_next, hno_next⟩)).mono_budget (Nat.zero_le _)
        · -- Case 3: `{s(q, r), s(p, q')}`!
          have hpair3 : (t₁ ::ₘ t₂ ::ₘ 0 : Multiset (Sym2 Point)) =
              s(q, r) ::ₘ s(q', p) ::ₘ 0 := by
            rw [Sym2.eq_swap (a := p) (b := q')] at hout3; exact hout3
          have hW_eq : t₁ ::ₘ t₂ ::ₘ R = s(q, r) ::ₘ (s(q', p) ::ₘ R) := by
            have h1 : t₁ ::ₘ t₂ ::ₘ R = (t₁ ::ₘ t₂ ::ₘ 0) + R := by
              rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
            rw [h1, hpair3, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
          -- Show `s(q', p)` crosses ZERO segments of `R` via `not_segCross_triangle_exit`!
          have hpq'_xStar_ne : orient p q' xStar ≠ 0 := by
            intro hz
            have h1 : orient p q' xStar = (1 - tStar) * orient p q' q := by
              dsimp only [xStar]; rw [orient_affine_comb, orient_self_left]; ring
            have hq0 : orient p q' q = 0 :=
              (mul_eq_zero.mp (h1.symm.trans hz)).resolve_left (by linarith)
            have hqp' : orient q p q' = 0 := by rw [orient_cycle, orient_cycle]; exact hq0
            have := hcr_q'r.left_lt; rw [hqp', zero_mul] at this; exact lt_irrefl 0 this
          have hno_q'p : ∀ e ∈ R, ¬ SegCross s(q', p) e := by
            intro e he
            rw [Sym2.eq_swap (a := q') (b := p)]
            induction e using Sym2.ind with | _ u v =>
            have htri_out : ∀ z ∈ insert q' C, z ≠ p → z ≠ q' →
                z ∉ convexHull ℝ ({p, q', xStar} : Set Point) := by
              intro z hz hzp hzq'
              have hzC : z ∈ C := (Finset.mem_insert.mp hz).resolve_left hzq'
              by_cases hzr : z = r
              · subst hzr
                exact notMem_tri_other_endpoint hu_r0 hu_r1 hxStar_q'r hpq'_xStar_ne
              · have hsub_tri : convexHull ℝ ({p, q', xStar} : Set Point) ⊆
                    convexHull ℝ ({p, r, q'} : Set Point) := by
                  apply convexHull_min _ (convex_convexHull ℝ _)
                  intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact subset_convexHull ℝ _ (by simp)
                  · exact subset_convexHull ℝ _ (by simp)
                  · rw [hxStar_q'r]
                    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
                      (subset_convexHull ℝ _ (by simp)) (by linarith) hu_r0.le (by ring)
                intro hz_tri
                exact notMem_tri_of_convex_and_hull_pt hconv hpC hrC hq'_in hzC hzp hzr hzq'
                  (hsub_tri hz_tri)
            exact not_segCross_triangle_exit hcfS₁ hS₁_q'r (hR_eq_q'r ▸ he) ht0 ht1 hu_r0 hu_r1
              hxStar_q'r hcr_q'r hmax_S₁
              (htri_out u (hvR.mem_endpoints he (by simp)))
              (htri_out v (hvR.mem_endpoints he (by simp)))
          set S₁' := s(q', p) ::ₘ R
          have hvS₁' : IsValidMultigraph (insert q' C) S₁' := by
            rw [isValidMultigraph_iff]
            refine ⟨hvS₁.generalPosition, fun s hs ↦ ?_⟩
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · refine ⟨Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hq'_notC (h ▸ hpC)), fun z hz ↦ ?_⟩
              simp only [Sym2.mem_iff] at hz
              rcases hz with rfl | rfl
              · simp
              · exact Finset.mem_insert_of_mem hpC
            · exact ⟨hvR.not_isDiag hs', fun z hz ↦ hvR.mem_endpoints hs' hz⟩
          have hcfS₁' : CrossingFree S₁' := by
            rw [crossingFree_iff]; intro a ha b hb
            rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
              rcases Multiset.mem_cons.mp hb with rfl | hb'
            · exact not_segCross_self _
            · exact hno_q'p b hb'
            · exact fun hc ↦ hno_q'p a ha' hc.symm
            · exact crossingFree_iff.mp hcfR a ha' b hb'
          have hcardS₁' : S₁'.card = S₁.card := by
            dsimp only [S₁']; rw [hS₁_cons_q'r, Multiset.card_cons, Multiset.card_cons]
          have hdegS₁' : vertexDegree S₁' q' = vertexDegree S₁ q' := by
            dsimp only [S₁']; rw [hS₁_cons_q'r, vertexDegree_cons, vertexDegree_cons]
            simp [Sym2.mem_iff]
          have hnoS₁' : ∀ w ∈ Q_pts, ∀ e ∈ S₁', ¬ SegCross s(q, w) e := by
            intro w hw e he
            rcases Multiset.mem_cons.mp he with rfl | he'
            · have hq'p_mem : s(q', p) ∈ ({t₁, t₂} : Multiset (Sym2 Point)) := by
                rw [Sym2.eq_swap (a := p) (b := q')] at hout3; rw [hout3]; simp
              rcases Multiset.mem_cons.mp hq'p_mem with h1 | h2
              · exact h1 ▸ (hQ_t₁₂ w hw).1
              · exact (Multiset.mem_singleton.mp h2) ▸ (hQ_t₁₂ w hw).2
            · exact hno w hw e (Multiset.mem_of_mem_erase he')
          -- Show `remQ' S₁' r < remQ' S₁ p ≤ k`!
          have hsgn_eq : (if 0 < orient q q' r then (1 : ℝ) else -1) = sgn := by
            by_cases hp' : 0 < orient q q' p
            · simp only [sgn, hp', ↓reduceIte] at hr_pos ⊢
              split_ifs with h1 <;> first | rfl | linarith
            · simp only [sgn, hp', ↓reduceIte] at hr_pos ⊢
              split_ifs with h1 <;> first | rfl | linarith
          have hrem_lt : remQ' S₁' r < remQ' S₁ p := by
            dsimp only [remQ']
            rw [hsgn_eq]
            let P_r := fun s : Sym2 Point ↦ ∃ y ∈ C, s = s(q', y) ∧
              0 < sgn * orient q q' y ∧ cotScore sgn y < cotScore sgn r
            let P_p := fun s : Sym2 Point ↦ ∃ y ∈ C, s = s(q', y) ∧
              0 < sgn * orient q q' y ∧ cotScore sgn y < cotScore sgn p
            have hnot_q'p : ¬ P_r s(q', p) := by
              rintro ⟨y, hyC, hy_eq, _, hy_lt⟩
              have hyp : y = p := by
                rcases Sym2.eq_iff.mp hy_eq with ⟨_, rfl⟩ | ⟨h1, _⟩
                · rfl
                · exact absurd h1 (fun h ↦ hq'_notC (h ▸ hyC))
              subst hyp; linarith
            have hfilt_eq : S₁'.filter P_r = R.filter P_r := by
              dsimp only [S₁']; rw [Multiset.filter_cons_of_neg R hnot_q'p]
            have hle_R : R.filter P_r ≤ R.filter P_p := by
              rw [Multiset.le_iff_count]; intro s
              rw [Multiset.count_filter, Multiset.count_filter]
              split_ifs with h1 h2
              · exact le_rfl
              · rcases h1 with ⟨y, hyC, rfl, hypos, hylt⟩
                exact absurd ⟨y, hyC, rfl, hypos, hylt.trans hcot_lt⟩ h2
              · exact Nat.zero_le _
              · exact le_rfl
            have hS₁_filt : S₁.filter P_p = s(q', r) ::ₘ R.filter P_p := by
              rw [hS₁_cons_q'r,
                Multiset.filter_cons_of_pos R ⟨r, hrC, rfl, hr_pos, hcot_lt⟩]
            rw [hfilt_eq, hS₁_filt, Multiset.card_cons]
            have := Multiset.card_le_card hle_R
            omega
          rw [hW_eq, ← hdegS₁']
          refine (ihk (k - 1) (by omega) S₁' r (by omega) (by omega) hrC hvS₁' hcfS₁'
            hnoS₁').mono_pred (fun W hW ↦ ?_)
          rcases hW with ⟨p', S₂, hW1, hp'C, hv2, hcard2, hdeg2, hcf2, hno2⟩ |
              ⟨S₂, hW2, hv2, hcard2, hdeg2, hcf2, hno2⟩
          · exact Or.inl ⟨p', S₂, hW1, hp'C, hv2, hcard2.trans hcardS₁', hdeg2,
              hcf2, hno2⟩
          · exact Or.inr ⟨S₂, hW2, hv2, hcard2.trans hcardS₁', hdeg2, hcf2, hno2⟩
      · -- Case 1: `s(a₀, b₀)` is a `CC`-segment (`a₀, b₀ ∈ C`)!
        have ha₀C : a₀ ∈ C := (Finset.mem_insert.mp ha₀_mem).resolve_left (fun h ↦
          hq'_in_star (by rw [h]; simp))
        have hb₀C : b₀ ∈ C := (Finset.mem_insert.mp hb₀_mem).resolve_left (fun h ↦
          hq'_in_star (by rw [h]; simp))
        -- `lineThrough a₀ b₀` crosses ZERO segments of `R`!
        have hno_lc_R : ∀ s ∈ R, ¬ LineCrossSeg (lineThrough a₀ b₀) s := by
          intro s hs
          have hsS₁ : s ∈ S₁ := Multiset.mem_of_mem_erase hs
          induction s using Sym2.ind with | _ c d =>
          exact not_lineCross_of_crossingFree_insert_in hconv hq'_in hq'_notC ha₀C hb₀C ha₀b₀
            (hvS₁.mem_endpoints hsS₁ (by simp)) (hvS₁.mem_endpoints hsS₁ (by simp))
            (crossingFree_iff.mp hcfS₁ _ hsStar_mem _ hsS₁)
        -- Build oriented normal `v, c` of `lineThrough a₀ b₀` with `inner v q < c < inner v p`!
        obtain ⟨v₀, hv₀_ne, c₀, hnorm₀⟩ := (isLine_lineThrough ha₀b₀).exists_normal
        have hqp_sep : (inner ℝ v₀ q - c₀) * (inner ℝ v₀ p - c₀) < 0 :=
          (lineCrossSeg_iff_of_normal hnorm₀ q p).mp
            ((lineCrossSeg_lineThrough_iff ha₀b₀ q p).mpr hcr_star.right_lt)
        set eps : ℝ := if inner ℝ v₀ q < c₀ then 1 else -1
        have heps_ne : eps ≠ 0 := by dsimp only [eps]; split_ifs <;> norm_num
        set v : Point := eps • v₀
        set c : ℝ := eps * c₀
        have hv_ne : v ≠ 0 := smul_ne_zero heps_ne hv₀_ne
        have hnorm : ∀ x : Point, x ∈ lineThrough a₀ b₀ ↔ inner ℝ v x = c := fun x ↦ by
          dsimp only [v, c]; rw [real_inner_smul_left, mul_right_inj' heps_ne]; exact hnorm₀ x
        have hq_lt : inner ℝ v q < c := by
          dsimp only [v, c, eps]; rw [real_inner_smul_left]
          split_ifs with h
          · linarith
          · have hne : inner ℝ v₀ q ≠ c₀ := fun heq ↦ by
              rw [heq, sub_self, zero_mul] at hqp_sep; exact lt_irrefl 0 hqp_sep
            have : c₀ < inner ℝ v₀ q := lt_of_le_of_ne (not_lt.mp h) hne.symm
            linarith
        have hp_gt : c < inner ℝ v p := by
          have hmul : (inner ℝ v q - c) * (inner ℝ v p - c) < 0 :=
            (lineCrossSeg_iff_of_normal hnorm q p).mp
              ((lineCrossSeg_lineThrough_iff ha₀b₀ q p).mpr hcr_star.right_lt)
          nlinarith
        have ha₀_eq : inner ℝ v a₀ = c :=
          (hnorm a₀).mp ((mem_lineThrough_iff_orient_eq_zero ha₀b₀).mpr (orient_self_left _ _))
        have hb₀_eq : inner ℝ v b₀ = c :=
          (hnorm b₀).mp ((mem_lineThrough_iff_orient_eq_zero ha₀b₀).mpr (orient_self_right _ _))
        have hq'_ne_c : inner ℝ v q' ≠ c := fun heq ↦ by
          have hor0 := (mem_lineThrough_iff_orient_eq_zero ha₀b₀).mp ((hnorm q').mpr heq)
          have ha₀P : a₀ ∈ (P : Set Point) := Finset.mem_coe.mpr
            (by rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha₀C))
          have hb₀P : b₀ ∈ (P : Set Point) := Finset.mem_coe.mpr
            (by rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb₀C))
          exact orient_ne_zero_of_inAffineGeneralPosition hgen ha₀P hb₀P hq'P ha₀b₀
            (fun h ↦ hq'_notC (h ▸ ha₀C)) (fun h ↦ hq'_notC (h ▸ hb₀C)) hor0
        -- Split `R = R₁ + R₂` across `lineThrough a₀ b₀` (`R₁` on `≤ c`, `R₂` on `≥ c`)!
        let R₁ := R.filter (fun s ↦ ∀ x ∈ s, inner ℝ v x ≤ c)
        let R₂ := R.filter (fun s ↦ ¬ ∀ x ∈ s, inner ℝ v x ≤ c)
        have hR_sp : R = R₁ + R₂ := (Multiset.filter_add_not _ R).symm
        have hR₂_ge : ∀ s ∈ R₂, ∀ x ∈ s, c ≤ inner ℝ v x := by
          intro s hs x hx
          have hsR := (Multiset.mem_filter.mp hs).1
          have hnotle := (Multiset.mem_filter.mp hs).2
          push Not at hnotle
          obtain ⟨y, hys, hygt⟩ := hnotle
          induction s using Sym2.ind with | _ a b =>
          have hno_lc := hno_lc_R s(a, b) hsR
          have hprod : 0 ≤ (inner ℝ v a - c) * (inner ℝ v b - c) := by
            by_contra hlt; push Not at hlt
            exact hno_lc ((lineCrossSeg_iff_of_normal hnorm a b).mpr hlt)
          simp only [Sym2.mem_iff] at hys hx
          rcases hys with rfl | rfl <;> rcases hx with rfl | rfl <;> nlinarith
        let P₁ := P.filter (fun x ↦ inner ℝ v x ≤ c)
        let P₂ := P.filter (fun x ↦ c ≤ inner ℝ v x)
        have hind : IndepSubsets P₁ P₂ :=
          indepSubsets_of_line hv_ne c (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
            (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
        have hbudget_1 : (vertexDegree S₁ q' + 1) * (m + 1) + k =
            ((vertexDegree S₁ q' + 1) * (m + 1) + k - 1) + 1 := by
          have hpos : 1 ≤ (vertexDegree S₁ q' + 1) * (m + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega
        rw [hbudget_1]
        refine ReachableR.step hStep_eq hcr_star_seg (fun t₁ t₂ hf ↦ ?_)
        have hQ_t₁₂ : ∀ w ∈ Q_pts, ¬ SegCross s(q, w) t₁ ∧ ¬ SegCross s(q, w) t₂ := fun w hw ↦
          not_segCross_flip_q_any hcr_star (hno w hw s(a₀, b₀) hsStar_mem) hf
        have hbranch : ∀ (pa pb : Point) (u' : ℝ),
            (pa = a₀ ∧ pb = b₀ ∧ u' = uStar) ∨ (pa = b₀ ∧ pb = a₀ ∧ u' = 1 - uStar) →
            ({t₁, t₂} : Multiset (Sym2 Point)) = {s(q, pb), s(p, pa)} →
            ReachableR
              (fun W ↦
                (∃ (p' : Point) (S₁' : Multiset (Sym2 Point)),
                  W = s(q, p') ::ₘ S₁' ∧ p' ∈ C ∧
                  IsValidMultigraph (insert q' C) S₁' ∧
                  S₁'.card = S₁.card ∧ vertexDegree S₁' q' = vertexDegree S₁ q' ∧
                  CrossingFree (s(q, p') ::ₘ S₁') ∧
                  ∀ w ∈ Q_pts, ∀ r ∈ S₁', ¬ SegCross s(q, w) r) ∨
                (∃ S₁' : Multiset (Sym2 Point),
                  W = s(q, q') ::ₘ S₁' ∧
                  IsValidMultigraph (insert q' C) S₁' ∧
                  S₁'.card = S₁.card ∧ vertexDegree S₁' q' + 1 = vertexDegree S₁ q' ∧
                  CrossingFree S₁' ∧
                  ∀ w ∈ Q_pts, ∀ r ∈ S₁', ¬ SegCross s(q, w) r))
              (t₁ ::ₘ t₂ ::ₘ R) ((vertexDegree S₁ q' + 1) * (m + 1) + k - 1) := by
          intro pa pb u' hpab hout
          have hpaC : pa ∈ C := by rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have hpbC : pb ∈ C := by rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have hpa_eq : inner ℝ v pa = c := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have hpb_eq : inner ℝ v pb = c := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
          have hcr_ab : ProperCross q p pa pb := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact hcr_star
            · exact hcr_star.swap_right
          have hu'0 : 0 < u' := by rcases hpab with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
          have hu'1 : u' < 1 := by rcases hpab with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
          have hx'_eq : (1 - tStar) • q + tStar • p = (1 - u') • pa + u' • pb := by
            rcases hpab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact hx_eq
            · rw [hx_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have h_ab_S₁ : s(pa, pb) ∈ S₁ := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact hsStar_mem
            · rwa [Sym2.eq_swap]
          have hR_eq_ab : R = S₁.erase s(pa, pb) := by
            rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · rfl
            · rw [Sym2.eq_swap]
          have hpa_ne : p ≠ pa := fun h ↦ by
            subst h; linarith
          have hqpb_ne : q ≠ pb := fun h ↦ by
            subst h; linarith
          have hno_Q_ppa : ∀ w ∈ Q_pts, ¬ SegCross s(q, w) s(p, pa) := fun w hw ↦ by
            have hmem : s(p, pa) ∈ ({t₁, t₂} : Multiset (Sym2 Point)) := by rw [hout]; simp
            rcases Multiset.mem_cons.mp hmem with h1 | h2
            · exact h1 ▸ (hQ_t₁₂ w hw).1
            · exact (Multiset.mem_singleton.mp h2) ▸ (hQ_t₁₂ w hw).2
          -- `s(p, pa)` crosses ZERO `CC`-segments of `R`!
          have hno_cc_ppa : ∀ e ∈ R, q' ∉ e → ¬ SegCross s(p, pa) e := by
            intro e he hnq'
            induction e using Sym2.ind with | _ u v' =>
            have huC : u ∈ C := (Finset.mem_insert.mp (hvR.mem_endpoints he (by simp))).resolve_left
              (fun h ↦ hnq' (by rw [h]; simp))
            have hvC : v' ∈ C :=
              (Finset.mem_insert.mp (hvR.mem_endpoints he (by simp))).resolve_left
              (fun h ↦ hnq' (by rw [h]; simp))
            set xStar : Point := (1 - tStar) • q + tStar • p
            have hxStar_pa_ne : orient p pa xStar ≠ 0 := by
              intro hz
              have h1 : orient p pa xStar = (1 - tStar) * orient p pa q := by
                dsimp only [xStar]; rw [orient_affine_comb, orient_self_left]; ring
              have hq0 : orient p pa q = 0 :=
                (mul_eq_zero.mp (h1.symm.trans hz)).resolve_left (by linarith)
              have hqp' : orient q p pa = 0 := by rw [orient_cycle, orient_cycle]; exact hq0
              have := hcr_ab.left_lt; rw [hqp', zero_mul] at this; exact lt_irrefl 0 this
            have htri_C : ∀ z ∈ C, z ≠ p → z ≠ pa →
                z ∉ convexHull ℝ ({p, pa, xStar} : Set Point) := by
              intro z hzC hzp hzpa
              by_cases hzpb : z = pb
              · subst hzpb
                exact notMem_tri_other_endpoint hu'0 hu'1 hx'_eq hxStar_pa_ne
              · have hsub3 : convexHull ℝ ({p, pa, xStar} : Set Point) ⊆
                    convexHull ℝ ((C : Set Point) \ {z}) := by
                  apply convexHull_min _ (convex_convexHull ℝ _)
                  intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact subset_convexHull ℝ ((C : Set Point) \ {z}) ⟨Finset.mem_coe.mpr hpC,
                    hzp.symm⟩
                  · exact subset_convexHull ℝ ((C : Set Point) \ {z})
                      ⟨Finset.mem_coe.mpr hpaC, hzpa.symm⟩
                  · rw [hx'_eq]
                    exact convex_convexHull ℝ _
                      (subset_convexHull ℝ ((C : Set Point) \ {z}) ⟨Finset.mem_coe.mpr hpaC,
                        hzpa.symm⟩)
                      (subset_convexHull ℝ ((C : Set Point) \ {z}) ⟨Finset.mem_coe.mpr hpbC,
                        Ne.symm hzpb⟩)
                      (by linarith) hu'0.le (by ring)
                intro hz_tri
                exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv z hzC) (hsub3 hz_tri)
            exact not_segCross_triangle_exit hcfS₁ h_ab_S₁ (hR_eq_ab ▸ he) ht0 ht1 hu'0 hu'1
              hx'_eq hcr_ab hmax_S₁ (htri_C u huC) (htri_C v' hvC)
          have hpair : (t₁ ::ₘ t₂ ::ₘ 0 : Multiset (Sym2 Point)) =
              s(q, pb) ::ₘ s(p, pa) ::ₘ 0 := hout
          have hW_split : t₁ ::ₘ t₂ ::ₘ R = (s(q, pb) ::ₘ R₁) + (s(p, pa) ::ₘ R₂) := by
            have h1 : t₁ ::ₘ t₂ ::ₘ R = (t₁ ::ₘ t₂ ::ₘ 0) + R := by
              rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
            rw [h1, hpair, hR_sp, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add,
              Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]
          have hv1_P₁ : IsValidMultigraph P₁ (s(q, pb) ::ₘ R₁) := by
            rw [isValidMultigraph_iff]
            refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqpb_ne, fun z hz ↦ ?_⟩
              simp only [Sym2.mem_iff] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨by rw [hP]; simp, hq_lt.le⟩
              · exact Finset.mem_filter.mpr ⟨by
                  rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpbC),
                  hpb_eq.le⟩
            · exact ⟨hvR.not_isDiag (Multiset.mem_filter.mp hs').1, fun z hz ↦
                Finset.mem_filter.mpr ⟨by
                  rw [hP]; exact Finset.mem_insert_of_mem
                    (hvR.mem_endpoints (Multiset.mem_filter.mp hs').1 hz),
                  (Multiset.mem_filter.mp hs').2 z hz⟩⟩
          have hv2_P₂ : IsValidMultigraph P₂ (s(p, pa) ::ₘ R₂) := by
            rw [isValidMultigraph_iff]
            refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · refine ⟨Sym2.mk_isDiag_iff.not.mpr hpa_ne, fun z hz ↦ ?_⟩
              simp only [Sym2.mem_iff] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨by
                  rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpC),
                  hp_gt.le⟩
              · exact Finset.mem_filter.mpr ⟨by
                  rw [hP]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpaC),
                  hpa_eq.ge⟩
            · exact ⟨hvR.not_isDiag (Multiset.mem_filter.mp hs').1, fun z hz ↦
                Finset.mem_filter.mpr ⟨by
                  rw [hP]; exact Finset.mem_insert_of_mem
                    (hvR.mem_endpoints (Multiset.mem_filter.mp hs').1 hz),
                  hR₂_ge s hs' z hz⟩⟩
          have hdeg_star : vertexDegree S₁ q' = vertexDegree R₁ q' + vertexDegree R₂ q' := by
            rw [hS₁_eq, vertexDegree_cons, hR_sp, vertexDegree_add]
            simp [hq'_in_star]
          -- Now split on whether `lineThrough a₀ b₀` separates `q` and `q'`!
          rcases lt_or_gt_of_ne hq'_ne_c with hq'_lt | hq'_gt
          · -- Subcase 1B: `q` and `q'` on SAME side (`inner v q' < c`)!
            -- `R₂` has ZERO `q'`-segments, so `s(p, pa) ::ₘ R₂` is ALREADY crossing-free!
            have hR₂_noq' : ∀ e ∈ R₂, q' ∉ e := fun e he hq'e ↦ by
              have := hR₂_ge e he q' hq'e; linarith
            have hdegR₂0 : vertexDegree R₂ q' = 0 := by
              rw [vertexDegree_eq_card_filter, Multiset.card_eq_zero, Multiset.filter_eq_nil]
              exact hR₂_noq'
            have hdegR₁ : vertexDegree R₁ q' = vertexDegree S₁ q' := by omega
            have hcf2 : CrossingFree (s(p, pa) ::ₘ R₂) := by
              rw [crossingFree_iff]; intro x hx y hy
              rcases Multiset.mem_cons.mp hx with rfl | hx' <;>
                rcases Multiset.mem_cons.mp hy with rfl | hy'
              · exact not_segCross_self _
              · exact hno_cc_ppa y (Multiset.mem_filter.mp hy').1 (hR₂_noq' y hy')
              · exact fun hc ↦ hno_cc_ppa x (Multiset.mem_filter.mp hx').1 (hR₂_noq' x hx') hc.symm
              · exact crossingFree_iff.mp hcfR x (Multiset.mem_filter.mp hx').1 y
                  (Multiset.mem_filter.mp hy').1
            have hvR₁ : IsValidMultigraph (insert q' C) R₁ := by
              rw [isValidMultigraph_iff]
              exact ⟨hvR.generalPosition, fun s hs ↦
                ⟨hvR.not_isDiag (Multiset.mem_filter.mp hs).1,
                  fun z hz ↦ hvR.mem_endpoints (Multiset.mem_filter.mp hs).1 hz⟩⟩
            have hcfR₁ : CrossingFree R₁ := by
              rw [crossingFree_iff]; intro x hx y hy
              exact crossingFree_iff.mp hcfR x (Multiset.mem_filter.mp hx).1 y
                (Multiset.mem_filter.mp hy).1
            have hR₁_card : R₁.card ≤ m :=
              (Multiset.card_le_card (Multiset.filter_le _ R)).trans hR_card
            have hIH := ((ihm (vertexDegree R₁ q') R₁ pb hR₁_card (hremQ'_le R₁ pb) hpbC hvR₁ hcfR₁
              (fun w hw e he ↦ hno w hw e (Multiset.mem_of_mem_erase
                (Multiset.mem_filter.mp he).1))).and_valid hv1_P₁).add_right
              (U := s(p, pa) ::ₘ R₂)
            rw [hW_split]
            refine (hIH.mono_pred (fun W hW ↦ ?_)).mono_budget ?_
            · rcases hW with ⟨W₁, rfl, ⟨hres, hvW₁⟩⟩
              have hv2_ins : IsValidMultigraph (insert q' C) (s(p, pa) ::ₘ R₂) := by
                rw [isValidMultigraph_iff]
                refine ⟨hvR.generalPosition, fun s hs ↦ ?_⟩
                rcases Multiset.mem_cons.mp hs with rfl | hs'
                · refine ⟨Sym2.mk_isDiag_iff.not.mpr hpa_ne, fun z hz ↦ ?_⟩
                  simp only [Sym2.mem_iff] at hz
                  rcases hz with rfl | rfl <;> exact Finset.mem_insert_of_mem ‹_›
                · exact ⟨hvR.not_isDiag (Multiset.mem_filter.mp hs').1,
                    fun z hz ↦ hvR.mem_endpoints (Multiset.mem_filter.mp hs').1 hz⟩
              have hno_2 : ∀ w ∈ Q_pts, ∀ e ∈ s(p, pa) ::ₘ R₂, ¬ SegCross s(q, w) e := by
                intro w hw e he
                rcases Multiset.mem_cons.mp he with rfl | he'
                · exact hno_Q_ppa w hw
                · exact hno w hw e (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp he').1)
              have hdeg2_0 : vertexDegree (s(p, pa) ::ₘ R₂) q' = 0 := by
                rw [vertexDegree_cons, hdegR₂0]
                have hq'p : q' ≠ p := fun h ↦ hq'_notC (h ▸ hpC)
                have hq'pa : q' ≠ pa := fun h ↦ hq'_notC (h ▸ hpaC)
                simp [Sym2.mem_iff, hq'p, hq'pa]
              rcases hres with ⟨p', R₁', rfl, hp'C, hvR₁', hcard1', hdeg1', hcf1', hno1'⟩ |
                  ⟨R₁', rfl, hvR₁', hcard1', hdeg1', hcf1', hno1'⟩
              · left
                refine ⟨p', R₁' + (s(p, pa) ::ₘ R₂), by rw [Multiset.cons_add], hp'C, ?_, ?_, ?_,
                  ?_, ?_⟩
                · rw [isValidMultigraph_iff]
                  refine ⟨hvR.generalPosition, fun s hs ↦ ?_⟩
                  rcases Multiset.mem_add.mp hs with h1 | h2
                  · exact ⟨hvR₁'.not_isDiag h1, fun z hz ↦ hvR₁'.mem_endpoints h1 hz⟩
                  · exact ⟨hv2_ins.not_isDiag h2, fun z hz ↦ hv2_ins.mem_endpoints h2 hz⟩
                · rw [Multiset.card_add, hcard1', Multiset.card_cons, hS₁_eq, Multiset.card_cons,
                    hR_sp, Multiset.card_add]; omega
                · rw [vertexDegree_add, hdeg1', hdeg2_0, add_zero, hdegR₁]
                · rw [← Multiset.cons_add]
                  exact crossingFree_add_of_indep hind hvW₁ hv2_P₂ hcf1' hcf2
                · intro w hw e he
                  rcases Multiset.mem_add.mp he with h1 | h2
                  · exact hno1' w hw e h1
                  · exact hno_2 w hw e h2
              · right
                refine ⟨R₁' + (s(p, pa) ::ₘ R₂), by rw [Multiset.cons_add], ?_, ?_, ?_, ?_, ?_⟩
                · rw [isValidMultigraph_iff]
                  refine ⟨hvR.generalPosition, fun s hs ↦ ?_⟩
                  rcases Multiset.mem_add.mp hs with h1 | h2
                  · exact ⟨hvR₁'.not_isDiag h1, fun z hz ↦ hvR₁'.mem_endpoints h1 hz⟩
                  · exact ⟨hv2_ins.not_isDiag h2, fun z hz ↦ hv2_ins.mem_endpoints h2 hz⟩
                · rw [Multiset.card_add, hcard1', Multiset.card_cons, hS₁_eq, Multiset.card_cons,
                    hR_sp, Multiset.card_add]; omega
                · rw [vertexDegree_add, hdeg2_0, add_zero]; omega
                · have hvR₁'_P₁ : IsValidMultigraph P₁ R₁' := by
                    rw [isValidMultigraph_iff]
                    exact ⟨hvW₁.generalPosition, fun s hs ↦
                      ⟨hvW₁.not_isDiag (Multiset.mem_cons_of_mem hs),
                        fun z hz ↦ hvW₁.mem_endpoints (Multiset.mem_cons_of_mem hs) hz⟩⟩
                  exact crossingFree_add_of_indep hind hvR₁'_P₁ hv2_P₂ hcf1' hcf2
                · intro w hw e he
                  rcases Multiset.mem_add.mp he with h1 | h2
                  · exact hno1' w hw e h1
                  · exact hno_2 w hw e h2
            · rw [hdegR₁]; nlinarith
          · -- Subcase 1A: `lineThrough a₀ b₀` separates `q` (`< c`) and `q'` (`> c`)!
            -- `R₁` is pure `CC` (`farthestFirst_reachableR`); `s(p, pa) ::ₘ R₂` via
            -- `thm_1InsideOutsideR`!
            have hR₁_noq' : ∀ e ∈ R₁, q' ∉ e := fun e he hq'e ↦ by
              have := (Multiset.mem_filter.mp he).2 q' hq'e; linarith
            have hdegR₁0 : vertexDegree R₁ q' = 0 := by
              rw [vertexDegree_eq_card_filter, Multiset.card_eq_zero, Multiset.filter_eq_nil]
              exact hR₁_noq'
            have hdegR₂ : vertexDegree R₂ q' = vertexDegree S₁ q' := by omega
            have hvR₁_C : IsValidMultigraph C R₁ := by
              rw [isValidMultigraph_iff]
              refine ⟨hvR.generalPosition.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _)),
                fun s hs ↦ ⟨hvR.not_isDiag (Multiset.mem_filter.mp hs).1, fun z hz ↦ ?_⟩⟩
              exact (Finset.mem_insert.mp
                (hvR.mem_endpoints (Multiset.mem_filter.mp hs).1 hz)).resolve_left
                (fun h ↦ hR₁_noq' s hs (h ▸ hz))
            have hcfR₁ : CrossingFree R₁ := by
              rw [crossingFree_iff]; intro x hx y hy
              exact crossingFree_iff.mp hcfR x (Multiset.mem_filter.mp hx).1 y
                (Multiset.mem_filter.mp hy).1
            have hgen_qC :
                EuclideanSpace.InAffineGeneralPosition ((insert q C : Finset Point) : Set Point) :=
              hgen.subset (Finset.coe_subset.mpr (by
                rw [hP]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxC
                · simp
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxC)))
            have hPhA := ((farthestFirst_reachableR hconv hgen_qC Q_pts hQsub R₁.card R₁ pb le_rfl
              hpbC hqpb_ne hvR₁_C hcfR₁ (fun w hw e he ↦ hno w hw e (Multiset.mem_of_mem_erase
                (Multiset.mem_filter.mp he).1))).and_valid hv1_P₁).add_right (U := s(p, pa) ::ₘ R₂)
            -- Now Phase B on `s(p, pa) ::ₘ R₂` using `thm_1InsideOutsideR`!
            let C₂ := C.filter (fun x ↦ c ≤ inner ℝ v x)
            have hC₂_sub : C₂ ⊆ C := Finset.filter_subset _ _
            have hP₂_eq : P₂ = C₂ ∪ {q'} := by
              ext x; simp only [P₂, C₂, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
              rw [hP]
              constructor
              · rintro ⟨hx, hge⟩
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · linarith
                · rcases Finset.mem_insert.mp hx' with rfl | hxC
                  · exact Or.inr rfl
                  · exact Or.inl ⟨hxC, hge⟩
              · rintro (⟨hxC, hge⟩ | rfl)
                · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxC), hge⟩
                · exact ⟨by simp, hq'_gt.le⟩
            have hP₂_sub : P₂ ⊆ insert q' C := by
              rw [hP₂_eq]; intro x hx
              rcases Finset.mem_union.mp hx with hx2 | hx'
              · exact Finset.mem_insert_of_mem (hC₂_sub hx2)
              · rw [Finset.mem_singleton.mp hx']; simp
            have hcfCC2 : CrossingFree ((s(p, pa) ::ₘ R₂).filter (fun s ↦ q' ∉ s)) := by
              rw [crossingFree_iff]; intro x hx y hy
              have hx1 := (Multiset.mem_filter.mp hx).1
              have hxnq' := (Multiset.mem_filter.mp hx).2
              have hy1 := (Multiset.mem_filter.mp hy).1
              have hynq' := (Multiset.mem_filter.mp hy).2
              rcases Multiset.mem_cons.mp hx1 with rfl | hx' <;>
                rcases Multiset.mem_cons.mp hy1 with rfl | hy'
              · exact not_segCross_self _
              · exact hno_cc_ppa y (Multiset.mem_filter.mp hy').1 hynq'
              · exact fun hc ↦ hno_cc_ppa x (Multiset.mem_filter.mp hx').1 hxnq' hc.symm
              · exact crossingFree_iff.mp hcfR x (Multiset.mem_filter.mp hx').1 y
                  (Multiset.mem_filter.mp hy').1
            have hno2_init : ∀ w ∈ Q_pts, ∀ e ∈ s(p, pa) ::ₘ R₂, ¬ SegCross s(q, w) e := by
              intro w hw e he
              rcases Multiset.mem_cons.mp he with rfl | he'
              · exact hno_Q_ppa w hw
              · exact hno w hw e (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp he').1)
            have hPhB_raw := thm_1InsideOutsideR (hconv.subset hC₂_sub) hP₂_eq hv2_P₂ hcfCC2
            have hPhB_pres := hPhB_raw.preserve_not_segCross_outside hconv hq_out hq'_in hQsub
              hP₂_sub hv2_P₂ hno2_init
            -- Also preserve card and `vertexDegree q'` across `hPhB_pres`!
            have hpres_cd : ∀ {Pred : Multiset (Sym2 Point) → Prop} {M : Multiset (Sym2 Point)}
                {k_s : ℕ}, ReachableR Pred M k_s →
                ReachableR (fun W ↦ Pred W ∧ W.card = M.card ∧
                  vertexDegree W q' = vertexDegree M q') M k_s := by
              intro Pred M k_s hrun
              induction hrun with
              | done hD => exact ReachableR.done ⟨hD, rfl, rfl⟩
              | @step S R_s s₁ s₂ k_a hS hcr _ ihs =>
                refine ReachableR.step hS hcr (fun t₁ t₂ hf_s ↦ ?_)
                refine (ihs t₁ t₂ hf_s).mono_pred (fun W ⟨h1, h4, h5⟩ ↦ ⟨h1, ?_, ?_⟩)
                · rw [h4, hS, Multiset.card_cons, Multiset.card_cons,
                    Multiset.card_cons, Multiset.card_cons]
                · rw [h5, hS]; exact hf_s.vertexDegree_eq R_s q'
            have hPhB_full : ReachableR
                (fun W ↦ CrossingFree W ∧ IsValidMultigraph P₂ W ∧
                  (∀ w ∈ Q_pts, ∀ r ∈ W, ¬ SegCross s(q, w) r) ∧
                  W.card = (s(p, pa) ::ₘ R₂).card ∧
                  vertexDegree W q' = vertexDegree (s(p, pa) ::ₘ R₂) q')
                (s(p, pa) ::ₘ R₂)
                (tSegCount {q'} (s(p, pa) ::ₘ R₂) * (s(p, pa) ::ₘ R₂).card) :=
              (hpres_cd hPhB_pres).mono_pred (fun W ⟨⟨h1, h2, h3⟩, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩)
            have htSeg2 : tSegCount {q'} (s(p, pa) ::ₘ R₂) = vertexDegree S₁ q' := by
              rw [tSegCount_singleton, vertexDegree_cons, hdegR₂]
              have hq'p : q' ≠ p := fun h ↦ hq'_notC (h ▸ hpC)
              have hq'pa : q' ≠ pa := fun h ↦ hq'_notC (h ▸ hpaC)
              simp [Sym2.mem_iff, hq'p, hq'pa]
            rw [hW_split]
            refine (hPhA.trans (k₂ := tSegCount {q'} (s(p, pa) ::ₘ R₂) * (s(p, pa) ::ₘ R₂).card)
              (fun W₁ hW₁ ↦ ?_)).mono_budget ?_
            · rcases hW₁ with ⟨W_a, rfl, ⟨⟨p', R₁', rfl, hp'C, _, hvR₁'_C, hcardR₁', hcf1', hqcf1',
                hQ1'⟩, hvW₁_P₁⟩⟩
              rw [add_comm]
              refine (hPhB_full.add_right (U := s(q, p') ::ₘ R₁')).mono_pred (fun W hW ↦ ?_)
              rcases hW with ⟨W₂, rfl, ⟨hcf2', hvW₂_P₂, hQ2', hcard2', hdeg2'⟩⟩
              left
              refine ⟨p', R₁' + W₂, by rw [add_comm, Multiset.cons_add], hp'C, ?_, ?_, ?_, ?_, ?_⟩
              · rw [isValidMultigraph_iff]
                refine ⟨hvS₁.generalPosition, fun s hs ↦ ?_⟩
                rcases Multiset.mem_add.mp hs with h1 | h2
                · exact ⟨hvR₁'_C.not_isDiag h1,
                    fun z hz ↦ Finset.mem_insert_of_mem (hvR₁'_C.mem_endpoints h1 hz)⟩
                · exact ⟨hvW₂_P₂.not_isDiag h2,
                    fun z hz ↦ hP₂_sub (hvW₂_P₂.mem_endpoints h2 hz)⟩
              · rw [Multiset.card_add, hcardR₁', hcard2', Multiset.card_cons, hS₁_eq,
                  Multiset.card_cons, hR_sp, Multiset.card_add]; omega
              · have hdegR₁'0 : vertexDegree R₁' q' = 0 := by
                  rw [vertexDegree_eq_card_filter, Multiset.card_eq_zero, Multiset.filter_eq_nil]
                  intro s hs hq's
                  exact hq'_notC (hvR₁'_C.mem_endpoints hs hq's)
                rw [vertexDegree_add, hdegR₁'0, zero_add, hdeg2', vertexDegree_cons, hdegR₂]
                have hq'p : q' ≠ p := fun h ↦ hq'_notC (h ▸ hpC)
                have hq'pa : q' ≠ pa := fun h ↦ hq'_notC (h ▸ hpaC)
                simp [Sym2.mem_iff, hq'p, hq'pa]
              · have hcf_all1 : CrossingFree (s(q, p') ::ₘ R₁') := by
                  rw [crossingFree_iff]; intro a ha b hb
                  rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
                    rcases Multiset.mem_cons.mp hb with rfl | hb'
                  · exact not_segCross_self _
                  · exact hqcf1' b hb'
                  · exact fun hc ↦ hqcf1' a ha' hc.symm
                  · exact crossingFree_iff.mp hcf1' a ha' b hb'
                rw [← Multiset.cons_add]
                exact crossingFree_add_of_indep hind hvW₁_P₁ hvW₂_P₂ hcf_all1 hcf2'
              · intro w hw e he
                rcases Multiset.mem_add.mp he with h1 | h2
                · exact hQ1' w hw e h1
                · exact hQ2' w hw e h2
            · rw [htSeg2, Multiset.card_cons]
              have hsum_r : R₁.card + R₂.card ≤ m := by
                rw [← Multiset.card_add, ← hR_sp]; exact hR_card
              nlinarith
        rcases isFlipOutcome_pair_eq hf with h1 | h2
        · exact hbranch b₀ a₀ (1 - uStar) (Or.inr ⟨rfl, rfl, rfl⟩) h1
        · exact hbranch a₀ b₀ uStar (Or.inl ⟨rfl, rfl, rfl⟩) h2

/-- **Lemma 3.6 (`lem:1Inside1OutsideR`)**: Given a valid multigraph `(P, S)` with
`P = C ∪ {q, q'}`, `C` in convex position, `q ∉ convexHull ℝ C`, `q' ∈ convexHull ℝ C`, a unique
segment `s ∈ S` incident to `q`, and all crossings in `S` involving `s`, there exists a
removal-choice flip sequence of length at most `t * n` (`t = tSegCount {q, q'} S`, `n = S.card`)
ending with all remaining crossings (if any) on `s(q, q')`. -/
theorem lem_1Inside1OutsideR {C : Finset Point} (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_out : q ∉ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point))
    {P : Finset Point} (hP : P = C ∪ {q, q'})
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S)
    {s : Sym2 Point} (hs : s ∈ S) (hqs : q ∈ s)
    (hdeg_q : vertexDegree S q = 1) (hcf_rest : CrossingFree (S.erase s)) :
    ReachableR (fun W ↦ CrossingFree (W.filter (· ≠ s(q, q'))))
      S (tSegCount ({q, q'} : Finset Point) S * S.card) := by
  classical
  have hqq' : q ≠ q' := fun h ↦ by subst h; exact hq_out hq'_in
  have hP_ins : P = insert q (insert q' C) := by
    rw [hP]; ext x; simp [Finset.mem_insert]
  by_cases hs_TT : s = s(q, q')
  · -- Already all crossings are on `s(q, q')` in `0` flips!
    refine (ReachableR.done ?_).mono_budget (Nat.zero_le _)
    have hfilt_le : S.filter (· ≠ s(q, q')) ≤ S.erase s := by
      rw [hs_TT, Multiset.le_iff_count]; intro r
      rw [Multiset.count_filter]
      by_cases hreq : r = s(q, q')
      · subst hreq; simp
      · simp only [hreq, ne_eq, not_false_eq_true, ↓reduceIte, Multiset.count_erase_of_ne]
        exact le_rfl
    rw [crossingFree_iff]; intro a ha b hb
    exact crossingFree_iff.mp hcf_rest a (Multiset.mem_of_le hfilt_le ha) b
      (Multiset.mem_of_le hfilt_le hb)
  -- `s = s(q, p)` with `p ∈ C`!
  set S₁ := S.erase s
  have hS_eq : S = s ::ₘ S₁ := (Multiset.cons_erase hs).symm
  have hS₁_noq : ∀ r ∈ S₁, q ∉ r := fun r hr hqr ↦ by
    have hpos : 0 < vertexDegree S₁ q := by
      rw [vertexDegree_eq_card_filter]
      exact Multiset.card_pos_iff_exists_mem.mpr ⟨r, Multiset.mem_filter.mpr ⟨hr, hqr⟩⟩
    rw [hS_eq, vertexDegree_cons] at hdeg_q
    simp only [hqs, ↓reduceIte] at hdeg_q; omega
  obtain ⟨p, hpC, hs_eq⟩ : ∃ p ∈ C, s = s(q, p) := by
    induction s using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hv.not_isDiag hs)
    simp only [Sym2.mem_iff] at hqs
    rcases hqs with rfl | rfl
    · have hbP : b ∈ insert q (insert q' C) := hP_ins ▸ hv.mem_endpoints hs (by simp)
      rcases Finset.mem_insert.mp hbP with rfl | hbP'
      · exact absurd rfl hab
      · rcases Finset.mem_insert.mp hbP' with rfl | hbC
        · exact absurd rfl hs_TT
        · exact ⟨b, hbC, rfl⟩
    · have haP : a ∈ insert q (insert q' C) := hP_ins ▸ hv.mem_endpoints hs (by simp)
      rcases Finset.mem_insert.mp haP with rfl | haP'
      · exact absurd rfl hab
      · rcases Finset.mem_insert.mp haP' with rfl | haC
        · exact absurd Sym2.eq_swap hs_TT
        · exact ⟨a, haC, Sym2.eq_swap⟩
  subst hs_eq
  by_cases hq'C : q' ∈ C
  · -- Degenerate case `q' ∈ C`: `S₁` is valid on `C`, use `lem_farthestFirst`!
    have hP_qC : P = insert q C := by
      rw [hP_ins, Finset.insert_eq_of_mem hq'C]
    have hvS₁_C : IsValidMultigraph C S₁ := by
      rw [isValidMultigraph_iff]
      refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (by
        rw [hP_qC]; exact Finset.subset_insert _ _)),
        fun r hr ↦ ⟨hv.not_isDiag (Multiset.mem_of_mem_erase hr), fun z hz ↦ ?_⟩⟩
      exact (Finset.mem_insert.mp
        (hP_qC ▸ hv.mem_endpoints (Multiset.mem_of_mem_erase hr) hz)).resolve_left
        (fun h ↦ hS₁_noq r hr (by rwa [← h]))
    have hqp : q ≠ p := fun h ↦ by
      subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpC))
    have hff := lem_farthestFirst hconv (hP_qC ▸ hv.generalPosition) hpC hqp hvS₁_C hcf_rest
    rw [hS_eq]
    refine (hff.mono_pred (fun W hcfW ↦ ?_)).mono_budget ?_
    · rw [crossingFree_iff]; intro a ha b hb
      exact crossingFree_iff.mp hcfW a (Multiset.mem_filter.mp ha).1 b (Multiset.mem_filter.mp hb).1
    · have ht_pos : 1 ≤ tSegCount ({q, q'} : Finset Point) (s(q, p) ::ₘ S₁) := by
        rw [tSegCount_eq_card_filter]
        exact Multiset.card_pos_iff_exists_mem.mpr
          ⟨s(q, p), Multiset.mem_filter.mpr ⟨Multiset.mem_cons_self _ _, q, by simp, by simp⟩⟩
      rw [Multiset.card_cons]; nlinarith
  · -- Main case `q' ∉ C`!
    have hvS₁ : IsValidMultigraph (insert q' C) S₁ := by
      rw [isValidMultigraph_iff]
      refine ⟨hv.generalPosition.subset (Finset.coe_subset.mpr (by
        rw [hP_ins]; exact Finset.subset_insert _ _)),
        fun r hr ↦ ⟨hv.not_isDiag (Multiset.mem_of_mem_erase hr), fun z hz ↦ ?_⟩⟩
      exact (Finset.mem_insert.mp
        (hP_ins ▸ hv.mem_endpoints (Multiset.mem_of_mem_erase hr) hz)).resolve_left
        (fun h ↦ hS₁_noq r hr (by rwa [← h]))
    have hprot := lem_1Inside1OutsideR_protected hconv hq_out hq'_in hq'C hP_ins hv.generalPosition
      ∅ (Finset.empty_subset C) S₁.card S₁ p le_rfl hpC hvS₁ hcf_rest
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
    have ht_eq : tSegCount ({q, q'} : Finset Point) S = vertexDegree S₁ q' + 1 := by
      rw [hS_eq, tSegCount_eq_card_filter,
        Multiset.filter_cons_of_pos S₁ (show ∃ x ∈ ({q, q'} : Finset Point), x ∈ s(q, p) from
          ⟨q, by simp, by simp⟩),
        Multiset.card_cons, vertexDegree_eq_card_filter]
      congr 1
      apply congrArg Multiset.card
      apply Multiset.filter_congr
      intro r hr
      constructor
      · rintro ⟨x, hx, hxr⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact absurd hxr (hS₁_noq r hr)
        · exact hxr
      · intro hq'r; exact ⟨q', by simp, hq'r⟩
    rw [hS_eq]
    refine (hprot.mono_pred (fun W hW ↦ ?_)).mono_budget ?_
    · rcases hW with ⟨p', S₁', rfl, _, _, _, _, hcfW, _⟩ | ⟨S₁', rfl, _, _, _, hcfW, _⟩
      · rw [crossingFree_iff]; intro a ha b hb
        exact crossingFree_iff.mp hcfW a (Multiset.mem_filter.mp ha).1 b
          (Multiset.mem_filter.mp hb).1
      · rw [Multiset.filter_cons_of_neg S₁' (by simp)]
        rw [crossingFree_iff]; intro a ha b hb
        exact crossingFree_iff.mp hcfW a (Multiset.mem_filter.mp ha).1 b
          (Multiset.mem_filter.mp hb).1
    · rw [← hS_eq, ht_eq, hS_eq, Multiset.card_cons]; ring_nf; omega

end Papers.arxiv_2307_00853
