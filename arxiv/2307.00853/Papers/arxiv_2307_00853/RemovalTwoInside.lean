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

public import Papers.arxiv_2307_00853.RemovalTwoInsidePhase12
public import Papers.arxiv_2307_00853.RemovalTwoInsidePhase3
public import Papers.arxiv_2307_00853.RemovalTwoInsidePhase4Loop

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3: Two Points Inside a Convex (Theorem 3.5 / `thm:2InsideR`)

This file completes the 5-phase removal-choice untangling algorithm for two points inside the
convex hull of a convex-position point set `C`:

1. `ReachableR.preserve_not_segCross_halfplane`: Golden-Lemma preservation for flips confined to
   `insert q' C_ge` against segments with endpoints in `insert q C`.
2. `phase5_TT_loop`: Phase 5 untangles all `TT`-segments `s(q, q')` in at most `TT.card * n`
   removal-choice flips by picking the central `CC`-segment closest to `q` along `s(q, q')`,
   flipping it with `s(q, q')`, and running Lemma 3.2 (`farthestFirst_reachableR`) on the
   `q'`-halfplane.
3. **Theorem 3.5 (`thm_2InsideR`)**: combines Phases 1–5 (plus all degenerate cases `q = q'`,
   `q ∈ C`, `q' ∈ C`, and `t = 0`) to untangle `(P, S)` with `P = C ∪ {q, q'}` and
   `q, q' ∈ convexHull ℝ C` in at most `3 * d S.card + 10 * tSegCount {q, q'} S * S.card`
   removal-choice flips.

## Main results

* `Papers.arxiv_2307_00853.phase5_TT_loop`
* `Papers.arxiv_2307_00853.thm_2InsideR` (Theorem 3.5 / `thm:2InsideR`)
-/

public section

namespace Papers.arxiv_2307_00853

open scoped RealInnerProductSpace

private theorem crossingFree_cons_of {s : Sym2 Point} {S : Multiset (Sym2 Point)}
    (hcf : CrossingFree S) (hno : ∀ r ∈ S, ¬ SegCross s r) : CrossingFree (s ::ₘ S) := by
  rw [crossingFree_iff]
  intro a ha b hb
  rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
    rcases Multiset.mem_cons.mp hb with rfl | hb'
  · exact not_segCross_self _
  · exact hno b hb'
  · exact fun h ↦ hno a ha' h.symm
  · exact crossingFree_iff.mp hcf a ha' b hb'

private theorem notMem_interior_convexHull_of_subset_convC {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {A : Set Point}
    (hA : A ⊆ convexHull ℝ (C : Set Point)) {p : Point} (hp : p ∈ C) :
    p ∉ interior (convexHull ℝ A) := by
  intro hint
  have hsub : convexHull ℝ A ⊆ convexHull ℝ (C : Set Point) :=
    convexHull_min hA (convex_convexHull ℝ _)
  exact notMem_interior_convexHull_of_isInConvexPosition hconv Set.Subset.rfl hp
    (interior_mono hsub hint)

/-! ### Phase 5 (`TT × central CC`): Halfplane Preservation & Loop -/

/-- Golden-Lemma preservation on a halfplane: any flip sequence on `insert q' C_ge` (where
`C_ge ⊆ C`, `∀ c ∈ C_ge, 0 ≤ sgn * orient a b c`, `0 < sgn * orient a b q'`, and
`sgn * orient a b q < 0`) preserves non-crossing with every segment `r ∈ R_prot` whose endpoints
lie in `insert q C`. -/
theorem ReachableR.preserve_not_segCross_halfplane {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' a b : Point} (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hab : a ≠ b)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hq_neg : sgn * orient a b q < 0) (hq'_pos : 0 < sgn * orient a b q')
    {C_ge : Finset Point} (hC_ge_sub : C_ge ⊆ C)
    (hC_ge_nonneg : ∀ c ∈ C_ge, 0 ≤ sgn * orient a b c)
    (R_prot : Multiset (Sym2 Point)) (hR_ep : ∀ r ∈ R_prot, ∀ z ∈ r, z ∈ insert q C)
    {Pred : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)} {k : ℕ}
    (hv : IsValidMultigraph (insert q' C_ge) S)
    (hno : ∀ r ∈ R_prot, ∀ s ∈ S, ¬ SegCross r s)
    (h : ReachableR Pred S k) :
    ReachableR (fun W ↦ Pred W ∧ IsValidMultigraph (insert q' C_ge) W ∧
      ∀ r ∈ R_prot, ∀ s ∈ W, ¬ SegCross r s) S k := by
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  let v : Point := sgn • edgeNormal a b
  have hv_ne : v ≠ 0 := smul_ne_zero hsgn_ne (edgeNormal_ne_zero hab)
  have hval : ∀ x : Point, inner ℝ v x - inner ℝ v a = sgn * orient a b x := fun x ↦ by
    dsimp only [v]
    rw [real_inner_smul_left, real_inner_smul_left, ← mul_sub, inner_edgeNormal]
  induction h with
  | done hP => exact ReachableR.done ⟨hP, hv, hno⟩
  | @step S R s₁ s₂ k hS hcr _ ih =>
    refine ReachableR.step hS hcr (fun t₁ t₂ hf ↦ ?_)
    have hv' : IsValidMultigraph (insert q' C_ge) (t₁ ::ₘ t₂ ::ₘ R) := by
      rw [isValidMultigraph_iff]
      refine ⟨hv.generalPosition, fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs'
      · obtain ⟨hnd, hmem⟩ := hf.out_nondeg_and_mem (Or.inl rfl)
        exact ⟨hnd, fun p hp ↦ by
          rcases hmem p hp with h1 | h2
          · exact hv.mem_endpoints (hS ▸ Multiset.mem_cons_self _ _) h1
          · exact hv.mem_endpoints
              (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) h2⟩
      · rcases Multiset.mem_cons.mp hs' with rfl | hs''
        · obtain ⟨hnd, hmem⟩ := hf.out_nondeg_and_mem (Or.inr rfl)
          exact ⟨hnd, fun p hp ↦ by
            rcases hmem p hp with h1 | h2
            · exact hv.mem_endpoints (hS ▸ Multiset.mem_cons_self _ _) h1
            · exact hv.mem_endpoints
                (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) h2⟩
        · exact ⟨hv.not_isDiag (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs'')),
            fun p hp ↦ hv.mem_endpoints
              (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs'')) hp⟩
    have hno' : ∀ r ∈ R_prot, ∀ s ∈ t₁ ::ₘ t₂ ::ₘ R, ¬ SegCross r s := by
      intro r hr s hs
      have hno1 : ¬ SegCross r s₁ := hno r hr s₁ (hS ▸ Multiset.mem_cons_self _ _)
      have hno2 : ¬ SegCross r s₂ :=
        hno r hr s₂ (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hnot_int : ∀ a₁ b₁ c₁ d₁ : Point, s₁ = s(a₁, b₁) → s₂ = s(c₁, d₁) →
          ∀ x ∈ r, x ∉ interior (convexHull ℝ ({a₁, b₁, c₁, d₁} : Set Point)) := by
        intro a₁ b₁ c₁ d₁ hs₁ hs₂ x hx
        have hsub_ins : ({a₁, b₁, c₁, d₁} : Set Point) ⊆
            ((insert q' C_ge : Finset Point) : Set Point) := by
          intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact Finset.mem_coe.mpr
              (hv.mem_endpoints (hS ▸ Multiset.mem_cons_self _ _) (by rw [hs₁]; simp))
          · exact Finset.mem_coe.mpr
              (hv.mem_endpoints (hS ▸ Multiset.mem_cons_self _ _) (by rw [hs₁]; simp))
          · exact Finset.mem_coe.mpr (hv.mem_endpoints
              (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by rw [hs₂]; simp))
          · exact Finset.mem_coe.mpr (hv.mem_endpoints
              (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by rw [hs₂]; simp))
        rcases Finset.mem_insert.mp (hR_ep r hr x hx) with rfl | hxC
        · refine notMem_interior_convexHull_of_forall_inner_ge hv_ne (fun y hy ↦ ?_)
          have hy_ins := Finset.mem_coe.mp (hsub_ins hy)
          have h1 := hval y; have h2 := hval x
          rcases Finset.mem_insert.mp hy_ins with rfl | hyC
          · linarith
          · have := hC_ge_nonneg y hyC; linarith
        · refine notMem_interior_convexHull_of_subset_convC hconv (fun y hy ↦ ?_) hxC
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp (hsub_ins hy)) with rfl | hyC
          · exact hq'_in
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (hC_ge_sub hyC))
      have hboth := hf.not_segCross_of_not_mem_interior hno1 hno2 hnot_int
      rcases Multiset.mem_cons.mp hs with rfl | hs'
      · exact hboth.1
      · rcases Multiset.mem_cons.mp hs' with rfl | hs''
        · exact hboth.2
        · exact hno r hr s (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs''))
    exact ih t₁ t₂ hf hv' hno'

/-- **Phase 5 (`phase5_TT_loop`)**: Untangles `U + S_cent + TT` in at most `m * n` removal-choice
flips (`TT.card ≤ m`, `(U + S_cent + TT).card ≤ n`), where `U + S_cent` is crossing-free, `U` has
no `s(q, q')` and crosses `0` of `s(q, q')`, every `s ∈ S_cent` is a `CC`-segment crossing
`s(q, q')`, and every `s ∈ TT` equals `s(q, q')`. -/
theorem phase5_TT_loop {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hq_notC : q ∉ C) (hq'_notC : q' ∉ C)
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q (insert q' C) : Finset Point) :
      Set Point))
    (n : ℕ) :
    ∀ (m : ℕ) (U S_cent TT : Multiset (Sym2 Point)),
      TT.card ≤ m →
      (U + S_cent + TT).card ≤ n →
      IsValidMultigraph (insert q (insert q' C)) U →
      (∀ r ∈ U, ¬ SegCross r s(q, q') ∧ r ≠ s(q, q')) →
      IsValidMultigraph C S_cent →
      (∀ s ∈ S_cent, SegCross s s(q, q')) →
      CrossingFree (U + S_cent) →
      (∀ s ∈ TT, isTTSeg q q' s) →
      UntangleR (U + S_cent + TT) (m * n) := by
  classical
  have hgen_q'C : EuclideanSpace.InAffineGeneralPosition ((insert q' C : Finset Point) : Set Point)
    :=
    fun L hL T hT hTL ↦ hgen L hL T (hT.trans (by
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxC
      · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxC)))) hTL
  intro m
  induction m with
  | zero =>
    intro U S_cent TT hTT _ _ _ _ _ hcf _
    have hTT0 : TT = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hTT0, add_zero]
    exact ReachableR.done hcf
  | succ m ih =>
    intro U S_cent TT hTT hn hvU hU_no hvS hS_cent hcf hTT_is
    by_cases hTT_empty : TT = 0
    · rw [hTT_empty, add_zero]; exact ReachableR.done hcf
    · obtain ⟨s_tt, hs_tt⟩ := Multiset.exists_mem_of_ne_zero hTT_empty
      have hs_tt_eq : s_tt = s(q, q') := isTTSeg_iff.mp (hTT_is s_tt hs_tt)
      subst hs_tt_eq
      set TT_r := TT.erase s(q, q')
      have hTT_eq : TT = s(q, q') ::ₘ TT_r := (Multiset.cons_erase hs_tt).symm
      have hTT_r_card : TT_r.card ≤ m := by
        have := congrArg Multiset.card hTT_eq; rw [Multiset.card_cons] at this; omega
      by_cases hS_empty : S_cent = 0
      · -- No central `CC`-segments remain: `U + 0 + TT` is already crossing-free!
        rw [hS_empty, add_zero]
        refine ReachableR.done (by
          rw [crossingFree_iff]; intro x hx y hy
          rcases Multiset.mem_add.mp hx with hxU | hxT <;>
            rcases Multiset.mem_add.mp hy with hyU | hyT
          · exact crossingFree_iff.mp hcf x (Multiset.mem_add.mpr (Or.inl hxU))
              y (Multiset.mem_add.mpr (Or.inl hyU))
          · rw [isTTSeg_iff.mp (hTT_is y hyT)]; exact (hU_no x hxU).1
          · rw [isTTSeg_iff.mp (hTT_is x hxT)]
            exact fun hc ↦ (hU_no y hyU).1 hc.symm
          · rw [isTTSeg_iff.mp (hTT_is x hxT), isTTSeg_iff.mp (hTT_is y hyT)]
            exact not_segCross_self _)
      · -- Pick `s(a, b) ∈ S_cent` minimizing intersection parameter `t ∈ (0, 1)` along `q → q'`!
        let tParam (s : Sym2 Point) : ℝ :=
          if h : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ u v : Point, s = s(u, v) ∧
              ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ (1 - t) • q + t • q' = (1 - μ) • u + μ • v then
            h.choose
          else 0
        have htParam_spec : ∀ s ∈ S_cent, 0 < tParam s ∧ tParam s < 1 ∧
            ∃ u v : Point, s = s(u, v) ∧ ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧
              (1 - tParam s) • q + tParam s • q' = (1 - μ) • u + μ • v := by
          intro s hs
          have hcr := hS_cent s hs
          induction s using Sym2.ind with | _ u v =>
          obtain ⟨t, μ, ht0, ht1, hμ0, hμ1, heq⟩ :=
            ((segCross_mk ..).mp hcr.symm).exists_inter_params
          have hex : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ u' v' : Point, s(u, v) = s(u', v') ∧
              ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ (1 - t) • q + t • q' = (1 - μ) • u' + μ • v' :=
            ⟨t, ht0, ht1, u, v, rfl, μ, hμ0, hμ1, heq⟩
          simpa only [tParam, hex, ↓reduceDIte] using hex.choose_spec
        have hne_S : S_cent.toFinset.Nonempty := by
          obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero hS_empty
          exact ⟨s, Multiset.mem_toFinset.mpr hs⟩
        obtain ⟨sStar, hsStar_f, hsStar_min⟩ := Finset.exists_min_image S_cent.toFinset tParam hne_S
        have hsStar_S : sStar ∈ S_cent := Multiset.mem_toFinset.mp hsStar_f
        obtain ⟨ht0, ht1, a, b, hsStar_eq, μStar, hμ0, hμ1, hx_eq⟩ := htParam_spec sStar hsStar_S
        set tStar := tParam sStar
        subst hsStar_eq
        have haC : a ∈ C := hvS.mem_endpoints hsStar_S (by simp)
        have hbC : b ∈ C := hvS.mem_endpoints hsStar_S (by simp)
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hvS.not_isDiag hsStar_S)
        have hcr_star : SegCross s(a, b) s(q, q') := hS_cent _ hsStar_S
        have hcr_ab : ProperCross a b q q' := (segCross_mk ..).mp hcr_star
        set S_cent_r := S_cent.erase s(a, b)
        have hS_eq : S_cent = s(a, b) ::ₘ S_cent_r := (Multiset.cons_erase hsStar_S).symm
        have hS_r_card : S_cent_r.card + 1 ≤ n := by
          have h1 : S_cent.card ≤ n := by
            have : S_cent.card ≤ (U + S_cent + TT).card := by simp only [Multiset.card_add]; omega
            omega
          rw [hS_eq, Multiset.card_cons] at h1; omega
        set sgn : ℝ := if 0 < orient a b q' then 1 else -1
        have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
        have hsq : sgn * sgn = 1 := by rcases hsgn with hsgn | hsgn <;> rw [hsgn] <;> ring
        have hq'_pos : 0 < sgn * orient a b q' := by
          have hne0 : orient a b q' ≠ 0 := fun h0 ↦ by
            have := hcr_ab.left_lt; rw [h0, mul_zero] at this; linarith
          dsimp only [sgn]; split_ifs with h
          · linarith
          · push Not at h; have : orient a b q' < 0 := lt_of_le_of_ne h hne0; linarith
        have hq_neg : sgn * orient a b q < 0 := by
          have hmul : (sgn * orient a b q) * (sgn * orient a b q') < 0 := by
            calc (sgn * orient a b q) * (sgn * orient a b q')
                = (sgn * sgn) * (orient a b q * orient a b q') := by ring
              _ = orient a b q * orient a b q' := by rw [hsq, one_mul]
              _ < 0 := hcr_ab.left_lt
          nlinarith
        -- Key halfplane property: every `r ∈ S_cent_r` has all endpoints in `{0 ≤ sgn * orient a b
        -- ·}`!
        have hSr_nonneg : ∀ r ∈ S_cent_r, ∀ z ∈ r, 0 ≤ sgn * orient a b z := by
          intro r hr z hz
          have hrS : r ∈ S_cent := Multiset.mem_of_mem_erase hr
          have hmin_r : tStar ≤ tParam r := hsStar_min r (Multiset.mem_toFinset.mpr hrS)
          obtain ⟨htr0, htr1, u, v, rfl, μr, hμr0, hμr1, hxr_eq⟩ := htParam_spec r hrS
          have huC : u ∈ C := hvS.mem_endpoints hrS (by simp)
          have hvC : v ∈ C := hvS.mem_endpoints hrS (by simp)
          have hxr_ge0 : 0 ≤ sgn * orient a b ((1 - tParam s(u, v)) • q + tParam s(u, v) • q') := by
            have h0 : (1 - tStar) * (sgn * orient a b q) + tStar * (sgn * orient a b q') = 0 := by
              have h1 := congrArg (fun p ↦ sgn * orient a b p) hx_eq
              simp only [orient_affine_comb, orient_self_left, orient_self_right, mul_zero,
                add_zero] at h1
              linarith
            rw [orient_affine_comb]
            have h2 : sgn * ((1 - tParam s(u, v)) * orient a b q +
                tParam s(u, v) * orient a b q') =
                (1 - tParam s(u, v)) * (sgn * orient a b q) +
                tParam s(u, v) * (sgn * orient a b q') := by ring
            rw [h2]
            have hdiff : (tParam s(u, v) - tStar) *
                (sgn * orient a b q' - sgn * orient a b q) ≥ 0 :=
              mul_nonneg (by linarith) (by linarith)
            linarith
          rw [hxr_eq, orient_affine_comb] at hxr_ge0
          have hcomb_ge0 : (1 - μr) * (sgn * orient a b u) + μr * (sgn * orient a b v) ≥ 0 := by
            linarith
          have hno_cross_ab : ¬ SegCross s(a, b) s(u, v) :=
            crossingFree_iff.mp hcf _ (Multiset.mem_add.mpr (Or.inr hsStar_S)) _
              (Multiset.mem_add.mpr (Or.inr hrS))
          have hprod_ge0 : 0 ≤ (sgn * orient a b u) * (sgn * orient a b v) := by
            have hno_lc : ¬ LineCrossSeg (lineThrough a b) s(u, v) := fun hlc ↦
              hno_cross_ab ((lineCrossSeg_lineThrough_iff_segCross_of_convex hconv
                hvS.generalPosition haC hbC huC hvC hab).mp hlc)
            rw [lineCrossSeg_lineThrough_iff hab] at hno_lc
            push Not at hno_lc
            calc (sgn * orient a b u) * (sgn * orient a b v)
                = (sgn * sgn) * (orient a b u * orient a b v) := by ring
              _ = orient a b u * orient a b v := by rw [hsq, one_mul]
              _ ≥ 0 := hno_lc
          have hu_ge0 : 0 ≤ sgn * orient a b u := by
            by_contra hlt; push Not at hlt
            have hv_le0 : sgn * orient a b v ≤ 0 := by
              by_contra hv_pos; push Not at hv_pos
              have := mul_neg_of_neg_of_pos hlt hv_pos; linarith
            have h1 : (1 - μr) * (sgn * orient a b u) < 0 :=
              mul_neg_of_pos_of_neg (by linarith) hlt
            have h2 : μr * (sgn * orient a b v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμr0.le hv_le0
            linarith
          have hv_ge0 : 0 ≤ sgn * orient a b v := by
            by_contra hlt; push Not at hlt
            have hu_le0 : sgn * orient a b u ≤ 0 := by
              by_contra hu_pos; push Not at hu_pos
              have := mul_neg_of_pos_of_neg hu_pos hlt; linarith
            have h1 : (1 - μr) * (sgn * orient a b u) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) hu_le0
            have h2 : μr * (sgn * orient a b v) < 0 := mul_neg_of_pos_of_neg hμr0 hlt
            linarith
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        -- Flip 1: flip `s(q, q')` and `s(a, b)`!
        have hsplit : U + S_cent + TT = s(a, b) ::ₘ s(q, q') ::ₘ (U + S_cent_r + TT_r) := by
          rw [hS_eq, hTT_eq]; simp only [Multiset.add_cons, Multiset.cons_add]
          exact Multiset.cons_swap _ _ _
        have hbudget : (m + 1) * n = (1 + S_cent_r.card + m * n) + ((n - 1) - S_cent_r.card) := by
          have : (m + 1) * n = n + m * n := by ring
          omega
        refine ReachableR.mono_budget ?_ (show 1 + (S_cent_r.card + m * n) ≤ (m + 1) * n by
          have : (m + 1) * n = n + m * n := by ring
          omega)
        rw [show 1 + (S_cent_r.card + m * n) = (S_cent_r.card + m * n) + 1 by omega]
        refine ReachableR.step hsplit hcr_star (fun t₁ t₂ hf ↦ ?_)
        -- Unify both flip outcomes `{t₁, t₂} = {s(q, x), s(q', y)}` where `{x, y} = {a, b}`!
        have hbranch : ∀ (x y : Point), (x = a ∧ y = b) ∨ (x = b ∧ y = a) →
            ({t₁, t₂} : Multiset (Sym2 Point)) = {s(q, x), s(q', y)} →
            UntangleR (t₁ ::ₘ t₂ ::ₘ (U + S_cent_r + TT_r)) (S_cent_r.card + m * n) := by
          intro x y hxy hperm
          have hxC : x ∈ C := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hyC : y ∈ C := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hx_0 : orient a b x = 0 := by
            rcases hxy with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx]
            · exact orient_self_left a b
            · exact orient_self_right a b
          have hy_0 : orient a b y = 0 := by
            rcases hxy with ⟨_, hy⟩ | ⟨_, hy⟩ <;> rw [hy]
            · exact orient_self_right a b
            · exact orient_self_left a b
          have hno_self : ¬ SegCross s(q, x) s(q', y) := by
            rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hf.not_segCross_out
            · exact fun hc ↦ hf.not_segCross_out hc.symm
          -- (1) Neither `s(q, x)` nor `s(q', y)` crosses any `r ∈ U` (Golden Lemma)!
          have hno_U : ∀ r ∈ U, ¬ SegCross r s(q, x) ∧ ¬ SegCross r s(q', y) := by
            intro r hr
            have hno1 : ¬ SegCross r s(a, b) :=
              crossingFree_iff.mp hcf _ (Multiset.mem_add.mpr (Or.inl hr)) _
                (Multiset.mem_add.mpr (Or.inr hsStar_S))
            have hno2 : ¬ SegCross r s(q, q') := (hU_no r hr).1
            have hnot_int : ∀ a₁ b₁ c₁ d₁ : Point, s(a, b) = s(a₁, b₁) → s(q, q') = s(c₁, d₁) →
                ∀ z ∈ r, z ∉ interior (convexHull ℝ ({a₁, b₁, c₁, d₁} : Set Point)) := by
              intro a₁ b₁ c₁ d₁ hs₁ hs₂ z hz
              have hsub4 : ∀ p ∈ ({a₁, b₁, c₁, d₁} : Set Point),
                  p = a ∨ p = b ∨ p = q ∨ p = q' := by
                intro p hp
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
                rcases hp with rfl | rfl | rfl | rfl
                · rcases Sym2.eq_iff.mp hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                · rcases Sym2.eq_iff.mp hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                · rcases Sym2.eq_iff.mp hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
                · rcases Sym2.eq_iff.mp hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
              have hmem_z := hvU.mem_endpoints hr hz
              have hsgn_ne : sgn ≠ 0 := by rcases hsgn with hsgn | hsgn <;> rw [hsgn] <;> norm_num
              let v : Point := sgn • edgeNormal a b
              have hv_ne : v ≠ 0 := smul_ne_zero hsgn_ne (edgeNormal_ne_zero hab)
              have hval : ∀ p : Point, inner ℝ v p - inner ℝ v a = sgn * orient a b p := fun p ↦ by
                dsimp only [v]
                rw [real_inner_smul_left, real_inner_smul_left, ← mul_sub, inner_edgeNormal]
              rcases Finset.mem_insert.mp hmem_z with rfl | hz'
              · refine notMem_interior_convexHull_of_forall_inner_ge hv_ne (fun p hp ↦ ?_)
                have h1 := hval p; have h2 := hval z
                rcases hsub4 p hp with rfl | rfl | rfl | rfl
                · rw [orient_self_left, mul_zero] at h1; linarith
                · rw [orient_self_right, mul_zero] at h1; linarith
                · linarith
                · linarith
              · rcases Finset.mem_insert.mp hz' with rfl | hzC
                · refine notMem_interior_convexHull_of_forall_inner_ge (v := -v)
                    (neg_ne_zero.mpr hv_ne) (fun p hp ↦ ?_)
                  rw [inner_neg_left, inner_neg_left]
                  have h1 := hval p; have h2 := hval z
                  rcases hsub4 p hp with rfl | rfl | rfl | rfl
                  · rw [orient_self_left, mul_zero] at h1; linarith
                  · rw [orient_self_right, mul_zero] at h1; linarith
                  · linarith
                  · linarith
                · refine notMem_interior_convexHull_of_subset_convC hconv (fun p hp ↦ ?_) hzC
                  rcases hsub4 p hp with rfl | rfl | rfl | rfl
                  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr haC)
                  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC)
                  · exact hq_in
                  · exact hq'_in
            have hboth := hf.not_segCross_of_not_mem_interior hno1 hno2 hnot_int
            rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hboth
            · exact ⟨hboth.2, hboth.1⟩
          -- (2) `s(q, x)` crosses 0 segments of `S_cent_r` (separated by `lineThrough a b`)!
          have hno_qx_Sr : ∀ r ∈ S_cent_r, ¬ SegCross s(q, x) r := by
            intro r hr hcr_r
            induction r using Sym2.ind with | _ u v =>
            obtain ⟨α, β, hα0, hα1, hβ0, hβ1, hm_eq⟩ :=
              ((segCross_mk ..).mp hcr_r).exists_inter_params
            have h1 := congrArg (fun p ↦ sgn * orient a b p) hm_eq
            simp only [orient_affine_comb, hx_0, mul_zero, add_zero] at h1
            have hLHS : sgn * ((1 - α) * orient a b q) < 0 := by
              have : sgn * ((1 - α) * orient a b q) = (1 - α) * (sgn * orient a b q) := by ring
              rw [this]; exact mul_neg_of_pos_of_neg (by linarith) hq_neg
            have hu0 := hSr_nonneg _ hr u (by simp)
            have hv0 := hSr_nonneg _ hr v (by simp)
            have hRHS : 0 ≤ sgn * ((1 - β) * orient a b u + β * orient a b v) := by
              have : sgn * ((1 - β) * orient a b u + β * orient a b v) =
                  (1 - β) * (sgn * orient a b u) + β * (sgn * orient a b v) := by ring
              rw [this]; linarith [mul_nonneg (show 0 ≤ 1 - β by linarith) hu0,
                mul_nonneg hβ0.le hv0]
            linarith
          -- (3) Run `farthestFirst_reachableR` on `s(q', y) ::ₘ S_cent_r` + halfplane preservation!
          let C_ge : Finset Point := C.filter (fun c ↦ 0 ≤ sgn * orient a b c)
          let Q_pts : Finset Point := C.filter (fun w ↦ ∀ s ∈ S_cent_r, ¬ SegCross s(q', w) s)
          let R_prot : Multiset (Sym2 Point) := (s(q, x) ::ₘ U).filter (fun r ↦ q' ∉ r)
          have hR_ep : ∀ r ∈ R_prot, ∀ z ∈ r, z ∈ insert q C := by
            intro r hr z hz
            obtain ⟨hrU, hq'_not⟩ := Multiset.mem_filter.mp hr
            rcases Multiset.mem_cons.mp hrU with rfl | hrU'
            · rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem hxC
            · have hzP := hvU.mem_endpoints hrU' hz
              rcases Finset.mem_insert.mp hzP with rfl | hz1
              · exact Finset.mem_insert_self _ _
              · rcases Finset.mem_insert.mp hz1 with rfl | hzC
                · exact absurd hz hq'_not
                · exact Finset.mem_insert_of_mem hzC
          have hv_ff_ge : IsValidMultigraph (insert q' C_ge) (s(q', y) ::ₘ S_cent_r) := by
            rw [isValidMultigraph_iff]
            refine ⟨fun L hL T hT hTL ↦ hgen_q'C L hL T (hT.trans (by
              intro p hp
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hpC
              · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
              · exact Finset.mem_coe.mpr
                  (Finset.mem_insert_of_mem (Finset.filter_subset _ C hpC)))) hTL,
              fun s hs ↦ ?_⟩
            rcases Multiset.mem_cons.mp hs with rfl | hs'
            · refine ⟨Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hq'_notC (h ▸ hyC)), fun p hp ↦ ?_⟩
              rcases Sym2.mem_iff.mp hp with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr ⟨hyC, by rw [hy_0, mul_zero]⟩)
            · have hsS := Multiset.mem_of_mem_erase hs'
              exact ⟨hvS.not_isDiag hsS, fun p hp ↦ Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨hvS.mem_endpoints hsS hp, hSr_nonneg s hs' p hp⟩)⟩
          have hno_R_init : ∀ r ∈ R_prot, ∀ s ∈ s(q', y) ::ₘ S_cent_r, ¬ SegCross r s := by
            intro r hr s hs
            have hrU := (Multiset.mem_filter.mp hr).1
            rcases Multiset.mem_cons.mp hrU with rfl | hrU' <;>
              rcases Multiset.mem_cons.mp hs with rfl | hs'
            · exact hno_self
            · exact hno_qx_Sr s hs'
            · exact (hno_U r hrU').2
            · exact crossingFree_iff.mp hcf r (Multiset.mem_add.mpr (Or.inl hrU'))
                s (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase hs')))
          have hff := (farthestFirst_reachableR hconv hgen_q'C Q_pts (Finset.filter_subset _ C)
              S_cent_r.card S_cent_r y le_rfl hyC (fun h ↦ hq'_notC (h ▸ hyC))
              (hvS.mono_segments (Multiset.erase_le _ _))
              (hcf.mono ((Multiset.erase_le _ _).trans (Multiset.le_add_left _ _)))
              (fun w hw s hs ↦ (Finset.mem_filter.mp hw).2 s hs)).preserve_not_segCross_halfplane
              hconv hq'_in hab hsgn hq_neg hq'_pos (Finset.filter_subset _ C)
              (fun c hc ↦ (Finset.mem_filter.mp hc).2) R_prot hR_ep hv_ff_ge hno_R_init
          have hstate_rearr : t₁ ::ₘ t₂ ::ₘ (U + S_cent_r + TT_r) =
              (s(q', y) ::ₘ S_cent_r) + (s(q, x) ::ₘ U + TT_r) := by
            have hrhs : (s(q', y) ::ₘ S_cent_r) + (s(q, x) ::ₘ U + TT_r) =
                s(q', y) ::ₘ s(q, x) ::ₘ (U + S_cent_r + TT_r) := by
              ext s; simp only [Multiset.count_add, Multiset.count_cons]; omega
            rw [hrhs]
            rcases eq_pair_or_swap hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Multiset.cons_swap _ _ _
            · rfl
          rw [hstate_rearr]
          refine (hff.add_right (U := s(q, x) ::ₘ U + TT_r)).trans (fun W hW ↦ ?_)
          obtain ⟨W₀, rfl, ⟨y', S_r', rfl, hy'C, hq'y', hvSr', hcard_Sr', hcf_Sr', hno_y'_Sr',
            hno_Q_Sr'⟩, _, hno_R_W⟩ := hW
          -- Partition `S_r'` into `S_cent_next` and `S_noncent`!
          set S_cent_next := S_r'.filter (fun s ↦ SegCross s s(q, q'))
          set S_noncent := S_r'.filter (fun s ↦ ¬ SegCross s s(q, q'))
          set U_next := s(q', y') ::ₘ s(q, x) ::ₘ (U + S_noncent)
          have hSr'_split : S_r' = S_cent_next + S_noncent := (Multiset.filter_add_not _ S_r').symm
          have hW_rearr : (s(q', y') ::ₘ S_r') + (s(q, x) ::ₘ U + TT_r) =
              U_next + S_cent_next + TT_r := by
            dsimp only [U_next]; rw [hSr'_split]
            ext s; simp only [Multiset.count_add, Multiset.count_cons]; omega
          rw [hW_rearr]
          have hcard_next : (U_next + S_cent_next + TT_r).card ≤ n := by
            have h1 : (U_next + S_cent_next + TT_r).card = (U + S_cent + TT).card := by
              dsimp only [U_next]
              have hS_part : S_cent_next.card + S_noncent.card = S_r'.card := by
                rw [← Multiset.card_add, ← hSr'_split]
              rw [hS_eq, hTT_eq]
              simp only [Multiset.card_add, Multiset.card_cons]
              omega
            omega
          have hvU_next : IsValidMultigraph (insert q (insert q' C)) U_next := by
            rw [isValidMultigraph_iff]
            refine ⟨hvU.generalPosition, fun s hs ↦ ?_⟩
            rcases Multiset.mem_cons.mp hs with rfl | hs1
            · exact ⟨Sym2.mk_isDiag_iff.not.mpr hq'y', fun p hp ↦ by
                rcases Sym2.mem_iff.mp hp with rfl | rfl
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy'C)⟩
            · rcases Multiset.mem_cons.mp hs1 with rfl | hs2
              · exact ⟨Sym2.mk_isDiag_iff.not.mpr (fun h ↦ hq_notC (h ▸ hxC)), fun p hp ↦ by
                  rcases Sym2.mem_iff.mp hp with rfl | rfl
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxC)⟩
              · rcases Multiset.mem_add.mp hs2 with hU' | hNC
                · exact ⟨hvU.not_isDiag hU', fun p hp ↦ hvU.mem_endpoints hU' hp⟩
                · have hS' := Multiset.mem_of_mem_filter hNC
                  exact ⟨hvSr'.not_isDiag hS', fun p hp ↦
                    Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem (hvSr'.mem_endpoints hS' hp))⟩
          have hU_next_no : ∀ r ∈ U_next, ¬ SegCross r s(q, q') ∧ r ≠ s(q, q') := by
            intro r hr
            rcases Multiset.mem_cons.mp hr with rfl | hr1
            · exact ⟨not_segCross_of_shared_endpoint (p := q') (by simp) (by simp), fun h ↦ by
                have : y' ∈ s(q, q') := by rw [← h]; simp
                rcases Sym2.mem_iff.mp this with h1 | h1 <;>
                  [exact hq_notC (h1 ▸ hy'C); exact hq'_notC (h1 ▸ hy'C)]⟩
            · rcases Multiset.mem_cons.mp hr1 with rfl | hr2
              · exact ⟨not_segCross_of_shared_endpoint (p := q) (by simp) (by simp), fun h ↦ by
                  have : x ∈ s(q, q') := by rw [← h]; simp
                  rcases Sym2.mem_iff.mp this with h1 | h1 <;>
                    [exact hq_notC (h1 ▸ hxC); exact hq'_notC (h1 ▸ hxC)]⟩
              · rcases Multiset.mem_add.mp hr2 with hU' | hNC
                · exact hU_no r hU'
                · refine ⟨(Multiset.mem_filter.mp hNC).2, fun h ↦ ?_⟩
                  have hqC : q ∈ C := hvSr'.mem_endpoints (Multiset.mem_of_mem_filter hNC)
                    (by rw [h]; simp)
                  exact hq_notC hqC
          -- Show `U_next + S_cent_next` is crossing-free!
          have hno_qxU_W : ∀ r ∈ s(q, x) ::ₘ U, ∀ s ∈ s(q', y') ::ₘ S_r', ¬ SegCross r s := by
            intro r hr s hs
            by_cases hq'_r : q' ∈ r
            · -- `r` is a `q'`-incident segment in `U` (`r ≠ s(q, q')`, so `r = s(q', w)`).
              rcases Multiset.mem_cons.mp hr with rfl | hrU
              · exfalso
                rcases Sym2.mem_iff.mp hq'_r with h1 | h1
                · exact hqq' h1.symm
                · exact hq'_notC (h1 ▸ hxC)
              · induction r using Sym2.ind with | _ u v =>
                have hne_uv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (hvU.not_isDiag hrU)
                have hru : ∃ w ∈ C, s(u, v) = s(q', w) := by
                  rcases Sym2.mem_iff.mp hq'_r with rfl | rfl
                  · have hvP : v ∈ insert q (insert q' C) := hvU.mem_endpoints hrU (by simp)
                    rcases Finset.mem_insert.mp hvP with rfl | hv1
                    · exact absurd Sym2.eq_swap (hU_no _ hrU).2
                    · rcases Finset.mem_insert.mp hv1 with rfl | hvC
                      · exact absurd rfl hne_uv
                      · exact ⟨v, hvC, rfl⟩
                  · have huP : u ∈ insert q (insert q' C) := hvU.mem_endpoints hrU (by simp)
                    rcases Finset.mem_insert.mp huP with rfl | hu1
                    · exact absurd rfl (hU_no _ hrU).2
                    · rcases Finset.mem_insert.mp hu1 with rfl | huC
                      · exact absurd rfl hne_uv
                      · exact ⟨u, huC, Sym2.eq_swap⟩
                obtain ⟨w, hwC, heq_r⟩ := hru
                rw [heq_r]
                rcases Multiset.mem_cons.mp hs with rfl | hs'
                · exact not_segCross_of_shared_endpoint (p := q') (by simp) (by simp)
                · have hwQ : w ∈ Q_pts := Finset.mem_filter.mpr ⟨hwC, fun s0 hs0 ↦ by
                    rw [← heq_r]
                    exact crossingFree_iff.mp hcf _ (Multiset.mem_add.mpr (Or.inl hrU)) _
                      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_mem_erase hs0)))⟩
                  exact hno_Q_Sr' w hwQ s hs'
            · exact hno_R_W r (Multiset.mem_filter.mpr ⟨hr, hq'_r⟩) s hs
          have hcf_next : CrossingFree (U_next + S_cent_next) := by
            have hcf_qxU : CrossingFree (s(q, x) ::ₘ U) :=
              crossingFree_cons_of (hcf.mono (Multiset.le_add_right _ _))
                (fun r hr hc ↦ (hno_U r hr).1 hc.symm)
            have hcf_W₀ : CrossingFree (s(q', y') ::ₘ S_r') :=
              crossingFree_cons_of hcf_Sr' hno_y'_Sr'
            have hcf_sum : CrossingFree ((s(q', y') ::ₘ S_r') + (s(q, x) ::ₘ U)) := by
              rw [crossingFree_iff]; intro r₁ h1 r₂ h2
              rcases Multiset.mem_add.mp h1 with h1W | h1U <;>
                rcases Multiset.mem_add.mp h2 with h2W | h2U
              · exact crossingFree_iff.mp hcf_W₀ r₁ h1W r₂ h2W
              · exact fun hc ↦ hno_qxU_W r₂ h2U r₁ h1W hc.symm
              · exact hno_qxU_W r₁ h1U r₂ h2W
              · exact crossingFree_iff.mp hcf_qxU r₁ h1U r₂ h2U
            have hrew_cf : U_next + S_cent_next = (s(q', y') ::ₘ S_r') + (s(q, x) ::ₘ U) := by
              dsimp only [U_next]; rw [hSr'_split]
              ext s; simp only [Multiset.count_add, Multiset.count_cons]; omega
            rwa [hrew_cf]
          exact ih U_next S_cent_next TT_r hTT_r_card hcard_next hvU_next hU_next_no
            (hvSr'.mono_segments (Multiset.filter_le _ _))
            (fun s hs ↦ (Multiset.mem_filter.mp hs).2) hcf_next
            (fun s hs ↦ hTT_is s (Multiset.mem_of_mem_erase hs))
        rcases isFlipOutcome_pair_eq hf with hpair1 | hpair2
        · exact hbranch a b (Or.inl ⟨rfl, rfl⟩)
            (by rw [hpair1, Sym2.eq_swap (a := a) (b := q), Sym2.eq_swap (a := b) (b := q')])
        · exact hbranch b a (Or.inr ⟨rfl, rfl⟩)
            (by rw [hpair2, Sym2.eq_swap (a := a) (b := q'), Sym2.eq_swap (a := b) (b := q),
              Multiset.pair_comm])

/-! ### Theorem 3.5 (`thm:2InsideR`): Two Points Inside a Convex -/

/-- **Theorem 3.5 (`thm:2InsideR`)**: Let `(P, S)` be a valid multigraph with `P = C ∪ {q, q'}`
where `C` is in convex position and `q, q' ∈ convexHull ℝ C`. Then there exists an untangle
sequence of length at most `3 * d S.card + 10 * tSegCount {q, q'} S * S.card` using only removal
choice, for any valid convex removal-choice bound `d`. -/
theorem thm_2InsideR {C : Finset Point} (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point))
    {P : Finset Point} (hP : P = C ∪ {q, q'})
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S)
    {d : ℕ → ℕ} (hd : IsConvexUntangleBoundR d) :
    UntangleR S (3 * d S.card + 10 * tSegCount {q, q'} S * S.card) := by
  classical
  -- Helper for the 1-point subcase (`P = C ∪ {q₀}` with `q₀ ∉ C`)!
  have hone_pt : ∀ (q₀ : Point), P = C ∪ {q₀} → q₀ ∈ ({q, q'} : Finset Point) → q₀ ∉ C →
      UntangleR S (3 * d S.card + 10 * tSegCount {q, q'} S * S.card) := by
    intro q₀ hPq₀ hq₀_mem hq₀_notC
    let S_T := S.filter (fun s ↦ q₀ ∈ s)
    let S_CC := S.filter (fun s ↦ q₀ ∉ s)
    have hS_split : S = S_CC + S_T := by
      rw [add_comm]; exact (Multiset.filter_add_not _ S).symm
    have hvCC : IsValidMultigraph C S_CC := by
      rw [isValidMultigraph_iff]
      refine ⟨fun L hL T hT hTL ↦ hv.generalPosition L hL T (hT.trans (by
        intro x hx; rw [hPq₀]; exact Finset.mem_coe.mpr (Finset.mem_union_left _ hx))) hTL,
        fun s hs ↦ ⟨hv.not_isDiag (Multiset.mem_of_mem_filter hs), fun p hp ↦ ?_⟩⟩
      have hpP := hv.mem_endpoints (Multiset.mem_of_mem_filter hs) hp
      rw [hPq₀, Finset.mem_union, Finset.mem_singleton] at hpP
      exact hpP.resolve_right (fun h ↦ (Multiset.mem_filter.mp hs).2 (h ▸ hp))
    have hCC_card : S_CC.card ≤ S.card := Multiset.card_le_card (Multiset.filter_le _ _)
    have h1 := ((hd.untangleR hconv hvCC hCC_card).and_valid hvCC).preserve_card_and_degSum_pair
      (q := q₀) (q' := q₀)
    have ht_le : tSegCount {q₀} S ≤ tSegCount {q, q'} S :=
      tSegCount_mono_left (Finset.singleton_subset_iff.mpr hq₀_mem) S
    have hstep : UntangleR S (d S.card + tSegCount {q₀} S * S.card) := by
      suffices hgoal : ∀ M : Multiset (Sym2 Point), M = S_CC + S_T →
          UntangleR M (d S.card + tSegCount {q₀} S * S.card) from hgoal S hS_split
      rintro M rfl
      refine (h1.add_right (U := S_T)).trans (fun W hW ↦ ?_)
      obtain ⟨CC', hW_eq, ⟨hcf', hv'⟩, hcard', _⟩ := hW
      have hvW : IsValidMultigraph P W := by
        rw [isValidMultigraph_iff]
        refine ⟨hv.generalPosition, fun s hs ↦ ?_⟩
        rw [hW_eq] at hs
        rcases Multiset.mem_add.mp hs with h1' | h2'
        · exact ⟨hv'.not_isDiag h1', fun p hp ↦ by
            rw [hPq₀]; exact Finset.mem_union_left _ (hv'.mem_endpoints h1' hp)⟩
        · exact ⟨hv.not_isDiag (Multiset.mem_of_mem_filter h2'),
            fun p hp ↦ hv.mem_endpoints (Multiset.mem_of_mem_filter h2') hp⟩
      have hW_card : W.card = S.card := by
        rw [hW_eq, hS_split, Multiset.card_add, Multiset.card_add, hcard']
      have hW_filter_CC : W.filter (fun s ↦ q₀ ∉ s) ≤ CC' := by
        rw [hW_eq, Multiset.filter_add]
        have hT0 : S_T.filter (fun s ↦ q₀ ∉ s) = 0 :=
          Multiset.filter_eq_nil.mpr (fun s hs hnot ↦ hnot (Multiset.mem_filter.mp hs).2)
        rw [hT0, add_zero]; exact Multiset.filter_le _ _
      have hW_t : tSegCount {q₀} W ≤ tSegCount {q₀} S := by
        rw [tSegCount_eq_card_filter, tSegCount_eq_card_filter]
        have h1' : W.filter (fun s ↦ ∃ r ∈ ({q₀} : Finset Point), r ∈ s) ≤ S_T := by
          rw [hW_eq, Multiset.filter_add]
          have hC0 : CC'.filter (fun s ↦ ∃ r ∈ ({q₀} : Finset Point), r ∈ s) = 0 :=
            Multiset.filter_eq_nil.mpr (fun s hs ⟨r, hr, hsr⟩ ↦ by
              rw [Finset.mem_singleton] at hr; subst hr
              exact hq₀_notC (hv'.mem_endpoints hs hsr))
          rw [hC0, zero_add]; exact Multiset.filter_le _ _
        have hST_eq : S_T = S.filter (fun s ↦ ∃ r ∈ ({q₀} : Finset Point), r ∈ s) := by
          dsimp only [S_T]; congr 1; ext s; simp
        rw [← hST_eq]; exact Multiset.card_le_card h1'
      exact (thm_1InsideOutsideR hconv hPq₀ hvW (hcf'.mono hW_filter_CC)).mono_budget
        (by rw [hW_card]; exact Nat.mul_le_mul_right _ hW_t)
    exact hstep.mono_budget (by
      have h10 : tSegCount {q₀} S * S.card ≤ 10 * tSegCount {q, q'} S * S.card :=
        Nat.mul_le_mul_right S.card (by omega)
      omega)
  -- Degenerate cases: `q ∈ C`, `q' ∈ C`, `q = q'`, or `tSegCount {q, q'} S = 0`!
  by_cases hqC : q ∈ C
  · by_cases hq'C : q' ∈ C
    · have hPC : P = C := by
        ext x; rw [hP]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim id (fun h' ↦ h'.elim (fun hx ↦ hx ▸ hqC) (fun hx ↦ hx ▸ hq'C)),
          Or.inl⟩
      exact (hd.untangleR hconv (hPC ▸ hv) le_rfl).mono_budget (by omega)
    · have hPq' : P = C ∪ {q'} := by
        ext x; rw [hP]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun hx ↦ Or.inl (hx ▸ hqC)) Or.inr),
          fun h ↦ h.elim Or.inl (fun hx ↦ Or.inr (Or.inr hx))⟩
      exact hone_pt q' hPq' (by simp) hq'C
  · by_cases hq'C : q' ∈ C
    · have hPq : P = C ∪ {q} := by
        ext x; rw [hP]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim Or.inr (fun hx ↦ Or.inl (hx ▸ hq'C))),
          fun h ↦ h.elim Or.inl (fun hx ↦ Or.inr (Or.inl hx))⟩
      exact hone_pt q hPq (by simp) hqC
    · by_cases hqq' : q = q'
      · have hPq : P = C ∪ {q} := by
          ext x; rw [hP, ← hqq']; simp
        exact hone_pt q hPq (by simp) hqC
      · set t := tSegCount {q, q'} S
        by_cases ht0 : t = 0
        · have hvC : IsValidMultigraph C S := by
            rw [isValidMultigraph_iff]
            refine ⟨fun L hL T hT hTL ↦ hv.generalPosition L hL T (hT.trans (by
              intro x hx; rw [hP]; exact Finset.mem_coe.mpr (Finset.mem_union_left _ hx))) hTL,
              fun s hs ↦ ⟨hv.not_isDiag hs, fun p hp ↦ ?_⟩⟩
            have hpP := hv.mem_endpoints hs hp
            rw [hP, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hpP
            refine hpP.resolve_right (fun hq_or ↦ ?_)
            have hmem : s ∈ S.filter (fun s ↦ ∃ r ∈ ({q, q'} : Finset Point), r ∈ s) :=
              Multiset.mem_filter.mpr ⟨hs, p, by simpa using hq_or, hp⟩
            have hpos : 0 < t := by
              dsimp only [t]; rw [tSegCount_eq_card_filter]
              exact Multiset.card_pos_iff_exists_mem.mpr ⟨s, hmem⟩
            omega
          exact (hd.untangleR hconv hvC le_rfl).mono_budget (by omega)
        · -- Main case: `q ≠ q'`, `q ∉ C`, `q' ∉ C`, `0 < t`! Chain Phases 1–5!
          have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
          have hP_ins : P = insert q (insert q' C) := by
            ext x; rw [hP]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hgen : EuclideanSpace.InAffineGeneralPosition
              ((insert q (insert q' C) : Finset Point) : Set Point) := hP_ins ▸ hv.generalPosition
          -- Budget split: `3*d n + (2*(t*n) + (7*t*n + t*n)) = 3*d n + 10*t*n`!
          refine ReachableR.mono_budget ?_ (show 3 * d S.card + (2 * (t * S.card) +
              (7 * t * S.card + t * S.card)) ≤ 3 * d S.card + 10 * t * S.card by ring_nf; omega)
          -- **Phases 1–2** (`3 * d S.card` flips):
          refine (phase12_2InsideR hd hconv hq_in hq'_in hqq' hqC hq'C (hP_ins ▸ hv)).trans
            (fun W₁ hW₁ ↦ ?_)
          obtain ⟨CC₁, CT₁, TT₁, hW₁_eq, hvCC₁, hcfCC₁, hCT₁, hcfCT₁, hTT₁, hcard₁, ht₁_le⟩ := hW₁
          -- **Phase 3** (`≤ 2 * t * S.card` flips):
          have hchi_le : chiOuter q q' CC₁ CT₁ ≤ t * S.card := by
            have h1 := chiOuter_le_mul q q' CC₁ CT₁
            have hCC₁_le : CC₁.card ≤ S.card := by
              rw [← hcard₁, hW₁_eq]; simp only [Multiset.card_add]; omega
            have hCT₁_le : CT₁.card ≤ t := by omega
            calc chiOuter q q' CC₁ CT₁ ≤ CC₁.card * CT₁.card := h1
              _ = CT₁.card * CC₁.card := Nat.mul_comm _ _
              _ ≤ t * S.card := Nat.mul_le_mul hCT₁_le hCC₁_le
          have hp3 := ((phase3_outermost_loop hconv hq_in hq'_in hqq' hqC hq'C hgen
              (t * S.card) CC₁ CT₁ hchi_le hvCC₁ hcfCC₁ hCT₁ hcfCT₁).preserve_card_and_degSum_pair
              (q := q) (q' := q')).add_right (U := TT₁)
          rw [hW₁_eq]
          refine hp3.trans (fun W₂ hW₂ ↦ ?_)
          obtain ⟨W₂', hW₂_eq, ⟨CC₂, CT₂, TT₂, hW₂'_eq, hvCC₂, hcfCC₂, hCT₂, hcfCT₂, hTT₂,
            hchi2_0, hCT₂_le, hCT₂_TT₂⟩, hcard₂', _⟩ := hW₂
          have hcard₂ : W₂.card = S.card := by
            rw [hW₂_eq, Multiset.card_add, hcard₂', ← Multiset.card_add, ← hW₁_eq, hcard₁]
          -- **Phase 4** (`≤ 7 * t * S.card` flips):
          set Locked := CC₂.filter (isOutermost q q')
          set CC_lc := CC₂.filter (fun s ↦ ¬ isOutermost q q' s)
          have hCC₂_split : CC₂ = Locked + CC_lc := (Multiset.filter_add_not _ CC₂).symm
          have hvL : IsValidMultigraph C Locked := hvCC₂.mono_segments (Multiset.filter_le _ _)
          have hvLC : IsValidMultigraph C CC_lc := hvCC₂.mono_segments (Multiset.filter_le _ _)
          have hcfL : CrossingFree Locked := hcfCC₂.mono (Multiset.filter_le _ _)
          have hcfLC : CrossingFree CC_lc := hcfCC₂.mono (Multiset.filter_le _ _)
          have hCC_lc_is : ∀ s ∈ CC_lc, isLineCrossCC q q' s := by
            intro s hs
            have hsC := Multiset.mem_of_mem_filter hs
            have hnot_out := (Multiset.mem_filter.mp hs).2
            induction s using Sym2.ind with | _ a b =>
            rw [isOutermost_mk] at hnot_out
            rw [isLineCrossCC_mk]
            have haC : a ∈ C := hvCC₂.mem_endpoints hsC (by simp)
            have hbC : b ∈ C := hvCC₂.mem_endpoints hsC (by simp)
            have ha_ne0 : orient q q' a ≠ 0 :=
              orient_ne_zero_of_inAffineGeneralPosition hgen
                (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
                (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haC)))
                hqq' (fun h ↦ hqC (h ▸ haC)) (fun h ↦ hq'C (h ▸ haC))
            have hb_ne0 : orient q q' b ≠ 0 :=
              orient_ne_zero_of_inAffineGeneralPosition hgen
                (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
                (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbC)))
                hqq' (fun h ↦ hqC (h ▸ hbC)) (fun h ↦ hq'C (h ▸ hbC))
            exact lt_of_le_of_ne (not_lt.mp hnot_out) (mul_ne_zero ha_ne0 hb_ne0)
          have hno_LC : ∀ r ∈ Locked, ∀ s ∈ CC_lc, ¬ SegCross r s := fun r hr s hs ↦
            crossingFree_iff.mp hcfCC₂ r (Multiset.mem_of_mem_filter hr) s
              (Multiset.mem_of_mem_filter hs)
          have hno_LT : ∀ r ∈ Locked, ∀ s ∈ CT₂, ¬ SegCross r s := fun r hr s hs ↦
            not_segCross_of_chiOuter_eq_zero hchi2_0 (Multiset.mem_of_mem_filter hr)
              (Multiset.mem_filter.mp hr).2 hs
          have hCT₂_card_le : CT₂.card ≤ t := by omega
          have hphi_le : phase4Phi t q q' CC_lc CT₂ ≤ 7 * t * S.card := by
            rw [phase4Phi_eq]
            have hCC_lc_le : CC_lc.card ≤ S.card := by
              rw [← hcard₂, hW₂_eq, hW₂'_eq, hCC₂_split]
              simp only [Multiset.card_add]; omega
            have hcent_le : centralCount q q' CC_lc ≤ CC_lc.card :=
              centralCount_le_card q q' CC_lc
            have hchi_cc_ct : chiCross CC_lc CT₂ ≤ t * CC_lc.card := by
              have h1 := chiCross_le_mul CC_lc CT₂
              calc chiCross CC_lc CT₂ ≤ CC_lc.card * CT₂.card := h1
                _ = CT₂.card * CC_lc.card := Nat.mul_comm _ _
                _ ≤ t * CC_lc.card := Nat.mul_le_mul_right _ hCT₂_card_le
            have hchi_ct_0 : chiCross CT₂ CT₂ = 0 := by
              have h0 : ∀ R : Multiset (Sym2 Point),
                  (∀ r ∈ R, ∀ s ∈ CT₂, ¬ SegCross r s) → chiCross R CT₂ = 0 := by
                intro R
                induction R using Multiset.induction_on with
                | empty => intro _; exact chiCross_zero_left CT₂
                | cons r R ihR =>
                  intro hno
                  rw [chiCross_cons_left, ihR (fun x hx ↦ hno x (Multiset.mem_cons_of_mem hx))]
                  have hf0 : CT₂.filter (SegCross r) = 0 :=
                    Multiset.filter_eq_nil.mpr (hno r (Multiset.mem_cons_self _ _))
                  rw [hf0, Multiset.card_zero]
              exact h0 CT₂ (fun r hr s hs ↦ crossingFree_iff.mp hcfCT₂ r hr s hs)
            have hmul1 : (2 * t + 1) * (CC_lc.card + centralCount q q' CC_lc) ≤
                (2 * t + 1) * (2 * CC_lc.card) :=
              Nat.mul_le_mul_left _ (by omega)
            have hmul2 : (5 * t + 2) * CC_lc.card ≤ (7 * t) * S.card :=
              Nat.mul_le_mul (by omega) hCC_lc_le
            have hlin : (2 * t + 1) * (2 * CC_lc.card) + t * CC_lc.card =
                (5 * t + 2) * CC_lc.card := by ring
            have hlin2 : (7 * t) * S.card = 7 * t * S.card := by ring
            omega
          have hp4 := ((phase4_ear_loop hconv hq_in hq'_in hqq' hqC hq'C hgen t (7 * t * S.card)
              Locked CC_lc CT₂ hphi_le hvL hcfL (fun r hr ↦ (Multiset.mem_filter.mp hr).2)
              hvLC hcfLC hCC_lc_is hCT₂ hCT₂_card_le hno_LC hno_LT).preserve_card_and_degSum_pair
              (q := q) (q' := q')).add_right (U := TT₂ + TT₁)
          have hW₂_rearr : W₂ = (Locked + CC_lc + CT₂) + (TT₂ + TT₁) := by
            rw [hW₂_eq, hW₂'_eq, hCC₂_split]; ac_rfl
          rw [hW₂_rearr]
          refine hp4.trans (fun W₃ hW₃ ↦ ?_)
          obtain ⟨W₃', hW₃_eq, ⟨L', C', CT', TT', hW₃'_eq, hvL', hvC', hCT', hTT', hcf3,
            hCT'_TT'⟩, hcard₃', _⟩ := hW₃
          have hcard₃ : W₃.card = S.card := by
            rw [hW₃_eq, Multiset.card_add, hcard₃', ← Multiset.card_add, ← hW₂_rearr, hcard₂]
          -- **Phase 5** (`≤ t * S.card` flips):
          set CC_all := L' + C'
          set S_cent := CC_all.filter (fun s ↦ SegCross s s(q, q'))
          set S_nc := CC_all.filter (fun s ↦ ¬ SegCross s s(q, q'))
          set U := S_nc + CT'
          set TT_all := TT' + TT₂ + TT₁
          have hCC_all_split : CC_all = S_cent + S_nc := (Multiset.filter_add_not _ CC_all).symm
          have hW₃_rearr : W₃ = U + S_cent + TT_all := by
            rw [hW₃_eq, hW₃'_eq]; dsimp only [U, TT_all]
            have : L' + C' = S_nc + S_cent := hCC_all_split.trans (add_comm S_cent S_nc)
            calc L' + C' + CT' + TT' + (TT₂ + TT₁)
                = (S_nc + S_cent) + CT' + TT' + (TT₂ + TT₁) := by rw [this]
              _ = S_nc + CT' + S_cent + (TT' + TT₂ + TT₁) := by ac_rfl
          rw [hW₃_rearr]
          have hvCC_all : IsValidMultigraph C CC_all := by
            rw [isValidMultigraph_iff]
            refine ⟨hvL'.generalPosition, fun s hs ↦ ?_⟩
            rcases Multiset.mem_add.mp hs with h1 | h2
            · exact ⟨hvL'.not_isDiag h1, fun p hp ↦ hvL'.mem_endpoints h1 hp⟩
            · exact ⟨hvC'.not_isDiag h2, fun p hp ↦ hvC'.mem_endpoints h2 hp⟩
          have hvU : IsValidMultigraph (insert q (insert q' C)) U := by
            rw [isValidMultigraph_iff]
            refine ⟨hgen, fun s hs ↦ ?_⟩
            rcases Multiset.mem_add.mp hs with hnc | hct
            · have hsC := Multiset.mem_of_mem_filter hnc
              exact ⟨hvCC_all.not_isDiag hsC, fun p hp ↦
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hvCC_all.mem_endpoints hsC hp))⟩
            · obtain ⟨q_s, c_s, hqs, hc_s, rfl⟩ := isCTSeg_iff.mp (hCT' s hct)
              refine ⟨Sym2.mk_isDiag_iff.not.mpr (fun h ↦ by
                rcases hqs with rfl | rfl <;> [exact hqC (h ▸ hc_s); exact hq'C (h ▸ hc_s)]),
                fun p hp ↦ ?_⟩
              rcases Sym2.mem_iff.mp hp with rfl | rfl
              · rcases hqs with rfl | rfl <;> simp
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc_s)
          have hU_no : ∀ r ∈ U, ¬ SegCross r s(q, q') ∧ r ≠ s(q, q') := by
            intro r hr
            rcases Multiset.mem_add.mp hr with hnc | hct
            · refine ⟨(Multiset.mem_filter.mp hnc).2, fun h ↦ ?_⟩
              exact hqC (hvCC_all.mem_endpoints (Multiset.mem_of_mem_filter hnc) (by rw [h]; simp))
            · obtain ⟨q_s, c_s, hqs, hc_s, rfl⟩ := isCTSeg_iff.mp (hCT' r hct)
              refine ⟨?_, fun h ↦ ?_⟩
              · rcases hqs with hqs | hqs <;> rw [hqs]
                · exact not_segCross_of_shared_endpoint (p := q) (by simp) (by simp)
                · exact not_segCross_of_shared_endpoint (p := q') (by simp) (by simp)
              · have : c_s ∈ s(q, q') := by rw [← h]; simp
                rcases Sym2.mem_iff.mp this with h1 | h1 <;>
                  [exact hqC (h1 ▸ hc_s); exact hq'C (h1 ▸ hc_s)]
          have hcf_US : CrossingFree (U + S_cent) := by
            have hrew : U + S_cent = L' + C' + CT' := by
              dsimp only [U]
              have : S_nc + S_cent = L' + C' := by rw [add_comm]; exact hCC_all_split.symm
              calc S_nc + CT' + S_cent = (S_nc + S_cent) + CT' := by ac_rfl
                _ = L' + C' + CT' := by rw [this]
            rwa [hrew]
          have hTT_all_is : ∀ s ∈ TT_all, isTTSeg q q' s := fun s hs ↦ by
            rcases Multiset.mem_add.mp hs with h1 | h1
            · rcases Multiset.mem_add.mp h1 with h' | h2
              · exact hTT' s h'
              · exact hTT₂ s h2
            · exact hTT₁ s h1
          have hTT_all_card : TT_all.card ≤ t := by
            dsimp only [TT_all]; simp only [Multiset.card_add]; omega
          exact phase5_TT_loop hconv hq_in hq'_in hqq' hqC hq'C hgen S.card t U S_cent TT_all
            hTT_all_card (by rw [← hW₃_rearr, hcard₃]) hvU hU_no
            (hvCC_all.mono_segments (Multiset.filter_le _ _))
            (fun s hs ↦ (Multiset.mem_filter.mp hs).2) hcf_US hTT_all_is

end Papers.arxiv_2307_00853
