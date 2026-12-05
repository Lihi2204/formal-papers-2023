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

public import Papers.arxiv_2307_00853.RemovalTwoInsideHelpers

import Mathlib.Tactic.Linarith

/-!
# Section 3.3 (Part 2a): Phases 1–2 of Theorem 3.5 (`thm:2InsideR`)

Untangling `CT_pos`, `CT_neg`, and `CC` in at most `3 * d S.card` removal-choice flips while
tracking `CT₁.card + TT₁.card ≤ tSegCount {q, q'} S`.
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### Phases 1–2: Untangling `CT × CT` and `CC × CC` -/

/-- Any flip preserves cardinality and `vertexDegree S q + vertexDegree S q'`. -/
theorem ReachableR.preserve_card_and_degSum_pair {q q' : Point}
    {Q : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)} {k : ℕ}
    (h : ReachableR Q S k) :
    ReachableR (fun W ↦ Q W ∧ W.card = S.card ∧
      vertexDegree W q + vertexDegree W q' = vertexDegree S q + vertexDegree S q') S k := by
  induction h with
  | done hQ => exact ReachableR.done ⟨hQ, rfl, rfl⟩
  | @step S R s₁ s₂ k hS hcr _ ih =>
    refine ReachableR.step hS hcr (fun t₁ t₂ hf ↦ ?_)
    have hcard : (t₁ ::ₘ t₂ ::ₘ R).card = S.card := by
      rw [hS, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons]
    have hdeg_q : vertexDegree (t₁ ::ₘ t₂ ::ₘ R) q = vertexDegree S q := by
      rw [hS]; exact hf.vertexDegree_eq R q
    have hdeg_q' : vertexDegree (t₁ ::ₘ t₂ ::ₘ R) q' = vertexDegree S q' := by
      rw [hS]; exact hf.vertexDegree_eq R q'
    exact (ih t₁ t₂ hf).mono_pred (fun W ⟨hQW, hcW, hdW⟩ ↦ ⟨hQW, by omega, by omega⟩)

/-- Decomposing a valid multigraph `M` on `insert q (insert q' H)` (`H ⊆ C`, `q ≠ q'`,
`q, q' ∉ C`) into `CC + CT + TT` with `CT.card + 2 * TT.card = vertexDegree M q +
vertexDegree M q'`. -/
theorem split_valid_two_pts {C H : Finset Point} (hHC : H ⊆ C)
    {q q' : Point} (hqq' : q ≠ q') (hq_notC : q ∉ C) (hq'_notC : q' ∉ C)
    {M : Multiset (Sym2 Point)} (hv : IsValidMultigraph (insert q (insert q' H)) M) :
    ∃ CC CT TT : Multiset (Sym2 Point),
      M = CC + CT + TT ∧
      IsValidMultigraph H CC ∧
      (∀ s ∈ CT, isCTSeg H q q' s) ∧
      (∀ s ∈ TT, isTTSeg q q' s) ∧
      CT.card + 2 * TT.card = vertexDegree M q + vertexDegree M q' := by
  classical
  set CC := M.filter (fun s ↦ q ∉ s ∧ q' ∉ s)
  set TT := M.filter (fun s ↦ s = s(q, q'))
  set CT := M.filter (fun s ↦ (q ∈ s ∨ q' ∈ s) ∧ s ≠ s(q, q'))
  have hpart : M = CC + CT + TT := by
    ext s
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_filter, Multiset.count_filter,
      Multiset.count_filter]
    by_cases hs : s ∈ M
    · by_cases hq : q ∈ s <;> by_cases hq' : q' ∈ s <;> by_cases htt : s = s(q, q')
      · simp [htt]
      · exfalso; apply htt
        induction s using Sym2.ind with | _ a b =>
        rcases Sym2.mem_iff.mp hq with rfl | rfl <;> rcases Sym2.mem_iff.mp hq' with h1 | h1
        · exact absurd h1 hqq'.symm
        · rw [h1]
        · rw [h1, Sym2.eq_swap]
        · exact absurd h1 hqq'.symm
      · simp [htt]
      · simp [hq, hq', htt]
      · simp [htt]
      · simp [hq, hq', htt]
      · exfalso; rw [htt] at hq; exact hq (by simp)
      · simp [hq, hq', htt]
    · simp [Multiset.count_eq_zero.mpr hs]
  have hvCC : IsValidMultigraph H CC := by
    rw [isValidMultigraph_iff]
    refine ⟨fun L hL T hT hTL ↦ hv.generalPosition L hL T (hT.trans (by
      intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem hx)))) hTL,
      fun s hs ↦ ⟨hv.not_isDiag (Multiset.mem_of_mem_filter hs), fun p hp ↦ ?_⟩⟩
    obtain ⟨hsM, hnq, hnq'⟩ := Multiset.mem_filter.mp hs
    have hpP := hv.mem_endpoints hsM hp
    rcases Finset.mem_insert.mp hpP with rfl | hp'
    · exact absurd hp hnq
    · rcases Finset.mem_insert.mp hp' with rfl | hpH
      · exact absurd hp hnq'
      · exact hpH
  have hCT : ∀ s ∈ CT, isCTSeg H q q' s := by
    intro s hs
    rw [isCTSeg_iff]
    obtain ⟨hsM, hor, hne⟩ := Multiset.mem_filter.mp hs
    induction s using Sym2.ind with | _ a b =>
    have haP := hv.mem_endpoints hsM (p := a) (by simp)
    have hbP := hv.mem_endpoints hsM (p := b) (by simp)
    have hab : a ≠ b := fun h ↦ hv.not_isDiag hsM (Sym2.mk_isDiag_iff.mpr h)
    rcases Finset.mem_insert.mp haP with rfl | ha'
    · rcases Finset.mem_insert.mp hbP with rfl | hb'
      · exact absurd rfl hab
      · rcases Finset.mem_insert.mp hb' with rfl | hbH
        · exact absurd rfl hne
        · exact ⟨a, b, Or.inl rfl, hbH, rfl⟩
    · rcases Finset.mem_insert.mp ha' with rfl | haH
      · rcases Finset.mem_insert.mp hbP with rfl | hb'
        · exact absurd Sym2.eq_swap hne
        · rcases Finset.mem_insert.mp hb' with rfl | hbH
          · exact absurd rfl hab
          · exact ⟨a, b, Or.inr rfl, hbH, rfl⟩
      · rcases Finset.mem_insert.mp hbP with rfl | hb'
        · exact ⟨b, a, Or.inl rfl, haH, Sym2.eq_swap⟩
        · rcases Finset.mem_insert.mp hb' with rfl | hbH
          · exact ⟨b, a, Or.inr rfl, haH, Sym2.eq_swap⟩
          · exfalso
            rcases hor with hq | hq'
            · rcases Sym2.mem_iff.mp hq with rfl | rfl
              · exact hq_notC (hHC haH)
              · exact hq_notC (hHC hbH)
            · rcases Sym2.mem_iff.mp hq' with rfl | rfl
              · exact hq'_notC (hHC haH)
              · exact hq'_notC (hHC hbH)
  have hTT : ∀ s ∈ TT, isTTSeg q q' s := fun s hs ↦
    isTTSeg_iff.mpr (Multiset.mem_filter.mp hs).2
  have hdeg : CT.card + 2 * TT.card = vertexDegree M q + vertexDegree M q' := by
    have hdeg_add : ∀ A B : Multiset (Sym2 Point), ∀ v : Point,
        vertexDegree (A + B) v = vertexDegree A v + vertexDegree B v := fun A B v ↦ by
      simp only [vertexDegree_eq_card_filter, Multiset.filter_add, Multiset.card_add]
    rw [hpart, hdeg_add, hdeg_add, hdeg_add, hdeg_add]
    have hCC_q : vertexDegree CC q = 0 := by
      rw [vertexDegree_eq_card_filter, Multiset.card_eq_zero]
      exact Multiset.filter_eq_nil.mpr (fun s hs ↦ (Multiset.mem_filter.mp hs).2.1)
    have hCC_q' : vertexDegree CC q' = 0 := by
      rw [vertexDegree_eq_card_filter, Multiset.card_eq_zero]
      exact Multiset.filter_eq_nil.mpr (fun s hs ↦ (Multiset.mem_filter.mp hs).2.2)
    have hTT_q : vertexDegree TT q = TT.card := by
      rw [vertexDegree_eq_card_filter]
      congr 1; exact Multiset.filter_eq_self.mpr (fun s hs ↦ by
        rw [isTTSeg_iff.mp (hTT s hs)]; simp)
    have hTT_q' : vertexDegree TT q' = TT.card := by
      rw [vertexDegree_eq_card_filter]
      congr 1; exact Multiset.filter_eq_self.mpr (fun s hs ↦ by
        rw [isTTSeg_iff.mp (hTT s hs)]; simp)
    have hCT_sum : ∀ A : Multiset (Sym2 Point), (∀ s ∈ A, isCTSeg H q q' s) →
        vertexDegree A q + vertexDegree A q' = A.card := by
      intro A hA
      rw [vertexDegree_eq_card_filter, vertexDegree_eq_card_filter]
      induction A using Multiset.induction_on with
      | empty => simp
      | cons s R ih =>
        obtain ⟨q'', c, hq'', hcH, rfl⟩ := isCTSeg_iff.mp (hA s (Multiset.mem_cons_self _ _))
        have hcC : c ∈ C := hHC hcH
        rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.card_cons]
        have hih := ih (fun r hr ↦ hA r (Multiset.mem_cons_of_mem hr))
        rcases hq'' with hq'' | hq''
        · rw [hq'']
          have h1 : q ∈ s(q, c) := by simp
          have h2 : q' ∉ s(q, c) := fun h ↦ by
            rcases Sym2.mem_iff.mp h with h' | h'
            · exact hqq' h'.symm
            · exact hq'_notC (h' ▸ hcC)
          simp only [h1, h2, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add]
          omega
        · rw [hq'']
          have h1 : q ∉ s(q', c) := fun h ↦ by
            rcases Sym2.mem_iff.mp h with h' | h'
            · exact hqq' h'
            · exact hq_notC (h' ▸ hcC)
          have h2 : q' ∈ s(q', c) := by simp
          simp only [h1, h2, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add]
          omega
    have := hCT_sum CT hCT
    omega
  exact ⟨CC, CT, TT, hpart, hvCC, hCT, hTT, hdeg⟩

/-- **Phases 1–2 (`phase12_2InsideR`)**: Starting from any valid multigraph `S` on
`insert q (insert q' C)` (`C` in convex position, `q, q' ∈ convexHull ℝ C \ C`, `q ≠ q'`),
untangles `CT_pos`, `CT_neg`, and `CC` in at most `3 * d S.card` flips, reaching `CC₁ + CT₁ + TT₁`
with `CC₁` crossing-free on `C`, `CT₁` crossing-free `CT`, `TT₁` all `s(q, q')`, and
`CT₁.card + TT₁.card ≤ tSegCount {q, q'} S`. -/
theorem phase12_2InsideR {C : Finset Point} {d : ℕ → ℕ}
    (hd : IsConvexUntangleBoundR d)
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q q' : Point} (hq_in : q ∈ convexHull ℝ (C : Set Point))
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hqq' : q ≠ q')
    (hq_notC : q ∉ C) (hq'_notC : q' ∉ C)
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph (insert q (insert q' C)) S) :
    ReachableR
      (fun W ↦ ∃ CC₁ CT₁ TT₁ : Multiset (Sym2 Point),
        W = CC₁ + CT₁ + TT₁ ∧
        IsValidMultigraph C CC₁ ∧ CrossingFree CC₁ ∧
        (∀ s ∈ CT₁, isCTSeg C q q' s) ∧ CrossingFree CT₁ ∧
        (∀ s ∈ TT₁, isTTSeg q q' s) ∧
        W.card = S.card ∧
        CT₁.card + TT₁.card ≤ tSegCount {q, q'} S)
      S (3 * d S.card) := by
  classical
  obtain ⟨CC₀, CT₀, TT₀, hS_eq, hvCC₀, hCT₀, hTT₀, _⟩ :=
    split_valid_two_pts (Finset.Subset.refl C) hqq' hq_notC hq'_notC hv
  have ht_eq : CT₀.card + TT₀.card = tSegCount {q, q'} S := by
    rw [tSegCount_eq_card_filter, hS_eq, Multiset.filter_add, Multiset.filter_add,
      Multiset.card_add, Multiset.card_add]
    have h1 : (CC₀.filter (fun s ↦ ∃ x ∈ ({q, q'} : Finset Point), x ∈ s)).card = 0 := by
      rw [Multiset.card_eq_zero]
      refine Multiset.filter_eq_nil.mpr (fun s hs ⟨x, hx, hxs⟩ ↦ ?_)
      have hxC := hvCC₀.mem_endpoints hs hxs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hq_notC hxC
      · exact hq'_notC hxC
    have h2 : (CT₀.filter (fun s ↦ ∃ x ∈ ({q, q'} : Finset Point), x ∈ s)).card = CT₀.card := by
      congr 1; refine Multiset.filter_eq_self.mpr (fun s hs ↦ ?_)
      obtain ⟨q'', _, hq'', _, rfl⟩ := isCTSeg_iff.mp (hCT₀ s hs)
      exact ⟨q'', by rcases hq'' with rfl | rfl <;> simp, by simp⟩
    have h3 : (TT₀.filter (fun s ↦ ∃ x ∈ ({q, q'} : Finset Point), x ∈ s)).card = TT₀.card := by
      congr 1; refine Multiset.filter_eq_self.mpr (fun s hs ↦ ?_)
      rw [isTTSeg_iff.mp (hTT₀ s hs)]; exact ⟨q, by simp, by simp⟩
    omega
  set C_pos := C.filter (fun c ↦ 0 < orient q q' c)
  set C_neg := C.filter (fun c ↦ 0 < (-1 : ℝ) * orient q q' c)
  have hC_pos_sub : C_pos ⊆ C := Finset.filter_subset _ _
  have hC_neg_sub : C_neg ⊆ C := Finset.filter_subset _ _
  set CT_pos := CT₀.filter (fun s ↦ ∃ c ∈ C_pos, c ∈ s)
  set CT_neg := CT₀.filter (fun s ↦ ∃ c ∈ C_neg, c ∈ s)
  have hCT₀_split : CT₀ = CT_pos + CT_neg := by
    ext s
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
    by_cases hs : s ∈ CT₀
    · obtain ⟨q'', c, hq'', hcC, rfl⟩ := isCTSeg_iff.mp (hCT₀ s hs)
      have hor_ne : orient q q' c ≠ 0 :=
        orient_ne_zero_of_inAffineGeneralPosition hv.generalPosition
          (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hcC)))
          hqq' (fun h ↦ hq_notC (h ▸ hcC)) (fun h ↦ hq'_notC (h ▸ hcC))
      have hpos_iff : (∃ x ∈ C_pos, x ∈ s(q'', c)) ↔ 0 < orient q q' c := by
        constructor
        · rintro ⟨x, hx, hxs⟩
          have hxC := hC_pos_sub hx
          rcases Sym2.mem_iff.mp hxs with rfl | rfl
          · rcases hq'' with rfl | rfl
            · exact absurd hxC hq_notC
            · exact absurd hxC hq'_notC
          · exact (Finset.mem_filter.mp hx).2
        · intro h; exact ⟨c, Finset.mem_filter.mpr ⟨hcC, h⟩, by simp⟩
      have hneg_iff : (∃ x ∈ C_neg, x ∈ s(q'', c)) ↔ orient q q' c < 0 := by
        constructor
        · rintro ⟨x, hx, hxs⟩
          have hxC := hC_neg_sub hx
          rcases Sym2.mem_iff.mp hxs with rfl | rfl
          · rcases hq'' with rfl | rfl
            · exact absurd hxC hq_notC
            · exact absurd hxC hq'_notC
          · have := (Finset.mem_filter.mp hx).2; linarith
        · intro h; exact ⟨c, Finset.mem_filter.mpr ⟨hcC, by linarith⟩, by simp⟩
      rcases lt_or_gt_of_ne hor_ne with hlt | hgt
      · simp only [show ¬(∃ x ∈ C_pos, x ∈ s(q'', c)) by rw [hpos_iff]; linarith,
          hneg_iff.mpr hlt, ↓reduceIte, zero_add]
      · simp only [hpos_iff.mpr hgt,
          show ¬(∃ x ∈ C_neg, x ∈ s(q'', c)) by rw [hneg_iff]; linarith, ↓reduceIte, add_zero]
    · simp [Multiset.count_eq_zero.mpr hs]
  have hconv_pos : EuclideanGeometry.IsInConvexPosition (insert q (insert q' C_pos)) := by
    have h := isInConvexPosition_half_union hconv hq_in hq'_in hqq' (1 : ℝ)
    have hEq : C_pos = C.filter (fun c ↦ 0 < (1 : ℝ) * orient q q' c) := by
      ext c; simp [C_pos]
    rw [hEq]; exact h
  have hconv_neg : EuclideanGeometry.IsInConvexPosition (insert q (insert q' C_neg)) :=
    isInConvexPosition_half_union hconv hq_in hq'_in hqq' (-1 : ℝ)
  have hgen_sub : ∀ H : Finset Point, H ⊆ C →
      EuclideanSpace.InAffineGeneralPosition ((insert q (insert q' H) : Finset Point) : Set Point)
        :=
    fun H hHC L hL T hT hTL ↦ hv.generalPosition L hL T (hT.trans (by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert] at hx ⊢
      rcases hx with rfl | rfl | hxH
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hHC hxH)))) hTL
  have hv_pos : IsValidMultigraph (insert q (insert q' C_pos)) CT_pos := by
    rw [isValidMultigraph_iff]
    refine ⟨hgen_sub C_pos hC_pos_sub, fun s hs ↦ ?_⟩
    have hs₀ := Multiset.mem_of_mem_filter hs
    refine ⟨hv.not_isDiag (by
        rw [hS_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hs₀)))),
      fun p hp ↦ ?_⟩
    obtain ⟨_, x, hx, hxs⟩ := Multiset.mem_filter.mp hs
    obtain ⟨q'', c, hq'', hcC, rfl⟩ := isCTSeg_iff.mp (hCT₀ s hs₀)
    have hxc : x = c := by
      rcases Sym2.mem_iff.mp hxs with rfl | rfl
      · rcases hq'' with rfl | rfl
        · exact absurd (hC_pos_sub hx) hq_notC
        · exact absurd (hC_pos_sub hx) hq'_notC
      · rfl
    subst hxc
    rcases Sym2.mem_iff.mp hp with rfl | rfl
    · rcases hq'' with rfl | rfl <;> simp
    · simp [hx]
  have hv_neg : IsValidMultigraph (insert q (insert q' C_neg)) CT_neg := by
    rw [isValidMultigraph_iff]
    refine ⟨hgen_sub C_neg hC_neg_sub, fun s hs ↦ ?_⟩
    have hs₀ := Multiset.mem_of_mem_filter hs
    refine ⟨hv.not_isDiag (by
        rw [hS_eq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hs₀)))),
      fun p hp ↦ ?_⟩
    obtain ⟨_, x, hx, hxs⟩ := Multiset.mem_filter.mp hs
    obtain ⟨q'', c, hq'', hcC, rfl⟩ := isCTSeg_iff.mp (hCT₀ s hs₀)
    have hxc : x = c := by
      rcases Sym2.mem_iff.mp hxs with rfl | rfl
      · rcases hq'' with rfl | rfl
        · exact absurd (hC_neg_sub hx) hq_notC
        · exact absurd (hC_neg_sub hx) hq'_notC
      · rfl
    subst hxc
    rcases Sym2.mem_iff.mp hp with rfl | rfl
    · rcases hq'' with rfl | rfl <;> simp
    · simp [hx]
  have hcard_pos : CT_pos.card ≤ S.card := by
    rw [hS_eq, hCT₀_split]; simp only [Multiset.card_add]; omega
  have hcard_neg : CT_neg.card ≤ S.card := by
    rw [hS_eq, hCT₀_split]; simp only [Multiset.card_add]; omega
  have hdeg_ct_only : ∀ (M : Multiset (Sym2 Point)), (∀ s ∈ M, isCTSeg C q q' s) →
      vertexDegree M q + vertexDegree M q' = M.card := by
    intro M hM
    rw [vertexDegree_eq_card_filter, vertexDegree_eq_card_filter]
    induction M using Multiset.induction_on with
    | empty => simp
    | cons s R ih =>
      obtain ⟨q'', c, hq'', hcC, rfl⟩ := isCTSeg_iff.mp (hM s (Multiset.mem_cons_self _ _))
      rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.card_cons]
      have hih := ih (fun r hr ↦ hM r (Multiset.mem_cons_of_mem hr))
      rcases hq'' with hq'' | hq''
      · rw [hq'']
        have h1 : q ∈ s(q, c) := by simp
        have h2 : q' ∉ s(q, c) := fun h ↦ by
          rcases Sym2.mem_iff.mp h with h' | h'
          · exact hqq' h'.symm
          · exact hq'_notC (h' ▸ hcC)
        simp only [h1, h2, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add]; omega
      · rw [hq'']
        have h1 : q ∉ s(q', c) := fun h ↦ by
          rcases Sym2.mem_iff.mp h with h' | h'
          · exact hqq' h'
          · exact hq_notC (h' ▸ hcC)
        have h2 : q' ∈ s(q', c) := by simp
        simp only [h1, h2, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add]; omega
  have h1a := ((hd.untangleR hconv_pos hv_pos hcard_pos).and_valid hv_pos)
    |>.preserve_card_and_degSum_pair (q := q) (q' := q')
  have h1b := ((hd.untangleR hconv_neg hv_neg hcard_neg).and_valid hv_neg)
    |>.preserve_card_and_degSum_pair (q := q) (q' := q')
  have hS_rearr : S = CT_pos + (CT_neg + (CC₀ + TT₀)) := by
    rw [hS_eq, hCT₀_split]; ac_rfl
  suffices hgoal : ∀ M : Multiset (Sym2 Point), M = CT_pos + (CT_neg + (CC₀ + TT₀)) →
      ReachableR
        (fun W ↦ ∃ CC₁ CT₁ TT₁ : Multiset (Sym2 Point),
          W = CC₁ + CT₁ + TT₁ ∧
          IsValidMultigraph C CC₁ ∧ CrossingFree CC₁ ∧
          (∀ s ∈ CT₁, isCTSeg C q q' s) ∧ CrossingFree CT₁ ∧
          (∀ s ∈ TT₁, isTTSeg q q' s) ∧
          W.card = S.card ∧
          CT₁.card + TT₁.card ≤ tSegCount {q, q'} S)
        M (d S.card + (d S.card + d S.card)) by
    rw [show 3 * d S.card = d S.card + (d S.card + d S.card) by omega]
    exact hgoal S hS_rearr
  rintro M rfl
  refine (h1a.add_right (U := CT_neg + (CC₀ + TT₀))).trans (fun W₁ hW₁ ↦ ?_)
  obtain ⟨M_pos, hW₁_eq, ⟨hcf_p, hv_p⟩, hcard_p, hdeg_p⟩ := hW₁
  rw [hW₁_eq, show M_pos + (CT_neg + (CC₀ + TT₀)) = CT_neg + (M_pos + CC₀ + TT₀) by ac_rfl]
  refine (h1b.add_right (U := M_pos + CC₀ + TT₀)).trans (fun W₂ hW₂ ↦ ?_)
  obtain ⟨M_neg, hW₂_eq, ⟨hcf_n, hv_n⟩, hcard_n, hdeg_n⟩ := hW₂
  obtain ⟨CC_p, CT_p, TT_p, hMp, hvCC_p, hCT_p, hTT_p, hdeg_Mp⟩ :=
    split_valid_two_pts hC_pos_sub hqq' hq_notC hq'_notC hv_p
  obtain ⟨CC_n, CT_n, TT_n, hMn, hvCC_n, hCT_n, hTT_n, hdeg_Mn⟩ :=
    split_valid_two_pts hC_neg_sub hqq' hq_notC hq'_notC hv_n
  set CC_all := CC_p + CC_n + CC₀
  set CT₁ := CT_p + CT_n
  set TT₁ := TT_p + TT_n + TT₀
  have hW₂_split : W₂ = CC_all + (CT₁ + TT₁) := by
    rw [hW₂_eq, hMp, hMn]; dsimp only [CC_all, CT₁, TT₁]; ac_rfl
  have hvCC_all : IsValidMultigraph C CC_all := by
    rw [isValidMultigraph_iff]
    refine ⟨hvCC₀.generalPosition, fun s hs ↦ ?_⟩
    rcases Multiset.mem_add.mp hs with h1 | h0
    · rcases Multiset.mem_add.mp h1 with hp | hn
      · exact ⟨hvCC_p.not_isDiag hp, fun x hx ↦ hC_pos_sub (hvCC_p.mem_endpoints hp hx)⟩
      · exact ⟨hvCC_n.not_isDiag hn, fun x hx ↦ hC_neg_sub (hvCC_n.mem_endpoints hn hx)⟩
    · exact ⟨hvCC₀.not_isDiag h0, fun x hx ↦ hvCC₀.mem_endpoints h0 hx⟩
  have hW₂_card : W₂.card = S.card := by
    rw [hW₂_eq, hS_eq, hCT₀_split]
    simp only [Multiset.card_add]; omega
  have hCC_all_card : CC_all.card ≤ S.card := by
    rw [← hW₂_card, hW₂_split]; exact Multiset.card_le_card (Multiset.le_add_right _ _)
  have hcf_CT₁ : CrossingFree CT₁ := by
    rw [crossingFree_iff]
    intro s₁ hs₁ s₂ hs₂ hcr
    have hno_cross_pn : ∀ a b : Sym2 Point, a ∈ CT_p → b ∈ CT_n → ¬ SegCross a b := by
      intro a b ha hb hcab
      obtain ⟨q₁, c₁, hq₁, hc₁, rfl⟩ := isCTSeg_iff.mp (hCT_p a ha)
      obtain ⟨q₂, c₂, hq₂, hc₂, rfl⟩ := isCTSeg_iff.mp (hCT_n b hb)
      obtain ⟨t, u, ht0, ht1, hu0, hu1, hm_eq⟩ := ((segCross_mk ..).mp hcab).exists_inter_params
      have h1 := congrArg (orient q q') hm_eq
      rw [orient_affine_comb, orient_affine_comb] at h1
      have hq₁0 : orient q q' q₁ = 0 := by
        rcases hq₁ with hq₁ | hq₁ <;> rw [hq₁]
        · exact orient_self_left q q'
        · exact orient_self_right q q'
      have hq₂0 : orient q q' q₂ = 0 := by
        rcases hq₂ with hq₂ | hq₂ <;> rw [hq₂]
        · exact orient_self_left q q'
        · exact orient_self_right q q'
      rw [hq₁0, hq₂0, mul_zero, mul_zero, zero_add, zero_add] at h1
      have hc₁_pos : 0 < orient q q' c₁ := (Finset.mem_filter.mp hc₁).2
      have hc₂_neg : orient q q' c₂ < 0 := by have := (Finset.mem_filter.mp hc₂).2; linarith
      nlinarith
    have hcf_CTp : CrossingFree CT_p := hcf_p.mono (by
      rw [hMp]; exact (Multiset.le_add_left _ _).trans (Multiset.le_add_right _ _))
    have hcf_CTn : CrossingFree CT_n := hcf_n.mono (by
      rw [hMn]; exact (Multiset.le_add_left _ _).trans (Multiset.le_add_right _ _))
    rcases Multiset.mem_add.mp hs₁ with h1p | h1n <;>
      rcases Multiset.mem_add.mp hs₂ with h2p | h2n
    · exact crossingFree_iff.mp hcf_CTp _ h1p _ h2p hcr
    · exact hno_cross_pn _ _ h1p h2n hcr
    · exact hno_cross_pn _ _ h2p h1n hcr.symm
    · exact crossingFree_iff.mp hcf_CTn _ h1n _ h2n hcr
  have hCT₁_isCT : ∀ s ∈ CT₁, isCTSeg C q q' s := fun s hs ↦ by
    rw [isCTSeg_iff]
    rcases Multiset.mem_add.mp hs with hp | hn
    · obtain ⟨q'', c, hq'', hc, rfl⟩ := isCTSeg_iff.mp (hCT_p s hp)
      exact ⟨q'', c, hq'', hC_pos_sub hc, rfl⟩
    · obtain ⟨q'', c, hq'', hc, rfl⟩ := isCTSeg_iff.mp (hCT_n s hn)
      exact ⟨q'', c, hq'', hC_neg_sub hc, rfl⟩
  have hTT₁_isTT : ∀ s ∈ TT₁, isTTSeg q q' s := fun s hs ↦ by
    rcases Multiset.mem_add.mp hs with h1 | h0
    · rcases Multiset.mem_add.mp h1 with hp | hn
      · exact hTT_p s hp
      · exact hTT_n s hn
    · exact hTT₀ s h0
  have hdeg_pos_init : vertexDegree CT_pos q + vertexDegree CT_pos q' = CT_pos.card :=
    hdeg_ct_only CT_pos (fun s hs ↦ hCT₀ s (Multiset.mem_of_mem_filter hs))
  have hdeg_neg_init : vertexDegree CT_neg q + vertexDegree CT_neg q' = CT_neg.card :=
    hdeg_ct_only CT_neg (fun s hs ↦ hCT₀ s (Multiset.mem_of_mem_filter hs))
  have ht_bound : CT₁.card + TT₁.card ≤ tSegCount {q, q'} S := by
    have hct_split : CT₀.card = CT_pos.card + CT_neg.card := by
      rw [hCT₀_split, Multiset.card_add]
    dsimp only [CT₁, TT₁]
    simp only [Multiset.card_add]
    omega
  rw [hW₂_split]
  have h2 := ((hd.untangleR hconv hvCC_all hCC_all_card).and_valid hvCC_all)
    |>.preserve_card_and_degSum_pair (q := q) (q' := q')
  exact (h2.add_right (U := CT₁ + TT₁)).mono_pred
    (fun W ⟨CC₁, hW, ⟨hcf₁, hv₁⟩, hcard₁, _⟩ ↦
      ⟨CC₁, CT₁, TT₁, by rw [hW, ← add_assoc], hv₁, hcf₁, hCT₁_isCT, hcf_CT₁, hTT₁_isTT, by
        have h1 : W.card = CC₁.card + (CT₁ + TT₁).card := by rw [hW, Multiset.card_add]
        have h2' : S.card = CC_all.card + (CT₁ + TT₁).card := by
          rw [← hW₂_card, hW₂_split, Multiset.card_add]
        omega,
        ht_bound⟩)

end Papers.arxiv_2307_00853
