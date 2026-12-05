/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josua Illian, Li Li, "Gr\"obner bases for
   bipartite determinantal ideals", arXiv:2305.01724 (v3), https://arxiv.org/abs/2305.01724v3, DOI:
   https://doi.org/10.1080/00927872.2024.2372686. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01724.DefectTransplant
public import Papers.arxiv_2305_01724.SPairQuotient

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Violation Criterion and Leading Terms of `P(M, N)`

Violation-based leading-term analysis of `P(M, N)` for a sink-source minor pair `(M, N)` under any
consistent lexicographic order `lexOrder ord`, corresponding to `arXiv:2305.01724v3`
(`main.tex`), Sections 2.5–2.6.

## Main declarations and source correspondence

*  → `MinorPair.actPt_ne_self_of_sigma`, `MinorPair.actPt_ne_self_of_tau`.
*  → `MinorPair.largerImage`.
*  → `MinorPair.L_exp_eq_lcmExp_iff`, `MinorPair.L_poly_eq_lcm_iff`,
  `MinorPair.hasStrictPointViolation_iff_exists_L_exp_gt`,
  `MinorPair.hasStrictViolation_minorM_minorN_iff`.
*  → `MinorPair.coeff_P_rowQuot_lcmExp`, `MinorPair.coeff_P_colQuot_lcmExp`,
  `MinorPair.P_MN_support_subset`, `MinorPair.coeff_P_MN_lcmExp`.
*  → `MinorPair.hasSufficientlySmallLeadingTerms_of_not_hasStrictViolation`,
  `MinorPair.hasSPolynomialChain_of_not_hasStrictViolation`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_01724

open MvPolynomial Finset
open scoped MonomialOrder

namespace MinorPair

/-! ### Section 1: Consistency and coordinate-order helpers -/

private theorem pt_lt_iff (mp : MinorPair) {a b : Fin mp.l} :
    mp.ord.lt (mp.pt a) (mp.pt b) ↔ a < b := by
  let _ := mp.ord; exact StrictMono.lt_iff_lt (f := mp.pt) mp.pt_strictMono
private theorem pt_le_iff (mp : MinorPair) {a b : Fin mp.l} :
    mp.ord.le (mp.pt a) (mp.pt b) ↔ a ≤ b := by
  let _ := mp.ord; rw [← not_lt, ← not_lt, mp.pt_lt_iff]
private theorem mem_S_M_or_S_N (mp : MinorPair) (i : Fin mp.l) : i ∈ mp.S_M ∨ i ∈ mp.S_N := by
  simpa [Finset.mem_union] using (mp.S_M_union_S_N ▸ Finset.mem_univ i : i ∈ mp.S_M ∪ mp.S_N)

private theorem lex_le_of_not_lt {α β : Type*} [LinearOrder α] [LinearOrder β]
    {a₁ a₂ : α} {b₁ b₂ : β} :
    ¬ (a₂ < a₁ ∨ (a₂ = a₁ ∧ b₂ < b₁)) ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ ≤ b₂) :=
  ⟨fun h ↦ (lt_trichotomy a₁ a₂).elim Or.inl fun h2 ↦ h2.elim
    (fun heq ↦ Or.inr ⟨heq, not_lt.mp fun hc ↦ h (Or.inr ⟨heq.symm, hc⟩)⟩)
    (fun hgt ↦ (h (Or.inl hgt)).elim),
   fun h1 h2 ↦ h1.elim (fun hlt ↦ h2.elim (lt_asymm hlt) fun h ↦ ne_of_lt hlt h.1.symm)
    fun ⟨heq, hle⟩ ↦ h2.elim (fun hgt ↦ ne_of_lt hgt heq.symm) fun h ↦ not_lt_of_ge hle h.2⟩

private theorem ord_lt_iff_of_tgt_row_eq (mp : MinorPair)
    {p q : LatticePoint mp.Q mp.m} (hp : mp.Q.tgt p.page = mp.γ₁)
    (hq : mp.Q.tgt q.page = mp.γ₁) (hrow : p.row.val = q.row.val) :
    mp.ord.lt p q ↔ p.page < q.page ∨ (p.page = q.page ∧ p.col.val < q.col.val) := by
  let _ := mp.ord
  obtain ⟨⟨r₁, c₁⟩, h1⟩ := (mem_range_phi_iff mp.Q mp.m mp.γ₁ p).mpr (by simp [mp.hγ₁, hp])
  obtain ⟨⟨r₂, c₂⟩, h2⟩ := (mem_range_phi_iff mp.Q mp.m mp.γ₁ q).mpr (by simp [mp.hγ₁, hq])
  have hr : r₁ = r₂ := (rowIdxSinkIso mp.Q mp.m mp.hγ₁).injective <| Fin.ext <| by
    rw [← row_val_phiSink mp.hγ₁ r₁ c₁, ← row_val_phiSink mp.hγ₁ r₂ c₂, h1, h2, hrow]
  subst hr; subst h1; subst h2
  rw [StrictMono.lt_iff_lt (f := fun c ↦ phi mp.Q mp.m mp.γ₁ (r₁, c)) ((mp.hord mp.γ₁).1 r₁),
    ← (colIdxSinkIso mp.Q mp.m mp.hγ₁).lt_iff_lt, SinkColIdx.lt_iff,
    col_val_phiSink mp.hγ₁, col_val_phiSink mp.hγ₁, page_phiSink mp.hγ₁, page_phiSink mp.hγ₁,
    (inArrows mp.Q mp.γ₁).lt_iff_lt, (inArrows mp.Q mp.γ₁).injective.eq_iff]
private theorem ord_le_iff_of_tgt_row_eq (mp : MinorPair)
    {p q : LatticePoint mp.Q mp.m} (hp : mp.Q.tgt p.page = mp.γ₁)
    (hq : mp.Q.tgt q.page = mp.γ₁) (hrow : p.row.val = q.row.val) :
    mp.ord.le p q ↔ p.page < q.page ∨ (p.page = q.page ∧ p.col.val ≤ q.col.val) := by
  let _ := mp.ord
  rw [← not_lt, mp.ord_lt_iff_of_tgt_row_eq hq hp hrow.symm]; exact lex_le_of_not_lt

private theorem ord_lt_iff_of_src_col_eq (mp : MinorPair)
    {p q : LatticePoint mp.Q mp.m} (hp : mp.Q.src p.page = mp.γ₂)
    (hq : mp.Q.src q.page = mp.γ₂) (hcol : p.col.val = q.col.val) :
    mp.ord.lt p q ↔ p.page < q.page ∨ (p.page = q.page ∧ p.row.val < q.row.val) := by
  let _ := mp.ord
  obtain ⟨⟨r₁, c₁⟩, h1⟩ := (mem_range_phi_iff mp.Q mp.m mp.γ₂ p).mpr (by simp [mp.hγ₂, hp])
  obtain ⟨⟨r₂, c₂⟩, h2⟩ := (mem_range_phi_iff mp.Q mp.m mp.γ₂ q).mpr (by simp [mp.hγ₂, hq])
  have hc : c₁ = c₂ := (colIdxSourceIso mp.Q mp.m mp.hγ₂).injective <| Fin.ext <| by
    rw [← col_val_phiSource mp.hγ₂ r₁ c₁, ← col_val_phiSource mp.hγ₂ r₂ c₂, h1, h2, hcol]
  subst hc; subst h1; subst h2
  rw [StrictMono.lt_iff_lt (f := fun r ↦ phi mp.Q mp.m mp.γ₂ (r, c₁))
      (fun _ _ h ↦ (mp.hord mp.γ₂).2 _ _ c₁ h),
    ← (rowIdxSourceIso mp.Q mp.m mp.hγ₂).lt_iff_lt, SourceRowIdx.lt_iff,
    row_val_phiSource mp.hγ₂, row_val_phiSource mp.hγ₂, page_phiSource mp.hγ₂,
    page_phiSource mp.hγ₂, (outArrows mp.Q mp.γ₂).lt_iff_lt,
    (outArrows mp.Q mp.γ₂).injective.eq_iff]
private theorem ord_le_iff_of_src_col_eq (mp : MinorPair)
    {p q : LatticePoint mp.Q mp.m} (hp : mp.Q.src p.page = mp.γ₂)
    (hq : mp.Q.src q.page = mp.γ₂) (hcol : p.col.val = q.col.val) :
    mp.ord.le p q ↔ p.page < q.page ∨ (p.page = q.page ∧ p.row.val ≤ q.row.val) := by
  let _ := mp.ord
  rw [← not_lt, mp.ord_lt_iff_of_src_col_eq hq hp hcol.symm]; exact lex_le_of_not_lt

private theorem ord_le_of_same_page (mp : MinorPair) {p q : LatticePoint mp.Q mp.m}
    (hpage : p.page = q.page) (hrow : p.row.val ≤ q.row.val) (hcol : p.col.val ≤ q.col.val) :
    mp.ord.le p q := by
  let γ := mp.Q.tgt p.page; have hγ : mp.Q.isSink γ = true := mp.Q.tgt_is_sink p.page
  obtain ⟨⟨r₁, c₁⟩, h1⟩ :=
    (mem_range_phi_iff mp.Q mp.m γ p).mpr (by simp only [hγ, ↓reduceIte]; rfl)
  obtain ⟨⟨r₂, c₂⟩, h2⟩ := (mem_range_phi_iff mp.Q mp.m γ q).mpr
    (by simp only [hγ, ↓reduceIte]; exact congrArg mp.Q.tgt hpage.symm)
  have hr : r₁ ≤ r₂ := by
    rw [← (rowIdxSinkIso mp.Q mp.m hγ).le_iff_le, Fin.le_def,
      ← row_val_phiSink hγ r₁ c₁, ← row_val_phiSink hγ r₂ c₂, h1, h2]; exact hrow
  have har : (colIdxSinkIso mp.Q mp.m hγ c₁).arrowIdx =
      (colIdxSinkIso mp.Q mp.m hγ c₂).arrowIdx := (inArrows mp.Q γ).injective <| by
    rw [← page_phiSink hγ r₁ c₁, ← page_phiSink hγ r₂ c₂, h1, h2, hpage]
  have hc : c₁ ≤ c₂ := by
    rw [← (colIdxSinkIso mp.Q mp.m hγ).le_iff_le, ← not_lt, SinkColIdx.lt_iff]
    rw [← h1, ← h2, col_val_phiSink hγ, col_val_phiSink hγ] at hcol
    exact fun h ↦ h.elim (fun hlt ↦ lt_irrefl _ (har ▸ hlt)) fun h ↦ not_lt_of_ge hcol h.2
  rw [← h1, ← h2]; exact (mp.hord γ).le_of_le_le hr hc
private theorem ord_lt_of_same_page (mp : MinorPair) {p q : LatticePoint mp.Q mp.m}
    (hpage : p.page = q.page) (hrow : p.row.val ≤ q.row.val) (hcol : p.col.val ≤ q.col.val)
    (hstrict : p.row.val < q.row.val ∨ p.col.val < q.col.val) : mp.ord.lt p q := by
  let _ := mp.ord
  exact lt_of_le_of_ne (mp.ord_le_of_same_page hpage hrow hcol) fun heq ↦
    hstrict.elim (fun hr ↦ ne_of_lt hr (congrArg (fun x ↦ x.row.val) heq))
      (fun hc ↦ ne_of_lt hc (congrArg (fun x ↦ x.col.val) heq))
private theorem ord_lt_of_page_lt_row_le (mp : MinorPair) {p q : LatticePoint mp.Q mp.m}
    (hp : mp.Q.tgt p.page = mp.γ₁) (hq : mp.Q.tgt q.page = mp.γ₁)
    (hpage : p.page < q.page) (hrow : p.row.val ≤ q.row.val) : mp.ord.lt p q := by
  let _ := mp.ord; let w : LatticePoint mp.Q mp.m := ⟨p.page, q.row.cast (by rw [hq, hp]), p.col⟩
  exact lt_of_le_of_lt (mp.ord_le_of_same_page (p := p) (q := w) rfl hrow le_rfl)
    ((mp.ord_lt_iff_of_tgt_row_eq (p := w) (q := q) hp hq rfl).mpr (Or.inl hpage))
private theorem ord_lt_of_page_lt_col_le (mp : MinorPair) {p q : LatticePoint mp.Q mp.m}
    (hp : mp.Q.src p.page = mp.γ₂) (hq : mp.Q.src q.page = mp.γ₂)
    (hpage : p.page < q.page) (hcol : p.col.val ≤ q.col.val) : mp.ord.lt p q := by
  let _ := mp.ord; let w : LatticePoint mp.Q mp.m := ⟨p.page, p.row, q.col.cast (by rw [hq, hp])⟩
  exact lt_of_le_of_lt (mp.ord_le_of_same_page (p := p) (q := w) rfl le_rfl hcol)
    ((mp.ord_lt_iff_of_src_col_eq (p := w) (q := q) hp hq rfl).mpr (Or.inl hpage))

private theorem S_M_lt_iff_row (mp : MinorPair) {a b : Fin mp.l}
    (ha : a ∈ mp.S_M) (hb : b ∈ mp.S_M) : a < b ↔ (mp.pt a).row.val < (mp.pt b).row.val := by
  obtain ⟨t₁, rfl⟩ := mp.exists_embM_eq ha; obtain ⟨t₂, rfl⟩ := mp.exists_embM_eq hb
  rw [mp.embM.lt_iff_lt, mp.pt_embM, mp.pt_embM, row_val_phiSink mp.hγ₁, row_val_phiSink mp.hγ₁,
    ← Fin.lt_def, (rowIdxSinkIso mp.Q mp.m mp.hγ₁).lt_iff_lt, mp.hrowsM.lt_iff_lt]
private theorem S_M_lt_iff_page_col (mp : MinorPair) {a b : Fin mp.l}
    (ha : a ∈ mp.S_M) (hb : b ∈ mp.S_M) :
    a < b ↔ (mp.pt a).page < (mp.pt b).page ∨
      ((mp.pt a).page = (mp.pt b).page ∧ (mp.pt a).col.val < (mp.pt b).col.val) := by
  obtain ⟨t₁, rfl⟩ := mp.exists_embM_eq ha; obtain ⟨t₂, rfl⟩ := mp.exists_embM_eq hb
  rw [mp.embM.lt_iff_lt, ← mp.hcolsM.lt_iff_lt, ← (colIdxSinkIso mp.Q mp.m mp.hγ₁).lt_iff_lt,
    SinkColIdx.lt_iff, mp.pt_embM, mp.pt_embM, col_val_phiSink mp.hγ₁, col_val_phiSink mp.hγ₁,
    page_phiSink mp.hγ₁, page_phiSink mp.hγ₁, (inArrows mp.Q mp.γ₁).lt_iff_lt,
    (inArrows mp.Q mp.γ₁).injective.eq_iff]
private theorem S_N_lt_iff_col (mp : MinorPair) {a b : Fin mp.l}
    (ha : a ∈ mp.S_N) (hb : b ∈ mp.S_N) : a < b ↔ (mp.pt a).col.val < (mp.pt b).col.val := by
  obtain ⟨t₁, rfl⟩ := mp.exists_embN_eq ha; obtain ⟨t₂, rfl⟩ := mp.exists_embN_eq hb
  rw [mp.embN.lt_iff_lt, mp.pt_embN, mp.pt_embN, col_val_phiSource mp.hγ₂,
    col_val_phiSource mp.hγ₂, ← Fin.lt_def, (colIdxSourceIso mp.Q mp.m mp.hγ₂).lt_iff_lt,
    mp.hcolsN.lt_iff_lt]
private theorem S_N_lt_iff_page_row (mp : MinorPair) {a b : Fin mp.l}
    (ha : a ∈ mp.S_N) (hb : b ∈ mp.S_N) :
    a < b ↔ (mp.pt a).page < (mp.pt b).page ∨
      ((mp.pt a).page = (mp.pt b).page ∧ (mp.pt a).row.val < (mp.pt b).row.val) := by
  obtain ⟨t₁, rfl⟩ := mp.exists_embN_eq ha; obtain ⟨t₂, rfl⟩ := mp.exists_embN_eq hb
  rw [mp.embN.lt_iff_lt, ← mp.hrowsN.lt_iff_lt, ← (rowIdxSourceIso mp.Q mp.m mp.hγ₂).lt_iff_lt,
    SourceRowIdx.lt_iff, mp.pt_embN, mp.pt_embN, row_val_phiSource mp.hγ₂,
    row_val_phiSource mp.hγ₂, page_phiSource mp.hγ₂, page_phiSource mp.hγ₂,
    (outArrows mp.Q mp.γ₂).lt_iff_lt, (outArrows mp.Q mp.γ₂).injective.eq_iff]

private theorem S_M_page_le (mp : MinorPair) {a b : Fin mp.l}
    (ha : a ∈ mp.S_M) (hb : b ∈ mp.S_M) (hab : a ≤ b) : (mp.pt a).page ≤ (mp.pt b).page :=
  hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    ((mp.S_M_lt_iff_page_col ha hb).mp hlt).elim le_of_lt (fun h ↦ h.1.le)
private theorem S_N_page_le (mp : MinorPair) {a b : Fin mp.l}
    (ha : a ∈ mp.S_N) (hb : b ∈ mp.S_N) (hab : a ≤ b) : (mp.pt a).page ≤ (mp.pt b).page :=
  hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    ((mp.S_N_lt_iff_page_row ha hb).mp hlt).elim le_of_lt (fun h ↦ h.1.le)
private theorem S_M_page_between (mp : MinorPair) {a b c : Fin mp.l} {r : Fin mp.Q.numArrows}
    (ha : a ∈ mp.S_M) (hb : b ∈ mp.S_M) (hc : c ∈ mp.S_M) (hab : a ≤ b) (hbc : b ≤ c)
    (har : (mp.pt a).page = r) (hcr : (mp.pt c).page = r) : (mp.pt b).page = r :=
  le_antisymm (hcr ▸ mp.S_M_page_le hb hc hbc) (har ▸ mp.S_M_page_le ha hb hab)
private theorem S_N_page_between (mp : MinorPair) {a b c : Fin mp.l} {r : Fin mp.Q.numArrows}
    (ha : a ∈ mp.S_N) (hb : b ∈ mp.S_N) (hc : c ∈ mp.S_N) (hab : a ≤ b) (hbc : b ≤ c)
    (har : (mp.pt a).page = r) (hcr : (mp.pt c).page = r) : (mp.pt b).page = r :=
  le_antisymm (hcr ▸ mp.S_N_page_le hb hc hbc) (har ▸ mp.S_N_page_le ha hb hab)
private theorem S_M_col_lt (mp : MinorPair) {a b : Fin mp.l}
    (ha : a ∈ mp.S_M) (hb : b ∈ mp.S_M) (hab : a < b) (hp : (mp.pt a).page = (mp.pt b).page) :
    (mp.pt a).col.val < (mp.pt b).col.val :=
  (((mp.S_M_lt_iff_page_col ha hb).mp hab).resolve_left (hp ▸ lt_irrefl _)).2
private theorem S_N_row_lt (mp : MinorPair) {a b : Fin mp.l}
    (ha : a ∈ mp.S_N) (hb : b ∈ mp.S_N) (hab : a < b) (hp : (mp.pt a).page = (mp.pt b).page) :
    (mp.pt a).row.val < (mp.pt b).row.val :=
  (((mp.S_N_lt_iff_page_row ha hb).mp hab).resolve_left (hp ▸ lt_irrefl _)).2

private theorem mk_strict_viol (mp : MinorPair) {a b c : Fin mp.l}
    (ha : a ∈ mp.S_M) (hb : b ∈ mp.S_N) (hcM : c ∈ mp.S_M) (hcN : c ∈ mp.S_N)
    (hp1 : (mp.pt a).page = (mp.pt b).page) (hp2 : (mp.pt b).page = (mp.pt c).page)
    (hr1 : (mp.pt a).row.val < (mp.pt b).row.val) (hr2 : (mp.pt b).row.val < (mp.pt c).row.val)
    (hc1 : (mp.pt b).col.val < (mp.pt a).col.val) (hc2 : (mp.pt a).col.val < (mp.pt c).col.val) :
    HasStrictPointViolation mp.ptsM mp.ptsN :=
  ⟨mp.pt a, (mp.mem_S_M_iff _).mp ha, mp.pt b, (mp.mem_S_N_iff _).mp hb, mp.pt c,
    Finset.mem_inter.mpr ⟨(mp.mem_S_M_iff _).mp hcM, (mp.mem_S_N_iff _).mp hcN⟩,
    hp1, hp2, hr1, hr2, hc1, hc2⟩

/-! ### Section 2: Non-fixed points and larger images -/

/-- If `p_i` is not fixed by `(σ, τ)`, then `p_{σ(i)}` is not fixed by `(σ, τ)` either. -/
theorem actPt_ne_self_of_sigma (mp : MinorPair) {σ : mp.symM} {τ : mp.symN} {i : Fin mp.l}
    (h : mp.actPt σ τ i ≠ mp.pt i) : mp.actPt σ τ (σ.1 i) ≠ mp.pt (σ.1 i) := fun hfix ↦
  h ((σ.1.injective ((mp.actPt_fixed_iff σ τ (σ.1 i)).mp hfix).1) ▸ hfix)

/-- If `p_i` is not fixed by `(σ, τ)`, then `p_{τ(i)}` is not fixed by `(σ, τ)` either. -/
theorem actPt_ne_self_of_tau (mp : MinorPair) {σ : mp.symM} {τ : mp.symN} {i : Fin mp.l}
    (h : mp.actPt σ τ i ≠ mp.pt i) : mp.actPt σ τ (τ.1 i) ≠ mp.pt (τ.1 i) := fun hfix ↦
  h ((τ.1.injective ((mp.actPt_fixed_iff σ τ (τ.1 i)).mp hfix).2) ▸ hfix)

/-- Geometry of an image `(σ, τ) p_i` strictly larger (smaller under `ord`) than `p_i` and weakly
larger than the largest non-fixed point `p_{k_hat}`: `i ∈ S_M ∩ S_N`, `p_{σ(i)}`, `p_{τ(i)}`, `p_i`
share the same page, and `p_{σ(i)}`, `p_{τ(i)}` sit northwest of `p_i` with `p_{σ(i)}` weakly
northeast of `p_{τ(i)}`. -/
theorem largerImage (mp : MinorPair) {σ : mp.symM} {τ : mp.symN} {k_hat i : Fin mp.l}
    (hk_min : ∀ j < k_hat, mp.actPt σ τ j = mp.pt j)
    (hgt : mp.ord.lt (mp.actPt σ τ i) (mp.pt i))
    (hge : mp.ord.le (mp.actPt σ τ i) (mp.pt k_hat)) :
    (i ∈ mp.S_M ∩ mp.S_N ∧ σ.1 i ∈ mp.S_M ∧ τ.1 i ∈ mp.S_N) ∧
      ((mp.pt (σ.1 i)).page = (mp.pt i).page ∧ (mp.pt (τ.1 i)).page = (mp.pt i).page) ∧
      ((mp.pt (σ.1 i)).row.val ≤ (mp.pt (τ.1 i)).row.val ∧
        (mp.pt (τ.1 i)).row.val < (mp.pt i).row.val ∧
        (mp.pt (τ.1 i)).col.val ≤ (mp.pt (σ.1 i)).col.val ∧
        (mp.pt (σ.1 i)).col.val < (mp.pt i).col.val) := by
  let _ := mp.ord; have hne : mp.actPt σ τ i ≠ mp.pt i := ne_of_lt hgt
  have hle_σ : mp.ord.le (mp.actPt σ τ i) (mp.pt (σ.1 i)) := le_trans hge <| mp.pt_le_iff.mpr <|
    not_lt.mp fun hlt ↦ mp.actPt_ne_self_of_sigma hne (hk_min _ hlt)
  have hle_τ : mp.ord.le (mp.actPt σ τ i) (mp.pt (τ.1 i)) := le_trans hge <| mp.pt_le_iff.mpr <|
    not_lt.mp fun hlt ↦ mp.actPt_ne_self_of_tau hne (hk_min _ hlt)
  have hsouth : (mp.pt i).page < (mp.pt (τ.1 i)).page ∨ ((mp.pt i).page = (mp.pt (τ.1 i)).page ∧
      (mp.pt (σ.1 i)).row.val ≤ (mp.pt (τ.1 i)).row.val) := by
    by_cases hiN : i ∈ mp.S_N
    · exact (mp.ord_le_iff_of_src_col_eq (p := mp.actPt σ τ i) (q := mp.pt (τ.1 i))
        (mp.src_page_of_mem_S_N hiN) (mp.src_page_of_mem_S_N (mp.symN_mem_S_N τ hiN)) rfl).mp hle_τ
    · have hτi : τ.1 i = i := τ.2 i hiN
      exact Or.inr ⟨by rw [hτi], not_lt.mp fun hlt ↦ not_lt_of_ge hle_τ <| mp.ord_lt_of_same_page
        (p := mp.pt (τ.1 i)) (q := mp.actPt σ τ i) (by rw [actPt_page, hτi]) hlt.le
        (by rw [actPt_col_val]) (Or.inl hlt)⟩
  have heast : (mp.pt i).page < (mp.pt (σ.1 i)).page ∨ ((mp.pt i).page = (mp.pt (σ.1 i)).page ∧
      (mp.pt (τ.1 i)).col.val ≤ (mp.pt (σ.1 i)).col.val) := by
    by_cases hiM : i ∈ mp.S_M
    · exact (mp.ord_le_iff_of_tgt_row_eq (p := mp.actPt σ τ i) (q := mp.pt (σ.1 i))
        (mp.tgt_page_of_mem_S_M hiM) (mp.tgt_page_of_mem_S_M (mp.symM_mem_S_M σ hiM)) rfl).mp hle_σ
    · have hσi : σ.1 i = i := σ.2 i hiM
      exact Or.inr ⟨by rw [hσi], not_lt.mp fun hlt ↦ not_lt_of_ge hle_σ <| mp.ord_lt_of_same_page
        (p := mp.pt (σ.1 i)) (q := mp.actPt σ τ i) (by rw [actPt_page, hσi]) (by rw [actPt_row_val])
        hlt.le (Or.inr hlt)⟩
  have hiM : i ∈ mp.S_M := by
    by_contra hnotM; have hiN := (mp.mem_S_M_or_S_N i).resolve_left hnotM
    have hσi : σ.1 i = i := σ.2 i hnotM
    have hcol_le : (mp.pt (τ.1 i)).col.val ≤ (mp.pt i).col.val := by
      rw [hσi] at heast; exact (heast.resolve_left (lt_irrefl _)).2
    have hτ_lt := (mp.S_N_lt_iff_col (mp.symN_mem_S_N τ hiN) hiN).mpr <|
      lt_of_le_of_ne hcol_le fun heq ↦ hne ((mp.actPt_fixed_iff σ τ i).mpr
        ⟨hσi, mp.col_injOn_S_N (mp.symN_mem_S_N τ hiN) hiN heq⟩)
    rw [hσi] at hsouth
    exact lex_le_of_not_lt.mpr hsouth
      ((mp.S_N_lt_iff_page_row (mp.symN_mem_S_N τ hiN) hiN).mp hτ_lt)
  have hiN : i ∈ mp.S_N := by
    by_contra hnotN; have hτi : τ.1 i = i := τ.2 i hnotN
    have hrow_le : (mp.pt (σ.1 i)).row.val ≤ (mp.pt i).row.val := by
      rw [hτi] at hsouth; exact (hsouth.resolve_left (lt_irrefl _)).2
    have hσ_lt := (mp.S_M_lt_iff_row (mp.symM_mem_S_M σ hiM) hiM).mpr <|
      lt_of_le_of_ne hrow_le fun heq ↦ hne ((mp.actPt_fixed_iff σ τ i).mpr
        ⟨mp.row_injOn_S_M (mp.symM_mem_S_M σ hiM) hiM heq, hτi⟩)
    rw [hτi] at heast
    exact lex_le_of_not_lt.mpr heast ((mp.S_M_lt_iff_page_col (mp.symM_mem_S_M σ hiM) hiM).mp hσ_lt)
  have hσM := mp.symM_mem_S_M σ hiM; have hτN := mp.symN_mem_S_N τ hiN
  have hpage_σ : (mp.pt (σ.1 i)).page = (mp.pt i).page :=
    (heast.resolve_left fun hp ↦ by
      have hr := (mp.S_M_lt_iff_row hiM hσM).mp ((mp.S_M_lt_iff_page_col hiM hσM).mpr (Or.inl hp))
      have hc : (mp.pt (τ.1 i)).col.val < (mp.pt i).col.val := lt_of_not_ge fun h ↦
        not_lt_of_ge (mp.ord_le_of_same_page (p := mp.pt i) (q := mp.actPt σ τ i) rfl hr.le h) hgt
      exact lex_le_of_not_lt.mpr (hsouth.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, le_trans hr.le h2⟩)
        ((mp.S_N_lt_iff_page_row hτN hiN).mp ((mp.S_N_lt_iff_col hτN hiN).mpr hc))).1.symm
  have hpage_τ : (mp.pt (τ.1 i)).page = (mp.pt i).page :=
    (hsouth.resolve_left fun hp ↦ by
      have hc := (mp.S_N_lt_iff_col hiN hτN).mp ((mp.S_N_lt_iff_page_row hiN hτN).mpr (Or.inl hp))
      have hr : (mp.pt (σ.1 i)).row.val < (mp.pt i).row.val := lt_of_not_ge fun h ↦
        not_lt_of_ge (mp.ord_le_of_same_page (p := mp.pt i) (q := mp.actPt σ τ i) rfl h hc.le) hgt
      exact lex_le_of_not_lt.mpr (heast.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, le_trans hc.le h2⟩)
        ((mp.S_M_lt_iff_page_col hσM hiM).mp ((mp.S_M_lt_iff_row hσM hiM).mpr hr))).1.symm
  have hrow_στ := (hsouth.resolve_left (by rw [hpage_τ]; exact lt_irrefl _)).2
  have hcol_τσ := (heast.resolve_left (by rw [hpage_σ]; exact lt_irrefl _)).2
  have hrow_τi : (mp.pt (τ.1 i)).row.val < (mp.pt i).row.val := by
    rcases lt_trichotomy (mp.pt (τ.1 i)).row.val (mp.pt i).row.val with hlt | heq | hgt_r
    · exact hlt
    · exfalso; have hτi := mp.page_row_injOn_S_N hτN hiN hpage_τ heq
      refine hne ((mp.actPt_fixed_iff σ τ i).mpr ⟨?_, hτi⟩)
      exact (lt_trichotomy (σ.1 i) i).elim (fun h ↦ by
          rw [hτi] at hcol_τσ; exact (not_lt_of_ge hcol_τσ (mp.S_M_col_lt hσM hiM h hpage_σ)).elim)
        fun h ↦ h.elim id fun h ↦ by
          rw [hτi] at hrow_στ; exact (not_lt_of_ge hrow_στ ((mp.S_M_lt_iff_row hiM hσM).mp h)).elim
    · exfalso
      have hc := (mp.S_N_lt_iff_col hiN hτN).mp
        ((mp.S_N_lt_iff_page_row hiN hτN).mpr (Or.inr ⟨hpage_τ.symm, hgt_r⟩))
      have hr := (mp.S_M_lt_iff_row hiM hσM).mp
        ((mp.S_M_lt_iff_page_col hiM hσM).mpr (Or.inr ⟨hpage_σ.symm, lt_of_lt_of_le hc hcol_τσ⟩))
      exact lt_asymm hgt (mp.ord_lt_of_same_page (p := mp.pt i) (q := mp.actPt σ τ i) rfl
        hr.le hc.le (Or.inl hr))
  have hcol_σi : (mp.pt (σ.1 i)).col.val < (mp.pt i).col.val := by
    rcases lt_trichotomy (mp.pt (σ.1 i)).col.val (mp.pt i).col.val with hlt | heq | hgt_c
    · exact hlt
    · exfalso; have hσi := mp.page_col_injOn_S_M hσM hiM hpage_σ heq
      refine hne ((mp.actPt_fixed_iff σ τ i).mpr ⟨hσi, ?_⟩)
      exact (lt_trichotomy (τ.1 i) i).elim (fun h ↦ by
          rw [hσi] at hrow_στ; exact (not_lt_of_ge hrow_στ (mp.S_N_row_lt hτN hiN h hpage_τ)).elim)
        fun h ↦ h.elim id fun h ↦ by
          rw [hσi] at hcol_τσ; exact (not_lt_of_ge hcol_τσ ((mp.S_N_lt_iff_col hiN hτN).mp h)).elim
    · exfalso
      have hr := (mp.S_M_lt_iff_row hiM hσM).mp
        ((mp.S_M_lt_iff_page_col hiM hσM).mpr (Or.inr ⟨hpage_σ.symm, hgt_c⟩))
      have hc := (mp.S_N_lt_iff_col hiN hτN).mp
        ((mp.S_N_lt_iff_page_row hiN hτN).mpr (Or.inr ⟨hpage_τ.symm, lt_of_lt_of_le hr hrow_στ⟩))
      exact lt_asymm hgt (mp.ord_lt_of_same_page (p := mp.pt i) (q := mp.actPt σ τ i) rfl
        hr.le hc.le (Or.inl hr))
  exact ⟨⟨Finset.mem_inter.mpr ⟨hiM, hiN⟩, hσM, hτN⟩, ⟨hpage_σ, hpage_τ⟩,
    ⟨hrow_στ, hrow_τi, hcol_τσ, hcol_σi⟩⟩

/-! ### Section 3: Characterization of `L(σ, τ) = L` (Proposition  (a)) -/

private theorem preimage_of_mem_inter (mp : MinorPair) {σ : mp.symM} {τ : mp.symN}
    {i d : Fin mp.l} (hi : i ∈ mp.S_M ∩ mp.S_N) (hd : mp.actPt σ τ d = mp.pt i) :
    d ∈ mp.S_M ∩ mp.S_N ∧ (mp.pt d).page = (mp.pt i).page ∧ σ.1 d = i ∧ τ.1 d = i := by
  have ⟨hiM, hiN⟩ := Finset.mem_inter.mp hi
  have hpage : (mp.pt d).page = (mp.pt i).page := by
    simpa [actPt_page] using congrArg LatticePoint.page hd
  have hrow : (mp.pt (σ.1 d)).row.val = (mp.pt i).row.val := by
    simpa [actPt_row_val] using congrArg (fun x ↦ x.row.val) hd
  have hcol : (mp.pt (τ.1 d)).col.val = (mp.pt i).col.val := by
    simpa [actPt_col_val] using congrArg (fun x ↦ x.col.val) hd
  have hdM : d ∈ mp.S_M := by
    by_contra hnotM; rw [σ.2 d hnotM] at hrow
    exact hnotM ((mp.page_row_injOn_S_N ((mp.mem_S_M_or_S_N d).resolve_left hnotM)
      hiN hpage hrow) ▸ hiM)
  have hdN : d ∈ mp.S_N := by
    by_contra hnotN; rw [τ.2 d hnotN] at hcol
    exact hnotN ((mp.page_col_injOn_S_M hdM hiM hpage hcol) ▸ hiN)
  exact ⟨Finset.mem_inter.mpr ⟨hdM, hdN⟩, hpage,
    mp.row_injOn_S_M (mp.symM_mem_S_M σ hdM) hiM hrow,
    mp.col_injOn_S_N (mp.symN_mem_S_N τ hdN) hiN hcol⟩

private theorem swap_mem_incidSubgroup (mp : MinorPair) {i d : Fin mp.l}
    (hi : i ∈ mp.S_M ∩ mp.S_N) (hd : d ∈ mp.S_M ∩ mp.S_N)
    (hpage : (mp.pt d).page = (mp.pt i).page) : Equiv.swap i d ∈ mp.incidSubgroup :=
  ⟨fun _ hj ↦ Equiv.swap_apply_of_ne_of_ne (fun h ↦ hj (h ▸ hi)) (fun h ↦ hj (h ▸ hd)), fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · rw [Equiv.swap_apply_left, hpage]
    · rcases eq_or_ne j d with rfl | hjd
      · rw [Equiv.swap_apply_right, hpage]
      · rw [Equiv.swap_apply_of_ne_of_ne hji hjd]⟩

private theorem L_exp_mul_swap (mp : MinorPair) (σ : mp.symM) (τ : mp.symN)
    {π : Equiv.Perm (Fin mp.l)} (hπ : π ∈ mp.incidSubgroup) :
    mp.L_exp (σ * ⟨π, mp.incidSubgroup_le_symM hπ⟩) (τ * ⟨π, mp.incidSubgroup_le_symN hπ⟩) =
      mp.L_exp σ τ := by
  rw [L_exp_def, L_exp_def]
  exact Fintype.sum_equiv π _ _ fun i ↦ congrArg (fun x ↦ Finsupp.single x 1)
    (LatticePoint.ext_val (by rw [actPt_page, actPt_page]; exact (hπ.2 i).symm) rfl rfl)

private theorem exists_actPt_eq_of_L_exp_eq (mp : MinorPair) {σ : mp.symM} {τ : mp.symN}
    (hL : mp.L_exp σ τ = mp.lcmExp) (i : Fin mp.l) :
    ∃ d : Fin mp.l, mp.actPt σ τ d = mp.pt i := by
  have hpos : 0 < mp.L_exp σ τ (mp.pt i) := by
    rw [hL, lcmExp_def, Finset.sum_apply']
    exact lt_of_lt_of_le (by simp) (Finset.single_le_sum
      (f := fun j ↦ Finsupp.single (mp.pt j) 1 (mp.pt i)) (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
  rw [L_exp_def, Finset.sum_apply'] at hpos
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact ⟨d, by by_contra hne; exact hd (Finsupp.single_eq_of_ne (Ne.symm hne))⟩

private theorem mem_diagH_of_L_exp_eq (mp : MinorPair) :
    ∀ n : ℕ, ∀ (σ : mp.symM) (τ : mp.symN),
      (Finset.univ.filter fun j : Fin mp.l ↦ mp.actPt σ τ j ≠ mp.pt j).card = n →
      mp.L_exp σ τ = mp.lcmExp → (σ, τ) ∈ mp.diagH := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ τ hcard hL
    let U : Finset (Fin mp.l) := Finset.univ.filter fun j ↦ mp.actPt σ τ j ≠ mp.pt j
    by_cases hU : U.Nonempty
    · let k_hat : Fin mp.l := U.min' hU
      have hk_min : ∀ j < k_hat, mp.actPt σ τ j = mp.pt j := fun j hj ↦ by
        by_contra hnf; exact not_lt_of_ge (U.min'_le j (mem_filter.mpr ⟨mem_univ j, hnf⟩)) hj
      obtain ⟨d₀, hd₀⟩ := mp.exists_actPt_eq_of_L_exp_eq hL k_hat
      have hk_nf : mp.actPt σ τ k_hat ≠ mp.pt k_hat := (mem_filter.mp (U.min'_mem hU)).2
      have hd₀_ne : d₀ ≠ k_hat := fun heq ↦ hk_nf (heq ▸ hd₀)
      have hd₀_U : d₀ ∈ U := mem_filter.mpr ⟨mem_univ d₀, fun h ↦
        hd₀_ne (mp.pt_injective (h.symm.trans hd₀))⟩
      have hd₀_inter : d₀ ∈ mp.S_M ∩ mp.S_N := (mp.largerImage hk_min
        (hd₀.symm ▸ mp.pt_strictMono (lt_of_le_of_ne (U.min'_le d₀ hd₀_U) hd₀_ne.symm))
        (hd₀.symm ▸ mp.ord.le_refl _)).1.1
      obtain ⟨d₁, hd₁⟩ := mp.exists_actPt_eq_of_L_exp_eq hL d₀
      obtain ⟨hd₁_inter, hpage, hσd₁, hτd₁⟩ := mp.preimage_of_mem_inter hd₀_inter hd₁
      have hπ := mp.swap_mem_incidSubgroup hd₀_inter hd₁_inter hpage
      let πM : mp.symM := ⟨Equiv.swap d₀ d₁, mp.incidSubgroup_le_symM hπ⟩
      let πN : mp.symN := ⟨Equiv.swap d₀ d₁, mp.incidSubgroup_le_symN hπ⟩
      let U' := Finset.univ.filter fun j : Fin mp.l ↦ mp.actPt (σ * πM) (τ * πN) j ≠ mp.pt j
      have hd₀_fix' : mp.actPt (σ * πM) (τ * πN) d₀ = mp.pt d₀ :=
        (mp.actPt_fixed_iff _ _ d₀).mpr ⟨by simp [πM, hσd₁], by simp [πN, hτd₁]⟩
      have hsub : U' ⊆ U.erase d₀ := fun j hj ↦ by
        have hj' := (mem_filter.mp hj).2; have hjd₀ : j ≠ d₀ := fun h ↦ hj' (h ▸ hd₀_fix')
        refine mem_erase.mpr ⟨hjd₀, mem_filter.mpr ⟨mem_univ j, ?_⟩⟩
        rcases eq_or_ne j d₁ with rfl | hjd₁
        · intro hfix; exact (mem_filter.mp hd₀_U).2
            ((hσd₁.symm.trans ((mp.actPt_fixed_iff σ τ j).mp hfix).1) ▸ hfix)
        · intro hfix; have ⟨hσj, hτj⟩ := (mp.actPt_fixed_iff σ τ j).mp hfix
          exact hj' ((mp.actPt_fixed_iff _ _ j).mpr
            ⟨by simp [πM, Equiv.swap_apply_of_ne_of_ne hjd₀ hjd₁, hσj],
             by simp [πN, Equiv.swap_apply_of_ne_of_ne hjd₀ hjd₁, hτj]⟩)
      have hmem' := ih U'.card
        (hcard ▸ lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem hd₀_U))
        (σ * πM) (τ * πN) rfl ((mp.L_exp_mul_swap σ τ hπ).trans hL)
      have hmul : (σ, τ) = (σ * πM, τ * πN) * (πM, πN)⁻¹ :=
        Prod.ext (mul_inv_cancel_right σ πM).symm (mul_inv_cancel_right τ πN).symm
      rw [hmul]; exact mp.diagH.mul_mem hmem' (mp.diagH.inv_mem ⟨Equiv.swap d₀ d₁, hπ, rfl, rfl⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      have hfix : ∀ j : Fin mp.l, mp.actPt σ τ j = mp.pt j := fun j ↦ by
        by_contra hnf; exact notMem_empty j (hU ▸ mem_filter.mpr ⟨mem_univ j, hnf⟩)
      rw [show σ = 1 from Subtype.ext <| Equiv.Perm.ext fun j ↦
          ((mp.actPt_fixed_iff _ _ j).mp (hfix j)).1,
        show τ = 1 from Subtype.ext <| Equiv.Perm.ext fun j ↦
          ((mp.actPt_fixed_iff _ _ j).mp (hfix j)).2]
      exact mp.diagH.one_mem

/-- Characterization of `L_exp σ τ = lcmExp`: equality holds iff `(σ, τ)` belongs to the diagonal
incidence subgroup `H`. -/
theorem L_exp_eq_lcmExp_iff (mp : MinorPair) (σ : mp.symM) (τ : mp.symN) :
    mp.L_exp σ τ = mp.lcmExp ↔ (σ, τ) ∈ mp.diagH := by
  refine ⟨mp.mem_diagH_of_L_exp_eq _ σ τ rfl, fun h ↦ ?_⟩
  have hrel : (((σ, τ) : mp.symM × mp.symN) : (mp.symM × mp.symN) ⧸ mp.diagH) =
      ((1, 1) : mp.symM × mp.symN) := QuotientGroup.eq.mpr (by simpa using mp.diagH.inv_mem h)
  rw [mp.L_exp_eq_of_leftRel hrel, L_exp_def, lcmExp_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [actPt_one_one]

/-- Monomial form of `L_exp_eq_lcmExp_iff` over any nontrivial commutative ring `K`. -/
theorem L_poly_eq_lcm_iff (mp : MinorPair) (K : Type*) [CommRing K] [Nontrivial K]
    (σ : mp.symM) (τ : mp.symN) :
    mp.L_poly K σ τ = monomial mp.lcmExp 1 ↔ (σ, τ) ∈ mp.diagH := by
  rw [mp.L_poly_eq_monomial K σ τ, MvPolynomial.monomial_left_inj (one_ne_zero : (1 : K) ≠ 0),
    mp.L_exp_eq_lcmExp_iff]

/-! ### Section 4: Strict violations and `L ≺ L(σ, τ)` (Proposition  (b)) -/

private theorem exists_L_exp_gt_of_hasStrictPointViolation (mp : MinorPair)
    (h : HasStrictPointViolation mp.ptsM mp.ptsN) :
    ∃ (σ : mp.symM) (τ : mp.symN), mp.lcmExp ≺[lexOrder mp.ord] mp.L_exp σ τ := by
  let _ := mp.ord
  rcases h with ⟨p_i, hiM_p, p_j, hjN_p, p_k, hk_p, hp_ij, hp_jk, hr_ij, hr_jk, hc_ji, hc_ik⟩
  obtain ⟨i, rfl⟩ := (mp.mem_ptsL_iff_exists_pt p_i).mp (Finset.mem_union_left _ hiM_p)
  obtain ⟨j, rfl⟩ := (mp.mem_ptsL_iff_exists_pt p_j).mp (Finset.mem_union_right _ hjN_p)
  obtain ⟨k, rfl⟩ := (mp.mem_ptsL_iff_exists_pt p_k).mp
    (Finset.mem_union_left _ (Finset.mem_inter.mp hk_p).1)
  have hiM := (mp.mem_S_M_iff i).mpr hiM_p; have hjN := (mp.mem_S_N_iff j).mpr hjN_p
  have hkM := (mp.mem_S_M_iff k).mpr (Finset.mem_inter.mp hk_p).1
  have hkN := (mp.mem_S_N_iff k).mpr (Finset.mem_inter.mp hk_p).2
  have hik : i ≠ k := fun h ↦ lt_irrefl _ (h ▸ lt_trans hr_ij hr_jk)
  have hjk : j ≠ k := fun h ↦ lt_irrefl _ (h ▸ hr_jk)
  have hij : i ≠ j := fun h ↦ lt_irrefl _ (h ▸ hr_ij)
  let σ : mp.symM := ⟨Equiv.swap i k, fun t ht ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ ht (h ▸ hiM)) (fun h ↦ ht (h ▸ hkM))⟩
  let τ : mp.symN := ⟨Equiv.swap j k, fun t ht ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ ht (h ▸ hjN)) (fun h ↦ ht (h ▸ hkN))⟩
  refine ⟨σ, τ, ?_⟩
  let qstar := mp.actPt σ τ k
  have hq_row : qstar.row.val = (mp.pt i).row.val := by
    rw [actPt_row_val]; dsimp [σ]; rw [Equiv.swap_apply_right]
  have hq_col : qstar.col.val = (mp.pt j).col.val := by
    rw [actPt_col_val]; dsimp [τ]; rw [Equiv.swap_apply_right]
  have hp_ik : (mp.pt i).page = (mp.pt k).page := hp_ij.trans hp_jk
  have hq_lt_i : mp.ord.lt qstar (mp.pt i) := mp.ord_lt_of_same_page hp_ik.symm
    (hq_row ▸ le_rfl) (hq_col ▸ hc_ji.le) (Or.inr (hq_col ▸ hc_ji))
  have hq_lt_j : mp.ord.lt qstar (mp.pt j) := mp.ord_lt_of_same_page hp_jk.symm
    (hq_row ▸ hr_ij.le) (hq_col ▸ le_rfl) (Or.inl (hq_row ▸ hr_ij))
  have hq_lt_k : mp.ord.lt qstar (mp.pt k) := mp.ord_lt_of_same_page rfl
    (hq_row ▸ (lt_trans hr_ij hr_jk).le) (hq_col ▸ (lt_trans hc_ji hc_ik).le)
    (Or.inl (hq_row ▸ lt_trans hr_ij hr_jk))
  have hq_lt_ai : mp.ord.lt qstar (mp.actPt σ τ i) := by
    have h1 : (mp.actPt σ τ i).row.val = (mp.pt k).row.val := by
      rw [actPt_row_val]; dsimp [σ]; rw [Equiv.swap_apply_left]
    have h2 : (mp.actPt σ τ i).col.val = (mp.pt i).col.val := by
      rw [actPt_col_val]; dsimp [τ]; rw [Equiv.swap_apply_of_ne_of_ne hij hik]
    exact mp.ord_lt_of_same_page hp_ik.symm (by rw [hq_row, h1]; exact (lt_trans hr_ij hr_jk).le)
      (by rw [hq_col, h2]; exact hc_ji.le) (Or.inr (by rw [hq_col, h2]; exact hc_ji))
  have hq_lt_aj : mp.ord.lt qstar (mp.actPt σ τ j) := by
    have h1 : (mp.actPt σ τ j).row.val = (mp.pt j).row.val := by
      rw [actPt_row_val]; dsimp [σ]; rw [Equiv.swap_apply_of_ne_of_ne hij.symm hjk]
    have h2 : (mp.actPt σ τ j).col.val = (mp.pt k).col.val := by
      rw [actPt_col_val]; dsimp [τ]; rw [Equiv.swap_apply_left]
    exact mp.ord_lt_of_same_page hp_jk.symm (by rw [hq_row, h1]; exact hr_ij.le)
      (by rw [hq_col, h2]; exact (lt_trans hc_ji hc_ik).le)
      (Or.inl (by rw [hq_row, h1]; exact hr_ij))
  have hfix : ∀ t : Fin mp.l, t ≠ i → t ≠ j → t ≠ k → mp.actPt σ τ t = mp.pt t :=
    fun t hti htj htk ↦ (mp.actPt_fixed_iff σ τ t).mpr
      ⟨Equiv.swap_apply_of_ne_of_ne hti htk, Equiv.swap_apply_of_ne_of_ne htj htk⟩
  rw [lexOrder_lt_iff]; refine ⟨qstar, fun y hy ↦ ?_, ?_⟩
  · rw [lcmExp_def, L_exp_def, Finset.sum_apply', Finset.sum_apply']
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases eq_or_ne t i with rfl | hti
    · rw [Finsupp.single_eq_of_ne (ne_of_lt (lt_trans hy hq_lt_i)),
        Finsupp.single_eq_of_ne (ne_of_lt (lt_trans hy hq_lt_ai))]
    · rcases eq_or_ne t j with rfl | htj
      · rw [Finsupp.single_eq_of_ne (ne_of_lt (lt_trans hy hq_lt_j)),
          Finsupp.single_eq_of_ne (ne_of_lt (lt_trans hy hq_lt_aj))]
      · rcases eq_or_ne t k with rfl | htk
        · rw [Finsupp.single_eq_of_ne (ne_of_lt (lt_trans hy hq_lt_k)),
            Finsupp.single_eq_of_ne (ne_of_lt hy)]
        · rw [hfix t hti htj htk]
  · rw [lcmExp_def, L_exp_def, Finset.sum_apply', Finset.sum_apply']
    refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨k, Finset.mem_univ k, by
      rw [Finsupp.single_eq_of_ne (ne_of_lt hq_lt_k), Finsupp.single_eq_same]
      exact Nat.zero_lt_one⟩
    rcases eq_or_ne t i with rfl | hti
    · rw [Finsupp.single_eq_of_ne (ne_of_lt hq_lt_i)]; exact Nat.zero_le _
    · rcases eq_or_ne t j with rfl | htj
      · rw [Finsupp.single_eq_of_ne (ne_of_lt hq_lt_j)]; exact Nat.zero_le _
      · rcases eq_or_ne t k with rfl | htk
        · rw [Finsupp.single_eq_of_ne (ne_of_lt hq_lt_k)]; exact Nat.zero_le _
        · rw [hfix t hti htj htk]

private noncomputable def sortPerm (mp : MinorPair) (σ : mp.symM) (τ : mp.symN) :
    Equiv.Perm (Fin mp.l) :=
  Tuple.sort (fun i : Fin mp.l ↦ (⟨mp.actPt σ τ i⟩ : WithVarOrder mp.ord))
private theorem sortPerm_monotone (mp : MinorPair) (σ : mp.symM) (τ : mp.symN) :
    ∀ ⦃a b : Fin mp.l⦄, a ≤ b →
      mp.ord.le (mp.actPt σ τ (mp.sortPerm σ τ a)) (mp.actPt σ τ (mp.sortPerm σ τ b)) :=
  fun _ _ hab ↦ Tuple.monotone_sort
    (fun i : Fin mp.l ↦ (⟨mp.actPt σ τ i⟩ : WithVarOrder mp.ord)) hab

private theorem lcmExp_lt_L_exp_iff_sorted (mp : MinorPair) (σ : mp.symM) (τ : mp.symN) :
    mp.lcmExp ≺[lexOrder mp.ord] mp.L_exp σ τ ↔
      ∃ j : Fin mp.l,
        (∀ t < j, mp.actPt σ τ (mp.sortPerm σ τ t) = mp.pt t) ∧
          mp.ord.lt (mp.actPt σ τ (mp.sortPerm σ τ j)) (mp.pt j) := by
  let _ := mp.ord
  let q : Fin mp.l → LatticePoint mp.Q mp.m := fun i ↦ mp.actPt σ τ (mp.sortPerm σ τ i)
  have hsum_q : mp.L_exp σ τ = ∑ t : Fin mp.l, Finsupp.single (q t) 1 := by
    rw [L_exp_def]; exact (Fintype.sum_equiv (mp.sortPerm σ τ) _ _ fun _ ↦ rfl).symm
  have hdir : ∀ (f g : Fin mp.l → LatticePoint mp.Q mp.m),
      (∀ ⦃a b : Fin mp.l⦄, a ≤ b → mp.ord.le (f a) (f b)) →
      (∀ ⦃a b : Fin mp.l⦄, a ≤ b → mp.ord.le (g a) (g b)) →
      ∀ j : Fin mp.l, (∀ t < j, f t = g t) → mp.ord.lt (g j) (f j) →
      (∑ t : Fin mp.l, Finsupp.single (f t) 1) ≺[lexOrder mp.ord]
        (∑ t : Fin mp.l, Finsupp.single (g t) 1) := by
    intro f g hf hg j heq hlt; rw [lexOrder_lt_iff]; refine ⟨g j, fun y hy ↦ ?_, ?_⟩
    · rw [Finset.sum_apply', Finset.sum_apply']
      refine Finset.sum_congr rfl fun t _ ↦ (lt_or_ge t j).elim (fun ht ↦ by rw [heq t ht])
        fun ht ↦ by
          rw [Finsupp.single_eq_of_ne (ne_of_lt (lt_of_lt_of_le (lt_trans hy hlt) (hf ht))),
            Finsupp.single_eq_of_ne (ne_of_lt (lt_of_lt_of_le hy (hg ht)))]
    · rw [Finset.sum_apply', Finset.sum_apply']
      refine Finset.sum_lt_sum (fun t _ ↦ (lt_or_ge t j).elim (fun ht ↦ by rw [heq t ht])
        fun ht ↦ by
          rw [Finsupp.single_eq_of_ne (ne_of_lt (lt_of_lt_of_le hlt (hf ht)))]; exact Nat.zero_le _)
        ⟨j, Finset.mem_univ j, by
          rw [Finsupp.single_eq_of_ne (ne_of_lt hlt), Finsupp.single_eq_same]
          exact Nat.zero_lt_one⟩
  have hpt_mono : ∀ ⦃a b : Fin mp.l⦄, a ≤ b → mp.ord.le (mp.pt a) (mp.pt b) :=
    fun _ _ h ↦ mp.pt_le_iff.mpr h
  constructor
  · intro hlt
    have hne_q : ∃ t : Fin mp.l, q t ≠ mp.pt t := by
      by_contra hall; push Not at hall
      have heq : mp.lcmExp = mp.L_exp σ τ := by
        rw [lcmExp_def, hsum_q]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hall t]
      exact lt_irrefl _ (heq ▸ hlt)
    let S := Finset.univ.filter fun t : Fin mp.l ↦ q t ≠ mp.pt t
    have hS : S.Nonempty := let ⟨t, ht⟩ := hne_q; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    let j := S.min' hS; have hj_ne : q j ≠ mp.pt j := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hj_eq : ∀ t < j, q t = mp.pt t := fun t ht ↦ by
      by_contra hne
      exact not_lt_of_ge (S.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)) ht
    refine ⟨j, hj_eq, (lt_trichotomy (q j) (mp.pt j)).elim id fun h ↦ h.elim (absurd · hj_ne)
      fun h3 ↦ (lt_asymm hlt (by
        rw [hsum_q, lcmExp_def]
        exact hdir q mp.pt (mp.sortPerm_monotone σ τ) hpt_mono j hj_eq h3)).elim⟩
  · rintro ⟨j, hj_eq, hj_lt⟩; rw [lcmExp_def, hsum_q]
    exact hdir mp.pt q hpt_mono (mp.sortPerm_monotone σ τ) j (fun t ht ↦ (hj_eq t ht).symm) hj_lt

private def deleteFinEmb {k : ℕ} (t₀ : Fin k) : Fin (k - 1) ↪o Fin k :=
  (Fin.succAboveOrderEmb (t₀.cast (Nat.sub_add_cancel t₀.pos).symm)).trans
    (Fin.castOrderIso (Nat.sub_add_cancel t₀.pos)).toOrderEmbedding
private theorem deleteFinEmb_ne {k : ℕ} (t₀ : Fin k) (j : Fin (k - 1)) :
    deleteFinEmb t₀ j ≠ t₀ := fun heq ↦
  Fin.succAbove_ne (t₀.cast (Nat.sub_add_cancel t₀.pos).symm) j
    (Fin.ext (by simpa [deleteFinEmb] using congrArg Fin.val heq))
private theorem exists_deleteFinEmb_eq {k : ℕ} {t₀ t : Fin k} (hne : t ≠ t₀) :
    ∃ j : Fin (k - 1), deleteFinEmb t₀ j = t := by
  have hk := Nat.sub_add_cancel t₀.pos
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (show t.cast hk.symm ≠ t₀.cast hk.symm from
    fun h ↦ hne (by simpa using congrArg (Fin.cast hk) h))
  exact ⟨j, by simpa [deleteFinEmb] using congrArg (Fin.cast hk) hj⟩

private theorem exists_deleteMinorData {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ}
    {γ : Fin Q.numVertices} {k : ℕ}
    {rows : Fin k → RowIdx Q m γ} {cols : Fin k → ColIdx Q m γ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) (p : LatticePoint Q m) :
    ∃ (k' : ℕ) (rows' : Fin k' → RowIdx Q m γ) (cols' : Fin k' → ColIdx Q m γ),
      StrictMono rows' ∧ StrictMono cols' ∧
        Finset.univ.image (fun t ↦ phi Q m γ (rows' t, cols' t)) =
          (Finset.univ.image fun t ↦ phi Q m γ (rows t, cols t)).erase p := by
  by_cases hp : ∃ t₀ : Fin k, phi Q m γ (rows t₀, cols t₀) = p
  · obtain ⟨t₀, rfl⟩ := hp; let e := deleteFinEmb t₀
    refine ⟨k - 1, rows ∘ e, cols ∘ e, hrows.comp e.strictMono, hcols.comp e.strictMono, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Function.comp_apply]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨fun h ↦ deleteFinEmb_ne t₀ j
      (hrows.injective (Prod.ext_iff.mp (phi_injective Q m γ (hj.trans h))).1), e j, hj⟩,
      fun ⟨hne, t, ht⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := exists_deleteFinEmb_eq (fun h : t = t₀ ↦ hne (by rw [← ht, h]))
    exact ⟨j, ht⟩
  · exact ⟨k, rows, cols, hrows, hcols, (Finset.erase_eq_of_notMem (by
      simpa [Finset.mem_image] using hp)).symm⟩

private theorem deleteMinorPair_step (mp : MinorPair) {σ : mp.symM} {τ : mp.symN}
    {i : Fin mp.l} (hfix : mp.actPt σ τ i = mp.pt i)
    (hno : ¬ HasStrictPointViolation mp.ptsM mp.ptsN)
    (hlt : mp.lcmExp ≺[lexOrder mp.ord] mp.L_exp σ τ) :
    ∃ (mp' : MinorPair) (σ' : mp'.symM) (τ' : mp'.symN),
      mp'.l < mp.l ∧ ¬ HasStrictPointViolation mp'.ptsM mp'.ptsN ∧
        mp'.lcmExp ≺[lexOrder mp'.ord] mp'.L_exp σ' τ' := by
  obtain ⟨u', rowsM', colsM', hrowsM', hcolsM', hptsM'⟩ :=
    exists_deleteMinorData mp.hrowsM mp.hcolsM (mp.pt i)
  obtain ⟨v', rowsN', colsN', hrowsN', hcolsN', hptsN'⟩ :=
    exists_deleteMinorData mp.hrowsN mp.hcolsN (mp.pt i)
  let mp' : MinorPair :=
    { Q := mp.Q, m := mp.m, ord := mp.ord, hord := mp.hord,
      γ₁ := mp.γ₁, hγ₁ := mp.hγ₁, γ₂ := mp.γ₂, hγ₂ := mp.hγ₂,
      u := u', rowsM := rowsM', hrowsM := hrowsM', colsM := colsM', hcolsM := hcolsM',
      v := v', rowsN := rowsN', hrowsN := hrowsN', colsN := colsN', hcolsN := hcolsN' }
  have hM_eq : mp'.ptsM = mp.ptsM.erase (mp.pt i) := hptsM'
  have hN_eq : mp'.ptsN = mp.ptsN.erase (mp.pt i) := hptsN'
  have hL_eq : mp'.ptsL = mp.ptsL.erase (mp.pt i) := by
    rw [ptsL_def, ptsL_def, hM_eq, hN_eq, Finset.erase_union_distrib]
  have hl_eq : mp'.l = mp.l - 1 := by
    rw [l_def, l_def, hL_eq, Finset.card_erase_of_mem (mp.pt_mem_ptsL i)]
  have hno' : ¬ HasStrictPointViolation mp'.ptsM mp'.ptsN := by
    rintro ⟨p_i, hi', p_j, hj', p_k, hk', htri⟩; have ⟨hkM, hkN⟩ := Finset.mem_inter.mp hk'
    exact hno ⟨p_i, (hM_eq ▸ Finset.erase_subset _ _) hi', p_j,
      (hN_eq ▸ Finset.erase_subset _ _) hj', p_k, Finset.mem_inter.mpr
        ⟨(hM_eq ▸ Finset.erase_subset _ _) hkM, (hN_eq ▸ Finset.erase_subset _ _) hkN⟩, htri⟩
  let e : Fin mp'.l ↪o Fin mp.l :=
    (Fin.castOrderIso hl_eq).toOrderEmbedding.trans (deleteFinEmb i)
  have he_ne : ∀ j : Fin mp'.l, e j ≠ i := fun j ↦ deleteFinEmb_ne i _
  have hpt' : ∀ j : Fin mp'.l, mp'.pt j = mp.pt (e j) := fun j ↦
    (congrFun (@Finset.orderEmbOfFin_unique (LatticePoint mp.Q mp.m) mp.ord mp'.ptsL mp'.l rfl
      (fun j ↦ mp.pt (e j)) (fun j ↦ hL_eq.symm ▸ Finset.mem_erase.mpr
        ⟨mp.pt_injective.ne (he_ne j), mp.pt_mem_ptsL (e j)⟩)
      (fun _ _ hab ↦ mp.pt_strictMono (e.strictMono hab))) j).symm
  let heq_equiv : Fin mp'.l ≃ {x : Fin mp.l // x ≠ i} :=
    { toFun := fun j ↦ ⟨e j, he_ne j⟩
      invFun := fun x ↦ (Fin.castOrderIso hl_eq).symm (exists_deleteFinEmb_eq x.2).choose
      left_inv := fun j ↦ e.injective <| by simp [e]
      right_inv := fun x ↦ Subtype.ext <| by simp [e, (exists_deleteFinEmb_eq x.2).choose_spec] }
  have ⟨hσi, hτi⟩ := (mp.actPt_fixed_iff σ τ i).mp hfix
  let σ'p : Equiv.Perm (Fin mp'.l) := heq_equiv.symm.permCongr
    (σ.1.subtypePerm fun x ↦ ⟨fun h heq ↦ h (by rw [heq, hσi]),
      fun h heq ↦ h (σ.1.injective (heq.trans hσi.symm))⟩)
  let τ'p : Equiv.Perm (Fin mp'.l) := heq_equiv.symm.permCongr
    (τ.1.subtypePerm fun x ↦ ⟨fun h heq ↦ h (by rw [heq, hτi]),
      fun h heq ↦ h (τ.1.injective (heq.trans hτi.symm))⟩)
  have hσ'_e : ∀ j : Fin mp'.l, e (σ'p j) = σ.1 (e j) := fun j ↦ by
    change (heq_equiv (σ'p j)).1 = _; simp [σ'p, Equiv.permCongr_apply]; rfl
  have hτ'_e : ∀ j : Fin mp'.l, e (τ'p j) = τ.1 (e j) := fun j ↦ by
    change (heq_equiv (τ'p j)).1 = _; simp [τ'p, Equiv.permCongr_apply]; rfl
  have hSM' : ∀ j : Fin mp'.l, j ∈ mp'.S_M ↔ e j ∈ mp.S_M := fun j ↦ by
    rw [mem_S_M_iff, mem_S_M_iff, hpt', hM_eq, Finset.mem_erase]
    exact ⟨And.right, fun h ↦ ⟨mp.pt_injective.ne (he_ne j), h⟩⟩
  have hSN' : ∀ j : Fin mp'.l, j ∈ mp'.S_N ↔ e j ∈ mp.S_N := fun j ↦ by
    rw [mem_S_N_iff, mem_S_N_iff, hpt', hN_eq, Finset.mem_erase]
    exact ⟨And.right, fun h ↦ ⟨mp.pt_injective.ne (he_ne j), h⟩⟩
  let σ' : mp'.symM := ⟨σ'p, fun j hj ↦ e.injective <| by
    rw [hσ'_e, σ.2 (e j) (fun h ↦ hj ((hSM' j).mpr h))]⟩
  let τ' : mp'.symN := ⟨τ'p, fun j hj ↦ e.injective <| by
    rw [hτ'_e, τ.2 (e j) (fun h ↦ hj ((hSN' j).mpr h))]⟩
  have hact' : ∀ j : Fin mp'.l, mp'.actPt σ' τ' j = mp.actPt σ τ (e j) := fun j ↦
    LatticePoint.ext_val (by rw [actPt_page, actPt_page, hpt'])
      (by rw [actPt_row_val, actPt_row_val, hpt', hσ'_e])
      (by rw [actPt_col_val, actPt_col_val, hpt', hτ'_e])
  have himg_e : Finset.univ.erase i = Finset.univ.image e := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨fun hx ↦ let ⟨j, hj⟩ := exists_deleteFinEmb_eq hx
      ⟨(Fin.castOrderIso hl_eq).symm j, by simpa [e] using hj⟩, fun ⟨j, hj⟩ ↦ hj ▸ he_ne j⟩
  have hsum_split : ∀ f : Fin mp.l → LatticePoint mp.Q mp.m →₀ ℕ,
      ∑ x : Fin mp.l, f x = f i + ∑ j : Fin mp'.l, f (e j) := fun f ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), himg_e,
      Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  have hlcm_eq : mp.lcmExp = Finsupp.single (mp.pt i) 1 + mp'.lcmExp := by
    rw [lcmExp_def, hsum_split, lcmExp_def]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hpt']
  have hL_split : mp.L_exp σ τ = Finsupp.single (mp.pt i) 1 + mp'.L_exp σ' τ' := by
    rw [L_exp_def, hsum_split, hfix, L_exp_def]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hact']
  refine ⟨mp', σ', τ', hl_eq ▸ Nat.sub_lt i.pos Nat.zero_lt_one, hno', ?_⟩
  have hlt' : (lexOrder mp.ord).toSyn (Finsupp.single (mp.pt i) 1 + mp'.lcmExp) <
      (lexOrder mp.ord).toSyn (Finsupp.single (mp.pt i) 1 + mp'.L_exp σ' τ') := by
    rw [← hlcm_eq, ← hL_split]; exact hlt
  rw [map_add, map_add] at hlt'; exact lt_of_add_lt_add_left hlt'

private theorem opp_transfer (mp : MinorPair) {σ : mp.symM} {τ : mp.symN}
    (hno : ¬ HasStrictPointViolation mp.ptsM mp.ptsN)
    (hnofix : ∀ i : Fin mp.l, mp.actPt σ τ i ≠ mp.pt i)
    (hlt : mp.lcmExp ≺[lexOrder mp.ord] mp.L_exp σ τ)
    (h0pos : 0 < mp.l) (h0 : ⟨0, h0pos⟩ ∈ mp.S_N \ mp.S_M) :
    ∃ (mp' : MinorPair) (σ' : mp'.symM) (τ' : mp'.symN) (hl : mp'.l = mp.l),
      ¬ HasStrictPointViolation mp'.ptsM mp'.ptsN ∧
        (∀ i : Fin mp'.l, mp'.actPt σ' τ' i ≠ mp'.pt i) ∧
        mp'.lcmExp ≺[lexOrder mp'.ord] mp'.L_exp σ' τ' ∧
        ⟨0, hl ▸ h0pos⟩ ∈ mp'.S_M \ mp'.S_N := by
  let mp' : MinorPair :=
    { Q := mp.Q.opposite, m := mp.m, ord := oppOrder mp.ord,
      hord := isConsistentOrder_oppOrder mp.hord,
      γ₁ := mp.γ₂, hγ₁ := by simp [mp.hγ₂], γ₂ := mp.γ₁, hγ₂ := by simp [mp.hγ₁],
      u := mp.v, rowsM := colIdxOppIso mp.Q mp.m mp.γ₂ ∘ mp.colsN,
      hrowsM := (colIdxOppIso mp.Q mp.m mp.γ₂).strictMono.comp mp.hcolsN,
      colsM := rowIdxOppIso mp.Q mp.m mp.γ₂ ∘ mp.rowsN,
      hcolsM := (rowIdxOppIso mp.Q mp.m mp.γ₂).strictMono.comp mp.hrowsN,
      v := mp.u, rowsN := colIdxOppIso mp.Q mp.m mp.γ₁ ∘ mp.colsM,
      hrowsN := (colIdxOppIso mp.Q mp.m mp.γ₁).strictMono.comp mp.hcolsM,
      colsN := rowIdxOppIso mp.Q mp.m mp.γ₁ ∘ mp.rowsM,
      hcolsN := (rowIdxOppIso mp.Q mp.m mp.γ₁).strictMono.comp mp.hrowsM }
  let eqv := LatticePoint.oppEquiv mp.Q mp.m
  have hM' : mp'.ptsM = mp.ptsN.image eqv := by
    ext p; simp only [ptsM_def, ptsN_def, Finset.mem_image, Finset.mem_univ, true_and, mp',
      Function.comp_apply, phi_opp]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨_, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩
  have hN' : mp'.ptsN = mp.ptsM.image eqv := by
    ext p; simp only [ptsN_def, ptsM_def, Finset.mem_image, Finset.mem_univ, true_and, mp',
      Function.comp_apply, phi_opp]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨_, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩
  have hL' : mp'.ptsL = mp.ptsL.image eqv := by
    rw [ptsL_def, ptsL_def, hM', hN', ← Finset.image_union, Finset.union_comm]
  have hl_eq : mp'.l = mp.l := by
    rw [l_def, l_def, hL', Finset.card_image_of_injective _ eqv.injective]
  let eL : Fin mp'.l ≃ Fin mp.l := (Fin.castOrderIso hl_eq).toEquiv
  have hpt' : ∀ j : Fin mp'.l, mp'.pt j = eqv (mp.pt (eL j)) := fun j ↦
    (congrFun (@Finset.orderEmbOfFin_unique (LatticePoint mp.Q.opposite mp.m) (oppOrder mp.ord)
      mp'.ptsL mp'.l rfl (fun j ↦ eqv (mp.pt (eL j)))
      (fun j ↦ hL'.symm ▸ Finset.mem_image_of_mem eqv (mp.pt_mem_ptsL (eL j)))
      (fun _ _ hab ↦ mp.pt_strictMono ((Fin.castOrderIso hl_eq).strictMono hab))) j).symm
  have hSM' : ∀ j : Fin mp'.l, j ∈ mp'.S_M ↔ eL j ∈ mp.S_N := fun j ↦ by
    rw [mem_S_M_iff, mem_S_N_iff, hpt', hM', Finset.mem_image]
    exact ⟨fun ⟨_, hp, he⟩ ↦ eqv.injective he ▸ hp, fun h ↦ ⟨_, h, rfl⟩⟩
  have hSN' : ∀ j : Fin mp'.l, j ∈ mp'.S_N ↔ eL j ∈ mp.S_M := fun j ↦ by
    rw [mem_S_N_iff, mem_S_M_iff, hpt', hN', Finset.mem_image]
    exact ⟨fun ⟨_, hp, he⟩ ↦ eqv.injective he ▸ hp, fun h ↦ ⟨_, h, rfl⟩⟩
  let σ' : mp'.symM := ⟨eL.symm.permCongr τ.1, fun j hj ↦ by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm]
    rw [τ.2 (eL j) (fun h ↦ hj ((hSM' j).mpr h)), eL.symm_apply_apply]⟩
  let τ' : mp'.symN := ⟨eL.symm.permCongr σ.1, fun j hj ↦ by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm]
    rw [σ.2 (eL j) (fun h ↦ hj ((hSN' j).mpr h)), eL.symm_apply_apply]⟩
  have hact' : ∀ j : Fin mp'.l, mp'.actPt σ' τ' j = eqv (mp.actPt σ τ (eL j)) := fun j ↦
    LatticePoint.ext_val (by rw [actPt_page, hpt']; rfl)
      (by rw [actPt_row_val, hpt', Equiv.permCongr_apply]; dsimp [σ']
          rw [eL.apply_symm_apply]; rfl)
      (by rw [actPt_col_val, hpt', Equiv.permCongr_apply]; dsimp [τ']
          rw [eL.apply_symm_apply]; rfl)
  have hno' : ¬ HasStrictPointViolation mp'.ptsM mp'.ptsN := by
    rintro ⟨q_i, hi', q_j, hj', q_k, hk', h1, h2, h3, h4, h5, h6⟩
    obtain ⟨p_j, hpjN, rfl⟩ := Finset.mem_image.mp (hM' ▸ hi')
    obtain ⟨p_i, hpiM, rfl⟩ := Finset.mem_image.mp (hN' ▸ hj')
    obtain ⟨p_k, hpkN, rfl⟩ := Finset.mem_image.mp (hM' ▸ (Finset.mem_inter.mp hk').1)
    obtain ⟨p_k', hpkM, heqk⟩ := Finset.mem_image.mp (hN' ▸ (Finset.mem_inter.mp hk').2)
    exact hno ⟨p_i, hpiM, p_j, hpjN, p_k, Finset.mem_inter.mpr ⟨eqv.injective heqk ▸ hpkM, hpkN⟩,
      h1.symm, h1.trans h2, h5, h6, h3, h4⟩
  have hnofix' : ∀ j : Fin mp'.l, mp'.actPt σ' τ' j ≠ mp'.pt j := fun j heq ↦
    hnofix (eL j) (eqv.injective (by rwa [← hact', ← hpt']))
  have hlt' : mp'.lcmExp ≺[lexOrder mp'.ord] mp'.L_exp σ' τ' := by
    rw [lexOrder_lt_iff] at hlt ⊢; obtain ⟨x, hx_eq, hx_lt⟩ := hlt
    have hsum_eqv : ∀ (f : Fin mp'.l → LatticePoint mp.Q.opposite mp.m)
        (g : Fin mp.l → LatticePoint mp.Q mp.m), (∀ j, f j = eqv (g (eL j))) →
        ∀ z, (∑ j : Fin mp'.l, Finsupp.single (f j) 1) z =
          (∑ k : Fin mp.l, Finsupp.single (g k) 1) (eqv.symm z) := fun f g hfg z ↦ by
      rw [Finset.sum_apply', Finset.sum_apply', ← Equiv.sum_comp eL]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [hfg j]; by_cases h : eqv (g (eL j)) = z
        · rw [h, Finsupp.single_eq_same, ← h, eqv.symm_apply_apply, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne (Ne.symm h),
            Finsupp.single_eq_of_ne fun h' ↦ h (by rw [← h', eqv.apply_symm_apply])]
    refine ⟨eqv x, fun y hy ↦ ?_, ?_⟩ <;>
      rw [lcmExp_def, L_exp_def, hsum_eqv _ _ hpt', hsum_eqv _ _ hact']
    · have hy' : mp.ord.lt (eqv.symm y) (eqv.symm (eqv x)) := hy
      rw [eqv.symm_apply_apply] at hy'; exact hx_eq (eqv.symm y) hy'
    · rw [eqv.symm_apply_apply]; exact hx_lt
  exact ⟨mp', σ', τ', hl_eq, hno', hnofix', hlt', by
    rw [Finset.mem_sdiff] at h0 ⊢; rw [hSM', hSN']; simpa [eL] using h0⟩

private theorem no_gt_at_zero (mp : MinorPair) {σ : mp.symM} {τ : mp.symN}
    (hno : ¬ HasStrictPointViolation mp.ptsM mp.ptsN)
    (j_hat : Fin mp.l) (hj0 : j_hat.val = 0)
    (hq_lt : mp.ord.lt (mp.actPt σ τ (mp.sortPerm σ τ j_hat)) (mp.pt j_hat)) : False := by
  let _ := mp.ord; let i := mp.sortPerm σ τ j_hat
  rcases mp.largerImage (k_hat := j_hat) (i := i)
      (fun t ht ↦ by exfalso; exact absurd ht (by change ¬ t.val < j_hat.val; omega))
      (lt_of_lt_of_le hq_lt (mp.pt_le_iff.mpr (Fin.le_def.mpr (by omega)))) hq_lt.le with
    ⟨⟨hi_inter, hσM, hτN⟩, ⟨hpage_σ, hpage_τ⟩, ⟨hr_στ, hr_τi, hc_τσ, hc_σi⟩⟩
  rcases hr_στ.eq_or_lt with hr_eq | hr_lt
  · exact not_lt_of_ge ((LatticePoint.ext_val hpage_τ.symm hr_eq rfl :
      mp.actPt σ τ i = mp.pt (τ.1 i)) ▸ mp.pt_le_iff.mpr (Fin.le_def.mpr (by omega))) hq_lt
  · rcases hc_τσ.eq_or_lt with hc_eq | hc_lt
    · exact not_lt_of_ge ((LatticePoint.ext_val hpage_σ.symm rfl hc_eq :
        mp.actPt σ τ i = mp.pt (σ.1 i)) ▸ mp.pt_le_iff.mpr (Fin.le_def.mpr (by omega))) hq_lt
    · exact hno (mp.mk_strict_viol hσM hτN (Finset.mem_inter.mp hi_inter).1
        (Finset.mem_inter.mp hi_inter).2 (hpage_σ.trans hpage_τ.symm) hpage_τ
        hr_lt hr_τi hc_lt hc_σi)

private theorem zigzag_contradiction (mp : MinorPair) {σ : mp.symM} {τ : mp.symN}
    (hno : ¬ HasStrictPointViolation mp.ptsM mp.ptsN)
    (hnofix : ∀ i : Fin mp.l, mp.actPt σ τ i ≠ mp.pt i)
    {j_hat : Fin mp.l} (hj_pos : 0 < j_hat.val)
    (hq_eq : ∀ t < j_hat, mp.actPt σ τ (mp.sortPerm σ τ t) = mp.pt t)
    (hq_lt : mp.ord.lt (mp.actPt σ τ (mp.sortPerm σ τ j_hat)) (mp.pt j_hat))
    (h0_sdiff : ⟨0, lt_trans hj_pos j_hat.isLt⟩ ∈ mp.S_M \ mp.S_N) : False := by
  let _ := mp.ord; let δ := mp.sortPerm σ τ
  have hl_pos : 0 < mp.l := lt_trans hj_pos j_hat.isLt
  let i0 : Fin mp.l := ⟨0, hl_pos⟩; let i1 : Fin mp.l := ⟨1, lt_of_le_of_lt hj_pos j_hat.isLt⟩
  have ⟨h0M, h0nN⟩ := Finset.mem_sdiff.mp h0_sdiff; let d₀ := δ i0; let r₀ := (mp.pt i0).page
  have hd₀_act : mp.actPt σ τ d₀ = mp.pt i0 := hq_eq i0 hj_pos
  have h0_lt_d₀ : i0 < d₀ := lt_of_le_of_ne (Nat.zero_le _) fun h ↦ hnofix i0 (h ▸ hd₀_act)
  rcases mp.largerImage (k_hat := i0) (i := d₀) (fun _ ht ↦ (Nat.not_lt_zero _ ht).elim)
      (hd₀_act.symm ▸ mp.pt_strictMono h0_lt_d₀) (hd₀_act.symm ▸ le_rfl) with
    ⟨⟨hd₀_inter, hσd₀M, hτd₀N⟩, ⟨_, hpage_τd₀⟩, ⟨hr_σd₀_τd₀, hr_τd₀_d₀, hc_τd₀_σd₀, hc_σd₀_d₀⟩⟩
  have ⟨hd₀M, hd₀N⟩ := Finset.mem_inter.mp hd₀_inter
  have hpage_d₀ : (mp.pt d₀).page = r₀ := by
    simpa [actPt_page, r₀] using congrArg LatticePoint.page hd₀_act
  have hσd₀_eq : σ.1 d₀ = i0 := mp.row_injOn_S_M hσd₀M h0M (by
    simpa [actPt_row_val] using congrArg (fun x ↦ x.row.val) hd₀_act)
  have hcol_τd₀ : (mp.pt (τ.1 d₀)).col.val = (mp.pt i0).col.val := by
    simpa [actPt_col_val] using congrArg (fun x ↦ x.col.val) hd₀_act
  have hcol_0_d₀ : (mp.pt i0).col.val < (mp.pt d₀).col.val := hσd₀_eq ▸ hc_σd₀_d₀
  have hrow_0_τd₀ : (mp.pt i0).row.val < (mp.pt (τ.1 d₀)).row.val :=
    lt_of_le_of_ne (hσd₀_eq ▸ hr_σd₀_τd₀) fun heq ↦ h0nN <| by
      have he : τ.1 d₀ = i0 :=
        mp.pt_injective (LatticePoint.ext_val (hpage_τd₀.trans hpage_d₀) heq.symm hcol_τd₀)
      change i0 ∈ mp.S_N; rw [← he]; exact hτd₀N
  have h0_lt_τd₀ : i0 < τ.1 d₀ := mp.pt_lt_iff.mp <| mp.ord_lt_of_same_page
    (hpage_τd₀.trans hpage_d₀).symm hrow_0_τd₀.le hcol_τd₀.symm.le (Or.inl hrow_0_τd₀)
  have hτd₀_lt_d₀ : τ.1 d₀ < d₀ := mp.pt_lt_iff.mp <| mp.ord_lt_of_same_page
    hpage_τd₀ hr_τd₀_d₀.le (le_trans hc_τd₀_σd₀ hc_σd₀_d₀.le) (Or.inl hr_τd₀_d₀)
  have hτd₀_eq : τ.1 d₀ = i1 := by
    by_contra hne
    have h1_lt_τd₀ : i1 < τ.1 d₀ := lt_of_le_of_ne h0_lt_τd₀ (fun h ↦ hne h.symm)
    rcases mp.mem_S_M_or_S_N i1 with h1M | h1N
    · have h1_lt_d₀ := lt_trans h1_lt_τd₀ hτd₀_lt_d₀
      have hpage_1 := mp.S_M_page_between h0M h1M hd₀M (Nat.zero_le _) h1_lt_d₀.le rfl hpage_d₀
      have hc01 := mp.S_M_col_lt h0M h1M Nat.zero_lt_one hpage_1.symm
      have hr1τ : (mp.pt i1).row.val < (mp.pt (τ.1 d₀)).row.val := lt_of_not_ge fun hge ↦
        lt_asymm (mp.pt_strictMono h1_lt_τd₀) <| mp.ord_lt_of_same_page
          ((hpage_τd₀.trans hpage_d₀).trans hpage_1.symm) hge
          (hcol_τd₀.symm ▸ hc01.le) (Or.inr (hcol_τd₀.symm ▸ hc01))
      exact hno (mp.mk_strict_viol h1M hτd₀N hd₀M hd₀N
        (hpage_1.trans (hpage_τd₀.trans hpage_d₀).symm) hpage_τd₀ hr1τ hr_τd₀_d₀
        (hcol_τd₀.symm ▸ hc01) (mp.S_M_col_lt h1M hd₀M h1_lt_d₀ (hpage_1.trans hpage_d₀.symm)))
    · have hc10 : (mp.pt i1).col.val < (mp.pt i0).col.val :=
        hcol_τd₀ ▸ (mp.S_N_lt_iff_col h1N hτd₀N).mp h1_lt_τd₀
      have hpage_1 : (mp.pt i1).page = r₀ :=
        ((hpage_τd₀.trans hpage_d₀) ▸ mp.S_N_page_le h1N hτd₀N h1_lt_τd₀.le).eq_or_lt.resolve_right
          fun hlt ↦ lt_asymm (mp.pt_strictMono (Nat.zero_lt_one : i0 < i1)) <|
            mp.ord_lt_of_page_lt_col_le (mp.src_page_of_mem_S_N h1N)
              (by change mp.Q.src r₀ = mp.γ₂; rw [← hpage_d₀]; exact mp.src_page_of_mem_S_N hd₀N)
              hlt hc10.le
      have hr01 : (mp.pt i0).row.val < (mp.pt i1).row.val := lt_of_not_ge fun hge ↦
        lt_asymm (mp.pt_strictMono (Nat.zero_lt_one : i0 < i1))
          (mp.ord_lt_of_same_page hpage_1 hge hc10.le (Or.inr hc10))
      exact hno (mp.mk_strict_viol h0M h1N hd₀M hd₀N hpage_1.symm (hpage_1.trans hpage_d₀.symm)
        hr01 (lt_trans (mp.S_N_row_lt h1N hτd₀N h1_lt_τd₀
          (hpage_1.trans (hpage_τd₀.trans hpage_d₀).symm)) hr_τd₀_d₀) hc10 hcol_0_d₀)
  have h1N : i1 ∈ mp.S_N := hτd₀_eq ▸ hτd₀N
  have hpage_1 : (mp.pt i1).page = r₀ := by rw [← hτd₀_eq, hpage_τd₀, hpage_d₀]
  have hcol_0_1 : (mp.pt i0).col.val = (mp.pt i1).col.val := by rw [← hτd₀_eq, hcol_τd₀]
  have h1nM : i1 ∉ mp.S_M := fun h1M ↦ absurd
    (congrArg Fin.val (mp.page_col_injOn_S_M h0M h1M hpage_1.symm hcol_0_1)) (by omega)
  have hInv : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ j_hat.val),
      (∀ t : Fin mp.l, t.val ≤ k →
        (mp.pt t).page = r₀ ∧ (mp.pt t).row.val < (mp.pt d₀).row.val ∧
          (mp.pt t).col.val < (mp.pt d₀).col.val ∧
          (if Even t.val then t ∈ mp.S_M \ mp.S_N else t ∈ mp.S_N \ mp.S_M)) ∧
      (∀ (t : Fin mp.l) (_ : t.val < k),
        (if Even t.val then
          (mp.pt t).row.val < (mp.pt ⟨t.val + 1, by omega⟩).row.val ∧
            (mp.pt t).col.val = (mp.pt ⟨t.val + 1, by omega⟩).col.val ∧
            τ.1 (δ t) = ⟨t.val + 1, by omega⟩
        else
          (mp.pt t).row.val = (mp.pt ⟨t.val + 1, by omega⟩).row.val ∧
            (mp.pt t).col.val < (mp.pt ⟨t.val + 1, by omega⟩).col.val ∧
            σ.1 (δ t) = ⟨t.val + 1, by omega⟩) ∧
        (if t.val = 0 then δ t = d₀ else δ t = ⟨t.val - 1, by omega⟩)) := by
    intro k; induction k with
    | zero => intro hk1; omega
    | succ k ih =>
      intro hk1 hkj; by_cases hk0 : k = 0
      · subst hk0
        have hr01 : (mp.pt i0).row.val < (mp.pt i1).row.val := hτd₀_eq ▸ hrow_0_τd₀
        have hr1d : (mp.pt i1).row.val < (mp.pt d₀).row.val := hτd₀_eq ▸ hr_τd₀_d₀
        refine ⟨fun t ht ↦ (Nat.le_one_iff_eq_zero_or_eq_one.mp ht).elim (fun h0 ↦ by
          obtain rfl : t = i0 := Fin.ext h0
          exact ⟨rfl, lt_trans hr01 hr1d, hcol_0_d₀, by simp [i0, h0_sdiff]⟩) fun h1 ↦ by
            obtain rfl : t = i1 := Fin.ext h1
            exact ⟨hpage_1, hr1d, hcol_0_1 ▸ hcol_0_d₀, by simp [i1, Finset.mem_sdiff, h1N, h1nM]⟩,
          fun t ht ↦ by
            obtain rfl : t = i0 := Fin.ext (Nat.lt_one_iff.mp ht)
            exact ⟨by simp only [i0, Even.zero, ↓reduceIte]; exact ⟨hr01, hcol_0_1, hτd₀_eq⟩,
              by simp [i0, d₀]⟩⟩
      · obtain ⟨h1, h2⟩ := ih (Nat.pos_of_ne_zero hk0) (Nat.le_of_succ_le hkj)
        let ik : Fin mp.l := ⟨k, by omega⟩; let ikm1 : Fin mp.l := ⟨k - 1, by omega⟩
        let ikp1 : Fin mp.l := ⟨k + 1, by omega⟩
        have hact_k : mp.actPt σ τ (δ ik) = mp.pt ik := hq_eq ik (Nat.lt_of_succ_le hkj)
        have hstep_prev := (h2 ikm1 (by dsimp [ikm1]; omega)).1
        have hkm1_succ : (⟨ikm1.val + 1, by dsimp [ikm1]; omega⟩ : Fin mp.l) = ik :=
          Fin.ext (by change k - 1 + 1 = k; omega)
        have h1k := h1 ik le_rfl; have h1km1 := h1 ikm1 (by dsimp [ikm1]; omega)
        rw [hkm1_succ] at hstep_prev
        by_cases hk_even : Even k
        · have hk_mem : ik ∈ mp.S_M \ mp.S_N := by simpa [ik, hk_even] using h1k.2.2.2
          have hkM := (Finset.mem_sdiff.mp hk_mem).1
          have hkm1_odd : ¬ Even (k - 1) := by rw [Nat.even_iff] at hk_even ⊢; omega
          have hkm1_mem : ikm1 ∈ mp.S_N \ mp.S_M := by
            simpa [ikm1, hkm1_odd] using h1km1.2.2.2
          have hkm1N := (Finset.mem_sdiff.mp hkm1_mem).1
          have hprev : (mp.pt ikm1).row.val = (mp.pt ik).row.val ∧
              (mp.pt ikm1).col.val < (mp.pt ik).col.val ∧ σ.1 (δ ikm1) = ik := by
            simpa [ikm1, hkm1_odd] using hstep_prev
          have hδk_nM : δ ik ∉ mp.S_M := fun hM ↦ by
            have hσδ := mp.row_injOn_S_M (mp.symM_mem_S_M σ hM) hkM
              (by simpa [actPt_row_val] using congrArg (fun x ↦ x.row.val) hact_k)
            exact (by dsimp [ik, ikm1]; omega : ik.val ≠ ikm1.val)
              (congrArg Fin.val (δ.injective (σ.1.injective (hσδ.trans hprev.2.2.symm))))
          have hδk_eq : δ ik = ikm1 := mp.page_row_injOn_S_N
            ((mp.mem_S_M_or_S_N (δ ik)).resolve_left hδk_nM) hkm1N
            (by rw [(by simpa [actPt_page] using congrArg LatticePoint.page hact_k :
                  (mp.pt (δ ik)).page = (mp.pt ik).page), h1k.1, h1km1.1])
            (by have hr1 : (mp.pt (σ.1 (δ ik))).row.val = (mp.pt ik).row.val := by
                  simpa [actPt_row_val] using congrArg (fun x ↦ x.row.val) hact_k
                rw [σ.2 (δ ik) hδk_nM] at hr1; exact hr1.trans hprev.1.symm)
          have hcol_τ : (mp.pt (τ.1 ikm1)).col.val = (mp.pt ik).col.val := by
            rw [hδk_eq] at hact_k; simpa [actPt_col_val] using congrArg (fun x ↦ x.col.val) hact_k
          have hτN := mp.symN_mem_S_N τ hkm1N
          have hkm1_lt_τ := (mp.S_N_lt_iff_col hkm1N hτN).mpr (hcol_τ.symm ▸ hprev.2.1)
          have hτ_lt_d₀ := (mp.S_N_lt_iff_col hτN hd₀N).mpr (hcol_τ.symm ▸ h1k.2.2.1)
          have hpage_τ :=
            mp.S_N_page_between hkm1N hτN hd₀N hkm1_lt_τ.le hτ_lt_d₀.le h1km1.1 hpage_d₀
          have hrow_k_τ : (mp.pt ik).row.val < (mp.pt (τ.1 ikm1)).row.val :=
            hprev.1 ▸ mp.S_N_row_lt hkm1N hτN hkm1_lt_τ (h1km1.1.trans hpage_τ.symm)
          have hrow_τ_d₀ := mp.S_N_row_lt hτN hd₀N hτ_lt_d₀ (hpage_τ.trans hpage_d₀.symm)
          have hk_lt_τ : ik < τ.1 ikm1 := mp.pt_lt_iff.mp <| mp.ord_lt_of_same_page
            (h1k.1.trans hpage_τ.symm) hrow_k_τ.le hcol_τ.symm.le (Or.inl hrow_k_τ)
          have hτ_eq : τ.1 ikm1 = ikp1 := by
            by_contra hne; have hkp1_lt_τ : ikp1 < τ.1 ikm1 := lt_of_le_of_ne hk_lt_τ (Ne.symm hne)
            rcases mp.mem_S_M_or_S_N ikp1 with hkp1M | hkp1N
            · have hkp1_lt_d₀ := lt_trans hkp1_lt_τ hτ_lt_d₀
              have hpage_kp1 := mp.S_M_page_between hkM hkp1M hd₀M (Nat.le_succ k)
                hkp1_lt_d₀.le h1k.1 hpage_d₀
              have hc_k_kp1 := mp.S_M_col_lt hkM hkp1M (Nat.lt_succ_self k)
                (h1k.1.trans hpage_kp1.symm)
              have hr_kp1_τ : (mp.pt ikp1).row.val < (mp.pt (τ.1 ikm1)).row.val :=
                lt_of_not_ge fun hge ↦ lt_asymm (mp.pt_strictMono hkp1_lt_τ) <|
                  mp.ord_lt_of_same_page (hpage_τ.trans hpage_kp1.symm) hge
                    (hcol_τ.symm ▸ hc_k_kp1.le) (Or.inr (hcol_τ.symm ▸ hc_k_kp1))
              exact hno (mp.mk_strict_viol hkp1M hτN hd₀M hd₀N (hpage_kp1.trans hpage_τ.symm)
                (hpage_τ.trans hpage_d₀.symm) hr_kp1_τ hrow_τ_d₀ (hcol_τ.symm ▸ hc_k_kp1)
                (mp.S_M_col_lt hkp1M hd₀M hkp1_lt_d₀ (hpage_kp1.trans hpage_d₀.symm)))
            · have hkm1_lt_kp1 : ikm1 < ikp1 := by change k - 1 < k + 1; omega
              have hpage_kp1 := mp.S_N_page_between hkm1N hkp1N hτN hkm1_lt_kp1.le
                hkp1_lt_τ.le h1km1.1 hpage_τ
              exact hno (mp.mk_strict_viol hkM hkp1N hd₀M hd₀N (h1k.1.trans hpage_kp1.symm)
                (hpage_kp1.trans hpage_d₀.symm)
                (hprev.1 ▸ mp.S_N_row_lt hkm1N hkp1N hkm1_lt_kp1 (h1km1.1.trans hpage_kp1.symm))
                (lt_trans (mp.S_N_row_lt hkp1N hτN hkp1_lt_τ (hpage_kp1.trans hpage_τ.symm))
                  hrow_τ_d₀) (hcol_τ ▸ (mp.S_N_lt_iff_col hkp1N hτN).mp hkp1_lt_τ) h1k.2.2.1)
          have hkp1_nM : ikp1 ∉ mp.S_M := fun hM ↦ absurd (congrArg Fin.val
            (mp.page_col_injOn_S_M hkM hM (h1k.1.trans (hτ_eq ▸ hpage_τ).symm)
              (hτ_eq ▸ hcol_τ).symm)) (by omega)
          have hkp1_odd : ¬ Even (k + 1) := by rw [Nat.even_iff] at hk_even ⊢; omega
          refine ⟨fun t ht ↦ (Nat.le_succ_iff_eq_or_le.mp ht).elim (fun heq ↦ by
              obtain rfl : t = ikp1 := Fin.ext heq
              exact ⟨hτ_eq ▸ hpage_τ, hτ_eq ▸ hrow_τ_d₀, (hτ_eq ▸ hcol_τ) ▸ h1k.2.2.1,
                by simp [ikp1, hkp1_odd, Finset.mem_sdiff, hτ_eq ▸ hτN, hkp1_nM]⟩) (h1 t),
            fun t ht ↦ (Nat.lt_succ_iff_lt_or_eq.mp ht).elim (h2 t) fun heq ↦ by
              obtain rfl : t = ik := Fin.ext heq
              refine ⟨by simp only [ik, hk_even, ↓reduceIte]; exact
                ⟨by change (mp.pt ik).row.val < (mp.pt ikp1).row.val; rw [← hτ_eq]; exact hrow_k_τ,
                 by change (mp.pt ik).col.val = (mp.pt ikp1).col.val
                    rw [← hτ_eq]; exact hcol_τ.symm,
                 by change τ.1 (δ ik) = ikp1; rw [hδk_eq, hτ_eq]⟩,
                by simp only [ik, hk0, ↓reduceIte]; exact hδk_eq⟩⟩
        · have hk_mem : ik ∈ mp.S_N \ mp.S_M := by simpa [ik, hk_even] using h1k.2.2.2
          have hkN := (Finset.mem_sdiff.mp hk_mem).1
          have hkm1_even : Even (k - 1) := by rw [Nat.even_iff] at hk_even ⊢; omega
          have hkm1_mem : ikm1 ∈ mp.S_M \ mp.S_N := by
            simpa [ikm1, hkm1_even] using h1km1.2.2.2
          have hkm1M := (Finset.mem_sdiff.mp hkm1_mem).1
          have hprev : (mp.pt ikm1).row.val < (mp.pt ik).row.val ∧
              (mp.pt ikm1).col.val = (mp.pt ik).col.val ∧ τ.1 (δ ikm1) = ik := by
            simpa [ikm1, hkm1_even] using hstep_prev
          have hδk_nN : δ ik ∉ mp.S_N := fun hN ↦ by
            have hτδ := mp.col_injOn_S_N (mp.symN_mem_S_N τ hN) hkN
              (by simpa [actPt_col_val] using congrArg (fun x ↦ x.col.val) hact_k)
            exact (by dsimp [ik, ikm1]; omega : ik.val ≠ ikm1.val)
              (congrArg Fin.val (δ.injective (τ.1.injective (hτδ.trans hprev.2.2.symm))))
          have hδk_eq : δ ik = ikm1 := mp.page_col_injOn_S_M
            ((mp.mem_S_M_or_S_N (δ ik)).resolve_right hδk_nN) hkm1M
            (by rw [(by simpa [actPt_page] using congrArg LatticePoint.page hact_k :
                  (mp.pt (δ ik)).page = (mp.pt ik).page), h1k.1, h1km1.1])
            (by have hc1 : (mp.pt (τ.1 (δ ik))).col.val = (mp.pt ik).col.val := by
                  simpa [actPt_col_val] using congrArg (fun x ↦ x.col.val) hact_k
                rw [τ.2 (δ ik) hδk_nN] at hc1; exact hc1.trans hprev.2.1.symm)
          have hrow_σ : (mp.pt (σ.1 ikm1)).row.val = (mp.pt ik).row.val := by
            rw [hδk_eq] at hact_k; simpa [actPt_row_val] using congrArg (fun x ↦ x.row.val) hact_k
          have hσM := mp.symM_mem_S_M σ hkm1M
          have hkm1_lt_σ := (mp.S_M_lt_iff_row hkm1M hσM).mpr (hrow_σ.symm ▸ hprev.1)
          have hσ_lt_d₀ := (mp.S_M_lt_iff_row hσM hd₀M).mpr (hrow_σ.symm ▸ h1k.2.1)
          have hpage_σ :=
            mp.S_M_page_between hkm1M hσM hd₀M hkm1_lt_σ.le hσ_lt_d₀.le h1km1.1 hpage_d₀
          have hcol_k_σ : (mp.pt ik).col.val < (mp.pt (σ.1 ikm1)).col.val :=
            hprev.2.1 ▸ mp.S_M_col_lt hkm1M hσM hkm1_lt_σ (h1km1.1.trans hpage_σ.symm)
          have hcol_σ_d₀ := mp.S_M_col_lt hσM hd₀M hσ_lt_d₀ (hpage_σ.trans hpage_d₀.symm)
          have hk_lt_σ : ik < σ.1 ikm1 := mp.pt_lt_iff.mp <| mp.ord_lt_of_same_page
            (h1k.1.trans hpage_σ.symm) hrow_σ.symm.le hcol_k_σ.le (Or.inr hcol_k_σ)
          have hσ_eq : σ.1 ikm1 = ikp1 := by
            by_contra hne; have hkp1_lt_σ : ikp1 < σ.1 ikm1 := lt_of_le_of_ne hk_lt_σ (Ne.symm hne)
            rcases mp.mem_S_M_or_S_N ikp1 with hkp1M | hkp1N
            · have hkm1_lt_kp1 : ikm1 < ikp1 := by change k - 1 < k + 1; omega
              have hpage_kp1 := mp.S_M_page_between hkm1M hkp1M hσM hkm1_lt_kp1.le
                hkp1_lt_σ.le h1km1.1 hpage_σ
              exact hno (mp.mk_strict_viol hkp1M hkN hd₀M hd₀N (hpage_kp1.trans h1k.1.symm)
                (h1k.1.trans hpage_d₀.symm) (hrow_σ ▸ (mp.S_M_lt_iff_row hkp1M hσM).mp hkp1_lt_σ)
                h1k.2.1 (hprev.2.1 ▸ mp.S_M_col_lt hkm1M hkp1M hkm1_lt_kp1
                  (h1km1.1.trans hpage_kp1.symm))
                (lt_trans (mp.S_M_col_lt hkp1M hσM hkp1_lt_σ (hpage_kp1.trans hpage_σ.symm))
                  hcol_σ_d₀))
            · have hkp1_lt_d₀ := lt_trans hkp1_lt_σ hσ_lt_d₀
              have hpage_kp1 := mp.S_N_page_between hkN hkp1N hd₀N (Nat.le_succ k)
                hkp1_lt_d₀.le h1k.1 hpage_d₀
              have hr_k_kp1 := mp.S_N_row_lt hkN hkp1N (Nat.lt_succ_self k)
                (h1k.1.trans hpage_kp1.symm)
              have hc_kp1_σ : (mp.pt ikp1).col.val < (mp.pt (σ.1 ikm1)).col.val :=
                lt_of_not_ge fun hge ↦ lt_asymm (mp.pt_strictMono hkp1_lt_σ) <|
                  mp.ord_lt_of_same_page (hpage_σ.trans hpage_kp1.symm)
                    (hrow_σ.symm ▸ hr_k_kp1.le) hge (Or.inl (hrow_σ.symm ▸ hr_k_kp1))
              exact hno (mp.mk_strict_viol hσM hkp1N hd₀M hd₀N (hpage_σ.trans hpage_kp1.symm)
                (hpage_kp1.trans hpage_d₀.symm) (hrow_σ.symm ▸ hr_k_kp1)
                (mp.S_N_row_lt hkp1N hd₀N hkp1_lt_d₀ (hpage_kp1.trans hpage_d₀.symm))
                hc_kp1_σ hcol_σ_d₀)
          have hkp1_nN : ikp1 ∉ mp.S_N := fun hN ↦ absurd (congrArg Fin.val
            (mp.page_row_injOn_S_N hkN hN (h1k.1.trans (hσ_eq ▸ hpage_σ).symm)
              (hσ_eq ▸ hrow_σ).symm)) (by omega)
          have hkp1_even : Even (k + 1) := by rw [Nat.even_iff] at hk_even ⊢; omega
          refine ⟨fun t ht ↦ (Nat.le_succ_iff_eq_or_le.mp ht).elim (fun heq ↦ by
              obtain rfl : t = ikp1 := Fin.ext heq
              exact ⟨hσ_eq ▸ hpage_σ, (hσ_eq ▸ hrow_σ) ▸ h1k.2.1, hσ_eq ▸ hcol_σ_d₀,
                by simp [ikp1, hkp1_even, Finset.mem_sdiff, hσ_eq ▸ hσM, hkp1_nN]⟩) (h1 t),
            fun t ht ↦ (Nat.lt_succ_iff_lt_or_eq.mp ht).elim (h2 t) fun heq ↦ by
              obtain rfl : t = ik := Fin.ext heq
              refine ⟨by simp only [ik, hk_even, ↓reduceIte]; exact
                ⟨by change (mp.pt ik).row.val = (mp.pt ikp1).row.val
                    rw [← hσ_eq]; exact hrow_σ.symm,
                 by change (mp.pt ik).col.val < (mp.pt ikp1).col.val; rw [← hσ_eq]; exact hcol_k_σ,
                 by change σ.1 (δ ik) = ikp1; rw [hδk_eq, hσ_eq]⟩,
                by simp only [ik, hk0, ↓reduceIte]; exact hδk_eq⟩⟩
  obtain ⟨h1, h2⟩ := hInv j_hat.val hj_pos le_rfl
  let dstar := δ j_hat; let qstar := mp.actPt σ τ dstar
  have hdstar_ge : j_hat.val - 1 ≤ dstar.val := by
    by_contra hlt; let t : Fin mp.l := ⟨dstar.val + 1, by omega⟩
    have h4t := (h2 t (by dsimp [t]; omega)).2
    simp only [show t.val ≠ 0 by dsimp [t]; omega, ↓reduceIte] at h4t
    exact (by dsimp [t]; omega : t.val ≠ j_hat.val) (congrArg Fin.val (δ.injective
      (h4t.trans (Fin.ext (by change dstar.val + 1 - 1 = dstar.val; omega)))))
  have hσ_gt : dstar ∈ mp.S_M → j_hat < σ.1 dstar := fun hM ↦ by
    by_contra hle; have hle' : (σ.1 dstar).val ≤ j_hat.val := not_lt.mp hle
    have h2σ := (h1 (σ.1 dstar) hle').2.2.2
    have hev : Even (σ.1 dstar).val := by
      by_contra hodd; simp only [hodd, ↓reduceIte, Finset.mem_sdiff] at h2σ
      exact h2σ.2 (mp.symM_mem_S_M σ hM)
    by_cases h0eq : (σ.1 dstar).val = 0
    · exact ne_of_lt hj_pos (congrArg Fin.val (δ.injective (σ.1.injective
        (hσd₀_eq.trans (Fin.ext h0eq).symm))))
    · let s : Fin mp.l := ⟨(σ.1 dstar).val - 1, by omega⟩
      have hs_eq := (h2 s (by dsimp [s]; omega)).1
      simp only [show ¬ Even s.val by rw [Nat.even_iff] at hev ⊢; dsimp [s]; omega,
        ↓reduceIte] at hs_eq
      exact (by dsimp [s]; omega : s.val ≠ j_hat.val) (congrArg Fin.val (δ.injective
        (σ.1.injective (hs_eq.2.2.trans (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0eq)))))))
  have hτ_gt : dstar ∈ mp.S_N → j_hat < τ.1 dstar := fun hN ↦ by
    by_contra hle; have hle' : (τ.1 dstar).val ≤ j_hat.val := not_lt.mp hle
    have h2τ := (h1 (τ.1 dstar) hle').2.2.2
    have hodd : ¬ Even (τ.1 dstar).val := fun hev ↦ by
      simp only [hev, ↓reduceIte, Finset.mem_sdiff] at h2τ; exact h2τ.2 (mp.symN_mem_S_N τ hN)
    have hne0 : (τ.1 dstar).val ≠ 0 := fun h ↦ hodd (h ▸ Even.zero)
    let s : Fin mp.l := ⟨(τ.1 dstar).val - 1, by omega⟩
    have hs_eq := (h2 s (by dsimp [s]; omega)).1
    simp only [show Even s.val by rw [Nat.even_iff] at hodd ⊢; dsimp [s]; omega,
      ↓reduceIte] at hs_eq
    exact (by dsimp [s]; omega : s.val ≠ j_hat.val) (congrArg Fin.val (δ.injective
      (τ.1.injective (hs_eq.2.2.trans (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hne0)))))))
  let jm1 : Fin mp.l := ⟨j_hat.val - 1, by omega⟩
  have hstep_last := (h2 jm1 (by dsimp [jm1]; omega)).1
  rw [(Fin.ext (by change j_hat.val - 1 + 1 = j_hat.val; omega) :
    (⟨jm1.val + 1, by dsimp [jm1]; omega⟩ : Fin mp.l) = j_hat)] at hstep_last
  have h1j := h1 j_hat le_rfl; have h1jm1 := h1 jm1 (by dsimp [jm1]; omega)
  by_cases hj_even : Even j_hat.val
  · have hj_mem : j_hat ∈ mp.S_M \ mp.S_N := by simpa [hj_even] using h1j.2.2.2
    have hjM := (Finset.mem_sdiff.mp hj_mem).1
    have hjm1_odd : ¬ Even jm1.val := by rw [Nat.even_iff] at hj_even ⊢; dsimp [jm1]; omega
    have hjm1_mem : jm1 ∈ mp.S_N \ mp.S_M := by simpa [hjm1_odd] using h1jm1.2.2.2
    have ⟨hjm1N, hjm1nM⟩ := Finset.mem_sdiff.mp hjm1_mem
    have hprev : (mp.pt jm1).row.val = (mp.pt j_hat).row.val ∧
        (mp.pt jm1).col.val < (mp.pt j_hat).col.val := by
      simp only [hjm1_odd, ↓reduceIte] at hstep_last; exact ⟨hstep_last.1, hstep_last.2.1⟩
    have hcol_le_N : ∀ b ∈ mp.S_N, j_hat < b → (mp.pt j_hat).col.val ≤ (mp.pt b).col.val := by
      intro b hb hjb; by_contra hlt_c; have hlt_c' := lt_of_not_ge hlt_c
      have hb_lt_d₀ := (mp.S_N_lt_iff_col hb hd₀N).mpr (lt_trans hlt_c' h1j.2.2.1)
      have hjm1_lt_b : jm1 < b := lt_trans (Fin.lt_def.mpr (by dsimp [jm1]; omega)) hjb
      have hpage_b := mp.S_N_page_between hjm1N hb hd₀N hjm1_lt_b.le hb_lt_d₀.le h1jm1.1 hpage_d₀
      exact hno (mp.mk_strict_viol hjM hb hd₀M hd₀N (h1j.1.trans hpage_b.symm)
        (hpage_b.trans hpage_d₀.symm)
        (hprev.1 ▸ mp.S_N_row_lt hjm1N hb hjm1_lt_b (h1jm1.1.trans hpage_b.symm))
        (mp.S_N_row_lt hb hd₀N hb_lt_d₀ (hpage_b.trans hpage_d₀.symm)) hlt_c' h1j.2.2.1)
    by_cases hdM : dstar ∈ mp.S_M
    · have hj_le_d : j_hat ≤ dstar := Fin.le_def.mpr <| by
        have : dstar.val ≠ j_hat.val - 1 := fun h ↦ hjm1nM ((Fin.ext h : dstar = jm1) ▸ hdM); omega
      have hr_lt := (mp.S_M_lt_iff_row hjM (mp.symM_mem_S_M σ hdM)).mp (hσ_gt hdM)
      rcases (h1j.1 ▸ mp.S_M_page_le hjM hdM hj_le_d).eq_or_lt with hpeq | hplt
      · exact not_lt_of_ge (mp.ord_le_of_same_page (p := mp.pt j_hat) (q := qstar)
          (h1j.1.trans hpeq) hr_lt.le (by
            by_cases hdN : dstar ∈ mp.S_N
            · exact hcol_le_N (τ.1 dstar) (mp.symN_mem_S_N τ hdN) (hτ_gt hdN)
            · rw [actPt_col_val, τ.2 dstar hdN]
              exact hj_le_d.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
                (mp.S_M_col_lt hjM hdM hlt (h1j.1.trans hpeq)).le)) hq_lt
      · exact lt_asymm hq_lt (mp.ord_lt_of_page_lt_row_le (p := mp.pt j_hat) (q := qstar)
          (mp.tgt_page_of_mem_S_M hjM) (mp.tgt_page_of_mem_S_M hdM) (h1j.1.symm ▸ hplt) hr_lt.le)
    · have hdN := (mp.mem_S_M_or_S_N dstar).resolve_left hdM
      have hcol_le := hcol_le_N (τ.1 dstar) (mp.symN_mem_S_N τ hdN) (hτ_gt hdN)
      rcases (h1jm1.1 ▸ mp.S_N_page_le hjm1N hdN hdstar_ge).eq_or_lt with hpeq | hplt
      · exact not_lt_of_ge (mp.ord_le_of_same_page (p := mp.pt j_hat) (q := qstar)
          (h1j.1.trans hpeq) (by
            rw [actPt_row_val, σ.2 dstar hdM]
            exact (Fin.le_def.mpr hdstar_ge : jm1 ≤ dstar).eq_or_lt.elim (fun h ↦ h ▸ hprev.1.ge)
              fun hlt ↦ (hprev.1 ▸ mp.S_N_row_lt hjm1N hdN hlt (h1jm1.1.trans hpeq)).le)
          hcol_le) hq_lt
      · exact lt_asymm hq_lt (mp.ord_lt_of_page_lt_col_le (p := mp.pt j_hat) (q := qstar)
          (by rw [h1j.1, ← hpage_d₀]; exact mp.src_page_of_mem_S_N hd₀N)
          (mp.src_page_of_mem_S_N hdN) (h1j.1.symm ▸ hplt) hcol_le)
  · have hj_mem : j_hat ∈ mp.S_N \ mp.S_M := by simpa [hj_even] using h1j.2.2.2
    have hjN := (Finset.mem_sdiff.mp hj_mem).1
    have hjm1_even : Even jm1.val := by rw [Nat.even_iff] at hj_even ⊢; dsimp [jm1]; omega
    have hjm1_mem : jm1 ∈ mp.S_M \ mp.S_N := by simpa [hjm1_even] using h1jm1.2.2.2
    have ⟨hjm1M, hjm1nN⟩ := Finset.mem_sdiff.mp hjm1_mem
    have hprev : (mp.pt jm1).row.val < (mp.pt j_hat).row.val ∧
        (mp.pt jm1).col.val = (mp.pt j_hat).col.val := by
      simp only [hjm1_even, ↓reduceIte] at hstep_last; exact ⟨hstep_last.1, hstep_last.2.1⟩
    have hrow_le_M : ∀ a ∈ mp.S_M, j_hat < a → (mp.pt j_hat).row.val ≤ (mp.pt a).row.val := by
      intro a ha hja; by_contra hlt_r; have hlt_r' := lt_of_not_ge hlt_r
      have ha_lt_d₀ := (mp.S_M_lt_iff_row ha hd₀M).mpr (lt_trans hlt_r' h1j.2.1)
      have hjm1_lt_a : jm1 < a := lt_trans (Fin.lt_def.mpr (by dsimp [jm1]; omega)) hja
      have hpage_a := mp.S_M_page_between hjm1M ha hd₀M hjm1_lt_a.le ha_lt_d₀.le h1jm1.1 hpage_d₀
      exact hno (mp.mk_strict_viol ha hjN hd₀M hd₀N (hpage_a.trans h1j.1.symm)
        (h1j.1.trans hpage_d₀.symm) hlt_r' h1j.2.1
        (hprev.2 ▸ mp.S_M_col_lt hjm1M ha hjm1_lt_a (h1jm1.1.trans hpage_a.symm))
        (mp.S_M_col_lt ha hd₀M ha_lt_d₀ (hpage_a.trans hpage_d₀.symm)))
    by_cases hdN : dstar ∈ mp.S_N
    · have hj_le_d : j_hat ≤ dstar := Fin.le_def.mpr <| by
        have : dstar.val ≠ j_hat.val - 1 := fun h ↦ hjm1nN ((Fin.ext h : dstar = jm1) ▸ hdN); omega
      have hc_lt := (mp.S_N_lt_iff_col hjN (mp.symN_mem_S_N τ hdN)).mp (hτ_gt hdN)
      rcases (h1j.1 ▸ mp.S_N_page_le hjN hdN hj_le_d).eq_or_lt with hpeq | hplt
      · exact not_lt_of_ge (mp.ord_le_of_same_page (p := mp.pt j_hat) (q := qstar)
          (h1j.1.trans hpeq) (by
            by_cases hdM : dstar ∈ mp.S_M
            · exact hrow_le_M (σ.1 dstar) (mp.symM_mem_S_M σ hdM) (hσ_gt hdM)
            · rw [actPt_row_val, σ.2 dstar hdM]
              exact hj_le_d.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
                (mp.S_N_row_lt hjN hdN hlt (h1j.1.trans hpeq)).le) hc_lt.le) hq_lt
      · exact lt_asymm hq_lt (mp.ord_lt_of_page_lt_col_le (p := mp.pt j_hat) (q := qstar)
          (mp.src_page_of_mem_S_N hjN) (mp.src_page_of_mem_S_N hdN) (h1j.1.symm ▸ hplt) hc_lt.le)
    · have hdM := (mp.mem_S_M_or_S_N dstar).resolve_right hdN
      have hrow_le := hrow_le_M (σ.1 dstar) (mp.symM_mem_S_M σ hdM) (hσ_gt hdM)
      rcases (h1jm1.1 ▸ mp.S_M_page_le hjm1M hdM hdstar_ge).eq_or_lt with hpeq | hplt
      · exact not_lt_of_ge (mp.ord_le_of_same_page (p := mp.pt j_hat) (q := qstar)
          (h1j.1.trans hpeq) hrow_le (by
            rw [actPt_col_val, τ.2 dstar hdN]
            exact (Fin.le_def.mpr hdstar_ge : jm1 ≤ dstar).eq_or_lt.elim (fun h ↦ h ▸ hprev.2.ge)
              fun hlt ↦ (hprev.2 ▸ mp.S_M_col_lt hjm1M hdM hlt (h1jm1.1.trans hpeq)).le)) hq_lt
      · exact lt_asymm hq_lt (mp.ord_lt_of_page_lt_row_le (p := mp.pt j_hat) (q := qstar)
          (by rw [h1j.1, ← hpage_d₀]; exact mp.tgt_page_of_mem_S_M hd₀M)
          (mp.tgt_page_of_mem_S_M hdM) (h1j.1.symm ▸ hplt) hrow_le)

private theorem false_of_not_hasStrictPointViolation_of_lt :
    ∀ n : ℕ, ∀ (mp : MinorPair) (σ : mp.symM) (τ : mp.symN),
      mp.l = n → ¬ HasStrictPointViolation mp.ptsM mp.ptsN →
      mp.lcmExp ≺[lexOrder mp.ord] mp.L_exp σ τ → False := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro mp σ τ hlen hno hlt
    by_cases hfix : ∃ i : Fin mp.l, mp.actPt σ τ i = mp.pt i
    · obtain ⟨i, hi⟩ := hfix
      obtain ⟨mp', σ', τ', hlt_l, hno', hlt'⟩ := mp.deleteMinorPair_step hi hno hlt
      exact ih mp'.l (hlen ▸ hlt_l) mp' σ' τ' rfl hno' hlt'
    · push Not at hfix
      obtain ⟨j_hat, hq_eq, hq_lt⟩ := (mp.lcmExp_lt_L_exp_iff_sorted σ τ).mp hlt
      rcases Nat.eq_zero_or_pos j_hat.val with hj0 | hj_pos
      · exact mp.no_gt_at_zero hno j_hat hj0 hq_lt
      · have hl_pos : 0 < mp.l := lt_trans hj_pos j_hat.isLt; let i0 : Fin mp.l := ⟨0, hl_pos⟩
        by_cases h0_inter : i0 ∈ mp.S_M ∩ mp.S_N
        · let d₀ := mp.sortPerm σ τ i0
          obtain ⟨hd₀_inter, hpage, hσd₀, hτd₀⟩ :=
            mp.preimage_of_mem_inter h0_inter (hq_eq i0 hj_pos)
          have hπ := mp.swap_mem_incidSubgroup h0_inter hd₀_inter hpage
          let πM : mp.symM := ⟨Equiv.swap i0 d₀, mp.incidSubgroup_le_symM hπ⟩
          let πN : mp.symN := ⟨Equiv.swap i0 d₀, mp.incidSubgroup_le_symN hπ⟩
          have hfix0 : mp.actPt (σ * πM) (τ * πN) i0 = mp.pt i0 := (mp.actPt_fixed_iff _ _ i0).mpr
            ⟨by simp [πM, d₀, hσd₀], by simp [πN, d₀, hτd₀]⟩
          obtain ⟨mp', σ', τ', hlt_l, hno', hlt'⟩ :=
            mp.deleteMinorPair_step hfix0 hno ((mp.L_exp_mul_swap σ τ hπ).symm ▸ hlt)
          exact ih mp'.l (hlen ▸ hlt_l) mp' σ' τ' rfl hno' hlt'
        · by_cases h0M : i0 ∈ mp.S_M
          · exact mp.zigzag_contradiction hno hfix hj_pos hq_eq hq_lt
              (Finset.mem_sdiff.mpr ⟨h0M, fun h ↦ h0_inter (Finset.mem_inter.mpr ⟨h0M, h⟩)⟩)
          · have h0N := (mp.mem_S_M_or_S_N i0).resolve_left h0M
            obtain ⟨mp', σ', τ', _, hno', hfix', hlt', h0'⟩ :=
              mp.opp_transfer hno hfix hlt hl_pos (Finset.mem_sdiff.mpr ⟨h0N, h0M⟩)
            obtain ⟨j_hat', hq_eq', hq_lt'⟩ := (mp'.lcmExp_lt_L_exp_iff_sorted σ' τ').mp hlt'
            rcases Nat.eq_zero_or_pos j_hat'.val with hj0' | hj_pos'
            · exact mp'.no_gt_at_zero hno' j_hat' hj0' hq_lt'
            · exact mp'.zigzag_contradiction hno' hfix' hj_pos' hq_eq' hq_lt' h0'

/-- Existence of a strict point violation between `ptsM` and `ptsN` is equivalent to the existence
of `(σ, τ) ∈ Sym(S_M) × Sym(S_N)` with `lcmExp ≺ L_exp σ τ`. -/
theorem hasStrictPointViolation_iff_exists_L_exp_gt (mp : MinorPair) :
    HasStrictPointViolation mp.ptsM mp.ptsN ↔
      ∃ (σ : mp.symM) (τ : mp.symN), mp.lcmExp ≺[lexOrder mp.ord] mp.L_exp σ τ :=
  ⟨mp.exists_L_exp_gt_of_hasStrictPointViolation, fun ⟨σ, τ, hlt⟩ ↦ by
    by_contra hno; exact false_of_not_hasStrictPointViolation_of_lt mp.l mp σ τ rfl hno hlt⟩

private theorem hasStrictViolation_iff_point {K : Type*} [CommSemiring K]
    {Q : BipartiteQuiver} {m : Fin Q.numVertices → ℕ} (ord : LinearOrder (LatticePoint Q m))
    (M N : MvPolynomial (LatticePoint Q m) K) :
    HasStrictViolation ord M N ↔ HasStrictPointViolation (minorVars ord M) (minorVars ord N) :=
  Iff.rfl
private theorem minorM_eq_pseudo (mp : MinorPair) (K : Type*) [CommRing K] :
    mp.minorM K = pseudoMinor mp.Q mp.m K mp.γ₁ mp.rowsM mp.colsM := rfl
private theorem minorN_eq_pseudo (mp : MinorPair) (K : Type*) [CommRing K] :
    mp.minorN K = pseudoMinor mp.Q mp.m K mp.γ₂ mp.rowsN mp.colsN := rfl
private theorem P_MN_eq_sub (mp : MinorPair) (K : Type*) [CommRing K] :
    mp.P_MN K =
      (∑ c : mp.symM ⧸ mp.incidSubgroupM, if c = QuotientGroup.mk 1 then 0 else mp.P_rowQuot K c) -
      (∑ c : mp.symN ⧸ mp.incidSubgroupN, if c = QuotientGroup.mk 1 then 0 else mp.P_colQuot K c) :=
  rfl

/-- Polynomial-level formulation of `hasStrictPointViolation_iff_exists_L_exp_gt` for
`(mp.minorM K, mp.minorN K)` over any nontrivial commutative ring `K`. -/
theorem hasStrictViolation_minorM_minorN_iff (mp : MinorPair) (K : Type*) [CommRing K]
    [Nontrivial K] :
    HasStrictViolation mp.ord (mp.minorM K) (mp.minorN K) ↔
      ∃ (σ : mp.symM) (τ : mp.symN), mp.lcmExp ≺[lexOrder mp.ord] mp.L_exp σ τ := by
  rw [hasStrictViolation_iff_point, minorM_eq_pseudo, minorN_eq_pseudo,
    minorVars_pseudoMinor (mp.hord mp.γ₁) mp.hrowsM mp.hcolsM,
    minorVars_pseudoMinor (mp.hord mp.γ₂) mp.hrowsN mp.hcolsN]
  exact mp.hasStrictPointViolation_iff_exists_L_exp_gt

/-! ### Section 5: Absence of `L` in `P(M, N)` -/

private theorem support_P_row_subset (mp : MinorPair) (K : Type*) [CommRing K]
    {σ : mp.symM} {e : LatticePoint mp.Q mp.m →₀ ℕ} (he : e ∈ (mp.P_row K σ).support) :
    ∃ τ : mp.symN, e = mp.L_exp σ τ := by
  rw [MvPolynomial.mem_support_iff, P_row_def, coeff_sum] at he
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [coeff_smul, mp.L_poly_eq_monomial K σ τ, coeff_monomial] at hτ
  exact ⟨τ, by by_contra hne; rw [ite_eq_right (Ne.symm hne), smul_zero] at hτ; exact hτ rfl⟩
private theorem support_P_col_subset (mp : MinorPair) (K : Type*) [CommRing K]
    {τ : mp.symN} {e : LatticePoint mp.Q mp.m →₀ ℕ} (he : e ∈ (mp.P_col K τ).support) :
    ∃ σ : mp.symM, e = mp.L_exp σ τ := by
  rw [MvPolynomial.mem_support_iff, P_col_def, coeff_sum] at he
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [coeff_smul, mp.L_poly_eq_monomial K σ τ, coeff_monomial] at hσ
  exact ⟨σ, by by_contra hne; rw [ite_eq_right (Ne.symm hne), smul_zero] at hσ; exact hσ rfl⟩

/-- No non-identity row-quotient term `P_{\overline{σ}, ·}` (`\overline{σ} ≠ 1`) contains the
monomial `L`. -/
theorem coeff_P_rowQuot_lcmExp (mp : MinorPair) (K : Type*) [CommRing K]
    {c : mp.symM ⧸ mp.incidSubgroupM} (hc : c ≠ QuotientGroup.mk 1) :
    (mp.P_rowQuot K c).coeff mp.lcmExp = 0 := by
  induction c using QuotientGroup.induction_on with
  | H σ => rw [P_rowQuot_mk]; by_contra hne
           obtain ⟨τ, heq⟩ := mp.support_P_row_subset K (MvPolynomial.mem_support_iff.mpr hne)
           obtain ⟨π, hπ, hσ, -⟩ := (mp.L_exp_eq_lcmExp_iff σ τ).mp heq.symm
           have hmem : σ ∈ mp.incidSubgroupM := show σ.1 ∈ mp.incidSubgroup from hσ.symm ▸ hπ
           exact hc (QuotientGroup.eq.mpr (by simpa using mp.incidSubgroupM.inv_mem hmem))

/-- No non-identity column-quotient term `P_{·, \overline{τ}}` (`\overline{τ} ≠ 1`) contains the
monomial `L`. -/
theorem coeff_P_colQuot_lcmExp (mp : MinorPair) (K : Type*) [CommRing K]
    {c : mp.symN ⧸ mp.incidSubgroupN} (hc : c ≠ QuotientGroup.mk 1) :
    (mp.P_colQuot K c).coeff mp.lcmExp = 0 := by
  induction c using QuotientGroup.induction_on with
  | H τ => rw [P_colQuot_mk]; by_contra hne
           obtain ⟨σ, heq⟩ := mp.support_P_col_subset K (MvPolynomial.mem_support_iff.mpr hne)
           obtain ⟨π, hπ, -, hτ⟩ := (mp.L_exp_eq_lcmExp_iff σ τ).mp heq.symm
           have hmem : τ ∈ mp.incidSubgroupN := show τ.1 ∈ mp.incidSubgroup from hτ.symm ▸ hπ
           exact hc (QuotientGroup.eq.mpr (by simpa using mp.incidSubgroupN.inv_mem hmem))

/-- The polynomial `P(M, N)` has coefficient `0` at `L = lcm(LM(M), LM(N))`. -/
theorem coeff_P_MN_lcmExp (mp : MinorPair) (K : Type*) [CommRing K] :
    (mp.P_MN K).coeff mp.lcmExp = 0 := by
  rw [P_MN_eq_sub, coeff_sub, coeff_sum, coeff_sum, Finset.sum_eq_zero (fun c _ ↦ by
      by_cases hc : c = QuotientGroup.mk 1 <;> simp [hc, mp.coeff_P_rowQuot_lcmExp K]),
    Finset.sum_eq_zero (fun c _ ↦ by
      by_cases hc : c = QuotientGroup.mk 1 <;> simp [hc, mp.coeff_P_colQuot_lcmExp K]), sub_zero]

/-- Every exponent in the support of `P(M, N)` has the form `L_exp σ τ` and is distinct from
`lcmExp`. -/
theorem P_MN_support_subset (mp : MinorPair) (K : Type*) [CommRing K]
    {e : LatticePoint mp.Q mp.m →₀ ℕ} (he : e ∈ (mp.P_MN K).support) :
    (∃ (σ : mp.symM) (τ : mp.symN), e = mp.L_exp σ τ) ∧ e ≠ mp.lcmExp := by
  refine ⟨?_, fun h ↦ MvPolynomial.mem_support_iff.mp he (h ▸ mp.coeff_P_MN_lcmExp K)⟩
  rw [MvPolynomial.mem_support_iff, P_MN_eq_sub, coeff_sub, coeff_sum, coeff_sum] at he
  by_cases hrow : (∑ c : mp.symM ⧸ mp.incidSubgroupM,
      (if c = QuotientGroup.mk 1 then (0 : MvPolynomial (LatticePoint mp.Q mp.m) K)
        else mp.P_rowQuot K c).coeff e) ≠ 0
  · obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrow
    simp only [ite_eq_right (fun h ↦ hc (by simp [h]) : c ≠ QuotientGroup.mk 1)] at hc
    induction c using QuotientGroup.induction_on with
    | H σ => rw [P_rowQuot_mk] at hc
             exact ⟨σ, (mp.support_P_row_subset K (MvPolynomial.mem_support_iff.mpr hc)).choose,
               (mp.support_P_row_subset K (MvPolynomial.mem_support_iff.mpr hc)).choose_spec⟩
  · push Not at hrow
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (fun h ↦ he (by rw [hrow, h, sub_zero]) : (∑ c : mp.symN ⧸ mp.incidSubgroupN,
        (if c = QuotientGroup.mk 1 then (0 : MvPolynomial (LatticePoint mp.Q mp.m) K)
          else mp.P_colQuot K c).coeff e) ≠ 0)
    simp only [ite_eq_right (fun h ↦ hc (by simp [h]) : c ≠ QuotientGroup.mk 1)] at hc
    induction c using QuotientGroup.induction_on with
    | H τ => rw [P_colQuot_mk] at hc
             exact ⟨(mp.support_P_col_subset K (MvPolynomial.mem_support_iff.mpr hc)).choose, τ,
               (mp.support_P_col_subset K (MvPolynomial.mem_support_iff.mpr hc)).choose_spec⟩

/-- Absence of strict point violations implies that `P(M, N)` has sufficiently small leading
terms. -/
theorem hasSufficientlySmallLeadingTerms_of_not_hasStrictViolation (mp : MinorPair) (K : Type*)
    [CommRing K] (hno : ¬ HasStrictPointViolation mp.ptsM mp.ptsN) :
    mp.HasSufficientlySmallLeadingTerms K := by
  have hle : ∀ (σ : mp.symM) (τ : mp.symN), mp.L_exp σ τ ≼[lexOrder mp.ord] mp.lcmExp :=
    fun σ τ ↦ not_lt.mp fun h ↦ hno (mp.hasStrictPointViolation_iff_exists_L_exp_gt.mpr ⟨σ, τ, h⟩)
  refine ⟨fun c hc hne ↦ ?_, fun c hc hne ↦ ?_⟩
  · have hm := MvPolynomial.mem_support_iff.mpr ((lexOrder mp.ord).leadingCoeff_ne_zero_iff.mpr hne)
    have hneL : (lexOrder mp.ord).degree (mp.P_rowQuot K c) ≠ mp.lcmExp := fun h ↦
      MvPolynomial.mem_support_iff.mp hm (h ▸ mp.coeff_P_rowQuot_lcmExp K hc)
    induction c using QuotientGroup.induction_on with
    | H σ => rw [P_rowQuot_mk] at hm hneL ⊢; obtain ⟨τ, hτ⟩ := mp.support_P_row_subset K hm
             exact lt_of_le_of_ne (hτ ▸ hle σ τ) fun h ↦ hneL ((lexOrder mp.ord).toSyn.injective h)
  · have hm := MvPolynomial.mem_support_iff.mpr ((lexOrder mp.ord).leadingCoeff_ne_zero_iff.mpr hne)
    have hneL : (lexOrder mp.ord).degree (mp.P_colQuot K c) ≠ mp.lcmExp := fun h ↦
      MvPolynomial.mem_support_iff.mp hm (h ▸ mp.coeff_P_colQuot_lcmExp K hc)
    induction c using QuotientGroup.induction_on with
    | H τ => rw [P_colQuot_mk] at hm hneL ⊢; obtain ⟨σ, hσ⟩ := mp.support_P_col_subset K hm
             exact lt_of_le_of_ne (hσ ▸ hle σ τ) fun h ↦ hneL ((lexOrder mp.ord).toSyn.injective h)

/-- If `(mp.minorM K, mp.minorN K)` has no strict violation over a nontrivial commutative ring `K`,
then `M` and `N` are connected by a one-step S-polynomial chain in
`D_u(A_{γ₁}) ∪ D_v(A_{γ₂})`. -/
theorem hasSPolynomialChain_of_not_hasStrictViolation (mp : MinorPair) (K : Type*) [CommRing K]
    [Nontrivial K] (hno : ¬ HasStrictViolation mp.ord (mp.minorM K) (mp.minorN K)) :
    (lexOrder mp.ord).HasSPolynomialChain
      (minorSet mp.Q mp.m K mp.γ₁ mp.u ∪ minorSet mp.Q mp.m K mp.γ₂ mp.v)
      (mp.minorM K) (mp.minorN K) := by
  refine mp.hasSPolynomialChain_of_hasSufficientlySmallLeadingTerms K
    (mp.hasSufficientlySmallLeadingTerms_of_not_hasStrictViolation K ?_)
  rwa [hasStrictViolation_iff_point, minorM_eq_pseudo, minorN_eq_pseudo,
    minorVars_pseudoMinor (mp.hord mp.γ₁) mp.hrowsM mp.hcolsM,
    minorVars_pseudoMinor (mp.hord mp.γ₂) mp.hrowsN mp.hcolsN] at hno

end MinorPair

end Papers.arxiv_2305_01724
