module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slava Naprienko, "Free fermionic Schur
   functions", arXiv:2301.12110, https://arxiv.org/abs/2301.12110, DOI:
   https://doi.org/10.1016/j.aim.2023.109413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12110.MayaRibbons

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ribbon Weights, Weight Duality, and Free Fermionic Schur Functions

This module formalizes explicit ribbon weights (`lem:operatorexplicitrow`, `eq:dualribbonweight`),
weight duality (`lem:weightduality`), and the definitions and finite-grid representations of free
fermionic Schur functions `ffSchur` and dual free fermionic Schur functions `dualFFSchur`
(Sections 4.2 and 5) from Slava Naprienko, *Free fermionic Schur functions* (`arXiv:2301.12110`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-! ### Section 4.2: Explicit ribbon weights (`lem:operatorexplicitrow`, `eq:dualribbonweight`) -/
section RibbonWeights
variable {K : Type*} [Field K]

/-- Weight $\mathrm{wt}_{a,b}(r; x, y)$ of a ribbon $r$ (`lem:operatorexplicitrow`). -/
noncomputable def ribbonWeight (a b : ℤ → K) (x y : K) (r : Finset (ℕ × ℕ)) : K :=
  if hne : r.Nonempty then
    let k := r.inf' hne cellContent; let M := r.sup' hne cellContent
    ((1 - a k * b k) * (x + y)) / ((1 + b k * y) * (1 - b (M + 1) * x)) *
      ∏ p ∈ r, if hasLeftNeighbor r p then (x - a (cellContent p)) / (1 - b (cellContent p) * x)
        else if hasBottomNeighbor r p then (y + a (cellContent p)) / (1 + b (cellContent p) * y)
        else 1
  else 1

theorem ribbonWeight_def (a b : ℤ → K) (x y : K) (r : Finset (ℕ × ℕ)) :
    ribbonWeight a b x y r =
      if hne : r.Nonempty then
        let k := r.inf' hne cellContent; let M := r.sup' hne cellContent
        ((1 - a k * b k) * (x + y)) / ((1 + b k * y) * (1 - b (M + 1) * x)) *
          ∏ p ∈ r,
            if hasLeftNeighbor r p then (x - a (cellContent p)) / (1 - b (cellContent p) * x)
            else if hasBottomNeighbor r p then (y + a (cellContent p)) / (1 + b (cellContent p) * y)
            else 1
      else 1 := by rfl

/-- Dual weight $\widehat{\mathrm{wt}}_{a,b}(r; x, y)$ of a ribbon $r$ (`eq:dualribbonweight`). -/
noncomputable def dualRibbonWeight (a b : ℤ → K) (x y : K) (r : Finset (ℕ × ℕ)) : K :=
  if hne : r.Nonempty then
    let k := r.inf' hne cellContent; let M := r.sup' hne cellContent
    ((1 - a (M + 1) * b (M + 1)) * (x + y)) / ((1 + a (M + 1) * y) * (1 - a k * x)) *
      ∏ p ∈ r, if hasRightNeighbor r p then
          (x - b (cellContent p + 1)) / (1 - a (cellContent p + 1) * x)
        else if hasTopNeighbor r p then
          (y + b (cellContent p + 1)) / (1 + a (cellContent p + 1) * y)
        else 1
  else 1

theorem dualRibbonWeight_def (a b : ℤ → K) (x y : K) (r : Finset (ℕ × ℕ)) :
    dualRibbonWeight a b x y r =
      if hne : r.Nonempty then
        let k := r.inf' hne cellContent; let M := r.sup' hne cellContent
        ((1 - a (M + 1) * b (M + 1)) * (x + y)) / ((1 + a (M + 1) * y) * (1 - a k * x)) *
          ∏ p ∈ r, if hasRightNeighbor r p then
              (x - b (cellContent p + 1)) / (1 - a (cellContent p + 1) * x)
            else if hasTopNeighbor r p then
              (y + b (cellContent p + 1)) / (1 + a (cellContent p + 1) * y)
            else 1
      else 1 := by rfl

private lemma colLen_le_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) (j : ℕ) :
    μ.colLen j ≤ lam.colLen j :=
  not_lt.mp fun hlt ↦
    absurd (h (YoungDiagram.mem_iff_lt_colLen.mpr hlt))
      (by rw [YoungDiagram.mem_iff_lt_colLen]; omega)

private lemma rowLen_le_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) (i : ℕ) :
    μ.rowLen i ≤ lam.rowLen i :=
  not_lt.mp fun hlt ↦
    absurd (h (YoungDiagram.mem_iff_lt_rowLen.mpr hlt))
      (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega)

private lemma windowBound_subdiagram_le {N M : ℕ} {c : ℤ} {μ ν lam : YoungDiagram}
    (hN : windowNegBound c μ lam ≤ N) (hM : windowPosBound c μ lam ≤ M) (hν : ν ≤ lam) :
    windowNegBound c ⊥ lam ≤ N ∧ windowPosBound c ⊥ lam ≤ M ∧ windowNegBound c μ ν ≤ N ∧
      windowPosBound c μ ν ≤ M ∧ windowNegBound c ν lam ≤ N ∧ windowPosBound c ν lam ≤ M := by
  have := colLen_le_of_le hν 0; have := rowLen_le_of_le hν 0
  simp only [windowNegBound_def, windowPosBound_def, YoungDiagram.colLen_bot,
    YoungDiagram.rowLen_bot, Nat.zero_max] at hN hM ⊢; omega

private lemma mem_alphaSet_iff_of_notMem_content {μ lam : YoungDiagram} (hle : μ ≤ lam)
    (hno : HasNoTwoByTwo μ lam) {u : ℤ} (hu : u ∉ (skewCells μ lam).image cellContent)
    (hu1 : u - 1 ∉ (skewCells μ lam).image cellContent) :
    u ∈ alphaSet 0 lam ↔ u ∈ alphaSet 0 μ := by
  classical
  have hd : ∀ q ∉ (skewCells μ lam).image cellContent, diagLen lam q = diagLen μ q := fun q hq ↦ by
    have := diagLen_eq_of_le_noTwoByTwo hle hno q; have := mt this.2.2.mpr hq; omega
  have e1 := diagLen_succ_eq μ (u - 1); have e2 := diagLen_succ_eq lam (u - 1)
  rw [sub_add_cancel] at e1 e2; rw [hd u hu, hd (u - 1) hu1] at e2
  constructor <;> intro h <;> by_contra hn <;> simp only [h, hn, ↓reduceIte] at e1 e2 <;> omega

private lemma prod_window_ratio_eq_prod_ribbons {μ lam : YoungDiagram} (c : ℤ)
    (f : ℤ → K) (W : Finset (ℕ × ℕ) → K)
    (hout : ∀ u : ℤ, -(windowNegBound c μ lam : ℤ) + 1 ≤ u + c → u + c ≤ windowPosBound c μ lam →
      u ∉ (skewCells μ lam).image cellContent → u - 1 ∉ (skewCells μ lam).image cellContent →
      f (u + c) = 1)
    (hrib : ∀ k ∈ ((skewCells μ lam).image cellContent).filter
      (fun k ↦ k - 1 ∉ (skewCells μ lam).image cellContent),
      let K₀ := maxContigContent ((skewCells μ lam).image cellContent) k
      f (k + c) * (f (K₀ + 1 + c) * ∏ u ∈ Finset.Icc (k + 1) K₀, f (u + c)) =
        W ((skewCells μ lam).filter (fun p ↦ k ≤ cellContent p ∧ cellContent p ≤ K₀))) :
    (∏ p ∈ Finset.Icc (-(windowNegBound c μ lam : ℤ) + 1) (windowPosBound c μ lam), f p) =
      ∏ r ∈ ribbons μ lam, W r := by
  classical
  set n := windowNegBound c μ lam; set m := windowPosBound c μ lam
  let C := (skewCells μ lam).image cellContent; let starts := C.filter (fun k ↦ k - 1 ∉ C)
  let J (k : ℤ) : Finset ℤ := (Finset.Icc k (maxContigContent C k + 1)).image (· + c)
  have hb := windowBounds_ineq c μ lam
  have hJ_sub : starts.biUnion J ⊆ Finset.Icc (-(n : ℤ) + 1) m := fun p hp ↦ by
    obtain ⟨k, hk, hpJ⟩ := Finset.mem_biUnion.mp hp; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hpJ
    obtain ⟨hkK, hIccK, _⟩ := maxContigContent_spec (Finset.mem_filter.mp hk).1
    have := skewCells_content_bounds (Finset.mem_filter.mp hk).1
    have := skewCells_content_bounds (hIccK (Finset.mem_Icc.mpr ⟨hkK, le_rfl⟩))
    rw [Finset.mem_Icc] at hw ⊢; omega
  have hsep : ∀ {k₁ k₂}, k₁ ∈ starts → k₂ ∈ starts → k₁ < k₂ → maxContigContent C k₁ + 1 < k₂ := by
    intro k₁ k₂ hk₁ hk₂ hlt
    obtain ⟨_, hIcc₁, hK₁⟩ := maxContigContent_spec (Finset.mem_filter.mp hk₁).1
    by_contra hle; rcases lt_or_eq_of_le (not_lt.mp hle) with _ | heq
    · exact (Finset.mem_filter.mp hk₂).2 (hIcc₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact hK₁ (heq ▸ (Finset.mem_filter.mp hk₂).1)
  have hJ_disj : (starts : Set ℤ).PairwiseDisjoint J := fun k₁ hk₁ k₂ hk₂ hne ↦
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨u₂, hu₂, _⟩ := Finset.mem_image.mp hp2; rw [Finset.mem_Icc] at hu₁ hu₂
      rcases lt_or_gt_of_ne hne with h | h
      · have := hsep hk₁ hk₂ h; omega
      · have := hsep hk₂ hk₁ h; omega
  rw [← Finset.prod_subset hJ_sub (fun p hp hpnot ↦ ?_), Finset.prod_biUnion hJ_disj]
  · have hrib_inj : Set.InjOn (fun k ↦ (skewCells μ lam).filter (fun p ↦ k ≤ cellContent p ∧
        cellContent p ≤ maxContigContent C k)) (starts : Set ℤ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      obtain ⟨_, hi₁, _⟩ := ribbon_inf_sup_eq (μ := μ) (lam := lam) (Finset.mem_filter.mp hk₁).1
      obtain ⟨_, hi₂, _⟩ := ribbon_inf_sup_eq (μ := μ) (lam := lam) (Finset.mem_filter.mp hk₂).1
      exact hi₁.symm.trans ((by congr 1 : _ = _).trans hi₂)
    rw [ribbons_def, Finset.prod_image hrib_inj]; refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkK := (maxContigContent_spec (Finset.mem_filter.mp hk).1).1
    have hsp : Finset.Icc k (maxContigContent C k + 1) = insert k
        (insert (maxContigContent C k + 1) (Finset.Icc (k + 1) (maxContigContent C k))) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [J]; rw [hsp, Finset.image_insert, Finset.image_insert,
      Finset.prod_insert (by simp [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.prod_insert (by simp [Finset.mem_Icc]), Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
    exact hrib k hk
  · have hex_st : ∀ w ∈ C, ∃ k ∈ starts, k ≤ w ∧ w ≤ maxContigContent C k := fun w hwC ↦ by
      have hex : ∃ t : ℕ, w - ((t : ℤ) + 1) ∉ C :=
        ⟨(w + (lam.colLen 0 : ℤ)).toNat, fun hm ↦ by have := (skewCells_content_bounds hm).1; omega⟩
      let t₀ := Nat.find hex; let k := w - (t₀ : ℤ)
      have hIcc_w : Finset.Icc k w ⊆ C := fun x hx ↦ by
        rw [Finset.mem_Icc] at hx; rcases eq_or_lt_of_le hx.2 with rfl | _; · exact hwC
        convert not_not.mp (Nat.find_min hex (by omega : (w - x - 1).toNat < t₀)) using 1; omega
      have hk_st : k ∈ starts := Finset.mem_filter.mpr
        ⟨hIcc_w (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
          (by dsimp [k]; ring : k - 1 = w - ((t₀ : ℤ) + 1)) ▸ Nat.find_spec hex⟩
      have hsp := maxContigContent_spec (Finset.mem_filter.mp hk_st).1
      exact ⟨k, hk_st, by omega, by_contra fun hgt ↦ hsp.2.2
        (hIcc_w (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))⟩
    rw [Finset.mem_Icc] at hp; set u := p - c; rw [(by ring : p = u + c)]
    have hmemJ : ∀ w ∈ C, u = w ∨ u = w + 1 → p ∈ starts.biUnion J := fun w hw hdw ↦ by
      obtain ⟨k, hk_st, h1, h2⟩ := hex_st w hw
      exact Finset.mem_biUnion.mpr ⟨k, hk_st,
        Finset.mem_image.mpr ⟨u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩⟩
    exact hout u (by omega) (by omega) (fun huC ↦ hpnot (hmemJ u huC (Or.inl rfl)))
      (fun hu1C ↦ hpnot (hmemJ (u - 1) hu1C (Or.inr (by ring))))

private lemma ribbon_interior_prod {μ lam : YoungDiagram} (hle : μ ≤ lam)
    (hno : HasNoTwoByTwo μ lam) {k K₀ : ℤ}
    (hk : k ∈ ((skewCells μ lam).image cellContent).filter
      (fun k ↦ k - 1 ∉ (skewCells μ lam).image cellContent))
    (hK₀ : K₀ = maxContigContent ((skewCells μ lam).image cellContent) k) (g fL fB : ℤ → K)
    (hL : ∀ u ∈ Finset.Icc (k + 1) K₀, u ∉ alphaSet 0 lam → u ∉ alphaSet 0 μ → g u = fL u)
    (hB : ∀ u ∈ Finset.Icc (k + 1) K₀, u ∈ alphaSet 0 lam → u ∈ alphaSet 0 μ → g u = fB u) :
    let r := (skewCells μ lam).filter (fun p ↦ k ≤ cellContent p ∧ cellContent p ≤ K₀)
    (∏ p ∈ r, if hasLeftNeighbor r p then fL (cellContent p)
      else if hasBottomNeighbor r p then fB (cellContent p) else 1) =
      ∏ u ∈ Finset.Icc (k + 1) K₀, g u ∧
    (∏ p ∈ r, if hasRightNeighbor r p then fL (cellContent p + 1)
      else if hasTopNeighbor r p then fB (cellContent p + 1) else 1) =
      ∏ u ∈ Finset.Icc (k + 1) K₀, g u := by
  subst hK₀
  classical
  set K₀ := maxContigContent ((skewCells μ lam).image cellContent) k; intro r
  obtain ⟨_, hIccK, _⟩ := maxContigContent_spec (Finset.mem_filter.mp hk).1
  obtain ⟨_, hrib, _, _, hleft_m, _⟩ :=
    ribbon_maya hle hno (by rw [ribbons_def]; exact Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  have hrib_inj := (isRibbon_iff.mp hrib).2.2.1
  have hsurj : ∀ u ∈ Finset.Icc k K₀, ∃ p ∈ r, cellContent p = u := fun u hu ↦ by
    obtain ⟨p, hp_sk, hpc⟩ := Finset.mem_image.mp (hIccK hu)
    exact ⟨p, Finset.mem_filter.mpr
      ⟨hp_sk, hpc ▸ (Finset.mem_Icc.mp hu).1, hpc ▸ (Finset.mem_Icc.mp hu).2⟩, hpc⟩
  have hstep : ∀ u ∈ Finset.Icc (k + 1) K₀, ∀ p₁ ∈ r, cellContent p₁ = u - 1 →
      ∀ p₂ ∈ r, cellContent p₂ = u →
      (hasLeftNeighbor r p₂ ∧ hasRightNeighbor r p₁ ∧ u ∉ alphaSet 0 lam ∧ u ∉ alphaSet 0 μ) ∨
      (¬ hasLeftNeighbor r p₂ ∧ hasBottomNeighbor r p₂ ∧ ¬ hasRightNeighbor r p₁ ∧
        hasTopNeighbor r p₁ ∧ u ∈ alphaSet 0 lam ∧ u ∈ alphaSet 0 μ) := by
    intro u _ p₁ hp₁ hc₁ p₂ hp₂ hc₂
    rcases skew_step_adj hle hno (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1
        (by omega) with ⟨⟨hr1, hr2⟩, hl, hm⟩ | ⟨⟨hr1, hr2⟩, hl, hm⟩
    · rw [hc₂] at hl hm
      exact Or.inl ⟨hasLeftNeighbor_iff.mpr
          ⟨by omega, (Prod.ext hr1.symm (by omega) : (p₂.1, p₂.2 - 1) = p₁) ▸ hp₁⟩,
        hasRightNeighbor_iff.mpr ((Prod.ext hr1 hr2 : (p₁.1, p₁.2 + 1) = p₂) ▸ hp₂), hl, hm⟩
    · rw [hc₂] at hl hm
      have hNR : ¬ hasRightNeighbor r p₁ := fun hm' ↦ by
        have := congrArg Prod.snd (hrib_inj (hasRightNeighbor_iff.mp hm') hp₂
          (by simp only [cellContent_apply] at hc₁ hc₂ ⊢; omega))
        dsimp only at this; omega
      exact Or.inr ⟨fun hl' ↦ hleft_m p₂ hp₂ hl' (Or.inl (hc₂.symm ▸ hl)),
        hasBottomNeighbor_iff.mpr ((Prod.ext hr1 hr2.symm : (p₂.1 + 1, p₂.2) = p₁) ▸ hp₁),
        hNR, hasTopNeighbor_iff.mpr
          ⟨by omega, (Prod.ext (by omega) hr2 : (p₁.1 - 1, p₁.2) = p₂) ▸ hp₂⟩, hl, hm⟩
  have haux : ∀ (skip δ : ℤ) (P1 P2 : ℕ × ℕ → Prop) [DecidablePred P1] [DecidablePred P2],
      (∀ p ∈ r, cellContent p = skip → ¬ P1 p ∧ ¬ P2 p) →
      (∀ p ∈ r, cellContent p ≠ skip → cellContent p + δ ∈ Finset.Icc (k + 1) K₀ ∧
        ((P1 p ∧ cellContent p + δ ∉ alphaSet 0 lam ∧ cellContent p + δ ∉ alphaSet 0 μ) ∨
         (¬ P1 p ∧ P2 p ∧ cellContent p + δ ∈ alphaSet 0 lam ∧ cellContent p + δ ∈ alphaSet 0 μ))) →
      (∀ u ∈ Finset.Icc (k + 1) K₀, u - δ ∈ Finset.Icc k K₀ ∧ u - δ ≠ skip) →
      (∏ p ∈ r, if P1 p then fL (cellContent p + δ) else if P2 p then fB (cellContent p + δ)
        else 1) = ∏ u ∈ Finset.Icc (k + 1) K₀, g u := by
    intro skip δ P1 P2 _ _ hskip hmain hinv
    rw [(Finset.prod_subset (Finset.filter_subset (fun p ↦ cellContent p ≠ skip) r)
      fun p hp hnot ↦ by
        obtain ⟨h1, h2⟩ := hskip p hp (by_contra fun hn ↦ hnot (Finset.mem_filter.mpr ⟨hp, hn⟩))
        simp only [h1, h2, ↓reduceIte]).symm]
    refine Finset.prod_bij (fun p _ ↦ cellContent p + δ)
      (fun p hp ↦ (hmain p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ hrib_inj (Finset.mem_filter.mp hp₁).1
        (Finset.mem_filter.mp hp₂).1 (by omega))
      (fun u hu ↦ let ⟨p, hp, hpc⟩ := hsurj (u - δ) (hinv u hu).1
        ⟨p, Finset.mem_filter.mpr ⟨hp, hpc ▸ (hinv u hu).2⟩, by omega⟩) fun p hp ↦ ?_
    obtain ⟨hu, hcase⟩ := hmain p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    rcases hcase with ⟨h1, hl, hm⟩ | ⟨h1, h2, hl, hm⟩
    · simp only [h1, ↓reduceIte, hL _ hu hl hm]
    · simp only [h1, h2, ↓reduceIte, hB _ hu hl hm]
  refine ⟨?_, ?_⟩
  · simpa only [add_zero] using haux k 0 (hasLeftNeighbor r) (hasBottomNeighbor r)
      (fun p _ hpk ↦ ⟨fun h ↦ by
          have h1 := (Finset.mem_filter.mp (hasLeftNeighbor_iff.mp h).2).2.1
          have h2 := (hasLeftNeighbor_iff.mp h).1; simp [cellContent_apply] at hpk h1; omega,
        fun hm ↦ by
          have := (Finset.mem_filter.mp (hasBottomNeighbor_iff.mp hm)).2.1
          simp [cellContent_apply] at hpk this; omega⟩)
      (fun p hp hne ↦ by
        have hp' := (Finset.mem_filter.mp hp).2
        have hu : cellContent p + 0 ∈ Finset.Icc (k + 1) K₀ :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        obtain ⟨p₁, hp₁, hc₁⟩ := hsurj (cellContent p - 1) (by rw [Finset.mem_Icc] at hu ⊢; omega)
        exact ⟨hu, (hstep _ hu p₁ hp₁ (by omega) p hp (by omega)).imp
          (fun ⟨h1, _, hl, hm⟩ ↦ ⟨h1, hl, hm⟩) (fun ⟨h1, h2, _, _, hl, hm⟩ ↦ ⟨h1, h2, hl, hm⟩)⟩)
      (fun u hu ↦ by rw [Finset.mem_Icc] at hu ⊢; omega)
  · exact haux K₀ 1 (hasRightNeighbor r) (hasTopNeighbor r)
      (fun p _ hpK ↦ ⟨fun hm ↦ by
          have := (Finset.mem_filter.mp (hasRightNeighbor_iff.mp hm)).2.2
          simp [cellContent_apply] at hpK this; omega,
        fun h ↦ by
          have h1 := (Finset.mem_filter.mp (hasTopNeighbor_iff.mp h).2).2.2
          have h2 := (hasTopNeighbor_iff.mp h).1; simp [cellContent_apply] at hpK h1; omega⟩)
      (fun p hp hne ↦ by
        have hp' := (Finset.mem_filter.mp hp).2
        have hu : cellContent p + 1 ∈ Finset.Icc (k + 1) K₀ :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        obtain ⟨p₂, hp₂, hc₂⟩ := hsurj (cellContent p + 1) (by rw [Finset.mem_Icc] at hu ⊢; omega)
        exact ⟨hu, (hstep _ hu p hp (by omega) p₂ hp₂ hc₂).imp
          (fun ⟨_, h1, hl, hm⟩ ↦ ⟨h1, hl, hm⟩) (fun ⟨_, _, h1, h2, hl, hm⟩ ↦ ⟨h1, h2, hl, hm⟩)⟩)
      (fun u hu ↦ by rw [Finset.mem_Icc] at hu ⊢; omega)

private lemma infOp_div_diag_core (isDual : Bool) {n m : ℕ} (c : ℤ) {μ lam : YoungDiagram}
    (hn : n = windowNegBound c μ lam) (hm : m = windowPosBound c μ lam)
    (hle : μ ≤ lam) (hno : HasNoTwoByTwo μ lam) (d : ℤ → K) (x y : K)
    (wt : ℤ → Bool → Bool → Bool → Bool → K) (W : Finset (ℕ × ℕ) → K) (fL fB : ℤ → K)
    (hprod_ne : (∏ k : Fin (n + m), if windowState n m c (if isDual then lam else μ) k then
      1 + windowSeq n m d k * y else 1 - windowSeq n m d k * x) ≠ 0)
    (hfttf : ∀ p, wt p false true true false = 1 + d p * y)
    (hffff : ∀ p, wt p false false false false = 1 - d p * x)
    (htfft : ∀ p, wt p true false false true / (1 - d p * x) = fL p)
    (htttt : ∀ p, wt p true true true true / (1 + d p * y) = fB p)
    (hW : ∀ (r : Finset (ℕ × ℕ)) (hne : r.Nonempty),
      let k := r.inf' hne cellContent; let M := r.sup' hne cellContent
      (if isDual then
        (wt (k + c) false false true true / (1 - d (k + c) * x)) *
          (wt (M + 1 + c) true true false false / (1 + d (M + 1 + c) * y)) *
          ∏ p ∈ r, if hasRightNeighbor r p then fL (cellContent p + 1 + c)
            else if hasTopNeighbor r p then fB (cellContent p + 1 + c) else 1
      else
        (wt (k + c) false true false true / (1 + d (k + c) * y)) *
          (wt (M + 1 + c) true false true false / (1 - d (M + 1 + c) * x)) *
          ∏ p ∈ r, if hasLeftNeighbor r p then fL (cellContent p + c)
            else if hasBottomNeighbor r p then fB (cellContent p + c) else 1) = W r) :
    (∏ k : Fin (n + m), wt ((k : ℤ) - (n : ℤ) + 1)
      (forcedHoriz (windowState n m c μ) (windowState n m c lam) k.castSucc)
      (windowState n m c (if isDual then lam else μ) k)
      (windowState n m c (if isDual then μ else lam) k)
      (forcedHoriz (windowState n m c μ) (windowState n m c lam) k.succ)) /
    (∏ k : Fin (n + m), if windowState n m c (if isDual then lam else μ) k then
      1 + windowSeq n m d k * y else 1 - windowSeq n m d k * x) =
      ∏ r ∈ ribbons μ lam, W r := by
  subst hn hm
  classical
  set n := windowNegBound c μ lam; set m := windowPosBound c μ lam
  let C := (skewCells μ lam).image cellContent
  let top := if isDual then lam else μ; let bot := if isDual then μ else lam
  let f (p : ℤ) : K := wt p (decide (p - 1 - c ∈ C)) (decide (p - c ∈ alphaSet 0 top))
    (decide (p - c ∈ alphaSet 0 bot)) (decide (p - c ∈ C)) /
    if p - c ∈ alphaSet 0 top then 1 + d p * y else 1 - d p * x
  rw [prod_windowState_diag] at hprod_ne; rw [← Finset.prod_div_distrib]
  have hrew : (∏ k : Fin (n + m), wt ((k : ℤ) - (n : ℤ) + 1)
      (forcedHoriz (windowState n m c μ) (windowState n m c lam) k.castSucc)
      (windowState n m c top k) (windowState n m c bot k)
      (forcedHoriz (windowState n m c μ) (windowState n m c lam) k.succ) /
      (if windowState n m c top k then 1 + windowSeq n m d k * y
        else 1 - windowSeq n m d k * x)) = ∏ p ∈ Finset.Icc (-(n : ℤ) + 1) m, f p := by
    rw [← prod_window_eq_prod_Icc n m f]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    obtain ⟨hl, hr, hμ, hlam⟩ := forcedHoriz_windowState_eq (n := n) (m := m) c le_rfl hle hno k
    cases isDual
    · simp only [f, top, bot, C, Bool.false_eq_true, ↓reduceIte, hl, hr, hμ, hlam, windowSeq_apply,
        decide_eq_true_eq]
    · simp only [f, top, bot, C, ↓reduceIte, hl, hr, hμ, hlam, windowSeq_apply, decide_eq_true_eq]
  rw [hrew]
  refine prod_window_ratio_eq_prod_ribbons c f W (fun u hlow hhigh hu hu1 ↦ ?_) fun k hk ↦ ?_
  · have hmul := mem_alphaSet_iff_of_notMem_content hle hno hu hu1
    have hne := Finset.prod_ne_zero_iff.mp hprod_ne (u + c) (Finset.mem_Icc.mpr ⟨hlow, hhigh⟩)
    simp only [add_mem_alphaSet_iff] at hne
    have htb : u ∈ alphaSet 0 top ↔ u ∈ alphaSet 0 bot := by cases isDual <;> simp [top, bot, hmul]
    dsimp only [f, C]; rw [show u + c - 1 - c = u - 1 by ring, add_sub_cancel_right]
    by_cases ht : u ∈ alphaSet 0 top
    · have ht' : u ∈ alphaSet 0 (if isDual then lam else μ) := ht
      simp only [hu, hu1, ht, ht', htb.mp ht, decide_true, decide_false, ↓reduceIte, hfttf] at hne ⊢
      exact div_self hne
    · have ht' : u ∉ alphaSet 0 (if isDual then lam else μ) := ht
      simp only [hu, hu1, ht, ht', mt htb.mpr ht, decide_false, ↓reduceIte, hffff] at hne ⊢
      exact div_self hne
  · obtain ⟨hkC, hkp⟩ := Finset.mem_filter.mp hk
    let K₀ := maxContigContent ((skewCells μ lam).image cellContent) k
    obtain ⟨hkK, hIccK, hK1⟩ := maxContigContent_spec hkC
    obtain ⟨hne, _, hmk, _, _, hMK1⟩ :=
      ribbon_maya hle hno (by rw [ribbons_def]; exact Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    obtain ⟨_, hi, hs⟩ := ribbon_inf_sup_eq (μ := μ) (lam := lam) hkC
    rw [hi] at hmk; rw [hs] at hMK1
    have hIcc_mem : ∀ u ∈ Finset.Icc (k + 1) K₀, u ∈ C ∧ u - 1 ∈ C := fun u hu ↦ by
      rw [Finset.mem_Icc] at hu
      exact ⟨hIccK (Finset.mem_Icc.mpr ⟨by omega, hu.2⟩),
        hIccK (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
    have hint := ribbon_interior_prod hle hno hk rfl (fun u ↦ f (u + c)) (fun u ↦ fL (u + c))
      (fun u ↦ fB (u + c))
      (fun u hu hl hm ↦ by
        obtain ⟨h1, h2⟩ := hIcc_mem u hu
        have : u ∉ alphaSet 0 top ∧ u ∉ alphaSet 0 bot := by cases isDual <;> exact ⟨‹_›, ‹_›⟩
        simp only [f, show u + c - 1 - c = u - 1 by ring, add_sub_cancel_right, h1, h2,
          this.1, this.2, decide_true, decide_false, ↓reduceIte, htfft])
      (fun u hu hl hm ↦ by
        obtain ⟨h1, h2⟩ := hIcc_mem u hu
        have : u ∈ alphaSet 0 top ∧ u ∈ alphaSet 0 bot := by cases isDual <;> exact ⟨‹_›, ‹_›⟩
        simp only [f, show u + c - 1 - c = u - 1 by ring, add_sub_cancel_right, h1, h2,
          this.1, this.2, decide_true, ↓reduceIte, htttt])
    have h1K : K₀ ∈ (skewCells μ lam).image cellContent := hIccK (Finset.mem_Icc.mpr ⟨hkK, le_rfl⟩)
    have hk_eq : k + c - 1 - c = k - 1 := by ring
    have hK_eq : K₀ + 1 + c - 1 - c = K₀ := by ring
    specialize hW _ hne; dsimp only at hW ⊢; rw [hi, hs] at hW
    cases isDual
    · rw [← hint.1, ← mul_assoc]
      simpa only [f, top, bot, C, K₀, Bool.false_eq_true, ↓reduceIte, hk_eq, hK_eq,
        add_sub_cancel_right, hkC, hkp, h1K, hK1, hmk.1, hmk.2, hMK1.1, hMK1.2,
        decide_false, decide_true] using hW
    · rw [← hint.2, ← mul_assoc]
      simpa only [f, top, bot, C, K₀, ↓reduceIte, hk_eq, hK_eq, add_sub_cancel_right,
        hkC, hkp, h1K, hK1, hmk.1, hmk.2, hMK1.1, hMK1.2, decide_false, decide_true] using hW

/-- **Explicit ribbon product formula for $\mathcal{A}$** (`lem:operatorexplicitrow`). -/
theorem infOpA_div_diag_eq_prod_ribbonWeight (a b : ℤ → K) (x y : K) (c : ℤ)
    {μ lam : YoungDiagram} (hle : μ ≤ lam) (hno : HasNoTwoByTwo μ lam)
    (hy : ∀ k < windowNegBound c μ lam, 1 + b (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k < windowPosBound c μ lam, 1 - b ((k : ℤ) + 1) * x ≠ 0)
    (hdiag : infOpA a b x y c μ μ ≠ 0) :
    infOpA a b x y c μ lam / infOpA a b x y c μ μ =
      ∏ r ∈ ribbons μ lam, ribbonWeight (shiftSeq c a) (shiftSeq c b) x y r := by
  have hb := windowBound_subdiagram_le (N := windowNegBound c μ lam) (M := windowPosBound c μ lam)
    le_rfl le_rfl hle
  rw [infOpA_eq_finNormOpA a b x y c μ μ hb.2.2.1 hb.2.2.2.1
    (fun k _ ↦ hy k) (fun k _ ↦ hx k)] at hdiag ⊢
  rw [finNormOpA_def] at hdiag; rw [infOpA_def, finNormOpA_def, finNormOpA_def,
    div_div_div_cancel_right₀ (fun h0 ↦ hdiag (by rw [h0, div_zero])), opA_eq_ite_forcedHoriz,
    ite_eq_left_iff.mpr fun h ↦
      absurd ((isRowAdmissible_windowState_iff le_rfl le_rfl).mpr ⟨hle, hno⟩) h, opA_self]
  simpa only [windowSeq_apply, Bool.false_eq_true, ↓reduceIte] using
    infOp_div_diag_core false c rfl rfl hle hno b x y (fun p ↦ vertexWeight x y (a p) (b p))
      (ribbonWeight (shiftSeq c a) (shiftSeq c b) x y)
      (fun p ↦ (x - a p) / (1 - b p * x)) (fun p ↦ (y + a p) / (1 + b p * y))
      (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [← opA_self (windowSeq _ _ a)]
          exact fun h0 ↦ hdiag (by rw [h0, zero_div]))
      (fun _ ↦ vertexWeight_fttf _ _ _ _) (fun _ ↦ vertexWeight_ffff _ _ _ _)
      (fun _ ↦ by rw [vertexWeight_tfft]) (fun _ ↦ by rw [vertexWeight_tttt]) fun r hne ↦ by
        dsimp only; rw [ribbonWeight_def, dite_eq_left hne]
        simp only [Bool.false_eq_true, ↓reduceIte, vertexWeight_ftft, vertexWeight_tftf,
          shiftSeq_apply, mul_div_mul_comm]

/-- **Explicit dual ribbon product formula for $\widehat{\mathcal{A}}$** (`eq:dualribbonweight`). -/
theorem infOpAHat_div_diag_eq_prod_dualRibbonWeight (a b : ℤ → K) (x y : K) (c : ℤ)
    {lam μ : YoungDiagram} (hle : μ ≤ lam) (hno : HasNoTwoByTwo μ lam)
    (hy : ∀ k < windowNegBound c μ lam, 1 + a (-(k : ℤ)) * y ≠ 0)
    (hx : ∀ k < windowPosBound c μ lam, 1 - a ((k : ℤ) + 1) * x ≠ 0)
    (hdiag : infOpAHat a b x y c lam lam ≠ 0) :
    infOpAHat a b x y c lam μ / infOpAHat a b x y c lam lam =
      ∏ r ∈ ribbons μ lam, dualRibbonWeight (shiftSeq c a) (shiftSeq c b) x y r := by
  have hb := windowBound_subdiagram_le (N := windowNegBound c μ lam) (M := windowPosBound c μ lam)
    le_rfl le_rfl (le_rfl : lam ≤ lam)
  rw [infOpAHat_eq_finNormOpAHat a b x y c lam lam hb.2.2.2.2.1 hb.2.2.2.2.2
    (fun k _ ↦ hy k) (fun k _ ↦ hx k)] at hdiag ⊢
  rw [finNormOpAHat_def] at hdiag; rw [infOpAHat_def, finNormOpAHat_def, finNormOpAHat_def,
    div_div_div_cancel_right₀ (fun h0 ↦ hdiag (by rw [h0, div_zero])), dualOpA_eq_ite_forcedHoriz,
    ite_eq_left_iff.mpr fun h ↦
      absurd ((isRowAdmissible_windowState_iff le_rfl le_rfl).mpr ⟨hle, hno⟩) h, dualOpA_self]
  simpa only [windowSeq_apply, ↓reduceIte] using
    infOp_div_diag_core true c rfl rfl hle hno a x y
      (fun p ↦ dualVertexWeight x y (a p) (b p))
      (dualRibbonWeight (shiftSeq c a) (shiftSeq c b) x y)
      (fun p ↦ (x - b p) / (1 - a p * x)) (fun p ↦ (y + b p) / (1 + a p * y))
      (by simp only [↓reduceIte]; rw [← dualOpA_self _ (windowSeq _ _ b)]
          exact fun h0 ↦ hdiag (by rw [h0, zero_div]))
      (fun _ ↦ dualVertexWeight_fttf _ _ _ _) (fun _ ↦ dualVertexWeight_ffff _ _ _ _)
      (fun _ ↦ by rw [dualVertexWeight_tfft]) (fun _ ↦ by rw [dualVertexWeight_tttt]) fun r hne ↦ by
        dsimp only; rw [dualRibbonWeight_def, dite_eq_left hne]
        simp only [↓reduceIte, dualVertexWeight_fftt, dualVertexWeight_ttff, shiftSeq_apply,
          mul_div_mul_comm]; ring

end RibbonWeights

/-! ### Section 4.2: Weight duality (`lem:weightduality`) -/
section WeightDuality

/-- **Weight duality** (`lem:weightduality`):
$\langle \mu; 0 \mid \mathcal{A}_{a,b}(x, y) \mid \lambda; 0 \rangle =
\langle \lambda'; 0 \mid \widehat{\mathcal{A}}_{\hat{b},\hat{a}}(y, x) \mid \mu'; 0 \rangle$. -/
theorem infOpA_duality {K : Type*} [Field K] (a b : ℤ → K) (x y : K) (μ lam : YoungDiagram) :
    infOpA a b x y 0 μ lam =
      infOpAHat (dualSeq b) (dualSeq a) y x 0 lam.transpose μ.transpose := by
  set n₁ := windowNegBound 0 μ lam; set m₁ := windowPosBound 0 μ lam
  set n₂ := windowNegBound 0 μ.transpose lam.transpose
  set m₂ := windowPosBound 0 μ.transpose lam.transpose
  have hn₂ : n₂ = m₁ := by simp [n₂, m₁, windowNegBound_def, windowPosBound_def]
  have hm₂ : m₂ = n₁ := by simp [m₂, n₁, windowNegBound_def, windowPosBound_def]
  rw [infOpA_def, finNormOpA_def, infOpAHat_def, finNormOpAHat_def,
    show dualShiftedPowNat y (dualSeq b) n₁ * dualShiftedPowNat x b m₁ =
      dualShiftedPowNat x (dualSeq (dualSeq b)) n₂ * dualShiftedPowNat y (dualSeq b) m₂ by
      rw [dualSeq_dualSeq, hn₂, hm₂, mul_comm]]
  congr 1; rw [opA_def, opM_def, rowTransferOp_apply, dualOpA_def, dualOpM_def, rowTransferOp_apply]
  let revCol : Fin (n₁ + m₁) ≃ Fin (n₂ + m₂) := (finCongr (by omega)).trans Fin.revPerm
  let revBdry : Fin (n₁ + m₁ + 1) ≃ Fin (n₂ + m₂ + 1) := (finCongr (by omega)).trans Fin.revPerm
  let e : {h : Fin (n₁ + m₁ + 1) → Bool // h 0 = false ∧ h (Fin.last (n₁ + m₁)) = false} ≃
      {h : Fin (n₂ + m₂ + 1) → Bool // h 0 = false ∧ h (Fin.last (n₂ + m₂)) = false} :=
    { toFun := fun h ↦ ⟨fun i ↦ h.1 (revBdry.symm i),
        by dsimp only; rw [(by ext; simp [revBdry] : revBdry.symm 0 = Fin.last _)]; exact h.2.2,
        by dsimp only; rw [(by ext; simp [revBdry] : revBdry.symm (Fin.last _) = 0)]; exact h.2.1⟩
      invFun := fun h ↦ ⟨fun i ↦ h.1 (revBdry i),
        by dsimp only; rw [(by ext; simp [revBdry] : revBdry 0 = Fin.last _)]; exact h.2.2,
        by dsimp only; rw [(by ext; simp [revBdry] : revBdry (Fin.last _) = 0)]; exact h.2.1⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }
  apply Fintype.sum_equiv e; intro h; apply Fintype.prod_equiv revCol; intro k
  have hcol : ((revCol k : ℕ) : ℤ) - (n₂ : ℤ) + 1 = 1 - ((k : ℤ) - (n₁ : ℤ) + 1) := by
    simp only [revCol, Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply, Fin.val_rev,
      Fin.val_cast]; omega
  have hcast : revBdry.symm (revCol k).castSucc = k.succ := by ext; simp [revBdry, revCol]; omega
  have hsucc : revBdry.symm (revCol k).succ = k.castSucc := by ext; simp [revBdry, revCol]; omega
  have hv : ∀ ν : YoungDiagram,
      windowState n₂ m₂ 0 ν.transpose (revCol k) = !(windowState n₁ m₁ 0 ν k) := fun ν ↦ by
    rw [Bool.eq_iff_iff, Bool.not_eq_true', windowState_eq_true_iff, windowState_eq_false_iff,
      hcol, mem_alphaSet_zero_transpose_iff]; ring_nf
  dsimp only [n₁, m₁, n₂, m₂] at hcol hv
  simp only [e, Equiv.coe_fn_mk, hcast, hsucc, windowSeq_apply, dualSeq_apply, hv, hcol,
    show -(1 - ((k : ℤ) - (windowNegBound 0 μ lam : ℤ) + 1)) + 1 =
      (k : ℤ) - (windowNegBound 0 μ lam : ℤ) + 1 by ring,
    dualVertexWeight_eq_vertexWeight_swap]
  cases h.1 k.castSucc <;> cases windowState n₁ m₁ 0 μ k <;> cases windowState n₁ m₁ 0 lam k <;>
    cases h.1 k.succ <;> first
      | (rw [vertexWeight_eq_zero_of_ne_sum, vertexWeight_eq_zero_of_ne_sum] <;> decide)
      | (simp only [vertexWeight_ffff, vertexWeight_tttt, vertexWeight_fttf, vertexWeight_tfft,
          vertexWeight_ftft, vertexWeight_tftf, Bool.not_false, Bool.not_true]; ring)

/-- **Dual weight duality**. -/
theorem infOpAHat_duality {K : Type*} [Field K] (a b : ℤ → K) (x y : K) (lam μ : YoungDiagram) :
    infOpAHat a b x y 0 lam μ =
      infOpA (dualSeq b) (dualSeq a) y x 0 μ.transpose lam.transpose := by
  rw [infOpA_duality (dualSeq b) (dualSeq a) y x μ.transpose lam.transpose,
    dualSeq_dualSeq, dualSeq_dualSeq, lam.transpose_transpose, μ.transpose_transpose]

/-- Empty-diagram evaluation for $\widehat{\mathcal{A}}$. -/
theorem infOpAHat_bot_bot {K : Type*} [Field K] (a b : ℤ → K) (x y : K)
    (hy0 : 1 + a 0 * y ≠ 0) (hx1 : 1 - a 1 * x ≠ 0) : infOpAHat a b x y 0 ⊥ ⊥ = 1 := by
  rw [infOpAHat_duality, show (⊥ : YoungDiagram).transpose = ⊥ by ext ⟨i, j⟩; simp]
  exact infOpA_bot_bot (dualSeq b) (dualSeq a) y x
    (by simpa [dualSeq_apply, sub_eq_add_neg] using hx1) (by simpa [dualSeq_apply] using hy0)

end WeightDuality

/-! ### Section 5: Free fermionic Schur functions and dual free fermionic Schur functions -/
section FFSchur
variable {K : Type*} [Field K]

/-- Free fermionic skew Schur function $s_{\lambda/\mu}(x; y \mid a, b)$ (Section 5). -/
noncomputable def ffSchur (a b : ℤ → K) :
    {n : ℕ} → (Fin n → K) → (Fin n → K) → YoungDiagram → YoungDiagram → K
  | 0, _, _, μ, lam => by classical exact if μ = lam then 1 else 0
  | n + 1, x, y, μ, lam => ∑ ν ∈ lam.subdiagrams,
      ffSchur a b (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) μ ν *
        infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ν lam

@[simp] theorem ffSchur_zero (a b : ℤ → K) (x y : Fin 0 → K) (μ lam : YoungDiagram) :
    ffSchur a b x y μ lam = by classical exact if μ = lam then 1 else 0 := by rfl

theorem ffSchur_succ (a b : ℤ → K) {n : ℕ} (x y : Fin (n + 1) → K) (μ lam : YoungDiagram) :
    ffSchur a b x y μ lam = ∑ ν ∈ lam.subdiagrams,
      ffSchur a b (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) μ ν *
        infOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ν lam := by rfl

@[simp] theorem ffSchur_one (a b : ℤ → K) (x y : Fin 1 → K) (μ lam : YoungDiagram) :
    ffSchur a b x y μ lam = by
      classical exact if μ ≤ lam then infOpA a b (x 0) (y 0) 0 μ lam else 0 := by
  classical rw [ffSchur_succ]; simp [ite_mul, YoungDiagram.mem_subdiagrams]

/-- Vanishing of `ffSchur` when $\mu \not\subseteq \lambda$. -/
theorem ffSchur_eq_zero_of_not_le (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    {μ lam : YoungDiagram} (h : ¬ μ ≤ lam) : ffSchur a b x y μ lam = 0 := by
  induction n generalizing μ lam with
  | zero => classical exact ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ le_rfl) h
  | succ n ih =>
    exact Finset.sum_eq_zero fun ν hν ↦ by
      rw [ih _ _ fun hμν ↦ h (hμν.trans (YoungDiagram.mem_subdiagrams.mp hν)), zero_mul]

/-- Dual free fermionic skew Schur function $\hat{s}_{\lambda/\mu}(x; y \mid a, b)$ (Section 5). -/
noncomputable def dualFFSchur (a b : ℤ → K) :
    {n : ℕ} → (Fin n → K) → (Fin n → K) → YoungDiagram → YoungDiagram → K
  | 0, _, _, μ, lam => by classical exact if μ = lam then 1 else 0
  | n + 1, x, y, μ, lam => ∑ ν ∈ lam.subdiagrams,
      infOpAHat a b (x 0) (y 0) 0 lam ν * dualFFSchur a b (x ∘ Fin.succ) (y ∘ Fin.succ) μ ν

@[simp] theorem dualFFSchur_zero (a b : ℤ → K) (x y : Fin 0 → K) (μ lam : YoungDiagram) :
    dualFFSchur a b x y μ lam = by classical exact if μ = lam then 1 else 0 := by rfl

theorem dualFFSchur_succ (a b : ℤ → K) {n : ℕ} (x y : Fin (n + 1) → K) (μ lam : YoungDiagram) :
    dualFFSchur a b x y μ lam = ∑ ν ∈ lam.subdiagrams,
      infOpAHat a b (x 0) (y 0) 0 lam ν *
        dualFFSchur a b (x ∘ Fin.succ) (y ∘ Fin.succ) μ ν := by rfl

@[simp] theorem dualFFSchur_one (a b : ℤ → K) (x y : Fin 1 → K) (μ lam : YoungDiagram) :
    dualFFSchur a b x y μ lam = by
      classical exact if μ ≤ lam then infOpAHat a b (x 0) (y 0) 0 lam μ else 0 := by
  classical rw [dualFFSchur_succ]; simp [mul_ite, YoungDiagram.mem_subdiagrams]

/-- Vanishing of `dualFFSchur` when $\mu \not\subseteq \lambda$. -/
theorem dualFFSchur_eq_zero_of_not_le (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    {μ lam : YoungDiagram} (h : ¬ μ ≤ lam) : dualFFSchur a b x y μ lam = 0 := by
  induction n generalizing μ lam with
  | zero => classical exact ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ le_rfl) h
  | succ n ih =>
    exact Finset.sum_eq_zero fun ν hν ↦ by
      rw [ih _ _ fun hμν ↦ h (hμν.trans (YoungDiagram.mem_subdiagrams.mp hν)), mul_zero]

/-- Normalized finite-grid partition function for $s_{\lambda/\mu}$ on `[-N + 1, M]`. -/
noncomputable def finNormGridA (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (N M : ℕ)
    (μ lam : YoungDiagram) : K :=
  gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (windowSeq N M a k) (windowSeq N M b k))
    (fun _ ↦ false) (fun _ ↦ false) (windowState N M 0 μ) (windowState N M 0 lam) /
    ∏ i : Fin n, (dualShiftedPowNat (y i) (dualSeq b) N * dualShiftedPowNat (x i) b M)

theorem finNormGridA_def (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (N M : ℕ)
    (μ lam : YoungDiagram) :
    finNormGridA a b x y N M μ lam =
      gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (windowSeq N M a k) (windowSeq N M b k))
        (fun _ ↦ false) (fun _ ↦ false) (windowState N M 0 μ) (windowState N M 0 lam) /
        ∏ i : Fin n, (dualShiftedPowNat (y i) (dualSeq b) N * dualShiftedPowNat (x i) b M) := by
  rfl

/-- Normalized finite-grid partition function for $\hat{s}_{\lambda/\mu}$ on `[-N + 1, M]`. -/
noncomputable def finNormGridAHat (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (N M : ℕ)
    (μ lam : YoungDiagram) : K :=
  gridPartitionFn (fun i k ↦ dualVertexWeight (x i) (y i) (windowSeq N M a k) (windowSeq N M b k))
    (fun _ ↦ false) (fun _ ↦ false) (windowState N M 0 lam) (windowState N M 0 μ) /
    ∏ i : Fin n, (dualShiftedPowNat (y i) (dualSeq a) N * dualShiftedPowNat (x i) a M)

theorem finNormGridAHat_def (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (N M : ℕ)
    (μ lam : YoungDiagram) :
    finNormGridAHat a b x y N M μ lam =
      gridPartitionFn
        (fun i k ↦ dualVertexWeight (x i) (y i) (windowSeq N M a k) (windowSeq N M b k))
        (fun _ ↦ false) (fun _ ↦ false) (windowState N M 0 lam) (windowState N M 0 μ) /
        ∏ i : Fin n, (dualShiftedPowNat (y i) (dualSeq a) N * dualShiftedPowNat (x i) a M) := by
  rfl

private lemma windowState_inj {N M : ℕ} {μ lam : YoungDiagram}
    (hN : windowNegBound 0 μ lam ≤ N) (hM : windowPosBound 0 μ lam ≤ M)
    (heq : windowState N M 0 μ = windowState N M 0 lam) : μ = lam := by
  have hb := windowBounds_ineq 0 μ lam
  refine (alphaSet_inj (c₁ := 0) (c₂ := 0).mp (Set.ext fun q ↦ ?_)).2
  by_cases hlow : q ≤ -(N : ℤ) + 1
  · exact iff_of_true (mem_alphaSet_of_le (by omega)) (mem_alphaSet_of_le (by omega))
  · by_cases hhigh : (M : ℤ) < q
    · exact iff_of_false (notMem_alphaSet_of_gt (by omega)) (notMem_alphaSet_of_gt (by omega))
    · have hk := congrFun heq ⟨(q + (N : ℤ) - 1).toNat, by omega⟩
      rw [Bool.eq_iff_iff, windowState_eq_true_iff, windowState_eq_true_iff] at hk
      convert hk using 2 <;> (dsimp only; omega)

private lemma card_filter_windowState_eq {N M : ℕ} {c : ℤ} {ν : YoungDiagram}
    (hlow : (ν.colLen 0 : ℤ) ≤ (N : ℤ) + c) (hhigh : (ν.rowLen 0 : ℤ) + c ≤ (M : ℤ)) :
    ((Finset.univ.filter (fun k : Fin (N + M) ↦ windowState N M c ν k = true)).card : ℤ) =
      (N : ℤ) + c := by
  classical
  have himg : (Finset.Icc (-(N : ℤ) + 1) M).filter (· ∈ alphaSet c ν) =
      (Finset.range ((N : ℤ) + c).toNat).image (fun i : ℕ ↦ (ν.rowLen i : ℤ) - (i : ℤ) + c) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Icc, mem_alphaSet_iff, Finset.mem_image,
      Finset.mem_range]
    refine ⟨fun ⟨⟨_, _⟩, i, hi⟩ ↦ ⟨i, by_contra fun hge ↦ by
        rw [ν.rowLen_eq_zero_of_colLen_le (by omega)] at hi; omega, hi⟩, fun ⟨i, _, hi⟩ ↦
      have := ν.rowLen_anti 0 i (Nat.zero_le i); ⟨⟨by omega, by omega⟩, i, hi⟩⟩
  have hcard : (Finset.univ.filter (fun k : Fin (N + M) ↦ windowState N M c ν k = true)).card =
      ((Finset.Icc (-(N : ℤ) + 1) M).filter (· ∈ alphaSet c ν)).card :=
    Finset.card_bij (fun (k : Fin (N + M)) _ ↦ (k : ℤ) - (N : ℤ) + 1)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        windowState_eq_true_iff.mp (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) fun q hq ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        exact ⟨⟨(q + (N : ℤ) - 1).toNat, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          windowState_eq_true_iff.mpr (by dsimp only; convert hq.2 using 1; omega)⟩,
          by dsimp only; omega⟩
  rw [hcard, himg, Finset.card_image_of_injective _
    (fun i j h ↦ by have := ν.rowLen_anti i j; have := ν.rowLen_anti j i; omega),
    Finset.card_range, Int.toNat_of_nonneg (by omega)]

private lemma exists_subdiagram_of_isRowAdmissible {N M : ℕ} {lam : YoungDiagram}
    (hN : windowNegBound 0 ⊥ lam ≤ N) (hM : windowPosBound 0 ⊥ lam ≤ M)
    {v : ColState (N + M)} (hadm : IsRowAdmissible v (windowState N M 0 lam)) :
    ∃ ν ∈ lam.subdiagrams, v = windowState N M 0 ν := by
  have hb := windowBounds_ineq 0 ⊥ lam
  let S : Set ℤ :=
    {q : ℤ | (∃ k : Fin (N + M), (k : ℤ) - (N : ℤ) + 1 = q ∧ v k = true) ∨ q ≤ -(N : ℤ)}
  have hmaya : Abacus.IsMayaSet S := Abacus.isMayaSet_iff.mpr ⟨⟨-(N : ℤ), fun _ h ↦ Or.inr h⟩,
    ⟨M, fun _ hq ↦ hq.elim (fun ⟨k, _, _⟩ ↦ by have := k.isLt; omega) (fun _ ↦ by omega)⟩⟩
  obtain ⟨⟨c, ν⟩, hcν, _⟩ := hmaya.existsUnique_shiftedBetaSet; dsimp only at hcν
  have hv_eq : v = windowState N M c ν := funext fun k ↦ by
    rw [Bool.eq_iff_iff, windowState_eq_true_iff, alphaSet_def, hcν]
    exact ⟨fun hv ↦ Or.inl ⟨k, rfl, hv⟩,
      fun h ↦ h.elim (fun ⟨k', _, hv⟩ ↦ (Fin.ext (by omega) : k' = k) ▸ hv) (fun _ ↦ by omega)⟩
  have hlow_ν : (ν.colLen 0 : ℤ) ≤ (N : ℤ) + c := by_contra fun hlt ↦
    (mem_betaSetCompl_compl_iff.mp (mem_betaSetCompl_iff.mpr ⟨0, by simp⟩) :
      1 - (ν.colLen 0 : ℤ) + c ∉ alphaSet c ν)
      (by rw [alphaSet_def, hcν]; exact Or.inr (by omega))
  have hrow_ν : (ν.rowLen 0 : ℤ) + c ≤ (M : ℤ) := by_contra fun hlt ↦ by
    have hmem : (ν.rowLen 0 : ℤ) + c ∈ S := by
      rw [← hcν, ← alphaSet_def]; exact mem_alphaSet_iff.mpr ⟨0, by simp⟩
    rcases hmem with ⟨k, _, _⟩ | _ <;> omega
  have hc_zero : c = 0 := by
    have := card_filter_windowState_eq hlow_ν hrow_ν
    have := card_filter_windowState_eq (c := 0) (ν := lam) (N := N) (M := M) (by omega) (by omega)
    have hsum : ∀ u : ColState (N + M), (∑ j : Fin (N + M), ((u j).toNat : ℤ)) =
        ((Finset.univ.filter (fun k : Fin (N + M) ↦ u k = true)).card : ℤ) := fun u ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by cases u j <;> simp
    have hdiff := (isRowAdmissible_iff _ _).mp hadm |>.2
    simp only [horizDiff_def, Fin.val_last, Fin.is_lt, Finset.filter_true, Finset.sum_sub_distrib,
      hsum, hv_eq] at hdiff; omega
  subst hc_zero; rw [hv_eq] at hadm
  exact ⟨ν, YoungDiagram.mem_subdiagrams.mpr
    ((isRowAdmissible_windowState_iff_of_le hlow_ν (by omega) hrow_ν (by omega)).mp hadm).1, hv_eq⟩

private lemma sum_windowState_subdiagrams {N M : ℕ} {lam : YoungDiagram}
    (hN : windowNegBound 0 ⊥ lam ≤ N) (hM : windowPosBound 0 ⊥ lam ≤ M) (g : ColState (N + M) → K)
    (hzero : ∀ mid : ColState (N + M), ¬ IsRowAdmissible mid (windowState N M 0 lam) → g mid = 0) :
    (∑ mid : ColState (N + M), g mid) = ∑ ν ∈ lam.subdiagrams, g (windowState N M 0 ν) := by
  classical
  refine (Finset.sum_subset (Finset.subset_univ (lam.subdiagrams.image (windowState N M 0)))
    fun mid _ hnot ↦ ?_).symm.trans (Finset.sum_image fun ν₁ hν₁ ν₂ hν₂ heq ↦ ?_)
  · by_contra hne; obtain ⟨ν, hν, rfl⟩ := exists_subdiagram_of_isRowAdmissible hN hM
      (by_contra fun hna ↦ hne (hzero mid hna))
    exact hnot (Finset.mem_image.mpr ⟨ν, hν, rfl⟩)
  · rw [Finset.mem_coe, YoungDiagram.mem_subdiagrams] at hν₁ hν₂
    have := colLen_le_of_le hν₁ 0; have := colLen_le_of_le hν₂ 0
    have := rowLen_le_of_le hν₁ 0; have := rowLen_le_of_le hν₂ 0
    simp only [windowNegBound_def, windowPosBound_def, YoungDiagram.colLen_bot,
      YoungDiagram.rowLen_bot, Nat.zero_max, Int.natAbs_zero, add_zero] at hN hM
    exact windowState_inj (by simp [windowNegBound_def]; omega)
      (by simp [windowPosBound_def]; omega) heq

/-- **Finite-grid representation of `ffSchur`**. -/
theorem ffSchur_eq_finNormGrid (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) {N M : ℕ}
    {μ lam : YoungDiagram} (hN : windowNegBound 0 μ lam ≤ N) (hM : windowPosBound 0 μ lam ≤ M)
    (hy : ∀ (i : Fin n) (k : ℕ), k < N → 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (k : ℕ), k < M → 1 - b ((k : ℤ) + 1) * x i ≠ 0) :
    ffSchur a b x y μ lam = finNormGridA a b x y N M μ lam := by
  induction n generalizing lam with
  | zero =>
    classical simp only [ffSchur_zero, finNormGridA, gridPartitionFn_zero, Finset.univ_eq_empty,
      Finset.prod_empty, div_one]
    split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd (h1 ▸ rfl) h2 | exact absurd (windowState_inj hN hM h2) h1
  | succ n ih =>
    have hb_lam := windowBound_subdiagram_le hN hM le_rfl
    rw [ffSchur_succ, finNormGridA, gridPartitionFn_succ, Fin.prod_univ_castSucc, ← div_div,
      div_eq_mul_inv, div_eq_mul_inv]; symm
    rw [sum_windowState_subdiagrams hb_lam.1 hb_lam.2.1 _ fun mid hnot ↦ by
      have h0 : opA (windowSeq N M a) (windowSeq N M b) (x (Fin.last n)) (y (Fin.last n))
          mid (windowState N M 0 lam) = 0 := by
        rw [opA_eq_ite_forcedHoriz, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      rw [opA_def, opM_def] at h0; rw [h0, mul_zero], Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hb := windowBound_subdiagram_le hN hM (YoungDiagram.mem_subdiagrams.mp hν)
    rw [ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) hb.2.2.1 hb.2.2.2.1
        (fun i k hk ↦ hy i.castSucc k hk) (fun i k hk ↦ hx i.castSucc k hk),
      infOpA_eq_finNormOpA a b (x (Fin.last n)) (y (Fin.last n)) 0 ν lam hb.2.2.2.2.1 hb.2.2.2.2.2
        (fun k _ hk ↦ hy (Fin.last n) k hk) (fun k _ hk ↦ hx (Fin.last n) k hk),
      finNormGridA, finNormOpA_def, opA_def, opM_def,
      show ((fun _ : Fin (n + 1) ↦ false) ∘ Fin.castSucc) = (fun _ : Fin n ↦ false) from rfl]
    simp only [Function.comp_apply]; ring

/-- **Finite-grid representation of `dualFFSchur`**. -/
theorem dualFFSchur_eq_finNormGrid (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) {N M : ℕ}
    {μ lam : YoungDiagram} (hN : windowNegBound 0 μ lam ≤ N) (hM : windowPosBound 0 μ lam ≤ M)
    (hy : ∀ (i : Fin n) (k : ℕ), k < N → 1 + a (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (k : ℕ), k < M → 1 - a ((k : ℤ) + 1) * x i ≠ 0) :
    dualFFSchur a b x y μ lam = finNormGridAHat a b x y N M μ lam := by
  induction n generalizing lam with
  | zero =>
    classical simp only [dualFFSchur_zero, finNormGridAHat, gridPartitionFn_zero,
      Finset.univ_eq_empty, Finset.prod_empty, div_one]
    split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd (h1 ▸ rfl) h2 | exact absurd (windowState_inj hN hM h2.symm) h1
  | succ n ih =>
    have hb_lam := windowBound_subdiagram_le hN hM le_rfl
    set vL := windowState N M 0 lam; set vM := windowState N M 0 μ
    have hsplit : gridPartitionFn
        (fun i k ↦ dualVertexWeight (x i) (y i) (windowSeq N M a k) (windowSeq N M b k))
        (fun _ ↦ false) (fun _ ↦ false) vL vM = ∑ mid : ColState (N + M),
        dualOpA (windowSeq N M a) (windowSeq N M b) (x 0) (y 0) vL mid *
          gridPartitionFn (fun i k ↦ dualVertexWeight (x i.succ) (y i.succ)
            (windowSeq N M a k) (windowSeq N M b k)) (fun _ ↦ false) (fun _ ↦ false) mid vM := by
      simp only [gridPartitionFn_def, Finset.mul_sum]; rw [← Fintype.sum_sigma']
      let e : {v : Fin (n + 2) → ColState (N + M) // v 0 = vL ∧ v (Fin.last (n + 1)) = vM} ≃
        Σ mid : ColState (N + M),
          {v : Fin (n + 1) → ColState (N + M) // v 0 = mid ∧ v (Fin.last n) = vM} :=
        { toFun := fun s ↦ ⟨s.1 (0 : Fin (n + 1)).succ, ⟨fun i ↦ s.1 i.succ, rfl, s.2.2⟩⟩
          invFun := fun p ↦ ⟨Fin.cons vL p.2.1, ⟨rfl, by simp [p.2.2.2]⟩⟩
          left_inv := fun s ↦ Subtype.ext (funext fun i ↦ Fin.cases s.2.1.symm (fun _ ↦ rfl) i)
          right_inv := fun ⟨mid, ⟨s', h0, _⟩⟩ ↦ by
            have hm : (Fin.cons vL s' : Fin (n + 2) → ColState (N + M)) (0 : Fin (n + 1)).succ =
              mid := h0
            refine Sigma.ext hm ?_; subst hm; simp }
      apply Fintype.sum_equiv e; intro s; rw [Fin.prod_univ_succ]
      simp only [e, Equiv.coe_fn_mk, Fin.castSucc_zero, dualOpA_def, dualOpM_def]; rw [s.2.1]; rfl
    rw [dualFFSchur_succ, finNormGridAHat, hsplit, Fin.prod_univ_succ, ← div_div,
      div_eq_mul_inv, div_eq_mul_inv]; symm
    rw [sum_windowState_subdiagrams hb_lam.1 hb_lam.2.1 _ fun mid hnot ↦ by
      rw [dualOpA_eq_ite_forcedHoriz, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul],
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hb := windowBound_subdiagram_le hN hM (YoungDiagram.mem_subdiagrams.mp hν)
    rw [ih (x ∘ Fin.succ) (y ∘ Fin.succ) hb.2.2.1 hb.2.2.2.1
        (fun i k hk ↦ hy i.succ k hk) (fun i k hk ↦ hx i.succ k hk),
      infOpAHat_eq_finNormOpAHat a b (x 0) (y 0) 0 lam ν hb.2.2.2.2.1 hb.2.2.2.2.2
        (fun k _ hk ↦ hy 0 k hk) (fun k _ hk ↦ hx 0 k hk), finNormGridAHat, finNormOpAHat_def]
    simp only [Function.comp_apply]; ring

end FFSchur

end Papers.arxiv_2301_12110
