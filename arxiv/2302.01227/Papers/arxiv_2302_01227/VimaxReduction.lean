module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01227.VimaxReductionBounds

/-!
# All-Pairs Vitality Decomposition and Threshold Equivalence (Appendix A)

Completes the quadratic leaf-weighting decomposition of `allPairsVitality` on `threeSATToVimax`
(`arXiv:2302.01227v1`, Appendix A, , lines 752–766), showing that reaching
threshold `C = (M + 1) ^ 2 * (n + m)` is equivalent (for `S` avoiding `k` and leaves) to achieving
`pairVitality (G \ S) k d₁ d₂ ≥ n + m`.

## Main declarations

- **Leaf-weighting decomposition & threshold equivalence**:
  `le_pairVitality_d1_d2_of_vimaxRedThreshold_le`, `vimaxRedThreshold_le_of_notMem_leaves`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Appendix A,
  , lines 752–766):
  - Leaf multiplicity weighting & all-pairs vitality reduction to `(d₁, d₂)`:
    `le_pairVitality_d1_d2_of_vimaxRedThreshold_le`, `vimaxRedThreshold_le_of_notMem_leaves`.
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset
open scoped Papers.arxiv_2302_01227

private lemma notMem_union_singleton {α : Type*} {S : Set α} {k x : α}
    (hxS : x ∉ S) (hxk : x ≠ k) : x ∉ S ∪ {k} := by simp [hxS, hxk]

private lemma sum_mid_pairVitality_le (Φ : Computability.ThreeSATInstance)
    (S : Set (Fin (vimaxRedNV Φ))) :
    (∑ s ∈ redMidSet Φ, pairVitality (deleteVertsCap (redCap Φ) S)
      (redK Φ) s (redD2 Φ)) ≤ vimaxRedM Φ := by
  let B : Finset (Fin (vimaxRedNV Φ)) :=
    univ.filter fun x : Fin (vimaxRedNV Φ) ↦ x.1 < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length
  have hcardB : B.card ≤ 3 + 4 * Φ.numVars + 2 * Φ.clauses.length :=
    (card_image_of_injective B Fin.val_injective).ge.trans
      ((card_le_card fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
          exact mem_range.mpr (mem_filter.mp hy).2).trans
        (card_range _).le)
  have hmidSub : redMidSet Φ ⊆ B := by
    intro s hs
    rw [redMidSet_def] at hs
    simp only [B, mem_filter, mem_univ, true_and, mem_union, mem_image] at hs ⊢
    rcases hs with (((((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) |
      ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩)
    · have := i.2; simp; omega
    · have := i.2; simp; omega
    · have := i.2; simp; omega
    · have := i.2; simp; omega
    · simp
    · have := j.2; simp; omega
  have hrowMid : ∀ s ∈ redMidSet Φ,
      (∑ w : Fin (vimaxRedNV Φ), (vimaxRedCapRaw Φ s.1 w.1 : ℤ)) ≤
        2 * (3 + 4 * Φ.numVars + 2 * Φ.clauses.length) := by
    intro s hs
    have hsB : 3 ≤ s.1 ∧ s.1 < 3 + 4 * Φ.numVars + 2 * Φ.clauses.length := by
      have hlt := (mem_filter.mp (hmidSub hs)).2
      rw [redMidSet_def] at hs
      simp only [mem_union, mem_image, mem_univ, true_and] at hs
      rcases hs with (((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      all_goals (simp at *; omega)
    rw [← sum_subset (subset_univ B) fun w _ hw ↦ ?_]
    · calc
        ∑ w ∈ B, (vimaxRedCapRaw Φ s.1 w.1 : ℤ) ≤ ∑ _w ∈ B, (2 : ℤ) :=
          sum_le_sum fun w _ ↦ by
            rw [vimaxRedCapRaw_eq]
            split_ifs with h1 h2 h3 h4
            · exact False.elim (by omega)
            · norm_num
            · norm_num
            · exfalso
              rcases h4 with ⟨p, hp, _⟩ | ⟨hs2, _⟩
              · have := p.2; omega
              · omega
            · norm_num
        _ = (B.card : ℤ) * 2 := by simp
        _ ≤ 2 * (3 + 4 * Φ.numVars + 2 * Φ.clauses.length) := by omega
    · simp only [B, mem_filter, mem_univ, true_and, not_lt] at hw
      have h0 : vimaxRedCapRaw Φ s.1 w.1 = 0 := vimaxRedCapRaw_eq_zero_of (by omega)
        (by omega)
        (by rintro ⟨i, _, _⟩; have := i.2; omega)
        (by rintro ⟨i, _, _⟩; have := i.2; omega)
        (by omega)
        (by rintro ⟨_, j, _⟩; have := j.2; omega)
        (by omega)
        (by rintro ⟨j, i, _⟩; have := i.2; omega)
        (by rintro ⟨j, i, _⟩; have := i.2; omega)
        (by rintro ⟨i, j, _⟩; have := j.2; omega)
        (by rintro ⟨i, j, _⟩; have := j.2; omega)
        (by rintro ⟨p, _⟩; omega)
        (by omega)
      simp [h0]
  calc
    ∑ s ∈ redMidSet Φ, pairVitality (deleteVertsCap (redCap Φ) S) (redK Φ) s (redD2 Φ)
        ≤ ∑ _s ∈ redMidSet Φ, (2 * (3 + 4 * Φ.numVars + 2 * Φ.clauses.length) : ℤ) :=
          sum_le_sum fun s hs ↦
            (pairVitality_le_outCap (redCap_nonneg Φ) S (redK Φ) s (redD2 Φ)).trans (hrowMid s hs)
    _ = ((redMidSet Φ).card : ℤ) * (2 * (3 + 4 * Φ.numVars + 2 * Φ.clauses.length)) := by simp
    _ ≤ vimaxRedM Φ := by
      rw [vimaxRedM_def]
      have h1 : ((redMidSet Φ).card : ℤ) ≤ 3 + 4 * Φ.numVars + 2 * Φ.clauses.length := by
        exact_mod_cast (card_le_card hmidSub).trans hcardB
      have h2 : (0 : ℤ) ≤ (redMidSet Φ).card := Int.natCast_nonneg _
      have hn : (0 : ℤ) ≤ Φ.numVars := Int.natCast_nonneg _
      have hm : (0 : ℤ) ≤ Φ.clauses.length := Int.natCast_nonneg _
      have hsq : ((redMidSet Φ).card : ℤ) * (2 * (3 + 4 * Φ.numVars + 2 * Φ.clauses.length)) ≤
          4 * ((Φ.numVars : ℤ) + Φ.clauses.length + 1) *
            (8 * ((Φ.numVars : ℤ) + Φ.clauses.length + 1)) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      push_cast; nlinarith

private lemma pairVitality_srcLeaf_eq (Φ : Computability.ThreeSATInstance)
    (S : Set (Fin (vimaxRedNV Φ))) (p : Fin (vimaxRedM Φ)) (hpS : redSrcLeaf Φ p ∉ S)
    {t : Fin (vimaxRedNV Φ)} (ht : t ∈ redRightSet Φ) :
    pairVitality (deleteVertsCap (redCap Φ) S) (redK Φ) (redSrcLeaf Φ p) t =
      pairVitality (deleteVertsCap (redCap Φ) S) (redK Φ) (redD1 Φ) t := by
  have hM1 := one_le_vimaxRedM Φ
  have hp := p.2
  have hpd1 : redSrcLeaf Φ p ≠ redD1 Φ := redVal_ne (by simp)
  have htne : t ≠ redSrcLeaf Φ p ∧ t ≠ redD1 Φ := by
    rw [redRightSet_def, redSnkSet_def] at ht
    simp only [mem_insert, mem_image, mem_univ, true_and] at ht
    rcases ht with rfl | ⟨q, rfl⟩
    · exact ⟨redVal_ne (by simp; omega), redVal_ne (by simp)⟩
    · exact ⟨redVal_ne (by simp; omega), redVal_ne (by simp)⟩
  have hsrcOut : ∀ (T : Set (Fin (vimaxRedNV Φ))) (y : Fin (vimaxRedNV Φ)),
      y ≠ redD1 Φ → deleteVertsCap (redCap Φ) T (.edge : UnitHom _ (redSrcLeaf Φ p) y) = 0 := by
    intro T y hy
    refine deleteVertsCap_red_eq_zero Φ T ?_
    have hy0 : y.1 ≠ 0 := fun h ↦ hy (Fin.ext h)
    exact vimaxRedCapRaw_eq_zero_of (by simp; omega)
      (by rintro ⟨h, _⟩; simp at h)
      (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
      (by rintro ⟨i, h | h, _⟩ <;> (have := i.2; simp at h; omega))
      (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
      (by simp)
      (by rintro ⟨j, h, _⟩; have := j.2; simp at h; omega)
      (by rintro ⟨j, i, h, _⟩; have := j.2; simp at h; omega)
      (by rintro ⟨j, i, h, _⟩; have := j.2; simp at h; omega)
      (by rintro ⟨i, j, h, _⟩; have := i.2; simp at h; omega)
      (by rintro ⟨i, j, h, _⟩; have := i.2; simp at h; omega)
      (by rintro ⟨_, _, h⟩; exact hy0 h) (by simp; omega)
  by_cases hd1S : redD1 Φ ∈ S
  · rw [pairVitality_deleteVertsCap_of_mem_left (redCap_nonneg Φ) (redK Φ) hd1S t]
    refine le_antisymm ?_ (pairVitality_nonneg (deleteVertsCap_nonneg (redCap_nonneg Φ) S) _ _ _)
    rw [pairVitality_def, sub_nonpos]
    have h0 : maxFlowVal (deleteVertsCap (redCap Φ) S) (redSrcLeaf Φ p) t = 0 :=
      le_antisymm ((maxFlowVal_le_arrowSum (deleteVertsCap_nonneg (redCap_nonneg Φ) S)
        (mem_singleton_self _) (Finset.notMem_singleton.mpr htne.1)).trans (by
          rw [arrowSum_def]; exact (sum_eq_zero fun u hu ↦ sum_eq_zero fun w _ ↦
            sum_eq_zero fun .edge _ ↦ by
              obtain rfl := mem_singleton.mp hu
              by_cases hwd1 : w = redD1 Φ
              · subst hwd1; exact deleteVertsCap_apply_of_mem_right (redCap Φ) hd1S .edge
              · exact hsrcOut S w hwd1).le)) (maxFlowVal_nonneg _ _ _)
    rw [h0]; exact maxFlowVal_nonneg _ _ _
  · have haux : ∀ T : Set (Fin (vimaxRedNV Φ)), redSrcLeaf Φ p ∉ T → redD1 Φ ∉ T →
        maxFlowVal (deleteVertsCap (redCap Φ) T) (redSrcLeaf Φ p) t =
          maxFlowVal (deleteVertsCap (redCap Φ) T) (redD1 Φ) t := by
      intro T hpT hd1T
      refine maxFlowVal_eq_of_srcLeaf (deleteVertsCap_nonneg (redCap_nonneg Φ) T) hpd1
        htne.1 htne.2 (fun x ↦ ?_) (fun y hy ↦ hsrcOut T y hy) ?_
      · refine deleteVertsCap_red_eq_zero Φ T ?_
        exact vimaxRedCapRaw_eq_zero_of (by simp; omega)
          (by rintro ⟨_, i, h⟩; have := i.2; simp at h; omega)
          (by rintro ⟨i, _, h | h⟩ <;> (have := i.2; simp at h; omega))
          (by rintro ⟨i, _, h | h⟩ <;> (have := i.2; simp at h; omega))
          (by simp; omega)
          (by rintro ⟨_, j, h⟩; have := j.2; simp at h; omega)
          (by simp; omega)
          (by rintro ⟨j, i, _, h, _⟩; have := i.2; simp at h; omega)
          (by rintro ⟨j, i, _, h, _⟩; have := i.2; simp at h; omega)
          (by rintro ⟨i, j, _, h, _⟩; have := j.2; simp at h; omega)
          (by rintro ⟨i, j, _, h, _⟩; have := j.2; simp at h; omega)
          (by simp) (by rintro ⟨_, q, h⟩; simp at h; omega)
      · calc
          ∑ w : Fin (vimaxRedNV Φ), deleteVertsCap (redCap Φ) T (.edge : UnitHom _ (redD1 Φ) w)
              ≤ ∑ w : Fin (vimaxRedNV Φ), redCap Φ (.edge : UnitHom _ (redD1 Φ) w) :=
                sum_le_sum fun w _ ↦ deleteVertsCap_le (redCap_nonneg Φ) T (redD1 Φ) w .edge
          _ ≤ 3 * Φ.numVars + Φ.clauses.length := outCap_d1_le Φ
          _ = deleteVertsCap (redCap Φ) T (.edge : UnitHom _ (redSrcLeaf Φ p) (redD1 Φ)) := by
                rw [deleteVertsCap_red_of_notMem hpT hd1T, cap_eval_srcLeaf_d1]; simp
    rw [pairVitality_def, pairVitality_def, deleteVertsCap_deleteVertsCap, haux S hpS hd1S,
      haux (S ∪ {redK Φ}) (notMem_union_singleton hpS (redVal_ne (by simp; omega)))
        (notMem_union_singleton hd1S (redVal_ne (by simp)))]

private lemma pairVitality_snkLeaf_eq (Φ : Computability.ThreeSATInstance)
    (S : Set (Fin (vimaxRedNV Φ))) (q : Fin (vimaxRedM Φ)) (hqS : redSnkLeaf Φ q ∉ S)
    {s : Fin (vimaxRedNV Φ)} (hs : s ∈ redLeftSet Φ) :
    pairVitality (deleteVertsCap (redCap Φ) S) (redK Φ) s (redSnkLeaf Φ q) =
      pairVitality (deleteVertsCap (redCap Φ) S) (redK Φ) s (redD2 Φ) := by
  have hM1 := one_le_vimaxRedM Φ
  have hq := q.2
  have hqd2 : redSnkLeaf Φ q ≠ redD2 Φ := redVal_ne (by simp; omega)
  have hsne : s ≠ redSnkLeaf Φ q ∧ s ≠ redD2 Φ := by
    have hnot : s ∉ redKeyRightSet Φ := (mem_redLeftSet_iff_notMem_redKeyRightSet Φ s).mp hs
    rw [redKeyRightSet_def, redRightSet_def, redSnkSet_def] at hnot
    simp only [mem_insert, mem_image, mem_univ, true_and, not_or, not_exists] at hnot
    exact ⟨fun h ↦ hnot.2.2 q h.symm, hnot.2.1⟩
  have hsnkIn : ∀ (T : Set (Fin (vimaxRedNV Φ))) (x : Fin (vimaxRedNV Φ)),
      x ≠ redD2 Φ → deleteVertsCap (redCap Φ) T (.edge : UnitHom _ x (redSnkLeaf Φ q)) = 0 := by
    intro T x hx
    refine deleteVertsCap_red_eq_zero Φ T ?_
    have hx2 : x.1 ≠ 2 := fun h ↦ hx (Fin.ext h)
    exact vimaxRedCapRaw_eq_zero_of (by simp; omega)
      (by rintro ⟨_, i, h⟩; have := i.2; simp at h; omega)
      (by rintro ⟨i, _, h | h⟩ <;> (have := i.2; simp at h; omega))
      (by rintro ⟨i, _, h | h⟩ <;> (have := i.2; simp at h; omega))
      (by simp; omega)
      (by rintro ⟨_, j, h⟩; have := j.2; simp at h; omega)
      (by simp; omega)
      (by rintro ⟨j, i, _, h, _⟩; have := i.2; simp at h; omega)
      (by rintro ⟨j, i, _, h, _⟩; have := i.2; simp at h; omega)
      (by rintro ⟨i, j, _, h, _⟩; have := j.2; simp at h; omega)
      (by rintro ⟨i, j, _, h, _⟩; have := j.2; simp at h; omega)
      (by simp) (by rintro ⟨h, _⟩; exact hx2 h)
  by_cases hd2S : redD2 Φ ∈ S
  · rw [pairVitality_deleteVertsCap_of_mem_right (redCap_nonneg Φ) (redK Φ) s hd2S]
    refine le_antisymm ?_ (pairVitality_nonneg (deleteVertsCap_nonneg (redCap_nonneg Φ) S) _ _ _)
    rw [pairVitality_def, sub_nonpos]
    have h0 : maxFlowVal (deleteVertsCap (redCap Φ) S) s (redSnkLeaf Φ q) = 0 :=
      le_antisymm ((maxFlowVal_le_arrowSum (deleteVertsCap_nonneg (redCap_nonneg Φ) S)
        (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hsne.1)) (by simp)).trans (by
          rw [compl_compl, arrowSum_def]; exact (sum_eq_zero fun u _ ↦ sum_eq_zero fun w hw ↦
            sum_eq_zero fun .edge _ ↦ by
              obtain rfl := mem_singleton.mp hw
              by_cases hud2 : u = redD2 Φ
              · subst hud2; exact deleteVertsCap_apply_of_mem_left (redCap Φ) hd2S .edge
              · exact hsnkIn S u hud2).le)) (maxFlowVal_nonneg _ _ _)
    rw [h0]; exact maxFlowVal_nonneg _ _ _
  · have haux : ∀ T : Set (Fin (vimaxRedNV Φ)), redSnkLeaf Φ q ∉ T → redD2 Φ ∉ T →
        maxFlowVal (deleteVertsCap (redCap Φ) T) s (redSnkLeaf Φ q) =
          maxFlowVal (deleteVertsCap (redCap Φ) T) s (redD2 Φ) := by
      intro T hqT hd2T
      refine maxFlowVal_eq_of_snkLeaf (deleteVertsCap_nonneg (redCap_nonneg Φ) T) hqd2
        hsne.1 hsne.2 (fun y ↦ ?_) (fun x hx ↦ hsnkIn T x hx) ?_
      · refine deleteVertsCap_red_eq_zero Φ T ?_
        exact vimaxRedCapRaw_eq_zero_of (by simp; omega)
          (by rintro ⟨h, _⟩; simp at h)
          (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
          (by rintro ⟨i, h | h, _⟩ <;> (have := i.2; simp at h; omega))
          (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
          (by simp)
          (by rintro ⟨j, h, _⟩; have := j.2; simp at h; omega)
          (by rintro ⟨j, i, h, _⟩; have := j.2; simp at h; omega)
          (by rintro ⟨j, i, h, _⟩; have := j.2; simp at h; omega)
          (by rintro ⟨i, j, h, _⟩; have := i.2; simp at h; omega)
          (by rintro ⟨i, j, h, _⟩; have := i.2; simp at h; omega)
          (by rintro ⟨p, h, _⟩; have := p.2; simp at h; omega) (by simp; omega)
      · calc
          ∑ u : Fin (vimaxRedNV Φ), deleteVertsCap (redCap Φ) T (.edge : UnitHom _ u (redD2 Φ))
              ≤ ∑ u : Fin (vimaxRedNV Φ), redCap Φ (.edge : UnitHom _ u (redD2 Φ)) :=
                sum_le_sum fun u _ ↦ deleteVertsCap_le (redCap_nonneg Φ) T u (redD2 Φ) .edge
          _ ≤ 3 * Φ.numVars + Φ.clauses.length := inCap_d2_le Φ
          _ = deleteVertsCap (redCap Φ) T (.edge : UnitHom _ (redD2 Φ) (redSnkLeaf Φ q)) := by
                rw [deleteVertsCap_red_of_notMem hd2T hqT, cap_eval_d2_snkLeaf]; simp
    rw [pairVitality_def, pairVitality_def, deleteVertsCap_deleteVertsCap, haux S hqS hd2S,
      haux (S ∪ {redK Φ}) (notMem_union_singleton hqS (redVal_ne (by simp; omega)))
        (notMem_union_singleton hd2S (redVal_ne (by simp)))]

private lemma red_threshold_bounds {M nm pv wL wR mid : ℤ}
    (hM : 0 ≤ M) (hnm : 1 ≤ nm)
    (hpv0 : 0 ≤ pv)
    (hwL0 : 0 ≤ wL) (hwL : wL ≤ M + 1)
    (hwR0 : 0 ≤ wR) (hwR : wR ≤ M + 1)
    (hmid0 : 0 ≤ mid) (hmid : mid ≤ M)
    (hC : (M + 1) ^ 2 * nm ≤ wR * (wL * pv + mid)) :
    0 < wR ∧ 0 < wL ∧ nm ≤ pv := by
  have hwRpos : 0 < wR := by
    by_contra h0; have hwR0' : wR = 0 := by omega
    rw [hwR0', zero_mul] at hC; nlinarith
  have hpvGe : nm ≤ pv := by
    by_contra hlt
    have hpvLe : pv ≤ nm - 1 := by omega
    have h1 : wL * pv ≤ (M + 1) * (nm - 1) := mul_le_mul hwL hpvLe hpv0 (by positivity)
    have h2 : wR * (wL * pv + mid) ≤ (M + 1) * ((M + 1) * (nm - 1) + M) :=
      mul_le_mul hwR (by linarith) (by positivity) (by positivity)
    nlinarith
  have hwLpos : 0 < wL := by
    by_contra h0; have hwL0' : wL = 0 := by omega
    rw [hwL0', zero_mul, zero_add] at hC
    have h1 : wR * mid ≤ (M + 1) * M := mul_le_mul hwR hmid hmid0 (by positivity)
    nlinarith
  exact ⟨hwRpos, hwLpos, hpvGe⟩

/-- Quadratic leaf-weighting decomposition of `allPairsVitality` on `threeSATToVimax Φ`
(`arXiv:2302.01227v1`, Appendix A, lines 752–760). -/
private lemma allPairsVitality_threeSATToVimax_decomp (Φ : Computability.ThreeSATInstance)
    (S : Finset (Fin (vimaxRedNV Φ))) :
    allPairsVitality (deleteVertsCap (redCap Φ) (S : Set (Fin (vimaxRedNV Φ)))) (redK Φ) =
      (((univ.filter fun q : Fin (vimaxRedM Φ) ↦ redSnkLeaf Φ q ∉ S).card : ℤ) +
          (if redD2 Φ ∈ S then 0 else 1)) *
        ((((univ.filter fun p : Fin (vimaxRedM Φ) ↦ redSrcLeaf Φ p ∉ S).card : ℤ) +
            (if redD1 Φ ∈ S then 0 else 1)) *
          pairVitality (deleteVertsCap (redCap Φ) (S : Set (Fin (vimaxRedNV Φ))))
            (redK Φ) (redD1 Φ) (redD2 Φ) +
          ∑ s ∈ redMidSet Φ \ S,
            pairVitality (deleteVertsCap (redCap Φ) (S : Set (Fin (vimaxRedNV Φ))))
              (redK Φ) s (redD2 Φ)) := by
  have hM1 := one_le_vimaxRedM Φ
  let Sset : Set (Fin (vimaxRedNV Φ)) := (S : Set (Fin (vimaxRedNV Φ)))
  let capS := deleteVertsCap (redCap Φ) Sset
  have hcapS : 0 ≤ capS := deleteVertsCap_nonneg (redCap_nonneg Φ) _
  let L : Finset (Fin (vimaxRedNV Φ)) := redLeftSet Φ \ S
  let R : Finset (Fin (vimaxRedNV Φ)) := redRightSet Φ \ S
  have hkR : redK Φ ∉ redRightSet Φ := by
    rw [redRightSet_def, redSnkSet_def]
    simp only [mem_insert, mem_image, mem_univ, true_and, not_or, not_exists]
    exact ⟨redVal_ne (by simp), fun q ↦ redVal_ne (by simp; omega)⟩
  have hdisjLR : Disjoint L R := by
    rw [disjoint_left]; intro x hxL hxR
    have hnot : x ∉ redKeyRightSet Φ :=
      (mem_redLeftSet_iff_notMem_redKeyRightSet Φ x).mp (mem_sdiff.mp hxL).1
    rw [redKeyRightSet_def] at hnot
    exact hnot (mem_insert.mpr (Or.inr (mem_sdiff.mp hxR).1))
  have huniv : univ \ insert (redK Φ) S = L ∪ R := by
    ext x
    simp only [L, R, mem_sdiff, mem_univ, true_and, mem_insert, not_or, mem_union,
      mem_redLeftSet_iff_notMem_redKeyRightSet]
    rw [redKeyRightSet_def, mem_insert, not_or]
    constructor
    · rintro ⟨hxk, hxS⟩; by_cases hxR : x ∈ redRightSet Φ <;> simp [hxk, hxS, hxR]
    · rintro (⟨⟨hxk, _⟩, hxS⟩ | ⟨hxR, hxS⟩)
      · exact ⟨hxk, hxS⟩
      · exact ⟨fun h ↦ hkR (h ▸ hxR), hxS⟩
  have hsumEq : allPairsVitality capS (redK Φ) =
      ∑ s ∈ L, ∑ t ∈ R, pairVitality capS (redK Φ) s t := by
    rw [allPairsVitality_deleteVertsCap_eq_sum_surviving (redCap_nonneg Φ) (redK Φ) S,
      huniv, sum_union hdisjLR]
    have hR0 : ∑ s ∈ R, ∑ t ∈ ((L ∪ R).erase s), pairVitality capS (redK Φ) s t = 0 :=
      sum_eq_zero fun s hs ↦ sum_eq_zero fun t _ ↦
        pairVitality_eq_zero_of_forwardClosed hcapS hkR
          (redRightSet_forwardClosed Φ Sset) (mem_sdiff.mp hs).1
    rw [hR0, add_zero]
    refine sum_congr rfl fun s hs ↦ ?_
    have hsL : s ∈ redLeftSet Φ := (mem_sdiff.mp hs).1
    have hsNotR : s ∉ R := fun h ↦ disjoint_left.mp hdisjLR hs h
    have herase : (L ∪ R).erase s = L.erase s ∪ R := by
      ext x; simp only [mem_erase, mem_union]
      constructor
      · rintro ⟨hxs, hxL | hxR⟩
        · exact Or.inl ⟨hxs, hxL⟩
        · exact Or.inr hxR
      · rintro (⟨hxs, hxL⟩ | hxR)
        · exact ⟨hxs, Or.inl hxL⟩
        · exact ⟨fun h ↦ hsNotR (h ▸ hxR), Or.inr hxR⟩
    rw [herase, sum_union (disjoint_of_subset_left (erase_subset _ _) hdisjLR)]
    have hL0 : ∑ t ∈ L.erase s, pairVitality capS (redK Φ) s t = 0 :=
      sum_eq_zero fun t ht ↦
        pairVitality_eq_zero_of_compl_forwardClosed hcapS
          (by rw [redKeyRightSet_def]; exact mem_insert_self _ _)
          (redKeyRightSet_forwardClosed Φ Sset)
          ((mem_redLeftSet_iff_notMem_redKeyRightSet Φ s).mp hsL)
          ((mem_redLeftSet_iff_notMem_redKeyRightSet Φ t).mp (mem_sdiff.mp (mem_of_mem_erase ht)).1)
    rw [hL0, zero_add]
  let remSrc : Finset (Fin (vimaxRedM Φ)) := univ.filter fun p ↦ redSrcLeaf Φ p ∉ S
  let remSnk : Finset (Fin (vimaxRedM Φ)) := univ.filter fun q ↦ redSnkLeaf Φ q ∉ S
  let wL : ℤ := (remSrc.card : ℤ) + (if redD1 Φ ∈ S then 0 else 1)
  let wR : ℤ := (remSnk.card : ℤ) + (if redD2 Φ ∈ S then 0 else 1)
  have hsumR : ∀ s ∈ redLeftSet Φ,
      (∑ t ∈ R, pairVitality capS (redK Φ) s t) = wR * pairVitality capS (redK Φ) s (redD2 Φ) := by
    intro s hsL
    have hRsplit : R = (remSnk.image (redSnkLeaf Φ)) ∪
        (if redD2 Φ ∈ S then ∅ else {redD2 Φ}) := by
      ext x; simp only [R, remSnk, mem_sdiff, mem_union, mem_image, mem_filter, mem_univ, true_and]
      rw [redRightSet_def, redSnkSet_def, mem_insert, mem_image]
      simp only [mem_univ, true_and]
      split_ifs with hd2
      · simp only [notMem_empty, or_false]; constructor
        · rintro ⟨rfl | ⟨q, rfl⟩, hxS⟩
          · exact False.elim (hxS hd2)
          · exact ⟨q, hxS, rfl⟩
        · rintro ⟨q, hqS, rfl⟩; exact ⟨Or.inr ⟨q, rfl⟩, hqS⟩
      · simp only [mem_singleton]; constructor
        · rintro ⟨rfl | ⟨q, rfl⟩, hxS⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨q, hxS, rfl⟩
        · rintro (⟨q, hqS, rfl⟩ | rfl)
          · exact ⟨Or.inr ⟨q, rfl⟩, hqS⟩
          · exact ⟨Or.inl rfl, hd2⟩
    have hdisjR : Disjoint (remSnk.image (redSnkLeaf Φ))
        (if redD2 Φ ∈ S then ∅ else {redD2 Φ}) := by
      split_ifs
      · exact disjoint_empty_right _
      · rw [disjoint_singleton_right, mem_image]; rintro ⟨q, _, h⟩
        have := congrArg Fin.val h; simp at this; omega
    have hcongrR : (∑ x ∈ remSnk, pairVitality capS (redK Φ) s (redSnkLeaf Φ x)) =
        ∑ _x ∈ remSnk, pairVitality capS (redK Φ) s (redD2 Φ) := by
      dsimp only [capS, Sset]
      exact sum_congr rfl fun q hq ↦ pairVitality_snkLeaf_eq Φ Sset q (mem_filter.mp hq).2 hsL
    rw [hRsplit, sum_union hdisjR, sum_image (redSnkLeaf_inj Φ (A := remSnk)), hcongrR]
    simp only [sum_const, nsmul_eq_mul]
    split_ifs with hd2
    · simp [capS, Sset, wR, hd2,
        pairVitality_deleteVertsCap_of_mem_right (redCap_nonneg Φ) (redK Φ) s hd2]
    · simp [wR, hd2]; ring
  have hsumL : (∑ s ∈ L, pairVitality capS (redK Φ) s (redD2 Φ)) =
      wL * pairVitality capS (redK Φ) (redD1 Φ) (redD2 Φ) +
        ∑ s ∈ redMidSet Φ \ S, pairVitality capS (redK Φ) s (redD2 Φ) := by
    have hLsplit : L = (remSrc.image (redSrcLeaf Φ)) ∪
        (if redD1 Φ ∈ S then ∅ else {redD1 Φ}) ∪ (redMidSet Φ \ S) := by
      ext x; simp only [L, remSrc, mem_sdiff, mem_union, mem_image, mem_filter, mem_univ, true_and]
      rw [redLeftSet_def, redSrcSet_def, mem_insert, mem_union, mem_image]
      simp only [mem_univ, true_and]
      split_ifs with hd1
      · simp only [notMem_empty, or_false]; constructor
        · rintro ⟨rfl | ⟨p, rfl⟩ | hxM, hxS⟩
          · exact False.elim (hxS hd1)
          · exact Or.inl ⟨p, hxS, rfl⟩
          · exact Or.inr ⟨hxM, hxS⟩
        · rintro (⟨p, hpS, rfl⟩ | ⟨hxM, hxS⟩)
          · exact ⟨Or.inr (Or.inl ⟨p, rfl⟩), hpS⟩
          · exact ⟨Or.inr (Or.inr hxM), hxS⟩
      · simp only [mem_singleton]; constructor
        · rintro ⟨rfl | ⟨p, rfl⟩ | hxM, hxS⟩
          · exact Or.inl (Or.inr rfl)
          · exact Or.inl (Or.inl ⟨p, hxS, rfl⟩)
          · exact Or.inr ⟨hxM, hxS⟩
        · rintro ((⟨p, hpS, rfl⟩ | rfl) | ⟨hxM, hxS⟩)
          · exact ⟨Or.inr (Or.inl ⟨p, rfl⟩), hpS⟩
          · exact ⟨Or.inl rfl, hd1⟩
          · exact ⟨Or.inr (Or.inr hxM), hxS⟩
    have hdisj1 : Disjoint (remSrc.image (redSrcLeaf Φ))
        (if redD1 Φ ∈ S then ∅ else {redD1 Φ}) := by
      split_ifs
      · exact disjoint_empty_right _
      · rw [disjoint_singleton_right, mem_image]; rintro ⟨p, _, h⟩
        have := congrArg Fin.val h; simp at this
    have hdisj2 : Disjoint ((remSrc.image (redSrcLeaf Φ)) ∪
        (if redD1 Φ ∈ S then ∅ else {redD1 Φ})) (redMidSet Φ \ S) := by
      rw [disjoint_left]; intro x hx1 hx2
      have hxM := (mem_sdiff.mp hx2).1
      rw [redMidSet_def] at hxM
      simp only [mem_union, mem_image, mem_univ, true_and] at hxM
      rcases mem_union.mp hx1 with hxSrc | hxD1
      · rcases mem_image.mp hxSrc with ⟨p, _, rfl⟩; have hp := p.2
        rcases hxM with (((((⟨i, h⟩ | ⟨i, h⟩) | ⟨i, h⟩) | ⟨i, h⟩) | ⟨j, h⟩) | ⟨j, h⟩)
        all_goals (have := congrArg Fin.val h; simp at this; omega)
      · split_ifs at hxD1
        · simp at hxD1
        · obtain rfl := mem_singleton.mp hxD1
          rcases hxM with (((((⟨i, h⟩ | ⟨i, h⟩) | ⟨i, h⟩) | ⟨i, h⟩) | ⟨j, h⟩) | ⟨j, h⟩)
          all_goals (have := congrArg Fin.val h; simp at this)
    have hcongrL : (∑ x ∈ remSrc, pairVitality capS (redK Φ) (redSrcLeaf Φ x) (redD2 Φ)) =
        ∑ _x ∈ remSrc, pairVitality capS (redK Φ) (redD1 Φ) (redD2 Φ) := by
      dsimp only [capS, Sset]
      exact sum_congr rfl fun p hp ↦
        pairVitality_srcLeaf_eq Φ Sset p (mem_filter.mp hp).2
          (by rw [redRightSet_def]; exact mem_insert_self _ _)
    rw [hLsplit, sum_union hdisj2, sum_union hdisj1,
      sum_image (redSrcLeaf_inj Φ (A := remSrc)), hcongrL]
    simp only [sum_const, nsmul_eq_mul]
    split_ifs with hd1
    · simp [capS, Sset, wL, hd1,
        pairVitality_deleteVertsCap_of_mem_left (redCap_nonneg Φ) (redK Φ) hd1 (redD2 Φ)]
    · simp [wL, hd1]; ring
  change allPairsVitality capS (redK Φ) =
    wR * (wL * pairVitality capS (redK Φ) (redD1 Φ) (redD2 Φ) +
      ∑ s ∈ redMidSet Φ \ S, pairVitality capS (redK Φ) s (redD2 Φ))
  rw [hsumEq, sum_congr rfl fun s hs ↦ hsumR s (mem_sdiff.mp hs).1, ← mul_sum, hsumL]

/-- **All-Pairs Vitality Reduction Necessity (`arXiv:2302.01227v1`, Appendix A, lines 752–766)**:
if `0 < n + m` and `S` avoids `k` with `allPairsVitality (G \ S) k ≥ C`, then `d₁ ∉ S`, `d₂ ∉ S`,
and `pairVitality (G \ S) k d₁ d₂ ≥ n + m`. -/
theorem le_pairVitality_d1_d2_of_vimaxRedThreshold_le (Φ : Computability.ThreeSATInstance)
    (hpos : 0 < Φ.numVars + Φ.clauses.length) (S : Finset (Fin (vimaxRedNV Φ)))
    (_hkS : redK Φ ∉ S)
    (hC : (vimaxRedThreshold Φ : ℤ) ≤
      allPairsVitality (deleteVertsCap (redCap Φ) (S : Set (Fin (vimaxRedNV Φ)))) (redK Φ)) :
    redD1 Φ ∉ S ∧ redD2 Φ ∉ S ∧
      ((Φ.numVars + Φ.clauses.length : ℕ) : ℤ) ≤
        pairVitality (deleteVertsCap (redCap Φ)
          (S : Set (Fin (vimaxRedNV Φ)))) (redK Φ) (redD1 Φ) (redD2 Φ) := by
  let Sset : Set (Fin (vimaxRedNV Φ)) := (S : Set (Fin (vimaxRedNV Φ)))
  let capS := deleteVertsCap (redCap Φ) Sset
  have hcapS : 0 ≤ capS := deleteVertsCap_nonneg (redCap_nonneg Φ) _
  let remSrc : Finset (Fin (vimaxRedM Φ)) := univ.filter fun p ↦ redSrcLeaf Φ p ∉ S
  let remSnk : Finset (Fin (vimaxRedM Φ)) := univ.filter fun q ↦ redSnkLeaf Φ q ∉ S
  let wL : ℤ := (remSrc.card : ℤ) + (if redD1 Φ ∈ S then 0 else 1)
  let wR : ℤ := (remSnk.card : ℤ) + (if redD2 Φ ∈ S then 0 else 1)
  have hmidLe : ∑ s ∈ redMidSet Φ \ S, pairVitality capS (redK Φ) s (redD2 Φ) ≤ vimaxRedM Φ :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset fun s _ _ ↦
      pairVitality_nonneg hcapS (redK Φ) s (redD2 Φ)).trans (sum_mid_pairVitality_le Φ Sset)
  have hmidNonneg : 0 ≤ ∑ s ∈ redMidSet Φ \ S, pairVitality capS (redK Φ) s (redD2 Φ) :=
    sum_nonneg fun s _ ↦ pairVitality_nonneg hcapS (redK Φ) s (redD2 Φ)
  let pv := pairVitality capS (redK Φ) (redD1 Φ) (redD2 Φ)
  have hpvNonneg : 0 ≤ pv := pairVitality_nonneg hcapS (redK Φ) (redD1 Φ) (redD2 Φ)
  let M : ℤ := vimaxRedM Φ
  let nm : ℤ := Φ.numVars + Φ.clauses.length
  have hpvLeNm : pv ≤ nm := by
    have hd1d2 : redD1 Φ ≠ redD2 Φ := redVal_ne (by simp)
    obtain ⟨U, hd1U, hd2U, hU⟩ := exists_cut_arrowSum_eq_maxFlowVal hd1d2
      (deleteVertsCap_nonneg hcapS {redK Φ})
    let U' : Finset (Fin (vimaxRedNV Φ)) := insert (redK Φ) U
    have hd1U' : redD1 Φ ∈ U' := mem_insert_of_mem hd1U
    have hd2U' : redD2 Φ ∉ U' := by
      simp only [U', mem_insert, not_or]; exact ⟨redVal_ne (by simp), hd2U⟩
    have h1 : (∑ u ∈ U.erase (redK Φ), ∑ w ∈ U'ᶜ, ∑ e : UnitHom _ u w, capS e) ≤
        ∑ u ∈ U, ∑ w ∈ Uᶜ, ∑ e : UnitHom _ u w, deleteVertsCap capS {redK Φ} e := by
      refine (sum_le_sum fun u hu ↦ ?_).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun u _ _ ↦
          sum_nonneg fun w _ ↦ sum_nonneg fun e _ ↦
            deleteVertsCap_nonneg hcapS {redK Φ} u w e)
      have huk : u ≠ redK Φ := (mem_erase.mp hu).1
      refine (sum_le_sum fun w hwU'c ↦ ?_).trans
        (sum_le_sum_of_subset_of_nonneg (compl_subset_compl.mpr (subset_insert _ _))
          fun w _ _ ↦ sum_nonneg fun e _ ↦ deleteVertsCap_nonneg hcapS {redK Φ} u w e)
      have hwk : w ≠ redK Φ := fun h ↦ by
        subst h; exact absurd (mem_insert_self _ _) (mem_compl.mp hwU'c)
      refine sum_le_sum fun e _ ↦ ?_
      cases e
      rw [deleteVertsCap_apply_of_notMem capS (by simp [huk]) (by simp [hwk])]
    have h2 : (∑ w ∈ U'ᶜ, ∑ e : UnitHom _ (redK Φ) w, capS e) ≤ nm := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ U'ᶜ) fun w _ _ ↦
        sum_nonneg fun e _ ↦ hcapS (redK Φ) w e).trans ?_
      rw [← sum_erase_add univ _ (mem_univ (redD2 Φ))]
      have hzero : (∑ w ∈ univ.erase (redD2 Φ),
          ∑ e : UnitHom _ (redK Φ) w, capS e) = 0 := by
        refine sum_eq_zero fun w hw ↦ sum_eq_zero fun e _ ↦ ?_
        cases e
        have hwd2 : w ≠ redD2 Φ := (mem_erase.mp hw).1
        refine deleteVertsCap_red_eq_zero Φ Sset ?_
        refine vimaxRedCapRaw_eq_zero_of (fun ⟨_, h⟩ ↦ hwd2 (Fin.ext h))
          (by simp) (by rintro ⟨i, h, _⟩; simp at h; omega)
          (by rintro ⟨i, h | h, _⟩ <;> simp at h) (by rintro ⟨i, h, _⟩; simp at h)
          (by simp) (by rintro ⟨j, h, _⟩; simp at h)
          (by rintro ⟨j, i, h, _⟩; simp at h; omega) (by rintro ⟨j, i, h, _⟩; simp at h; omega)
          (by rintro ⟨i, j, h, _⟩; simp at h) (by rintro ⟨i, j, h, _⟩; simp at h)
          (by rintro ⟨p, h, _⟩; simp at h; omega) (by simp)
      rw [hzero, zero_add]
      have hsingle : (∑ e : UnitHom _ (redK Φ) (redD2 Φ), capS e) =
          capS (.edge : UnitHom _ (redK Φ) (redD2 Φ)) := by simp
      rw [hsingle]
      have hle := deleteVertsCap_le (redCap_nonneg Φ) Sset (redK Φ) (redD2 Φ) .edge
      rw [redCap_apply, cap_eval_kd2] at hle
      simpa [nm] using hle
    have hCutLe : arrowSum capS U' U'ᶜ ≤
        arrowSum (deleteVertsCap capS {redK Φ}) U Uᶜ + nm := by
      rw [arrowSum_def, arrowSum_def]
      have hSplitU' : (∑ u ∈ U', ∑ w ∈ U'ᶜ, ∑ e : UnitHom _ u w, capS e) =
          (∑ u ∈ U.erase (redK Φ), ∑ w ∈ U'ᶜ, ∑ e : UnitHom _ u w, capS e) +
            (∑ w ∈ U'ᶜ, ∑ e : UnitHom _ (redK Φ) w, capS e) := by
        rw [← sum_erase_add U' _ (mem_insert_self (redK Φ) U)]
        have heraseU' : U'.erase (redK Φ) = U.erase (redK Φ) := by
          ext x; simp [U', mem_erase]
        rw [heraseU']
      rw [hSplitU']
      exact add_le_add h1 h2
    have hFlowLe : maxFlowVal capS (redD1 Φ) (redD2 Φ) ≤
        maxFlowVal (deleteVertsCap capS {redK Φ}) (redD1 Φ) (redD2 Φ) + nm := by
      calc
        maxFlowVal capS (redD1 Φ) (redD2 Φ) ≤ arrowSum capS U' U'ᶜ :=
          maxFlowVal_le_arrowSum hcapS hd1U' hd2U'
        _ ≤ arrowSum (deleteVertsCap capS {redK Φ}) U Uᶜ + nm := hCutLe
        _ = maxFlowVal (deleteVertsCap capS {redK Φ}) (redD1 Φ) (redD2 Φ) + nm := by rw [hU]
    dsimp only [pv]
    rw [pairVitality_def]
    linarith
  have hcast : (((vimaxRedM Φ + 1) ^ 2 * (Φ.numVars + Φ.clauses.length) : ℕ) : ℤ) =
      (M + 1) ^ 2 * nm := by push_cast [M, nm]; ring
  change (vimaxRedThreshold Φ : ℤ) ≤ allPairsVitality capS (redK Φ) at hC
  rw [vimaxRedThreshold_def, allPairsVitality_threeSATToVimax_decomp Φ S, hcast] at hC
  change (M + 1) ^ 2 * nm ≤ wR * (wL * pv +
    ∑ s ∈ redMidSet Φ \ S, pairVitality capS (redK Φ) s (redD2 Φ)) at hC
  have hMnn : 0 ≤ M := Int.natCast_nonneg _
  have hnmPos : (1 : ℤ) ≤ nm := by dsimp [nm]; omega
  have hwRnonneg : 0 ≤ wR := by dsimp [wR]; split_ifs <;> positivity
  have hwLle : wL ≤ M + 1 := by
    have hcard : remSrc.card ≤ vimaxRedM Φ := (card_filter_le _ _).trans (by simp)
    dsimp [wL, M]; split_ifs <;> omega
  have hwRle : wR ≤ M + 1 := by
    have hcard : remSnk.card ≤ vimaxRedM Φ := (card_filter_le _ _).trans (by simp)
    dsimp [wR, M]; split_ifs <;> omega
  have hwLnonneg : 0 ≤ wL := by dsimp [wL]; split_ifs <;> positivity
  obtain ⟨_hwRpos, _hwLpos, hpvGe⟩ := red_threshold_bounds hMnn hnmPos hpvNonneg
    hwLnonneg hwLle hwRnonneg hwRle hmidNonneg (by exact_mod_cast hmidLe) hC
  have hd1 : redD1 Φ ∉ S := by
    intro hd1in
    have : pv = 0 :=
      pairVitality_deleteVertsCap_of_mem_left (redCap_nonneg Φ) (redK Φ) hd1in (redD2 Φ)
    linarith
  have hd2 : redD2 Φ ∉ S := by
    intro hd2in
    have : pv = 0 :=
      pairVitality_deleteVertsCap_of_mem_right (redCap_nonneg Φ) (redK Φ) (redD1 Φ) hd2in
    linarith
  exact ⟨hd1, hd2, by simpa [nm] using hpvGe⟩

/-- **All-Pairs Vitality Reduction Sufficiency (`arXiv:2302.01227v1`, Appendix A, lines 752–766)**:
when `S` avoids `k`, `d₁`, `d₂`, and all `2M` source/sink leaves,
`pairVitality (G \ S) k d₁ d₂ ≥ n + m` implies `allPairsVitality (G \ S) k ≥ C`. -/
theorem vimaxRedThreshold_le_of_notMem_leaves (Φ : Computability.ThreeSATInstance)
    (S : Finset (Fin (vimaxRedNV Φ))) (_hkS : redK Φ ∉ S)
    (hsrcAll : ∀ p : Fin (vimaxRedM Φ), redSrcLeaf Φ p ∉ S)
    (hsnkAll : ∀ q : Fin (vimaxRedM Φ), redSnkLeaf Φ q ∉ S)
    (hd1 : redD1 Φ ∉ S) (hd2 : redD2 Φ ∉ S)
    (hpvGe : ((Φ.numVars + Φ.clauses.length : ℕ) : ℤ) ≤
      pairVitality (deleteVertsCap (redCap Φ)
        (S : Set (Fin (vimaxRedNV Φ)))) (redK Φ) (redD1 Φ) (redD2 Φ)) :
    (vimaxRedThreshold Φ : ℤ) ≤
      allPairsVitality (deleteVertsCap (redCap Φ) (S : Set (Fin (vimaxRedNV Φ)))) (redK Φ) := by
  let Sset : Set (Fin (vimaxRedNV Φ)) := (S : Set (Fin (vimaxRedNV Φ)))
  let capS := deleteVertsCap (redCap Φ) Sset
  have hcapS : 0 ≤ capS := deleteVertsCap_nonneg (redCap_nonneg Φ) _
  let remSrc : Finset (Fin (vimaxRedM Φ)) := univ.filter fun p ↦ redSrcLeaf Φ p ∉ S
  let remSnk : Finset (Fin (vimaxRedM Φ)) := univ.filter fun q ↦ redSnkLeaf Φ q ∉ S
  let wL : ℤ := (remSrc.card : ℤ) + (if redD1 Φ ∈ S then 0 else 1)
  let wR : ℤ := (remSnk.card : ℤ) + (if redD2 Φ ∈ S then 0 else 1)
  have hremSrc : remSrc = univ := by ext p; simp [remSrc, hsrcAll p]
  have hremSnk : remSnk = univ := by ext q; simp [remSnk, hsnkAll q]
  let M : ℤ := vimaxRedM Φ
  let nm : ℤ := Φ.numVars + Φ.clauses.length
  have hwL : wL = M + 1 := by simp [wL, hremSrc, hd1, M]
  have hwR : wR = M + 1 := by simp [wR, hremSnk, hd2, M]
  have hmidNonneg : 0 ≤ ∑ s ∈ redMidSet Φ \ S, pairVitality capS (redK Φ) s (redD2 Φ) :=
    sum_nonneg fun s _ ↦ pairVitality_nonneg hcapS (redK Φ) s (redD2 Φ)
  have hcast : (((vimaxRedM Φ + 1) ^ 2 * (Φ.numVars + Φ.clauses.length) : ℕ) : ℤ) =
      (M + 1) ^ 2 * nm := by push_cast [M, nm]; ring
  change (vimaxRedThreshold Φ : ℤ) ≤ allPairsVitality capS (redK Φ)
  rw [vimaxRedThreshold_def, allPairsVitality_threeSATToVimax_decomp Φ S, hcast]
  change (M + 1) ^ 2 * nm ≤ wR * (wL * pairVitality capS (redK Φ) (redD1 Φ) (redD2 Φ) +
    ∑ s ∈ redMidSet Φ \ S, pairVitality capS (redK Φ) s (redD2 Φ))
  rw [hwL, hwR]
  have hMnn : 0 ≤ M := Int.natCast_nonneg _
  have hpv' : nm ≤ pairVitality capS (redK Φ) (redD1 Φ) (redD2 Φ) := by simpa [nm] using hpvGe
  calc
    (M + 1) ^ 2 * nm ≤ (M + 1) ^ 2 * pairVitality capS (redK Φ) (redD1 Φ) (redD2 Φ) :=
      mul_le_mul_of_nonneg_left hpv' (by positivity)
    _ ≤ (M + 1) * ((M + 1) * pairVitality capS (redK Φ) (redD1 Φ) (redD2 Φ) +
        ∑ s ∈ redMidSet Φ \ S, pairVitality capS (redK Φ) s (redD2 Φ)) := by
      nlinarith

end Papers.arxiv_2302_01227
