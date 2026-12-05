module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.SubdivisionStep
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue

/-!
# Hoffman–Smith Internal Path and Internal Cycle Subdivision

This module formalizes Lemma 2.5 (`\label{ies}`, citing Hoffman–Smith 1975, Proposition 2.4)
of Jinwon Choi and Jooyeon Park, *The minimal spectral radius with given independence number*
(`arXiv:2304.06290`):

- `adjSpectralRadius_subdivideEdge_lt_of_isInternalPath`: subdividing any edge on an internal path
  of a connected finite simple graph `G` with `2 < G.adjSpectralRadius` strictly decreases its
  adjacency spectral radius.
- `adjSpectralRadius_subdivideEdge_lt_of_isInternalCycle`: subdividing any edge on an internal cycle
  of a connected finite simple graph `G` with `2 < G.adjSpectralRadius` strictly decreases its
  adjacency spectral radius.

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`, Section 2, lines
113–123).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_06290

open SimpleGraph

section HoffmanSmith

variable {V : Type*} [Fintype V]

/-- Contracted graph obtained from `G'` by deleting `w m` and joining `w (m - 1)` to `w (m + 1)`. -/
private def subdivideContractGraph (G' : SimpleGraph (V ⊕ Unit))
    (w : ℕ → V ⊕ Unit) (m : ℕ) (hne_pair_m : w (m - 1) ≠ w (m + 1)) :
    SimpleGraph {x : V ⊕ Unit // x ≠ w m} where
  Adj a b :=
    G'.Adj a.1 b.1 ∨
      (a.1 = w (m - 1) ∧ b.1 = w (m + 1)) ∨
      (a.1 = w (m + 1) ∧ b.1 = w (m - 1))
  symm := ⟨by
    rintro a b (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨by
    rintro a (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact G'.loopless.irrefl a.1 h
    · exact hne_pair_m (h1.symm.trans h2)
    · exact hne_pair_m (h2.symm.trans h1)⟩

/-- Parameterized contraction isomorphism at any interior index `m` (`1 ≤ m ≤ k`) of a subdivided
chain `w`: deleting `w m` and joining `w (m - 1)` to `w (m + 1)` yields a graph isomorphic to
`G`. -/
private theorem subdivideChain_contract_iso {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (q : ℕ → V)
    (hq_inj0 : ∀ r s : ℕ, r < k → s < k → q r = q s → r = s)
    (hq_last : ∀ r : ℕ, 1 ≤ r → r < k → q k ≠ q r)
    (hnot_q0_q2 : k = 2 → q 2 ≠ q 0)
    (hq_adj : ∀ r : ℕ, r < k → G.Adj (q r) (q (r + 1)))
    (hq_deg2 : ∀ r : ℕ, 1 ≤ r → r < k → G.degree (q r) = 2)
    {j : ℕ} (hj_lt : j < k) {u v : V}
    (hj_eq : s(q j, q (j + 1)) = s(u, v))
    {G' : SimpleGraph (V ⊕ Unit)} [DecidableRel G'.Adj] (hG'_eq : G' = G.subdivideEdge s(u, v))
    (w : ℕ → V ⊕ Unit)
    (hw_def : w = fun i ↦
      if i ≤ j then Sum.inl (q i)
      else if i = j + 1 then Sum.inr ()
      else Sum.inl (q (i - 1)))
    (hw_inj0 : ∀ i₁ i₂ : ℕ, i₁ ≤ k → i₂ ≤ k → w i₁ = w i₂ → i₁ = i₂)
    (hw_last : ∀ i : ℕ, 1 ≤ i → i ≤ k → w (k + 1) ≠ w i)
    (hw_first : w 0 = Sum.inl (q 0))
    (hw_last_eq : w (k + 1) = Sum.inl (q k))
    (hw_mem : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      w i = Sum.inr () ∨ ∃ r : ℕ, 1 ≤ r ∧ r < k ∧ w i = Sum.inl (q r))
    (hG'_nbr_int : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      G'.neighborFinset (w i) = {w (i - 1), w (i + 1)})
    (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hne_pair_m : w (m - 1) ≠ w (m + 1)) :
    ¬ G'.Adj (w (m - 1)) (w (m + 1)) ∧
      ∃ _iso : G ≃g subdivideContractGraph G' w m hne_pair_m, True := by
  classical
  -- Show `¬ G'.Adj (w (m - 1)) (w (m + 1))`.
  have hnot_adj_m : ¬ G'.Adj (w (m - 1)) (w (m + 1)) := by
    intro hadj_m
    -- Case split on whether `w m = Sum.inr ()` or `w m = Sum.inl (q r)`.
    rcases eq_or_ne m (j + 1) with rfl | hm_ne_j1
    · -- `w (j + 1) = Sum.inr ()`, `w j = Sum.inl (q j)`, `w (j + 2) = Sum.inl (q (j + 1))`
      have h1 : w (j + 1 - 1) = Sum.inl (q j) := by simp [hw_def]
      have h2 : w (j + 1 + 1) = Sum.inl (q (j + 1)) := by
        rw [hw_def]
        have ha : ¬ (j + 2 ≤ j) := by omega
        have hb : j + 2 ≠ j + 1 := by omega
        simp only [ha, ↓reduceIte, hb, Nat.add_sub_cancel]
      rw [h1, h2, hG'_eq, subdivideEdge_adj_inl_inl] at hadj_m
      exact hadj_m.2 hj_eq
    · by_cases hm_le_j : m ≤ j
      · -- `m ≤ j`, so `w (m - 1) = Sum.inl (q (m - 1))`, `w m = Sum.inl (q m)`, and `w (m + 1)`
        -- is `Sum.inr ()` (if `m = j`) or `Sum.inl (q (m + 1))` (if `m < j`).
        have hwm1 : w (m - 1) = Sum.inl (q (m - 1)) := by
          rw [hw_def]; simp [show m - 1 ≤ j by omega]
        rcases eq_or_lt_of_le hm_le_j with hm_eq_j | hm_lt_j
        · -- `m = j`: `w (j + 1) = Sum.inr ()`
          subst hm_eq_j
          have hwp1 : w (m + 1) = Sum.inr () := by
            rw [hw_def]; simp [show ¬ (m + 1 ≤ m) by omega]
          rw [hwm1, hwp1, hG'_eq, subdivideEdge_adj_inl_inr, ← hj_eq, Sym2.mem_iff] at hadj_m
          rcases hadj_m with hA | hB
          · have := hq_inj0 (m - 1) m (by omega) hj_lt hA; omega
          · by_cases hj1k : m + 1 < k
            · have := hq_inj0 (m - 1) (m + 1) (by omega) hj1k hB; omega
            · have hk_eq : k = m + 1 := by omega
              rcases eq_or_ne m 1 with rfl | hj1
              · subst hk_eq; exact hnot_q0_q2 rfl hB.symm
              · exact hq_last (m - 1) (by omega) (by omega) (hk_eq ▸ hB.symm)
        · -- `m < j`: `w (m + 1) = Sum.inl (q (m + 1))`, and `G.degree (q (m + 1)) = 2`
          have hwp1 : w (m + 1) = Sum.inl (q (m + 1)) := by
            rw [hw_def]; simp [show m + 1 ≤ j by omega]
          rw [hwm1, hwp1, hG'_eq, subdivideEdge_adj_inl_inl] at hadj_m
          have hnbr_m1 : G.neighborFinset (q (m + 1)) = {q m, q (m + 2)} := by
            refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [mem_neighborFinset]
              rcases hz with rfl | rfl
              · exact (hq_adj m (by omega)).symm
              · exact hq_adj (m + 1) (by omega)
            · rw [card_neighborFinset_eq_degree, hq_deg2 (m + 1) (by omega) (by omega),
                Finset.card_pair (fun h ↦ by
                  by_cases hm2k : m + 2 < k
                  · have := hq_inj0 m (m + 2) (by omega) hm2k h; omega
                  · have hkm2 : k = m + 2 := by omega
                    exact hq_last m hm1 (by omega) (hkm2 ▸ h.symm))]
          have hmem_m1 : q (m - 1) ∈ G.neighborFinset (q (m + 1)) :=
            (mem_neighborFinset G _ _).mpr hadj_m.1.symm
          rw [hnbr_m1, Finset.mem_insert, Finset.mem_singleton] at hmem_m1
          rcases hmem_m1 with h1 | h2
          · have := hq_inj0 (m - 1) m (by omega) (by omega) h1; omega
          · by_cases hm2k : m + 2 < k
            · have := hq_inj0 (m - 1) (m + 2) (by omega) hm2k h2; omega
            · have hkm2 : k = m + 2 := by omega
              by_cases hm2 : 2 ≤ m
              · exact hq_last (m - 1) (by omega) (by omega) (hkm2 ▸ h2.symm)
              · have hm1_eq : m = 1 := by omega
                subst hm1_eq
                apply hadj_m.2
                rw [← hj_eq, Sym2.eq_iff]
                right
                exact ⟨(hkm2 ▸ h2).trans (by congr 1; omega), by congr 1; omega⟩
      · -- `m > j + 1`, so `w m = Sum.inl (q (m - 1))`, `w (m + 1) = Sum.inl (q m)`,
        -- and `w (m - 1)` is either `Sum.inr ()` (if `m = j + 2`) or `Sum.inl (q (m - 2))`.
        have hm_ge_j2 : j + 2 ≤ m := by omega
        have hwp1 : w (m + 1) = Sum.inl (q m) := by
          rw [hw_def]; dsimp only
          rw [ite_eq_right (show ¬ (m + 1 ≤ j) by omega),
            ite_eq_right (show m + 1 ≠ j + 1 by omega)]
          simp
        rcases eq_or_ne m (j + 2) with rfl | hm_ne_j2
        · have hwm1 : w (j + 2 - 1) = Sum.inr () := by
            rw [hw_def]; simp [show ¬ (j + 1 ≤ j) by omega]
          rw [hwm1, hwp1, hG'_eq, subdivideEdge_adj_inr_inl, ← hj_eq, Sym2.mem_iff] at hadj_m
          rcases hadj_m with hA | hB
          · by_cases hj2k : j + 2 < k
            · have := hq_inj0 (j + 2) j hj2k hj_lt hA; omega
            · have hk_eq : k = j + 2 := by omega
              rcases eq_or_ne j 0 with rfl | hj0
              · subst hk_eq; exact hnot_q0_q2 rfl hA
              · exact hq_last j (by omega) hj_lt (hk_eq ▸ hA)
          · by_cases hj2k : j + 2 < k
            · have := hq_inj0 (j + 2) (j + 1) hj2k (by omega) hB; omega
            · have hk_eq : k = j + 2 := by omega
              exact hq_last (j + 1) (by omega) (by omega) (hk_eq ▸ hB)
        · have hm_ge_j3 : j + 3 ≤ m := by omega
          have hwm1 : w (m - 1) = Sum.inl (q (m - 2)) := by
            rw [hw_def]
            have ha : ¬ (m - 1 ≤ j) := by omega
            have hb : m - 1 ≠ j + 1 := by omega
            have hc : m - 1 - 1 = m - 2 := by omega
            simp [ha, hb, hc]
          rw [hwm1, hwp1, hG'_eq, subdivideEdge_adj_inl_inl] at hadj_m
          have hmem_m : q m ∈ G.neighborFinset (q (m - 2)) :=
            (mem_neighborFinset G _ _).mpr hadj_m.1
          have hnbr_m2 : G.neighborFinset (q (m - 2)) = {q (m - 3), q (m - 1)} := by
            refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [mem_neighborFinset]
              rcases hz with rfl | rfl
              · have hstep := hq_adj (m - 3) (by omega)
                rw [show m - 3 + 1 = m - 2 by omega] at hstep; exact hstep.symm
              · have hstep := hq_adj (m - 2) (by omega)
                rw [show m - 2 + 1 = m - 1 by omega] at hstep; exact hstep
            · rw [card_neighborFinset_eq_degree, hq_deg2 (m - 2) (by omega) (by omega),
                Finset.card_pair (fun h ↦ by
                  have := hq_inj0 (m - 3) (m - 1) (by omega) (by omega) h; omega)]
          rw [hnbr_m2, Finset.mem_insert, Finset.mem_singleton] at hmem_m
          rcases hmem_m with hm3 | hm1'
          · by_cases hmk' : m < k
            · have := hq_inj0 m (m - 3) hmk' (by omega) hm3; omega
            · have hkm : k = m := by omega
              by_cases hm4 : 4 ≤ m
              · exact hq_last (m - 3) (by omega) (by omega) (hkm ▸ hm3)
              · have hm3_eq : m = 3 := by omega
                have hj0 : j = 0 := by omega
                subst hm3_eq hj0
                apply hadj_m.2
                rw [← hj_eq, Sym2.eq_iff]
                right; exact ⟨rfl, by simpa [hkm] using hm3⟩
          · by_cases hmk' : m < k
            · have := hq_inj0 m (m - 1) hmk' (by omega) hm1'; omega
            · have hkm : k = m := by omega
              exact hq_last (m - 1) (by omega) (by omega) (hkm ▸ hm1')
  refine ⟨hnot_adj_m, ?_, trivial⟩
  -- Build the bijection `V ≃ {x : V ⊕ Unit // x ≠ w m}`:
  -- `q r ↦ w r` for `1 ≤ r < m`, `q r ↦ w (r + 1)` for `m ≤ r < k`, and `x ↦ Sum.inl x` outside.
  let S_V : Finset V := (Finset.Ico 1 k).image q
  let S_W : Finset (V ⊕ Unit) := (Finset.Icc 1 k).image w
  have hSV_card : S_V.card = k - 1 := by
    rw [Finset.card_image_of_injOn (fun r₁ hr₁ r₂ hr₂ h ↦ by
      simp only [Finset.coe_Ico, Set.mem_Ico] at hr₁ hr₂
      exact hq_inj0 r₁ r₂ hr₁.2 hr₂.2 h), Nat.card_Ico]
  have hSW_card : S_W.card = k := by
    rw [Finset.card_image_of_injOn (fun i₁ hi₁ i₂ hi₂ h ↦ by
      simp only [Finset.coe_Icc, Set.mem_Icc] at hi₁ hi₂
      exact hw_inj0 i₁ i₂ hi₁.2 hi₂.2 h), Nat.card_Icc, Nat.add_sub_cancel]
  have hSW_eq_insert : S_W = insert (Sum.inr ()) (S_V.image Sum.inl) := by
    have hsub : S_W ⊆ insert (Sum.inr ()) (S_V.image Sum.inl) := by
      intro z hz
      simp only [S_W, Finset.mem_image, Finset.mem_Icc] at hz
      obtain ⟨i, ⟨hi1, hik⟩, rfl⟩ := hz
      rcases hw_mem i hi1 hik with h_inr | ⟨r, hr1, hrk, h_inl⟩
      · rw [h_inr]; exact Finset.mem_insert_self _ _
      · rw [h_inl]
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q r, ?_, rfl⟩)
        exact Finset.mem_image.mpr ⟨r, Finset.mem_Ico.mpr ⟨hr1, hrk⟩, rfl⟩
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Sum.inl_injective, hSV_card, hSW_card]
    omega
  have hwm_mem_SW : w m ∈ S_W :=
    Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmk⟩, rfl⟩
  have hnot_SW_iff : ∀ x : V, Sum.inl x ∉ S_W ↔ x ∉ S_V := by
    intro x
    rw [hSW_eq_insert, Finset.mem_insert, Finset.mem_image]
    simp only [reduceCtorEq, Sum.inl.injEq, exists_eq_right, false_or]
  let toH : V → {z : V ⊕ Unit // z ≠ w m} := fun x ↦
    if hx : ∃ r, 1 ≤ r ∧ r < k ∧ q r = x then
      let r := Classical.choose hx
      let idx := if r < m then r else r + 1
      ⟨w idx, fun h ↦ by
        have hr1 := (Classical.choose_spec hx).1
        have hrk := (Classical.choose_spec hx).2.1
        dsimp only [idx] at h
        by_cases hrm : r < m
        · simp only [hrm, ↓reduceIte] at h
          have := hw_inj0 r m (by omega) hmk h; omega
        · simp only [hrm, ↓reduceIte] at h
          have := hw_inj0 (r + 1) m (by omega) hmk h; omega⟩
    else
      ⟨Sum.inl x, fun h ↦
        (hnot_SW_iff x).mpr (fun hx' ↦ by
          simp only [S_V, Finset.mem_image, Finset.mem_Ico] at hx'
          exact hx (by simpa [and_assoc] using hx')) (h ▸ hwm_mem_SW)⟩
  let ofH : {z : V ⊕ Unit // z ≠ w m} → V := fun z ↦
    if hz : ∃ i, 1 ≤ i ∧ i ≤ k ∧ w i = z.1 then
      let i := Classical.choose hz
      q (if i < m then i else i - 1)
    else
      match z with
      | ⟨Sum.inl x, _⟩ => x
      | ⟨Sum.inr (), _⟩ => by
        exfalso
        apply hz
        obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp (hSW_eq_insert ▸ Finset.mem_insert_self _ _)
        simp only [Finset.mem_Icc] at hi
        exact ⟨i, hi.1, hi.2, hwi⟩
  have htoH_int : ∀ r : ℕ, 1 ≤ r → r < k →
      (toH (q r)).1 = if r < m then w r else w (r + 1) := by
    intro r hr1 hrk
    have hx : ∃ s, 1 ≤ s ∧ s < k ∧ q s = q r := ⟨r, hr1, hrk, rfl⟩
    dsimp only [toH]
    rw [dite_eq_left hx]
    have hs := Classical.choose_spec hx
    have hsr : Classical.choose hx = r := hq_inj0 _ r hs.2.1 hrk hs.2.2
    simp only [hsr]
    split_ifs <;> rfl
  have hofH_int : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ hne : w i ≠ w m,
      ofH ⟨w i, hne⟩ = q (if i < m then i else i - 1) := by
    intro i hi1 hik hne
    have hz : ∃ j', 1 ≤ j' ∧ j' ≤ k ∧ w j' = w i := ⟨i, hi1, hik, rfl⟩
    dsimp only [ofH]
    rw [dite_eq_left hz]
    have hj' := Classical.choose_spec hz
    have hji : Classical.choose hz = i := hw_inj0 _ i hj'.2.1 hik hj'.2.2
    simp only [hji]
  let eqv : V ≃ {z : V ⊕ Unit // z ≠ w m} :=
    { toFun := toH
      invFun := ofH
      left_inv := fun x ↦ by
        by_cases hx : ∃ r, 1 ≤ r ∧ r < k ∧ q r = x
        · obtain ⟨r, hr1, hrk, rfl⟩ := hx
          by_cases hrm : r < m
          · have hne : w r ≠ w m := fun h ↦ by
              have := hw_inj0 r m (by omega) hmk h; omega
            have hsub : toH (q r) = ⟨w r, hne⟩ := by
              apply Subtype.ext; rw [htoH_int r hr1 hrk, ite_eq_left hrm]
            rw [hsub, hofH_int r hr1 (by omega) hne, ite_eq_left hrm]
          · have hne : w (r + 1) ≠ w m := fun h ↦ by
              have := hw_inj0 (r + 1) m (by omega) hmk h; omega
            have hsub : toH (q r) = ⟨w (r + 1), hne⟩ := by
              apply Subtype.ext; rw [htoH_int r hr1 hrk, ite_eq_right hrm]
            rw [hsub, hofH_int (r + 1) (by omega) (by omega) hne,
              ite_eq_right (show ¬ (r + 1 < m) by omega), Nat.add_sub_cancel]
        · have hnot_w : ¬ ∃ i, 1 ≤ i ∧ i ≤ k ∧ w i = Sum.inl x := by
            rintro ⟨i, hi1, hik, hwi⟩
            have hmem : Sum.inl x ∈ S_W :=
              Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hik⟩, hwi⟩
            have hmemV : x ∈ S_V := by
              by_contra hnotV; exact (hnot_SW_iff x).mpr hnotV hmem
            simp only [S_V, Finset.mem_image, Finset.mem_Ico] at hmemV
            exact hx (by simpa [and_assoc] using hmemV)
          dsimp only [toH, ofH]
          rw [dite_eq_right hx, dite_eq_right hnot_w]
      right_inv := by
        rintro ⟨z, hne⟩
        by_cases hz : ∃ i, 1 ≤ i ∧ i ≤ k ∧ w i = z
        · obtain ⟨i, hi1, hik, rfl⟩ := hz
          have him : i ≠ m := fun h ↦ hne (congrArg w h)
          rw [hofH_int i hi1 hik hne]
          apply Subtype.ext
          by_cases hlt : i < m
          · simp only [hlt, ↓reduceIte]
            rw [htoH_int i hi1 (by omega), ite_eq_left hlt]
          · simp only [hlt, ↓reduceIte]
            rw [htoH_int (i - 1) (by omega) (by omega),
              ite_eq_right (show ¬ (i - 1 < m) by omega), Nat.sub_add_cancel hi1]
        · dsimp only [ofH, toH]
          rw [dite_eq_right hz]
          rcases z with x | u_unit
          · have hnot_q : ¬ ∃ r, 1 ≤ r ∧ r < k ∧ q r = x := by
              rintro ⟨r, hr1, hrk, rfl⟩
              by_cases hrj : r ≤ j
              · have hwr : w r = Sum.inl (q r) := by rw [hw_def]; simp [hrj]
                exact hz ⟨r, hr1, by omega, hwr⟩
              · have hwr1 : w (r + 1) = Sum.inl (q r) := by
                  rw [hw_def]; dsimp only
                  rw [ite_eq_right (show ¬ (r + 1 ≤ j) by omega),
                    ite_eq_right (show r + 1 ≠ j + 1 by omega)]
                  simp
                exact hz ⟨r + 1, by omega, by omega, hwr1⟩
            apply Subtype.ext
            dsimp only
            rw [dite_eq_right hnot_q]
          · cases u_unit
            exfalso
            obtain ⟨i, hi, hwi⟩ :=
              Finset.mem_image.mp (hSW_eq_insert ▸ Finset.mem_insert_self _ _)
            simp only [Finset.mem_Icc] at hi
            exact hz ⟨i, hi.1, hi.2, hwi⟩ }
  have htoH_all : ∀ r : ℕ, r ≤ k →
      (toH (q r)).1 = if r < m then w r else w (r + 1) := by
    intro r hrk
    by_cases hr0 : r = 0
    · subst hr0
      have hx_not : ¬ ∃ s, 1 ≤ s ∧ s < k ∧ q s = q 0 := by
        rintro ⟨s, hs1, hsk, hsq⟩
        have := hq_inj0 s 0 hsk hk hsq; omega
      dsimp only [toH]
      rw [dite_eq_right hx_not, ite_eq_left (show 0 < m by omega), hw_first]
    · by_cases hr_eq_k : r = k
      · have hx_not : ¬ ∃ s, 1 ≤ s ∧ s < k ∧ q s = q r := by
          rintro ⟨s, hs1, hsk, hsq⟩
          exact hq_last s hs1 hsk (hr_eq_k ▸ hsq.symm)
        subst hr_eq_k
        dsimp only [toH]
        rw [dite_eq_right hx_not, ite_eq_right (show ¬ (r < m) by omega), hw_last_eq]
      · exact htoH_int r (by omega) (by omega)
  have hG_nbr_int : ∀ r : ℕ, 1 ≤ r → r < k →
      G.neighborFinset (q r) = {q (r - 1), q (r + 1)} := by
    intro r hr1 hrk
    have hsub : {q (r - 1), q (r + 1)} ⊆ G.neighborFinset (q r) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      · have h1 := hq_adj (r - 1) (by omega)
        rw [Nat.sub_add_cancel hr1] at h1; exact h1.symm
      · exact hq_adj r hrk
    have hne_pair : q (r - 1) ≠ q (r + 1) := by
      intro heq
      by_cases hr1k : r + 1 < k
      · have := hq_inj0 (r - 1) (r + 1) (by omega) hr1k heq; omega
      · have hkr1 : k = r + 1 := by omega
        rcases eq_or_ne r 1 with rfl | hr_ne1
        · subst hkr1; exact hnot_q0_q2 rfl heq.symm
        · exact hq_last (r - 1) (by omega) (by omega) (hkr1 ▸ heq.symm)
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [card_neighborFinset_eq_degree, hq_deg2 r hr1 hrk, Finset.card_pair hne_pair]
  have hmap : ∀ x y : V,
      (G'.Adj (eqv x).1 (eqv y).1 ∨
        ((eqv x).1 = w (m - 1) ∧ (eqv y).1 = w (m + 1)) ∨
        ((eqv x).1 = w (m + 1) ∧ (eqv y).1 = w (m - 1))) ↔ G.Adj x y := by
    intro x y
    by_cases hx : ∃ r, 1 ≤ r ∧ r < k ∧ q r = x
    · obtain ⟨r, hr1, hrk, rfl⟩ := hx
      have hG_iff : G.Adj (q r) y ↔ y = q (r - 1) ∨ y = q (r + 1) := by
        rw [← mem_neighborFinset, hG_nbr_int r hr1 hrk, Finset.mem_insert, Finset.mem_singleton]
      by_cases hrm : r < m
      · have heqx : (eqv (q r)).1 = w r := by
          change (toH (q r)).1 = w r; rw [htoH_int r hr1 hrk, ite_eq_left hrm]
        have hH_iff :
            (G'.Adj (eqv (q r)).1 (eqv y).1 ∨
              ((eqv (q r)).1 = w (m - 1) ∧ (eqv y).1 = w (m + 1)) ∨
              ((eqv (q r)).1 = w (m + 1) ∧ (eqv y).1 = w (m - 1))) ↔
            (eqv y).1 = w (r - 1) ∨ (eqv y).1 = (if r + 1 = m then w (m + 1) else w (r + 1)) := by
          rw [heqx]
          have hnot_mp1 : w r ≠ w (m + 1) := fun h ↦ by
            by_cases hm1k : m + 1 ≤ k
            · have := hw_inj0 r (m + 1) (by omega) hm1k h; omega
            · have hkm : k = m := by omega
              exact hw_last r hr1 (by omega) (hkm ▸ h.symm)
          rw [← mem_neighborFinset, hG'_nbr_int r hr1 (by omega),
            Finset.mem_insert, Finset.mem_singleton]
          by_cases hrm1 : r = m - 1
          · subst hrm1
            have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
            have hy_ne_wm : (eqv y).1 ≠ w m := (eqv y).2
            simp [hm_sub, hy_ne_wm, hnot_mp1]
          · have hne_mm1 : w r ≠ w (m - 1) := fun h ↦ by
              have := hw_inj0 r (m - 1) (by omega) (by omega) h; omega
            have hne_r1m : r + 1 ≠ m := by omega
            simp [hnot_mp1, hne_mm1, hne_r1m]
        rw [hG_iff, hH_iff]
        constructor
        · rintro (hy1 | hy2)
          · left; apply eqv.injective; apply Subtype.ext
            change (eqv y).1 = (toH (q (r - 1))).1
            rw [hy1, htoH_all (r - 1) (by omega), ite_eq_left (show r - 1 < m by omega)]
          · right; apply eqv.injective; apply Subtype.ext
            change (eqv y).1 = (toH (q (r + 1))).1
            rw [hy2, htoH_all (r + 1) (by omega)]
            by_cases hr1m : r + 1 = m
            · subst hr1m; simp
            · simp [hr1m, show r + 1 < m by omega]
        · rintro (rfl | rfl)
          · left; change (toH (q (r - 1))).1 = w (r - 1)
            rw [htoH_all (r - 1) (by omega), ite_eq_left (show r - 1 < m by omega)]
          · right; change (toH (q (r + 1))).1 = _
            rw [htoH_all (r + 1) (by omega)]
            by_cases hr1m : r + 1 = m
            · subst hr1m; simp
            · simp [hr1m, show r + 1 < m by omega]
      · have heqx : (eqv (q r)).1 = w (r + 1) := by
          change (toH (q r)).1 = w (r + 1); rw [htoH_int r hr1 hrk, ite_eq_right hrm]
        have hH_iff :
            (G'.Adj (eqv (q r)).1 (eqv y).1 ∨
              ((eqv (q r)).1 = w (m - 1) ∧ (eqv y).1 = w (m + 1)) ∨
              ((eqv (q r)).1 = w (m + 1) ∧ (eqv y).1 = w (m - 1))) ↔
            (eqv y).1 = (if r = m then w (m - 1) else w r) ∨ (eqv y).1 = w (r + 2) := by
          rw [heqx]
          have hnot_mm1 : w (r + 1) ≠ w (m - 1) := fun h ↦ by
            have := hw_inj0 (r + 1) (m - 1) (by omega) (by omega) h; omega
          rw [← mem_neighborFinset, hG'_nbr_int (r + 1) (by omega) (by omega),
            Finset.mem_insert, Finset.mem_singleton, Nat.add_sub_cancel, Nat.add_assoc]
          by_cases hrm_eq : r = m
          · subst hrm_eq
            have hy_ne_wm : (eqv y).1 ≠ w r := (eqv y).2
            simp [hnot_mm1, hy_ne_wm, or_comm]
          · have hne_mp1 : w (r + 1) ≠ w (m + 1) := fun h ↦ by
              by_cases hm1k : m + 1 ≤ k
              · have := hw_inj0 (r + 1) (m + 1) (by omega) hm1k h; omega
              · have hkm : k = m := by omega
                exact hw_last (r + 1) (by omega) (by omega) (hkm ▸ h.symm)
            simp [hnot_mm1, hne_mp1, hrm_eq]
        rw [hG_iff, hH_iff]
        constructor
        · rintro (hy1 | hy2)
          · left; apply eqv.injective; apply Subtype.ext
            change (eqv y).1 = (toH (q (r - 1))).1
            rw [hy1, htoH_all (r - 1) (by omega)]
            by_cases hrm_eq : r = m
            · subst hrm_eq
              rw [ite_eq_left rfl, ite_eq_left (show r - 1 < r by omega)]
            · rw [ite_eq_right hrm_eq, ite_eq_right (show ¬ (r - 1 < m) by omega),
                Nat.sub_add_cancel hr1]
          · right; apply eqv.injective; apply Subtype.ext
            change (eqv y).1 = (toH (q (r + 1))).1
            rw [hy2, htoH_all (r + 1) (by omega), ite_eq_right (show ¬ (r + 1 < m) by omega)]
        · rintro (rfl | rfl)
          · left; change (toH (q (r - 1))).1 = _
            rw [htoH_all (r - 1) (by omega)]
            by_cases hrm_eq : r = m
            · subst hrm_eq
              rw [ite_eq_left rfl, ite_eq_left (show r - 1 < r by omega)]
            · rw [ite_eq_right hrm_eq, ite_eq_right (show ¬ (r - 1 < m) by omega),
                Nat.sub_add_cancel hr1]
          · right; change (toH (q (r + 1))).1 = w (r + 2)
            rw [htoH_all (r + 1) (by omega), ite_eq_right (show ¬ (r + 1 < m) by omega)]
    · by_cases hy : ∃ r, 1 ≤ r ∧ r < k ∧ q r = y
      · -- Symmetry `G.Adj x y ↔ G.Adj y x` reduces to the first case!
        obtain ⟨r, hr1, hrk, rfl⟩ := hy
        have hG_iff : G.Adj x (q r) ↔ x = q (r - 1) ∨ x = q (r + 1) := by
          rw [adj_comm, ← mem_neighborFinset, hG_nbr_int r hr1 hrk,
            Finset.mem_insert, Finset.mem_singleton]
        by_cases hrm : r < m
        · have heqy : (eqv (q r)).1 = w r := by
            change (toH (q r)).1 = w r; rw [htoH_int r hr1 hrk, ite_eq_left hrm]
          have hH_iff :
              (G'.Adj (eqv x).1 (eqv (q r)).1 ∨
                ((eqv x).1 = w (m - 1) ∧ (eqv (q r)).1 = w (m + 1)) ∨
                ((eqv x).1 = w (m + 1) ∧ (eqv (q r)).1 = w (m - 1))) ↔
              (eqv x).1 = w (r - 1) ∨ (eqv x).1 = (if r + 1 = m then w (m + 1) else w (r + 1)) := by
            rw [adj_comm G', heqy]
            have hnot_mp1 : w r ≠ w (m + 1) := fun h ↦ by
              by_cases hm1k : m + 1 ≤ k
              · have := hw_inj0 r (m + 1) (by omega) hm1k h; omega
              · have hkm : k = m := by omega
                exact hw_last r hr1 (by omega) (hkm ▸ h.symm)
            rw [← mem_neighborFinset, hG'_nbr_int r hr1 (by omega),
              Finset.mem_insert, Finset.mem_singleton]
            by_cases hrm1 : r = m - 1
            · subst hrm1
              have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
              have hx_ne_wm : (eqv x).1 ≠ w m := (eqv x).2
              simp [hm_sub, hx_ne_wm, hnot_mp1]
            · have hne_mm1 : w r ≠ w (m - 1) := fun h ↦ by
                have := hw_inj0 r (m - 1) (by omega) (by omega) h; omega
              have hne_r1m : r + 1 ≠ m := by omega
              simp [hnot_mp1, hne_mm1, hne_r1m]
          rw [hG_iff, hH_iff]
          constructor
          · rintro (hx1 | hx2)
            · left; apply eqv.injective; apply Subtype.ext
              change (eqv x).1 = (toH (q (r - 1))).1
              rw [hx1, htoH_all (r - 1) (by omega), ite_eq_left (show r - 1 < m by omega)]
            · right; apply eqv.injective; apply Subtype.ext
              change (eqv x).1 = (toH (q (r + 1))).1
              rw [hx2, htoH_all (r + 1) (by omega)]
              by_cases hr1m : r + 1 = m
              · subst hr1m; simp
              · simp [hr1m, show r + 1 < m by omega]
          · rintro (rfl | rfl)
            · left; change (toH (q (r - 1))).1 = w (r - 1)
              rw [htoH_all (r - 1) (by omega), ite_eq_left (show r - 1 < m by omega)]
            · right; change (toH (q (r + 1))).1 = _
              rw [htoH_all (r + 1) (by omega)]
              by_cases hr1m : r + 1 = m
              · subst hr1m; simp
              · simp [hr1m, show r + 1 < m by omega]
        · have heqy : (eqv (q r)).1 = w (r + 1) := by
            change (toH (q r)).1 = w (r + 1); rw [htoH_int r hr1 hrk, ite_eq_right hrm]
          have hH_iff :
              (G'.Adj (eqv x).1 (eqv (q r)).1 ∨
                ((eqv x).1 = w (m - 1) ∧ (eqv (q r)).1 = w (m + 1)) ∨
                ((eqv x).1 = w (m + 1) ∧ (eqv (q r)).1 = w (m - 1))) ↔
              (eqv x).1 = (if r = m then w (m - 1) else w r) ∨ (eqv x).1 = w (r + 2) := by
            rw [adj_comm G', heqy]
            have hnot_mm1 : w (r + 1) ≠ w (m - 1) := fun h ↦ by
              have := hw_inj0 (r + 1) (m - 1) (by omega) (by omega) h; omega
            rw [← mem_neighborFinset, hG'_nbr_int (r + 1) (by omega) (by omega),
              Finset.mem_insert, Finset.mem_singleton, Nat.add_sub_cancel, Nat.add_assoc]
            by_cases hrm_eq : r = m
            · subst hrm_eq
              have hx_ne_wm : (eqv x).1 ≠ w r := (eqv x).2
              simp [hnot_mm1, hx_ne_wm, or_comm]
            · have hne_mp1 : w (r + 1) ≠ w (m + 1) := fun h ↦ by
                by_cases hm1k : m + 1 ≤ k
                · have := hw_inj0 (r + 1) (m + 1) (by omega) hm1k h; omega
                · have hkm : k = m := by omega
                  exact hw_last (r + 1) (by omega) (by omega) (hkm ▸ h.symm)
              simp [hnot_mm1, hne_mp1, hrm_eq]
          rw [hG_iff, hH_iff]
          constructor
          · rintro (hx1 | hx2)
            · left; apply eqv.injective; apply Subtype.ext
              change (eqv x).1 = (toH (q (r - 1))).1
              rw [hx1, htoH_all (r - 1) (by omega)]
              by_cases hrm_eq : r = m
              · subst hrm_eq
                rw [ite_eq_left rfl, ite_eq_left (show r - 1 < r by omega)]
              · rw [ite_eq_right hrm_eq, ite_eq_right (show ¬ (r - 1 < m) by omega),
                  Nat.sub_add_cancel hr1]
            · right; apply eqv.injective; apply Subtype.ext
              change (eqv x).1 = (toH (q (r + 1))).1
              rw [hx2, htoH_all (r + 1) (by omega), ite_eq_right (show ¬ (r + 1 < m) by omega)]
          · rintro (rfl | rfl)
            · left; change (toH (q (r - 1))).1 = _
              rw [htoH_all (r - 1) (by omega)]
              by_cases hrm_eq : r = m
              · subst hrm_eq
                rw [ite_eq_left rfl, ite_eq_left (show r - 1 < r by omega)]
              · rw [ite_eq_right hrm_eq, ite_eq_right (show ¬ (r - 1 < m) by omega),
                  Nat.sub_add_cancel hr1]
            · right; change (toH (q (r + 1))).1 = w (r + 2)
              rw [htoH_all (r + 1) (by omega), ite_eq_right (show ¬ (r + 1 < m) by omega)]
      · -- Neither `x` nor `y` is in `{q 1, ..., q (k - 1)}`: both map to `Sum.inl`.
        have heqx : (eqv x).1 = Sum.inl x := by
          change (toH x).1 = Sum.inl x; dsimp only [toH]; rw [dite_eq_right hx]
        have heqy : (eqv y).1 = Sum.inl y := by
          change (toH y).1 = Sum.inl y; dsimp only [toH]; rw [dite_eq_right hy]
        rw [heqx, heqy, hG'_eq, subdivideEdge_adj_inl_inl]
        constructor
        · rintro (⟨hxy, _⟩ | ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩)
          · exact hxy
          · by_cases hm1_eq : m = 1
            · subst hm1_eq
              rw [Nat.sub_self, hw_first] at hx_eq
              have hx0 : x = q 0 := Sum.inl.inj hx_eq
              by_cases hk1 : k = 1
              · subst hk1
                rw [hw_last_eq] at hy_eq
                have hy1 : y = q 1 := Sum.inl.inj hy_eq
                rw [hx0, hy1]
                exact hq_adj 0 zero_lt_one
              · rcases hw_mem 2 (by omega) (by omega) with h_inr | ⟨r, hr1, hrk, h_inl⟩
                · rw [h_inr] at hy_eq; cases hy_eq
                · rw [h_inl] at hy_eq
                  exact False.elim (hy ⟨r, hr1, hrk, (Sum.inl.inj hy_eq).symm⟩)
            · have hx_mem : Sum.inl x ∈ S_W := hx_eq ▸ Finset.mem_image.mpr
                ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
              have hxV : x ∈ S_V := by
                by_contra hnotV; exact (hnot_SW_iff x).mpr hnotV hx_mem
              simp only [S_V, Finset.mem_image, Finset.mem_Ico] at hxV
              exact False.elim (hx (by simpa [and_assoc] using hxV))
          · by_cases hm1_eq : m = 1
            · subst hm1_eq
              rw [Nat.sub_self, hw_first] at hy_eq
              have hy0 : y = q 0 := Sum.inl.inj hy_eq
              by_cases hk1 : k = 1
              · subst hk1
                rw [hw_last_eq] at hx_eq
                have hx1 : x = q 1 := Sum.inl.inj hx_eq
                rw [hx1, hy0]
                exact (hq_adj 0 zero_lt_one).symm
              · rcases hw_mem 2 (by omega) (by omega) with h_inr | ⟨r, hr1, hrk, h_inl⟩
                · rw [h_inr] at hx_eq; cases hx_eq
                · rw [h_inl] at hx_eq
                  exact False.elim (hx ⟨r, hr1, hrk, (Sum.inl.inj hx_eq).symm⟩)
            · have hy_mem : Sum.inl y ∈ S_W := hy_eq ▸ Finset.mem_image.mpr
                ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
              have hyV : y ∈ S_V := by
                by_contra hnotV; exact (hnot_SW_iff y).mpr hnotV hy_mem
              simp only [S_V, Finset.mem_image, Finset.mem_Ico] at hyV
              exact False.elim (hy (by simpa [and_assoc] using hyV))
        · intro hxy
          by_cases hsym : s(x, y) = s(u, v)
          · rw [← hj_eq, Sym2.eq_iff] at hsym
            by_cases hk1 : k = 1
            · subst hk1
              have hj0 : j = 0 := by omega
              subst hj0
              have hm1_eq : m = 1 := by omega
              subst hm1_eq
              rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · right; left; exact ⟨hw_first.symm, hw_last_eq.symm⟩
              · right; right; exact ⟨hw_last_eq.symm, hw_first.symm⟩
            · rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · by_cases hj0 : j = 0
                · exact False.elim (hy ⟨1, by omega, by omega, by simp [hj0]⟩)
                · exact False.elim (hx ⟨j, by omega, hj_lt, rfl⟩)
              · by_cases hj0 : j = 0
                · exact False.elim (hx ⟨1, by omega, by omega, by simp [hj0]⟩)
                · exact False.elim (hy ⟨j, by omega, hj_lt, rfl⟩)
          · left; exact ⟨hxy, hsym⟩
  let H : SimpleGraph {x : V ⊕ Unit // x ≠ w m} := subdivideContractGraph G' w m hne_pair_m
  let iso : G ≃g H := { toEquiv := eqv, map_rel_iff' := fun {a b} ↦ hmap a b }
  exact iso

/-- Unified Hoffman–Smith subdivision helper along any `ℕ`-indexed chain `q : ℕ → V` (`k ≥ 1`,
covering both internal paths `q k ≠ q 0` and internal cycles `q k = q 0`). -/
private theorem adjSpectralRadius_subdivideEdge_lt_of_chain {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hρ2 : 2 < G.adjSpectralRadius)
    {k : ℕ} (hk : 1 ≤ k) (q : ℕ → V)
    (hq_inj0 : ∀ r s : ℕ, r < k → s < k → q r = q s → r = s)
    (hq_last : ∀ r : ℕ, 1 ≤ r → r < k → q k ≠ q r)
    (hnot_q0_q2 : k = 2 → q 2 ≠ q 0)
    (hend_deg : q k ≠ q 0 → 3 ≤ G.degree (q 0) ∧ 3 ≤ G.degree (q k))
    (hq_adj : ∀ r : ℕ, r < k → G.Adj (q r) (q (r + 1)))
    (hq_deg2 : ∀ r : ℕ, 1 ≤ r → r < k → G.degree (q r) = 2)
    {j : ℕ} (hj_lt : j < k) {u v : V}
    (hj_eq : s(q j, q (j + 1)) = s(u, v))
    {G' : SimpleGraph (V ⊕ Unit)} (hG'_eq : G' = G.subdivideEdge s(u, v))
    [DecidableRel G'.Adj] :
    G'.adjSpectralRadius < G.adjSpectralRadius := by
  classical
  have hadj : G.Adj u v := by
    have h1 := hq_adj j hj_lt
    rw [← SimpleGraph.mem_edgeSet, hj_eq, SimpleGraph.mem_edgeSet] at h1
    exact h1
  by_cases hρ'2 : 2 < G'.adjSpectralRadius
  · have hG' : G'.Connected := by
      refine Connected.mk fun x y ↦ ?_
      have hreach_inl : ∀ a b : V, G.Reachable a b → G'.Reachable (Sum.inl a) (Sum.inl b) := by
        rintro a b ⟨p⟩
        induction p with
        | nil => exact Reachable.refl _
        | @cons x₁ x₂ x₃ hadj₁₂ _ ih =>
          have hstep : G'.Reachable (Sum.inl x₁) (Sum.inl x₂) := by
            rw [hG'_eq]
            by_cases hsym : s(x₁, x₂) = s(u, v)
            · exact (Adj.reachable ((subdivideEdge_adj_inl_inr G s(u, v) x₁ ()).mpr
                (hsym ▸ Sym2.mem_mk_left x₁ x₂))).trans
                (Adj.reachable ((subdivideEdge_adj_inr_inl G s(u, v) () x₂).mpr
                  (hsym ▸ Sym2.mem_mk_right x₁ x₂)))
            · exact Adj.reachable ((subdivideEdge_adj_inl_inl G s(u, v) x₁ x₂).mpr
                ⟨hadj₁₂, hsym⟩)
          exact hstep.trans ih
      have hx : G'.Reachable (Sum.inl u) x := by
        rcases x with z | u_unit
        · exact hreach_inl u z (hG u z)
        · cases u_unit
          rw [hG'_eq]
          exact Adj.reachable ((subdivideEdge_adj_inl_inr G s(u, v) u ()).mpr
            (Sym2.mem_mk_left u v))
      have hy : G'.Reachable (Sum.inl u) y := by
        rcases y with z | u_unit
        · exact hreach_inl u z (hG u z)
        · cases u_unit
          rw [hG'_eq]
          exact Adj.reachable ((subdivideEdge_adj_inl_inr G s(u, v) u ()).mpr
            (Sym2.mem_mk_left u v))
      exact hx.symm.trans hy
    let w : ℕ → V ⊕ Unit := fun i ↦
      if i ≤ j then Sum.inl (q i)
      else if i = j + 1 then Sum.inr ()
      else Sum.inl (q (i - 1))
    have hw_inj0 : ∀ i₁ i₂ : ℕ, i₁ ≤ k → i₂ ≤ k → w i₁ = w i₂ → i₁ = i₂ := by
      intro i₁ i₂ hi₁ hi₂ heq
      dsimp only [w] at heq
      split_ifs at heq <;> try cases heq
      · exact hq_inj0 i₁ i₂ (by omega) (by omega) (Sum.inl.inj heq)
      · have := hq_inj0 i₁ (i₂ - 1) (by omega) (by omega) (Sum.inl.inj heq); omega
      · omega
      · have := hq_inj0 (i₁ - 1) i₂ (by omega) (by omega) (Sum.inl.inj heq); omega
      · have := hq_inj0 (i₁ - 1) (i₂ - 1) (by omega) (by omega) (Sum.inl.inj heq); omega
    have hw_last : ∀ i : ℕ, 1 ≤ i → i ≤ k → w (k + 1) ≠ w i := by
      intro i hi1 hik heq
      have h1 : ¬ (k + 1 ≤ j) := by omega
      have h2 : k + 1 ≠ j + 1 := by omega
      dsimp only [w] at heq
      simp only [h1, ↓reduceIte, h2, Nat.add_sub_cancel] at heq
      split_ifs at heq <;> try cases heq
      · exact hq_last i (by omega) (by omega) (Sum.inl.inj heq)
      · exact hq_last (i - 1) (by omega) (by omega) (Sum.inl.inj heq)
    have hw_adj : ∀ i : ℕ, i < k + 1 → G'.Adj (w i) (w (i + 1)) := by
      intro i hik
      rw [hG'_eq]
      dsimp only [w]
      by_cases hij : i < j
      · have h1 : i ≤ j := by omega
        have h2 : i + 1 ≤ j := by omega
        simp only [h1, ↓reduceIte, h2]
        refine (subdivideEdge_adj_inl_inl G s(u, v) _ _).mpr ⟨hq_adj i (by omega), ?_⟩
        intro hsym; rw [← hj_eq] at hsym
        rcases Sym2.eq_iff.mp hsym with ⟨hA, _⟩ | ⟨hA, hB⟩
        · have := hq_inj0 i j (by omega) hj_lt hA; omega
        · by_cases hj1k : j + 1 < k
          · have := hq_inj0 i (j + 1) (by omega) hj1k hA; omega
          · have hk_eq : k = j + 1 := by omega
            rcases eq_or_ne i 0 with rfl | hi0
            · rcases eq_or_ne j 1 with rfl | hj1
              · subst hk_eq; exact hnot_q0_q2 rfl hA.symm
              · have := hq_inj0 1 j (by omega) hj_lt hB; omega
            · exact hq_last i (by omega) (by omega) (hk_eq ▸ hA.symm)
      · by_cases hij_eq : i = j
        · simp only [hij_eq, le_rfl, ↓reduceIte, add_le_iff_nonpos_right, nonpos_iff_eq_zero,
            one_ne_zero]
          refine (subdivideEdge_adj_inl_inr G s(u, v) _ ()).mpr ?_
          rw [← hj_eq]; exact Sym2.mem_mk_left _ _
        · by_cases hij1 : i = j + 1
          · have h1 : ¬ (j + 1 ≤ j) := by omega
            have h2 : ¬ (j + 2 ≤ j) := by omega
            have h3 : j + 2 ≠ j + 1 := by omega
            simp only [hij1, h1, ↓reduceIte, h2, h3, Nat.add_sub_cancel]
            refine (subdivideEdge_adj_inr_inl G s(u, v) () _).mpr ?_
            rw [← hj_eq]; exact Sym2.mem_mk_right _ _
          · have h1 : ¬ (i ≤ j) := by omega
            have h2 : i ≠ j + 1 := by omega
            have h3 : ¬ (i + 1 ≤ j) := by omega
            have h4 : i + 1 ≠ j + 1 := by omega
            have hsub_eq : i + 1 - 1 = i - 1 + 1 := by omega
            simp only [h1, h2, ↓reduceIte, h3, h4, hsub_eq]
            refine (subdivideEdge_adj_inl_inl G s(u, v) _ _).mpr ⟨hq_adj (i - 1) (by omega), ?_⟩
            intro hsym; rw [← hj_eq] at hsym
            rcases Sym2.eq_iff.mp hsym with ⟨hA, _⟩ | ⟨hA, hB⟩
            · have := hq_inj0 (i - 1) j (by omega) hj_lt hA; omega
            · by_cases hj2k : j + 2 < k
              · have := hq_inj0 (i - 1) (j + 1) (by omega) (by omega) hA
                have hi_eq : i = j + 2 := by omega
                have hB' : q (j + 2) = q j := by
                  have hidx : i - 1 + 1 = j + 2 := by omega
                  rwa [hidx] at hB
                have := hq_inj0 (j + 2) j hj2k hj_lt hB'; omega
              · have hk_eq : k = j + 2 := by omega
                have := hq_inj0 (i - 1) (j + 1) (by omega) (by omega) hA
                have hB' : q k = q j := by
                  have hidx : i - 1 + 1 = k := by omega
                  rwa [hidx] at hB
                rcases eq_or_ne j 0 with rfl | hj0
                · subst hk_eq; exact hnot_q0_q2 rfl hB'
                · exact hq_last j (by omega) hj_lt hB'
    have hdeg_inl : ∀ x : V, G'.degree (Sum.inl x) = G.degree x := by
      intro x
      rcases eq_or_ne x u with rfl | hxu
      · have hnbr : G'.neighborFinset (Sum.inl x) =
            insert (Sum.inr ()) ((G.neighborFinset x |>.erase v).image Sum.inl) := by
          ext z; rw [mem_neighborFinset, hG'_eq]; rcases z with y | u_unit
          · simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_image,
              Finset.mem_erase, mem_neighborFinset, Sum.inl.injEq, false_or, exists_eq_right,
              subdivideEdge_adj_inl_inl]
            refine ⟨fun ⟨hxy, hne⟩ ↦ ⟨fun hy ↦ hne (hy ▸ rfl), hxy⟩, fun ⟨hy, hxy⟩ ↦ ⟨hxy, ?_⟩⟩
            intro hsym; rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hy rfl
            · exact hadj.ne rfl
          · cases u_unit; simp
        have hnot_mem : (Sum.inr () : V ⊕ Unit) ∉
            (G.neighborFinset x |>.erase v).image Sum.inl := by simp
        rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnot_mem,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_erase_of_mem ((mem_neighborFinset G x v).mpr hadj)]
        have hpos : 1 ≤ G.degree x := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G x v).mpr hadj⟩
        rw [card_neighborFinset_eq_degree]; omega
      · rcases eq_or_ne x v with rfl | hxv
        · have hnbr : G'.neighborFinset (Sum.inl x) =
              insert (Sum.inr ()) ((G.neighborFinset x |>.erase u).image Sum.inl) := by
            ext z; rw [mem_neighborFinset, hG'_eq]; rcases z with y | u_unit
            · simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_image,
                Finset.mem_erase, mem_neighborFinset, Sum.inl.injEq, false_or, exists_eq_right,
                subdivideEdge_adj_inl_inl]
              refine ⟨fun ⟨hxy, hne⟩ ↦ ⟨fun hy ↦ hne (hy ▸ Sym2.eq_swap), hxy⟩,
                fun ⟨hy, hxy⟩ ↦ ⟨hxy, ?_⟩⟩
              intro hsym; rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact hadj.ne rfl
              · exact hy rfl
            · cases u_unit; simp
          have hnot_mem : (Sum.inr () : V ⊕ Unit) ∉
              (G.neighborFinset x |>.erase u).image Sum.inl := by simp
          rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnot_mem,
            Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_erase_of_mem ((mem_neighborFinset G x u).mpr hadj.symm)]
          have hpos : 1 ≤ G.degree x := by
            rw [← card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G x u).mpr hadj.symm⟩
          rw [card_neighborFinset_eq_degree]; omega
        · have hx_not : x ∉ s(u, v) := by
            simp only [Sym2.mem_iff, not_or]; exact ⟨hxu, hxv⟩
          have hnbr : G'.neighborFinset (Sum.inl x) = (G.neighborFinset x).image Sum.inl := by
            ext z; rw [mem_neighborFinset, hG'_eq]; rcases z with y | u_unit
            · simp only [Finset.mem_image, mem_neighborFinset, Sum.inl.injEq, exists_eq_right,
                subdivideEdge_adj_inl_inl]
              refine ⟨And.left, fun hxy ↦ ⟨hxy, fun hsym ↦ hx_not (hsym ▸ Sym2.mem_mk_left x y)⟩⟩
            · cases u_unit; simp [hx_not]
          rw [← card_neighborFinset_eq_degree, hnbr,
            Finset.card_image_of_injective _ Sum.inl_injective, card_neighborFinset_eq_degree]
    have hdeg_inr : G'.degree (Sum.inr ()) = 2 := by
      have hnbr : G'.neighborFinset (Sum.inr ()) = {Sum.inl u, Sum.inl v} := by
        ext z; rw [mem_neighborFinset, hG'_eq]; rcases z with y | u_unit
        · simp
        · cases u_unit; simp
      rw [← card_neighborFinset_eq_degree, hnbr,
        Finset.card_pair (Sum.inl_injective.ne hadj.ne)]
    have hw_deg2 : ∀ i : ℕ, 1 ≤ i → i ≤ k → G'.degree (w i) = 2 := by
      intro i hi1 hik
      by_cases h1 : i ≤ j
      · have hwi : w i = Sum.inl (q i) := by dsimp only [w]; rw [ite_eq_left h1]
        rw [congrArg (fun x ↦ G'.degree x) hwi, hdeg_inl]; exact hq_deg2 i hi1 (by omega)
      · by_cases h2 : i = j + 1
        · have hwi : w i = Sum.inr () := by
            dsimp only [w]; rw [ite_eq_right h1, ite_eq_left h2]
          rw [congrArg (fun x ↦ G'.degree x) hwi, hdeg_inr]
        · have hwi : w i = Sum.inl (q (i - 1)) := by
            dsimp only [w]; rw [ite_eq_right h1, ite_eq_right h2]
          rw [congrArg (fun x ↦ G'.degree x) hwi, hdeg_inl]
          exact hq_deg2 (i - 1) (by omega) (by omega)
    have hw_first : w 0 = Sum.inl (q 0) := by
      dsimp only [w]; simp
    have hw_last_eq : w (k + 1) = Sum.inl (q k) := by
      dsimp only [w]
      split_ifs with h1 h2
      · omega
      · omega
      · simp
    have hw_mem : ∀ i : ℕ, 1 ≤ i → i ≤ k →
        w i = Sum.inr () ∨ ∃ r : ℕ, 1 ≤ r ∧ r < k ∧ w i = Sum.inl (q r) := by
      intro i hi1 hik
      dsimp only [w]
      split_ifs with h1 h2
      · exact Or.inr ⟨i, hi1, by omega, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i - 1, by omega, by omega, rfl⟩
    have hG'_nbr_int : ∀ i : ℕ, 1 ≤ i → i ≤ k →
        G'.neighborFinset (w i) = {w (i - 1), w (i + 1)} := by
      intro i hi1 hik
      have hsub : {w (i - 1), w (i + 1)} ⊆ G'.neighborFinset (w i) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | rfl
        · have h1 := hw_adj (i - 1) (by omega)
          rw [Nat.sub_add_cancel hi1] at h1; exact h1.symm
        · exact hw_adj i (by omega)
      have hne_pair : w (i - 1) ≠ w (i + 1) := by
        intro heq
        by_cases hik1 : i + 1 ≤ k
        · have := hw_inj0 (i - 1) (i + 1) (by omega) hik1 heq; omega
        · have hki_eq : k = i := by omega
          rcases eq_or_ne i 1 with rfl | hi_ne1
          · have hk1 : k = 1 := by omega
            subst hk1
            rw [Nat.sub_self, hw_first, hw_last_eq] at heq
            exact G.loopless.irrefl _ ((Sum.inl.inj heq) ▸ hq_adj 0 zero_lt_one)
          · exact hw_last (i - 1) (by omega) (by omega) (hki_eq ▸ heq.symm)
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [card_neighborFinset_eq_degree, hw_deg2 i hi1 hik, Finset.card_pair hne_pair]
    -- Choose `m ∈ {1, ..., k}` minimizing the Perron eigenvector `z (w i)` of `G'`.
    let ρ' := G'.adjSpectralRadius
    let z := perronVec hG'
    have hz_pos : ∀ x : V ⊕ Unit, 0 < z x := perronVec_pos hG'
    have hmid_convex : ∀ i : ℕ, 1 ≤ i → i ≤ k →
        2 * z (w i) < z (w (i - 1)) + z (w (i + 1)) := by
      intro i hi1 hik
      have heig := adjMatrix_mulVec_perronVec_apply hG' (w i)
      have hne_pair : w (i - 1) ≠ w (i + 1) := by
        intro heq
        by_cases hik1 : i + 1 ≤ k
        · have := hw_inj0 (i - 1) (i + 1) (by omega) hik1 heq; omega
        · have hki_eq : k = i := by omega
          rcases eq_or_ne i 1 with rfl | hi_ne1
          · have hk1 : k = 1 := by omega
            subst hk1
            rw [Nat.sub_self, hw_first, hw_last_eq] at heq
            exact G.loopless.irrefl _ ((Sum.inl.inj heq) ▸ hq_adj 0 zero_lt_one)
          · exact hw_last (i - 1) (by omega) (by omega) (hki_eq ▸ heq.symm)
      rw [hG'_nbr_int i hi1 hik, Finset.sum_pair hne_pair] at heig
      have hpos_i : 0 < z (w i) := hz_pos (w i)
      have h2lt : 2 * z (w i) < ρ' * z (w i) := by nlinarith
      linarith
    have hIcc_ne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
    obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (Finset.Icc 1 k) (fun i ↦ z (w i)) hIcc_ne
    simp only [Finset.mem_Icc] at hm_mem
    rcases hm_mem with ⟨hm1, hmk⟩
    by_cases hlocal_min : z (w m) ≤ z (w (m - 1)) ∧ z (w m) ≤ z (w (m + 1))
    · have hne01 : w (m - 1) ≠ w m := fun h ↦ by
        have := hw_inj0 (m - 1) m (by omega) hmk h; omega
      have hne12 : w m ≠ w (m + 1) := by
        by_cases hm1k : m + 1 ≤ k
        · intro h; have := hw_inj0 m (m + 1) hmk hm1k h; omega
        · have hkm : k = m := by omega
          intro h; exact hw_last m hm1 hmk (hkm ▸ h.symm)
      have hne02 : w (m - 1) ≠ w (m + 1) := by
        by_cases hm1k : m + 1 ≤ k
        · intro h; have := hw_inj0 (m - 1) (m + 1) (by omega) hm1k h; omega
        · have hkm : k = m := by omega
          rcases eq_or_ne m 1 with rfl | hm_ne1
          · have hk1 : k = 1 := by omega
            subst hk1
            intro h; rw [Nat.sub_self, hw_first, hw_last_eq] at h
            exact G.loopless.irrefl _ ((Sum.inl.inj h) ▸ hq_adj 0 zero_lt_one)
          · intro h; exact hw_last (m - 1) (by omega) (by omega) (hkm ▸ h.symm)
      obtain ⟨hnot_adj_m, ⟨iso, _⟩⟩ := subdivideChain_contract_iso hk q hq_inj0 hq_last
        hnot_q0_q2 hq_adj hq_deg2 hj_lt hj_eq hG'_eq w rfl hw_inj0 hw_last hw_first
        hw_last_eq hw_mem hG'_nbr_int m hm1 hmk hne02
      have hadj01 : G'.Adj (w (m - 1)) (w m) := by
        have hstep := hw_adj (m - 1) (by omega)
        rwa [Nat.sub_add_cancel hm1] at hstep
      have hadj12 : G'.Adj (w m) (w (m + 1)) := hw_adj m (by omega)
      have hlt := adjSpectralRadius_lt_of_min_contracted_step
        (G := subdivideContractGraph G' w m hne02) hG' hρ'2
        hne01 hne12 hne02 hadj01 hadj12 hnot_adj_m (hw_deg2 m hm1 hmk)
        hlocal_min.1 hlocal_min.2 (fun _ _ ↦ Iff.rfl)
      rwa [← iso.adjSpectralRadius_eq] at hlt
    · -- Not an interior minimum: `z` is strictly monotone along `w 0, ..., w (k + 1)`, so
      -- `w 0 ≠ w (k + 1)` (`q k ≠ q 0`) and one endpoint (`w 0` or `w (k + 1)`) has degree `≥ 3`.
      have hmin_ge_prev : 2 ≤ m → z (w m) ≤ z (w (m - 1)) := fun hm2 ↦
        hm_min (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hmin_ge_next : m + 1 ≤ k → z (w m) ≤ z (w (m + 1)) := fun hm1k ↦
        hm_min (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm1k⟩)
      by_cases h01_lt : z (w 0) < z (w 1)
      · -- Strictly increasing `z (w 0) < z (w 1) < ... < z (w (k + 1))`.
        have hinc : ∀ i : ℕ, i ≤ k → z (w i) < z (w (i + 1)) := by
          intro i
          induction i with
          | zero => intro _; exact h01_lt
          | succ i ih =>
            intro hi1k
            have hprev := ih (by omega)
            have hconv := hmid_convex (i + 1) (by omega) hi1k
            rw [Nat.add_sub_cancel] at hconv
            linarith
        have h12_lt : z (w 1) < z (w 2) := hinc 1 hk
        have h0_lt_end : z (w 0) < z (w (k + 1)) := by
          have hle_k : z (w 1) ≤ z (w k) := by
            have hmono : ∀ d : ℕ, 1 + d ≤ k → z (w 1) ≤ z (w (1 + d)) := by
              intro d
              induction d with
              | zero => intro _; exact le_rfl
              | succ d ihd =>
                intro hd
                exact (ihd (by omega)).trans (hinc (1 + d) (by omega)).le
            have hsub_eq : 1 + (k - 1) = k := Nat.add_sub_cancel' hk
            rw [← hsub_eq]
            exact hmono (k - 1) (by omega)
          linarith [h01_lt, hle_k, hinc k le_rfl]
        have hqk_ne_q0 : q k ≠ q 0 := by
          intro hqeq
          have hw_eq : w (k + 1) = w 0 := by rw [hw_last_eq, hw_first, hqeq]
          linarith [congrArg z hw_eq]
        have hdeg_w0 : 3 ≤ G'.degree (w 0) := by
          rw [hw_first, hdeg_inl]
          exact (hend_deg hqk_ne_q0).1
        have hne21 : w 2 ≠ w 1 := fun h ↦ by linarith [congrArg z h]
        have hne10 : w 1 ≠ w 0 := fun h ↦ by linarith [congrArg z h]
        have hne20 : w 2 ≠ w 0 := fun h ↦ by linarith [congrArg z h]
        have hne02 : w (1 - 1) ≠ w (1 + 1) := by simpa using hne20.symm
        obtain ⟨hnot_adj_1, ⟨iso, _⟩⟩ := subdivideChain_contract_iso hk q hq_inj0 hq_last
          hnot_q0_q2 hq_adj hq_deg2 hj_lt hj_eq hG'_eq w rfl hw_inj0 hw_last hw_first
          hw_last_eq hw_mem hG'_nbr_int 1 le_rfl hk hne02
        rw [Nat.sub_self] at hnot_adj_1
        have hadj21 : G'.Adj (w 2) (w 1) := (hw_adj 1 (by omega)).symm
        have hadj10 : G'.Adj (w 1) (w 0) := (hw_adj 0 (by omega)).symm
        have hnot20 : ¬ G'.Adj (w 2) (w 0) := fun h ↦ hnot_adj_1 h.symm
        have hlt := adjSpectralRadius_lt_of_monotone_end_contracted_step
          (G := subdivideContractGraph G' w 1 hne02) hG' hρ'2
          hne21 hne10 hne20 hadj21 hadj10 hnot20 (hw_deg2 1 le_rfl hk) hdeg_w0
          h12_lt h01_lt (fun a b ↦ by
            simp only [subdivideContractGraph, Nat.sub_self, Nat.reduceAdd,
              or_comm (a := a.1 = w 0 ∧ b.1 = w 2)])
        rwa [← iso.adjSpectralRadius_eq] at hlt
      · -- Since `¬ (z (w 0) < z (w 1))` and `¬ hlocal_min`, we must have `m = k` and
        -- `z (w (k + 1)) < z (w k)`.
        have h10_le : z (w 1) ≤ z (w 0) := not_lt.mp h01_lt
        have hm_eq_k : m = k := by
          by_contra hm_ne_k
          apply hlocal_min
          refine ⟨?_, hmin_ge_next (by omega)⟩
          rcases eq_or_lt_of_le hm1 with rfl | hm2
          · rw [Nat.sub_self]; exact h10_le
          · exact hmin_ge_prev hm2
        subst hm_eq_k
        have h_end_lt_k : z (w (m + 1)) < z (w m) := by
          by_contra h_le
          apply hlocal_min
          refine ⟨?_, not_lt.mp h_le⟩
          rcases eq_or_lt_of_le hm1 with rfl | hm2
          · rw [Nat.sub_self]; exact h10_le
          · exact hmin_ge_prev hm2
        -- Strictly decreasing `z (w (m + 1)) < z (w m) < ... < z (w 0)`.
        have hdec : ∀ d : ℕ, d ≤ m → z (w (m + 1 - d)) < z (w (m - d)) := by
          intro d
          induction d with
          | zero => intro _; simpa using h_end_lt_k
          | succ d ihd =>
            intro hdm
            have hprev := ihd (by omega)
            have hconv := hmid_convex (m - d) (by omega) (by omega)
            have hidx1 : m - d - 1 = m - (d + 1) := by omega
            have hidx2 : m - d + 1 = m + 1 - d := by omega
            have hidx3 : m + 1 - (d + 1) = m - d := by omega
            rw [hidx1, hidx2] at hconv
            rw [hidx3]
            linarith
        have h_k_lt_prev : z (w m) < z (w (m - 1)) := by
          have h := hdec 1 hm1
          simpa using h
        have h_end_lt_0 : z (w (m + 1)) < z (w 0) := by
          have hle_0 : z (w m) ≤ z (w 0) := by
            have hmono : ∀ d : ℕ, d ≤ m → z (w m) ≤ z (w (m - d)) := by
              intro d
              induction d with
              | zero => intro _; exact le_rfl
              | succ d ihd =>
                intro hdm
                have hstep := hdec (d + 1) hdm
                have hidx : m + 1 - (d + 1) = m - d := by omega
                rw [hidx] at hstep
                exact (ihd (by omega)).trans hstep.le
            simpa using hmono m le_rfl
          linarith [h_end_lt_k, hle_0]
        have hqk_ne_q0 : q m ≠ q 0 := by
          intro hqeq
          have hw_eq : w (m + 1) = w 0 := by rw [hw_last_eq, hw_first, hqeq]
          linarith [congrArg z hw_eq]
        have hdeg_wend : 3 ≤ G'.degree (w (m + 1)) := by
          rw [hw_last_eq, hdeg_inl]
          exact (hend_deg hqk_ne_q0).2
        have hne_prev_m : w (m - 1) ≠ w m := fun h ↦ by linarith [congrArg z h]
        have hne_m_end : w m ≠ w (m + 1) := fun h ↦ by linarith [congrArg z h]
        have hne_prev_end : w (m - 1) ≠ w (m + 1) := fun h ↦ by linarith [congrArg z h]
        obtain ⟨hnot_adj_m, ⟨iso, _⟩⟩ := subdivideChain_contract_iso hm1 q hq_inj0 hq_last
          hnot_q0_q2 hq_adj hq_deg2 hj_lt hj_eq hG'_eq w rfl hw_inj0 hw_last hw_first
          hw_last_eq hw_mem hG'_nbr_int m hm1 le_rfl hne_prev_end
        have hadj_prev_m : G'.Adj (w (m - 1)) (w m) := by
          have hstep := hw_adj (m - 1) (by omega)
          rwa [Nat.sub_add_cancel hm1] at hstep
        have hadj_m_end : G'.Adj (w m) (w (m + 1)) := hw_adj m (by omega)
        have hlt := adjSpectralRadius_lt_of_monotone_end_contracted_step
          (G := subdivideContractGraph G' w m hne_prev_end) hG' hρ'2
          hne_prev_m hne_m_end hne_prev_end hadj_prev_m hadj_m_end hnot_adj_m
          (hw_deg2 m hm1 le_rfl) hdeg_wend h_k_lt_prev h_end_lt_k (fun _ _ ↦ Iff.rfl)
        rwa [← iso.adjSpectralRadius_eq] at hlt
  · exact lt_of_le_of_lt (not_lt.mp hρ'2) hρ2

/-- Subdividing any edge `e ∈ p.edges` of an internal path `p` in a connected finite simple graph
`G` with `2 < G.adjSpectralRadius` strictly decreases `G.adjSpectralRadius`. -/
theorem adjSpectralRadius_subdivideEdge_lt_of_isInternalPath {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hρ2 : 2 < G.adjSpectralRadius)
    {u₀ v₀ : V} {p : G.Walk u₀ v₀} (hp : p.IsInternalPath)
    {e : Sym2 V} (he : e ∈ p.edges)
    {G' : SimpleGraph (V ⊕ Unit)} (hG'_eq : G' = G.subdivideEdge e)
    [DecidableRel G'.Adj] :
    G'.adjSpectralRadius < G.adjSpectralRadius := by
  rw [Walk.isInternalPath_def] at hp
  rcases hp with ⟨hpath, hlen1, hdegu, hdegv, hdeg2⟩
  obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp he
  rw [Walk.length_edges] at hj_lt
  rw [Walk.getElem_edges] at hG'_eq
  exact adjSpectralRadius_subdivideEdge_lt_of_chain hG hρ2 hlen1 p.getVert
    (fun r s hr hs h ↦ hpath.getVert_injOn (by simp; omega) (by simp; omega) h)
    (fun r hr1 hrk h ↦ by
      have := hpath.getVert_injOn (by simp) (by simp; omega) h; omega)
    (fun hk2 h ↦ by
      have := hpath.getVert_injOn (by simp; omega) (by simp) h; omega)
    (fun _ ↦ by
      rw [Walk.getVert_zero, Walk.getVert_length]
      exact ⟨by omega, by omega⟩)
    (fun r hr ↦ p.adj_getVert_succ hr)
    hdeg2 hj_lt rfl hG'_eq

/-- Subdividing any edge `e ∈ p.edges` of an internal cycle `p` in a connected finite simple graph
`G` with `2 < G.adjSpectralRadius` strictly decreases `G.adjSpectralRadius`. -/
theorem adjSpectralRadius_subdivideEdge_lt_of_isInternalCycle {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hρ2 : 2 < G.adjSpectralRadius)
    {u₀ : V} {p : G.Walk u₀ u₀} (hp : p.IsInternalCycle)
    {e : Sym2 V} (he : e ∈ p.edges)
    {G' : SimpleGraph (V ⊕ Unit)} (hG'_eq : G' = G.subdivideEdge e)
    [DecidableRel G'.Adj] :
    G'.adjSpectralRadius < G.adjSpectralRadius := by
  rw [Walk.isInternalCycle_def] at hp
  rcases hp with ⟨hcyc, hdegu, hdeg2⟩
  have hlen3 : 3 ≤ p.length := hcyc.three_le_length
  obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp he
  rw [Walk.length_edges] at hj_lt
  rw [Walk.getElem_edges] at hG'_eq
  have hlast_eq_zero : p.getVert p.length = p.getVert 0 := by
    rw [Walk.getVert_length, Walk.getVert_zero]
  have hq_inj0 : ∀ r s : ℕ, r < p.length → s < p.length → p.getVert r = p.getVert s → r = s := by
    intro r s hr hs h
    let normIdx : ℕ → ℕ := fun t ↦ if t = 0 then p.length else t
    have hnorm_mem : ∀ t : ℕ, t < p.length → normIdx t ∈ {i | 1 ≤ i ∧ i ≤ p.length} := by
      intro t ht; dsimp only [normIdx]; split_ifs <;> simp <;> omega
    have hnorm_get : ∀ t : ℕ, p.getVert (normIdx t) = p.getVert t := by
      intro t; dsimp only [normIdx]; split_ifs with ht0
      · rw [ht0, hlast_eq_zero]
      · rfl
    have heq_norm : normIdx r = normIdx s :=
      hcyc.getVert_injOn (hnorm_mem r hr) (hnorm_mem s hs) (by rw [hnorm_get, hnorm_get, h])
    dsimp only [normIdx] at heq_norm
    split_ifs at heq_norm <;> omega
  exact adjSpectralRadius_subdivideEdge_lt_of_chain hG hρ2 (by omega) p.getVert
    hq_inj0
    (fun r hr1 hrk h ↦ by
      rw [hlast_eq_zero] at h
      have := hq_inj0 0 r (by omega) hrk h; omega)
    (fun hk2 ↦ by omega)
    (fun hne ↦ False.elim (hne hlast_eq_zero))
    (fun r hr ↦ p.adj_getVert_succ hr)
    hdeg2 hj_lt rfl hG'_eq

end HoffmanSmith

end Papers.arxiv_2304_06290
