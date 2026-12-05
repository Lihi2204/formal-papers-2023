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

public import Papers.arxiv_2304_06290.BicyclicCore

/-!
# Section 4 Structural Lemmas on Theta Supergraphs and Mutually Disjoint Cycles

This module establishes the two Section 4 structural theorems of Jinwon Choi and Jooyeon Park,
*The minimal spectral radius with given independence number* (`arXiv:2304.06290`), publicly
re-exporting `Papers.arxiv_2304_06290.BicyclicCore` (and transitively
`Papers.arxiv_2304_06290.BicyclicCycles`):

1. **Theta supergraph chord shortcutting**:
   `exists_smaller_thetaBicyclic_of_proper_supergraph`.
2. **Minimal-bridge induced dumbbell under mutually disjoint cycles**:
   `not_containsSubgraph_coalescedCycles_of_cyclesMutuallyDisjoint`,
   `not_containsSubgraph_thetaBicyclic_of_cyclesMutuallyDisjoint`, and
   `exists_induced_dumbbellBicyclic_of_cyclesMutuallyDisjoint`.

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`, Section 4 lines
535–572).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Chord Shortcutting on Proper Supergraphs of `thetaBicyclic` -/

section ThetaSupergraphChord

/-- Any proper supergraph `G` of `thetaBicyclic a b c` with `2 ≤ a, b, c` contains a theta
bicyclic subgraph `thetaBicyclic m' p' q'` of strictly smaller total parameter sum
`m' + p' + q' < a + b + c`. -/
theorem exists_smaller_thetaBicyclic_of_proper_supergraph {a b c : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    {G : SimpleGraph (Fin 2 ⊕ Σ e : Fin 3, Fin (![a, b, c] e - 1))}
    (hgt : thetaBicyclic a b c < G) :
    ∃ m' p' q', IsValidThetaParams m' p' q' ∧ m' + p' + q' < a + b + c ∧
      ContainsSubgraph G (thetaBicyclic m' p' q') := by
  have hL2 : ∀ e : Fin 3, 2 ≤ ![a, b, c] e := fun e ↦ by fin_cases e <;> simp [ha, hb, hc]
  have hVal : IsValidThetaParams a b c := by rw [isValidThetaParams_iff]; omega
  have hSub : IsSimpleSubdivision (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) ![a, b, c] :=
    isSimpleSubdivision_theta_iff.mpr hVal
  have hle : thetaBicyclic a b c ≤ G := le_of_lt hgt
  have hex_edge : ∃ x y, G.Adj x y ∧ ¬ (thetaBicyclic a b c).Adj x y := by
    by_contra hnot
    push Not at hnot
    exact (not_le_of_gt hgt) (fun _ _ hab ↦ hnot _ _ hab)
  obtain ⟨x, y, hGxy, hnTxy⟩ := hex_edge
  let cw (e : Fin 3) := chainWalk hSub e
  have hcw_len : ∀ e, (cw e).length = ![a, b, c] e := fun e ↦ chainWalk_length hSub e
  have hcw_0 : ∀ e, (cw e).getVert 0 = Sum.inl 0 := fun e ↦ Walk.getVert_zero (cw e)
  have hcw_end : ∀ e, (cw e).getVert (![a, b, c] e) = Sum.inl 1 := fun e ↦ by
    rw [← hcw_len e]; exact Walk.getVert_length (cw e)
  have hcw_int : ∀ (e : Fin 3) (t : ℕ) (ht0 : 0 < t) (htl : t < ![a, b, c] e),
      (cw e).getVert t = Sum.inr ⟨e, ⟨t - 1, by omega⟩⟩ := fun e t ht0 htl ↦
    chainWalk_getVert_of_pos_of_lt hSub e ht0 htl
  have hcw_adj : ∀ (e : Fin 3) (t : ℕ), t < ![a, b, c] e →
      G.Adj ((cw e).getVert t) ((cw e).getVert (t + 1)) := fun e t ht ↦
    hle ((cw e).adj_getVert_succ (by rw [hcw_len]; exact ht))
  have hcw_Tadj : ∀ (e : Fin 3) (t : ℕ), t < ![a, b, c] e →
      (thetaBicyclic a b c).Adj ((cw e).getVert t) ((cw e).getVert (t + 1)) := fun e t ht ↦
    (cw e).adj_getVert_succ (by rw [hcw_len]; exact ht)
  have hcw_inj : ∀ (e : Fin 3) (s t : ℕ), s ≤ ![a, b, c] e → t ≤ ![a, b, c] e →
      (cw e).getVert s = (cw e).getVert t → s = t := fun e s t hs ht h ↦
    (chainWalk_isPath hSub e (by decide)).getVert_injOn
      (by simp [chainWalk_length, hs]) (by simp [chainWalk_length, ht]) h
  have hsame : ∀ (e₀ : Fin 3) (s t : ℕ), s < t → t ≤ ![a, b, c] e₀ →
      G.Adj ((cw e₀).getVert s) ((cw e₀).getVert t) →
      ¬ (thetaBicyclic a b c).Adj ((cw e₀).getVert s) ((cw e₀).getVert t) →
      ∃ m' p' q', IsValidThetaParams m' p' q' ∧ m' + p' + q' < a + b + c ∧
        ContainsSubgraph G (thetaBicyclic m' p' q') := by
    intro e₀ s t hst htl hG_st hnT_st
    have hgap : s + 2 ≤ t := by
      by_contra hlt
      have hteq : t = s + 1 := by omega
      subst hteq
      exact hnT_st (hcw_Tadj e₀ s (by omega))
    let L' := s + 1 + (![a, b, c] e₀ - t)
    let seq : ℕ → Fin 2 ⊕ Σ e : Fin 3, Fin (![a, b, c] e - 1) :=
      fun r ↦ if r ≤ s then (cw e₀).getVert r else (cw e₀).getVert (t + (r - s - 1))
    have hseq_adj : ∀ r < L', G.Adj (seq r) (seq (r + 1)) := by
      intro r hr
      dsimp only [seq]
      split_ifs with h1 h2 h2
      · exact hcw_adj e₀ r (by omega)
      · obtain rfl : r = s := by omega
        simpa using hG_st
      · omega
      · have hstep := hcw_adj e₀ (t + (r - s - 1)) (by omega)
        rwa [show t + (r - s - 1) + 1 = t + (r + 1 - s - 1) by omega] at hstep
    have hseq_inj : ∀ r₁ r₂, r₁ ≤ L' → r₂ ≤ L' → seq r₁ = seq r₂ → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂ heq
      dsimp only [seq] at heq
      split_ifs at heq with h1 h2 h2
      · exact hcw_inj e₀ r₁ r₂ (by omega) (by omega) heq
      · have := hcw_inj e₀ r₁ (t + (r₂ - s - 1)) (by omega) (by omega) heq; omega
      · have := hcw_inj e₀ (t + (r₁ - s - 1)) r₂ (by omega) (by omega) heq; omega
      · have := hcw_inj e₀ (t + (r₁ - s - 1)) (t + (r₂ - s - 1)) (by omega) (by omega) heq; omega
    let wShort : G.Walk (Sum.inl 0) (Sum.inl 1) :=
      (walkOfSeq seq L' hseq_adj).copy (by simp [seq, hcw_0])
        (by
          dsimp only [seq]
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [show t + (L' - s - 1) = ![a, b, c] e₀ by omega, hcw_end])
    have hwShort_len : wShort.length = L' := by simp [wShort]
    have hwShort_path : wShort.IsPath :=
      walk_isPath_copy (walkOfSeq_isPath seq L' hseq_adj hseq_inj) _ _
    have hwShort_int : ∀ r, 0 < r → r < L' → ∃ i, wShort.getVert r = Sum.inr ⟨e₀, i⟩ := by
      intro r hr0 hrl
      simp only [wShort, Walk.getVert_copy, walkOfSeq_getVert seq L' hseq_adj (le_of_lt hrl), seq]
      split_ifs with hrs
      · exact ⟨⟨r - 1, by omega⟩, hcw_int e₀ r hr0 (by omega)⟩
      · exact ⟨⟨t + (r - s - 1) - 1, by omega⟩,
          hcw_int e₀ (t + (r - s - 1)) (by omega) (by omega)⟩
    let pair : Fin 3 × Fin 3 := if e₀ = 0 then (1, 2) else if e₀ = 1 then (0, 2) else (0, 1)
    have hpair_ne : e₀ ≠ pair.1 ∧ e₀ ≠ pair.2 ∧ pair.1 ≠ pair.2 := by
      fin_cases e₀ <;> simp [pair]
    have hsum_L : ![a, b, c] e₀ + ![a, b, c] pair.1 + ![a, b, c] pair.2 = a + b + c := by
      fin_cases e₀ <;> simp [pair] <;> omega
    have hle_chain : chainGraph (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) ![a, b, c] ≤ G := hle
    let w1 : G.Walk (Sum.inl 0) (Sum.inl 1) := (cw pair.1).map (Hom.ofLE hle_chain)
    let w2 : G.Walk (Sum.inl 0) (Sum.inl 1) := (cw pair.2).map (Hom.ofLE hle_chain)
    have hw1_len : w1.length = ![a, b, c] pair.1 := by simp [w1, hcw_len]
    have hw2_len : w2.length = ![a, b, c] pair.2 := by simp [w2, hcw_len]
    have hw1_path : w1.IsPath :=
      (chainWalk_isPath hSub pair.1 (by decide)).map Function.injective_id
    have hw2_path : w2.IsPath :=
      (chainWalk_isPath hSub pair.2 (by decide)).map Function.injective_id
    have hw1_get : ∀ r, 0 < r → r < ![a, b, c] pair.1 →
        ∃ i, w1.getVert r = Sum.inr ⟨pair.1, i⟩ := by
      intro r hr0 hrl
      simp only [w1, Walk.getVert_map]
      exact ⟨⟨r - 1, by omega⟩, hcw_int pair.1 r hr0 hrl⟩
    have hw2_get : ∀ r, 0 < r → r < ![a, b, c] pair.2 →
        ∃ i, w2.getVert r = Sum.inr ⟨pair.2, i⟩ := by
      intro r hr0 hrl
      simp only [w2, Walk.getVert_map]
      exact ⟨⟨r - 1, by omega⟩, hcw_int pair.2 r hr0 hrl⟩
    have hCont := containsSubgraph_thetaBicyclic_of_walks
      (fun h ↦ absurd (Sum.inl.inj h) (by decide))
      hwShort_path hw1_path hw2_path
      (fun i j hi0 hil hj0 hjl heq ↦ by
        rw [hwShort_len] at hil; rw [hw1_len] at hjl
        obtain ⟨_, h1⟩ := hwShort_int i hi0 hil; obtain ⟨_, h2⟩ := hw1_get j hj0 hjl
        rw [h1, h2] at heq
        exact hpair_ne.1 (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).1)
      (fun i j hi0 hil hj0 hjl heq ↦ by
        rw [hwShort_len] at hil; rw [hw2_len] at hjl
        obtain ⟨_, h1⟩ := hwShort_int i hi0 hil; obtain ⟨_, h2⟩ := hw2_get j hj0 hjl
        rw [h1, h2] at heq
        exact hpair_ne.2.1 (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).1)
      (fun i j hi0 hil hj0 hjl heq ↦ by
        rw [hw1_len] at hil; rw [hw2_len] at hjl
        obtain ⟨_, h1⟩ := hw1_get i hi0 hil; obtain ⟨_, h2⟩ := hw2_get j hj0 hjl
        rw [h1, h2] at heq
        exact hpair_ne.2.2 (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).1)
    rw [hwShort_len, hw1_len, hw2_len] at hCont
    have hL1 := hL2 pair.1
    have hL2' := hL2 pair.2
    refine ⟨L', ![a, b, c] pair.1, ![a, b, c] pair.2, ?_, by omega, hCont⟩
    rw [isValidThetaParams_iff]
    omega
  rcases x with bx | ⟨e₁, i⟩ <;> rcases y with by_ | ⟨e₂, j⟩
  · fin_cases bx <;> fin_cases by_
    · exact (G.loopless.irrefl _ hGxy).elim
    · exact hsame 0 0 (![a, b, c] 0) (by have := hL2 0; omega) le_rfl
        (by rw [hcw_0, hcw_end]; exact hGxy) (by rw [hcw_0, hcw_end]; exact hnTxy)
    · exact hsame 0 0 (![a, b, c] 0) (by have := hL2 0; omega) le_rfl
        (by rw [hcw_0, hcw_end]; exact hGxy.symm)
        (by rw [hcw_0, hcw_end]; exact fun h ↦ hnTxy h.symm)
    · exact (G.loopless.irrefl _ hGxy).elim
  · have hj := j.2
    have hjeq : (cw e₂).getVert (j.1 + 1) = Sum.inr ⟨e₂, j⟩ := by
      have h := hcw_int e₂ (j.1 + 1) (by omega) (by omega)
      simpa using h
    fin_cases bx
    · exact hsame e₂ 0 (j.1 + 1) (by omega) (by omega)
        (by rw [hcw_0, hjeq]; exact hGxy)
        (by rw [hcw_0, hjeq]; exact hnTxy)
    · exact hsame e₂ (j.1 + 1) (![a, b, c] e₂) (by omega) le_rfl
        (by rw [hcw_end, hjeq]; exact hGxy.symm)
        (by rw [hcw_end, hjeq]; exact fun h ↦ hnTxy h.symm)
  · have hi := i.2
    have hieq : (cw e₁).getVert (i.1 + 1) = Sum.inr ⟨e₁, i⟩ := by
      have h := hcw_int e₁ (i.1 + 1) (by omega) (by omega)
      simpa using h
    fin_cases by_
    · exact hsame e₁ 0 (i.1 + 1) (by omega) (by omega)
        (by rw [hcw_0, hieq]; exact hGxy.symm)
        (by rw [hcw_0, hieq]; exact fun h ↦ hnTxy h.symm)
    · exact hsame e₁ (i.1 + 1) (![a, b, c] e₁) (by omega) le_rfl
        (by rw [hcw_end, hieq]; exact hGxy)
        (by rw [hcw_end, hieq]; exact hnTxy)
  · by_cases heq : e₁ = e₂
    · subst heq
      have hi := i.2; have hj := j.2
      have hieq : (cw e₁).getVert (i.1 + 1) = Sum.inr ⟨e₁, i⟩ := by
        simpa using hcw_int e₁ (i.1 + 1) (by omega) (by omega)
      have hjeq : (cw e₁).getVert (j.1 + 1) = Sum.inr ⟨e₁, j⟩ := by
        simpa using hcw_int e₁ (j.1 + 1) (by omega) (by omega)
      rcases lt_trichotomy i.1 j.1 with hlt | he | hgt'
      · exact hsame e₁ (i.1 + 1) (j.1 + 1) (by omega) (by omega)
          (by rw [hieq, hjeq]; exact hGxy) (by rw [hieq, hjeq]; exact hnTxy)
      · exact (G.loopless.irrefl _ (by rw [Fin.ext he] at hGxy; exact hGxy)).elim
      · exact hsame e₁ (j.1 + 1) (i.1 + 1) (by omega) (by omega)
          (by rw [hieq, hjeq]; exact hGxy.symm)
          (by rw [hieq, hjeq]; exact fun h ↦ hnTxy h.symm)
    · -- Chord between interior vertices of distinct chains `e₁ ≠ e₂`.
      have hi := i.2; have hj := j.2
      let a₁ := i.1 + 1; let a₂ := ![a, b, c] e₁ - a₁
      let b₁ := j.1 + 1; let b₂ := ![a, b, c] e₂ - b₁
      have hx_eq : (cw e₁).getVert a₁ = Sum.inr ⟨e₁, i⟩ := by
        simpa [a₁] using hcw_int e₁ a₁ (by omega) (by omega)
      have hy_eq : (cw e₂).getVert b₁ = Sum.inr ⟨e₂, j⟩ := by
        simpa [b₁] using hcw_int e₂ b₁ (by omega) (by omega)
      let seq0 : ℕ → Fin 2 ⊕ Σ e : Fin 3, Fin (![a, b, c] e - 1) :=
        fun r ↦ if r ≤ a₁ then (cw e₁).getVert (a₁ - r) else (cw e₂).getVert (r - a₁)
      have hseq0_adj : ∀ r < a₁ + b₁, G.Adj (seq0 r) (seq0 (r + 1)) := by
        intro r hr
        dsimp only [seq0]
        split_ifs with h1 h2 h2
        · have hstep := hcw_adj e₁ (a₁ - (r + 1)) (by omega)
          rw [show a₁ - (r + 1) + 1 = a₁ - r by omega] at hstep
          exact hstep.symm
        · obtain rfl : r = a₁ := by omega
          simpa [Nat.sub_self, hcw_0] using hcw_adj e₂ 0 (by omega)
        · omega
        · have hstep := hcw_adj e₂ (r - a₁) (by omega)
          rwa [show r - a₁ + 1 = r + 1 - a₁ by omega] at hstep
      have hseq0_inj : ∀ r₁ r₂, r₁ ≤ a₁ + b₁ → r₂ ≤ a₁ + b₁ → seq0 r₁ = seq0 r₂ → r₁ = r₂ := by
        intro r₁ r₂ hr₁ hr₂ h
        dsimp only [seq0] at h
        split_ifs at h with h1 h2 h2
        · have := hcw_inj e₁ (a₁ - r₁) (a₁ - r₂) (by omega) (by omega) h; omega
        · have h2' : (cw e₂).getVert (r₂ - a₁) = Sum.inr ⟨e₂, ⟨r₂ - a₁ - 1, by omega⟩⟩ :=
            hcw_int e₂ (r₂ - a₁) (by omega) (by omega)
          rw [h2'] at h
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · rw [Nat.sub_self, hcw_0] at h; exact absurd h (by simp)
          · rw [hcw_int e₁ (a₁ - r₁) (by omega) (by omega)] at h
            exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1 heq
        · have h1' : (cw e₂).getVert (r₁ - a₁) = Sum.inr ⟨e₂, ⟨r₁ - a₁ - 1, by omega⟩⟩ :=
            hcw_int e₂ (r₁ - a₁) (by omega) (by omega)
          rw [h1'] at h
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · rw [Nat.sub_self, hcw_0] at h; exact absurd h (by simp)
          · rw [hcw_int e₁ (a₁ - r₂) (by omega) (by omega)] at h
            exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1.symm heq
        · have := hcw_inj e₂ (r₁ - a₁) (r₂ - a₁) (by omega) (by omega) h; omega
      let w0 : G.Walk (Sum.inr ⟨e₁, i⟩) (Sum.inr ⟨e₂, j⟩) :=
        (walkOfSeq seq0 (a₁ + b₁) hseq0_adj).copy (by simp [seq0, hx_eq])
          (by dsimp only [seq0]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]; simp [hy_eq])
      let w1 : G.Walk (Sum.inr ⟨e₁, i⟩) (Sum.inr ⟨e₂, j⟩) := Walk.cons hGxy .nil
      let seq2 : ℕ → Fin 2 ⊕ Σ e : Fin 3, Fin (![a, b, c] e - 1) :=
        fun r ↦ if r ≤ a₂ then (cw e₁).getVert (a₁ + r)
          else (cw e₂).getVert (![a, b, c] e₂ - (r - a₂))
      have hseq2_adj : ∀ r < a₂ + b₂, G.Adj (seq2 r) (seq2 (r + 1)) := by
        intro r hr
        dsimp only [seq2]
        split_ifs with h1 h2 h2
        · have hstep := hcw_adj e₁ (a₁ + r) (by omega)
          rwa [show a₁ + r + 1 = a₁ + (r + 1) by omega] at hstep
        · obtain rfl : r = a₂ := by omega
          have hstep := hcw_adj e₂ (![a, b, c] e₂ - 1) (by omega)
          rw [show ![a, b, c] e₂ - 1 + 1 = ![a, b, c] e₂ by omega, hcw_end] at hstep
          simpa [show a₁ + a₂ = ![a, b, c] e₁ by omega, hcw_end] using hstep.symm
        · omega
        · have hstep := hcw_adj e₂ (![a, b, c] e₂ - (r + 1 - a₂)) (by omega)
          rw [show ![a, b, c] e₂ - (r + 1 - a₂) + 1 = ![a, b, c] e₂ - (r - a₂) by omega] at hstep
          exact hstep.symm
      have hseq2_inj : ∀ r₁ r₂, r₁ ≤ a₂ + b₂ → r₂ ≤ a₂ + b₂ → seq2 r₁ = seq2 r₂ → r₁ = r₂ := by
        intro r₁ r₂ hr₁ hr₂ h
        dsimp only [seq2] at h
        split_ifs at h with h1 h2 h2
        · have := hcw_inj e₁ (a₁ + r₁) (a₁ + r₂) (by omega) (by omega) h; omega
        · have h2' : (cw e₂).getVert (![a, b, c] e₂ - (r₂ - a₂)) =
              Sum.inr ⟨e₂, ⟨![a, b, c] e₂ - (r₂ - a₂) - 1, by omega⟩⟩ :=
            hcw_int e₂ (![a, b, c] e₂ - (r₂ - a₂)) (by omega) (by omega)
          rw [h2'] at h
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · rw [show a₁ + a₂ = ![a, b, c] e₁ by omega, hcw_end] at h; exact absurd h (by simp)
          · rw [hcw_int e₁ (a₁ + r₁) (by omega) (by omega)] at h
            exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1 heq
        · have h1' : (cw e₂).getVert (![a, b, c] e₂ - (r₁ - a₂)) =
              Sum.inr ⟨e₂, ⟨![a, b, c] e₂ - (r₁ - a₂) - 1, by omega⟩⟩ :=
            hcw_int e₂ (![a, b, c] e₂ - (r₁ - a₂)) (by omega) (by omega)
          rw [h1'] at h
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · rw [show a₁ + a₂ = ![a, b, c] e₁ by omega, hcw_end] at h; exact absurd h (by simp)
          · rw [hcw_int e₁ (a₁ + r₂) (by omega) (by omega)] at h
            exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1.symm heq
        · have := hcw_inj e₂ (![a, b, c] e₂ - (r₁ - a₂)) (![a, b, c] e₂ - (r₂ - a₂))
            (by omega) (by omega) h
          omega
      let w2 : G.Walk (Sum.inr ⟨e₁, i⟩) (Sum.inr ⟨e₂, j⟩) :=
        (walkOfSeq seq2 (a₂ + b₂) hseq2_adj).copy (by simp [seq2, hx_eq])
          (by
            dsimp only [seq2]
            rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
            rw [show ![a, b, c] e₂ - (a₂ + b₂ - a₂) = b₁ by omega, hy_eq])
      have hw0_len : w0.length = a₁ + b₁ := by simp [w0]
      have hw1_len : w1.length = 1 := rfl
      have hw2_len : w2.length = a₂ + b₂ := by simp [w2]
      have hw0_path : w0.IsPath :=
        walk_isPath_copy (walkOfSeq_isPath seq0 (a₁ + b₁) hseq0_adj hseq0_inj) _ _
      have hw1_path : w1.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hGxy.ne])
      have hw2_path : w2.IsPath :=
        walk_isPath_copy (walkOfSeq_isPath seq2 (a₂ + b₂) hseq2_adj hseq2_inj) _ _
      have h02_disj : ∀ s t, 0 < s → s < w0.length → 0 < t → t < w2.length →
          w0.getVert s ≠ w2.getVert t := by
        intro s t hs0 hsl ht0 htl heqv
        rw [hw0_len] at hsl; rw [hw2_len] at htl
        simp only [w0, w2, Walk.getVert_copy,
          walkOfSeq_getVert seq0 (a₁ + b₁) hseq0_adj (le_of_lt hsl),
          walkOfSeq_getVert seq2 (a₂ + b₂) hseq2_adj (le_of_lt htl), seq0, seq2] at heqv
        split_ifs at heqv with hs1 ht1 ht1
        · rcases eq_or_lt_of_le hs1 with rfl | hslt <;> rcases eq_or_lt_of_le ht1 with rfl | htlt
          · rw [Nat.sub_self, hcw_0, show a₁ + a₂ = ![a, b, c] e₁ by omega, hcw_end] at heqv
            exact absurd (Sum.inl.inj heqv) (by decide)
          · rw [Nat.sub_self, hcw_0, hcw_int e₁ (a₁ + t) (by omega) (by omega)] at heqv
            exact absurd heqv (by simp)
          · rw [hcw_int e₁ (a₁ - s) (by omega) (by omega),
              show a₁ + a₂ = ![a, b, c] e₁ by omega, hcw_end] at heqv
            exact absurd heqv (by simp)
          · have := hcw_inj e₁ (a₁ - s) (a₁ + t) (by omega) (by omega) heqv; omega
        · rw [hcw_int e₂ (![a, b, c] e₂ - (t - a₂)) (by omega) (by omega)] at heqv
          rcases eq_or_lt_of_le hs1 with rfl | hslt
          · rw [Nat.sub_self, hcw_0] at heqv; exact absurd heqv (by simp)
          · rw [hcw_int e₁ (a₁ - s) (by omega) (by omega)] at heqv
            exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj heqv)).1 heq
        · rw [hcw_int e₂ (s - a₁) (by omega) (by omega)] at heqv
          rcases eq_or_lt_of_le ht1 with rfl | htlt
          · rw [show a₁ + a₂ = ![a, b, c] e₁ by omega, hcw_end] at heqv; exact absurd heqv (by simp)
          · rw [hcw_int e₁ (a₁ + t) (by omega) (by omega)] at heqv
            exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj heqv)).1.symm heq
        · have := hcw_inj e₂ (s - a₁) (![a, b, c] e₂ - (t - a₂)) (by omega) (by omega) heqv; omega
      have hCont := containsSubgraph_thetaBicyclic_of_walks hGxy.ne hw0_path hw1_path hw2_path
        (fun _ _ _ _ hj0 hjl ↦ by rw [hw1_len] at hjl; omega)
        h02_disj
        (fun _ _ hi0 hil _ _ ↦ by rw [hw1_len] at hil; omega)
      rw [hw0_len, hw1_len, hw2_len] at hCont
      have hsum_lt : (a₁ + b₁) + 1 + (a₂ + b₂) < a + b + c := by
        have hsum3 : ![a, b, c] e₁ + ![a, b, c] e₂ + 2 ≤ a + b + c := by
          fin_cases e₁ <;> fin_cases e₂ <;> simp at heq ⊢ <;> omega
        omega
      refine ⟨a₁ + b₁, 1, a₂ + b₂, ?_, hsum_lt, hCont⟩
      rw [isValidThetaParams_iff]; omega

end ThetaSupergraphChord

/-! ### 2. Minimal-Bridge Induced Dumbbell under Mutually Disjoint Cycles -/

section MinimalBridgeInducedDumbbell

/-- A graph whose cycles are mutually vertex-disjoint cannot contain `coalescedCycles m q`
(`3 ≤ m`, `3 ≤ q`) as a subgraph. -/
theorem not_containsSubgraph_coalescedCycles_of_cyclesMutuallyDisjoint
    {V : Type*} {G : SimpleGraph V} (hDisj : CyclesMutuallyDisjoint G)
    {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) :
    ¬ ContainsSubgraph G (coalescedCycles m q) := by
  intro hCont
  obtain ⟨f, hf⟩ := containsSubgraph_iff.mp hCont
  have hSub := isSimpleSubdivision_coalesced_iff.mpr ⟨hm, hq⟩
  have hadj : ∀ x y, (coalescedCycles m q).Adj x y → G.Adj (f x) (f y) :=
    map_embedding_le_iff.mp hf
  let hom : chainGraph (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ ↦ 0) ![m, q] →g G :=
    ⟨f, fun h ↦ hadj _ _ h⟩
  have hinj : Function.Injective hom := f.injective
  let c0 : G.Walk (f (Sum.inl 0)) (f (Sum.inl 0)) :=
    ((chainWalk hSub 0).copy rfl rfl).map hom
  let c1 : G.Walk (f (Sum.inl 0)) (f (Sum.inl 0)) :=
    ((chainWalk hSub 1).copy rfl rfl).map hom
  have hc0 : c0.IsCycle := (chainWalk_isCycle hSub 0 rfl).map hinj
  have hc1 : c1.IsCycle := (chainWalk_isCycle hSub 1 rfl).map hinj
  have hshare : ∃ w, w ∈ c0.support ∧ w ∈ c1.support :=
    ⟨f (Sum.inl 0), Walk.start_mem_support c0, Walk.start_mem_support c1⟩
  have he_in_c0 : s(f (Sum.inl 0), f (Sum.inr ⟨0, ⟨0, by simp; omega⟩⟩)) ∈ c0.edges := by
    have h0 := (chainWalk hSub 0).getVert_zero
    have h1 := chainWalk_getVert_of_pos_of_lt hSub 0 (k := 1) (by decide) (by simp; omega)
    have hlen : (chainWalk hSub 0).length = m := chainWalk_length hSub 0
    have hmem : ((chainWalk hSub 0).edges[0]'(by rw [Walk.length_edges]; omega)) ∈
        (chainWalk hSub 0).edges := List.getElem_mem _
    rw [Walk.getElem_edges, h0, h1] at hmem
    have hmap : s(hom (Sum.inl 0), hom (Sum.inr ⟨0, ⟨0, by simp; omega⟩⟩)) ∈ c0.edges := by
      simp only [c0, Walk.edges_map, Walk.edges_copy, List.mem_map]
      exact ⟨s(Sum.inl 0, Sum.inr ⟨0, ⟨0, by simp; omega⟩⟩), hmem, rfl⟩
    exact hmap
  have he_in_c1 : s(f (Sum.inl 0), f (Sum.inr ⟨0, ⟨0, by simp; omega⟩⟩)) ∈ c1.edges :=
    (cyclesMutuallyDisjoint_iff.mp hDisj c0 c1 hc0 hc1 hshare _).mp he_in_c0
  have hv_in_c1 : f (Sum.inr ⟨0, ⟨0, by simp; omega⟩⟩) ∈ c1.support :=
    Walk.snd_mem_support_of_mem_edges c1 he_in_c1
  rw [Walk.mem_support_iff_exists_getVert] at hv_in_c1
  obtain ⟨k, hk_eq, hk_le⟩ := hv_in_c1
  simp only [c1, Walk.length_map, Walk.length_copy, chainWalk_length, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hk_le
  simp only [c1, Walk.getVert_map, Walk.getVert_copy] at hk_eq
  have hk_pre : (chainWalk hSub 1).getVert k = Sum.inr ⟨0, ⟨0, by simp; omega⟩⟩ :=
    f.injective hk_eq
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Walk.getVert_zero] at hk_pre; exact absurd hk_pre (by simp)
  · rcases eq_or_lt_of_le hk_le with hkq | hklt
    · have h1end : (chainWalk hSub 1).getVert q = Sum.inl 0 :=
        (congrArg (chainWalk hSub 1).getVert (chainWalk_length hSub 1).symm).trans
          (Walk.getVert_length _)
      rw [hkq, h1end] at hk_pre
      exact absurd hk_pre (by simp)
    · rw [chainWalk_getVert_of_pos_of_lt hSub 1 (by omega) (by change k < q; exact hklt)] at hk_pre
      exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj hk_pre)).1 (by decide)

/-- A graph whose cycles are mutually vertex-disjoint cannot contain `thetaBicyclic m p q`
(`IsValidThetaParams m p q`) as a subgraph. -/
theorem not_containsSubgraph_thetaBicyclic_of_cyclesMutuallyDisjoint
    {V : Type*} {G : SimpleGraph V} (hDisj : CyclesMutuallyDisjoint G)
    {m p q : ℕ} (hval : IsValidThetaParams m p q) :
    ¬ ContainsSubgraph G (thetaBicyclic m p q) := by
  intro hCont
  obtain ⟨f, hf⟩ := containsSubgraph_iff.mp hCont
  have hSub := isSimpleSubdivision_theta_iff.mpr hval
  have hadj : ∀ x y, (thetaBicyclic m p q).Adj x y → G.Adj (f x) (f y) :=
    map_embedding_le_iff.mp hf
  let hom : chainGraph (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) ![m, p, q] →g G :=
    ⟨f, fun h ↦ hadj _ _ h⟩
  have hinj : Function.Injective hom := f.injective
  let cw (e : Fin 3) := chainWalk hSub e
  have hcw_len : ∀ e, (cw e).length = ![m, p, q] e := fun e ↦ chainWalk_length hSub e
  have hcw_0 : ∀ e, (cw e).getVert 0 = Sum.inl 0 := fun e ↦ Walk.getVert_zero (cw e)
  have hcw_end : ∀ e, (cw e).getVert (![m, p, q] e) = Sum.inl 1 := fun e ↦
    (congrArg (cw e).getVert (hcw_len e).symm).trans (Walk.getVert_length (cw e))
  have hcw0_end : (cw 0).getVert m = Sum.inl 1 := hcw_end 0
  have hcw1_end : (cw 1).getVert p = Sum.inl 1 := hcw_end 1
  have hcw_int : ∀ (e : Fin 3) (t : ℕ) (ht0 : 0 < t) (htl : t < ![m, p, q] e),
      (cw e).getVert t = Sum.inr ⟨e, ⟨t - 1, by omega⟩⟩ := fun e t ht0 htl ↦
    chainWalk_getVert_of_pos_of_lt hSub e ht0 htl
  have hmp3 : 3 ≤ m + p := by rw [isValidThetaParams_iff] at hval; omega
  let seq : ℕ → V := fun t ↦
    if t ≤ m then f ((cw 0).getVert t) else f ((cw 1).getVert (m + p - t))
  have hseq_adj : ∀ t < m + p, G.Adj (seq t) (seq (t + 1)) := by
    intro t ht
    dsimp only [seq]
    split_ifs with h1 h2 h2
    · exact hadj _ _ ((cw 0).adj_getVert_succ (by rw [hcw_len]; exact h2))
    · have htm : t = m := by omega
      have hstep := (cw 1).adj_getVert_succ (i := p - 1) (by rw [hcw_len]; simp; omega)
      rw [show p - 1 + 1 = p by omega, hcw1_end] at hstep
      rw [htm, show m + p - (m + 1) = p - 1 by omega, hcw0_end]
      exact hadj _ _ hstep.symm
    · omega
    · have hstep := (cw 1).adj_getVert_succ (i := m + p - (t + 1))
        (by rw [hcw_len]; simp; omega)
      rw [show m + p - (t + 1) + 1 = m + p - t by omega] at hstep
      exact hadj _ _ hstep.symm
  have hseq_inj : ∀ s t, s < m + p → t < m + p → seq s = seq t → s = t := by
    intro s t hs ht heq
    dsimp only [seq] at heq
    split_ifs at heq with h1 h2 h2
    · exact (chainWalk_isPath hSub 0 (by decide)).getVert_injOn
        (by simp [chainWalk_length, h1]) (by simp [chainWalk_length, h2]) (f.injective heq)
    · have heq' := f.injective heq
      rw [hcw_int 1 (m + p - t) (by omega) (by simp; omega)] at heq'
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [hcw_0] at heq'; exact absurd heq' (by simp)
      · rcases eq_or_lt_of_le h1 with hsm | hslt
        · rw [hsm, hcw0_end] at heq'; exact absurd heq' (by simp)
        · rw [hcw_int 0 s (by omega) (by simpa using hslt)] at heq'
          exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj heq')).1 (by decide)
    · have heq' := f.injective heq
      rw [hcw_int 1 (m + p - s) (by omega) (by simp; omega)] at heq'
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [hcw_0] at heq'; exact absurd heq' (by simp)
      · rcases eq_or_lt_of_le h2 with htm | htlt
        · rw [htm, hcw0_end] at heq'; exact absurd heq' (by simp)
        · rw [hcw_int 0 t (by omega) (by simpa using htlt)] at heq'
          exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj heq')).1.symm (by decide)
    · have := (chainWalk_isPath hSub 1 (by decide)).getVert_injOn
        (by simp [chainWalk_length]; omega) (by simp [chainWalk_length]; omega) (f.injective heq)
      omega
  have hseq_0 : seq 0 = f (Sum.inl 0) := by simp [seq, hcw_0]
  have hseq_end : seq (m + p) = f (Sum.inl 0) := by
    dsimp only [seq]
    rw [ite_eq_right_iff.mpr (fun h ↦ by rw [isValidThetaParams_iff] at hval; omega),
      Nat.sub_self, hcw_0]
  let c01 : G.Walk (f (Sum.inl 0)) (f (Sum.inl 0)) :=
    ((walkOfSeq seq (m + p) hseq_adj).copy rfl (hseq_end.trans hseq_0.symm)).copy hseq_0 hseq_0
  have hc01 : c01.IsCycle :=
    walk_isCycle_copy (walkOfSeq_isCycle seq (m + p) hmp3 hseq_adj
      (hseq_end.trans hseq_0.symm) hseq_inj) hseq_0
  have ha_supp : f (Sum.inl 0) ∈ c01.support := Walk.start_mem_support c01
  have hb_supp : f (Sum.inl 1) ∈ c01.support := by
    rw [Walk.mem_support_iff_exists_getVert]
    refine ⟨m, ?_, by simp [c01]⟩
    have hget : c01.getVert m = seq m := by
      simp only [c01, Walk.getVert_copy]
      exact walkOfSeq_getVert seq (m + p) hseq_adj (by omega)
    rw [hget]
    simp only [seq, le_refl, ↓reduceIte, hcw0_end]
  let r : G.Walk (f (Sum.inl 0)) (f (Sum.inl 1)) := (cw 2).map hom
  have hr_path : r.IsPath := (chainWalk_isPath hSub 2 (by decide)).map hinj
  have hr_len : r.length = q := by simp [r, hcw_len]
  have hc01_supp_not2 : ∀ (i : Fin (q - 1)), f (Sum.inr ⟨2, i⟩) ∉ c01.support := by
    intro i hmem
    rw [Walk.mem_support_iff_exists_getVert] at hmem
    obtain ⟨t, ht_eq, ht_le⟩ := hmem
    simp only [c01, Walk.length_copy, walkOfSeq_length] at ht_le
    simp only [c01, Walk.getVert_copy, walkOfSeq_getVert seq (m + p) hseq_adj ht_le, seq] at ht_eq
    split_ifs at ht_eq with htm
    · have hpre := f.injective ht_eq
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [hcw_0] at hpre; exact absurd hpre (by simp)
      · rcases eq_or_lt_of_le htm with htm' | htlt
        · rw [htm', hcw0_end] at hpre; exact absurd hpre (by simp)
        · rw [hcw_int 0 t (by omega) (by simpa using htlt)] at hpre
          exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj hpre)).1 (by decide)
    · have hpre := f.injective ht_eq
      rcases eq_or_lt_of_le ht_le with rfl | htlt
      · rw [Nat.sub_self, hcw_0] at hpre; exact absurd hpre (by simp)
      · rw [hcw_int 1 (m + p - t) (by omega) (by simp; omega)] at hpre
        exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj hpre)).1 (by decide)
  have hint : ∀ i, 0 < i → i < r.length → r.getVert i ∉ c01.support := by
    intro i hi0 hil
    rw [hr_len] at hil
    simp only [r, Walk.getVert_map]
    rw [hcw_int 2 i hi0 (by simpa using hil)]
    exact hc01_supp_not2 ⟨i - 1, by omega⟩
  have hedge : ∃ e ∈ r.edges, e ∉ c01.edges := by
    have hq1 : 1 ≤ q := (isValidThetaParams_iff.mp hval).2.2.1
    have hmem_r : s(r.getVert 0, r.getVert 1) ∈ r.edges := by
      have hm := List.getElem_mem (l := r.edges) (n := 0) (by rw [Walk.length_edges, hr_len]; omega)
      rwa [Walk.getElem_edges] at hm
    refine ⟨s(r.getVert 0, r.getVert 1), hmem_r, fun hmem_c ↦ ?_⟩
    rcases eq_or_lt_of_le hq1 with hq_eq | hq_gt
    · have hm2 : 2 ≤ m := by rw [isValidThetaParams_iff] at hval; omega
      have hp2 : 2 ≤ p := by rw [isValidThetaParams_iff] at hval; omega
      have hr0 : r.getVert 0 = f (Sum.inl 0) := Walk.getVert_zero r
      have hr1 : r.getVert 1 = f (Sum.inl 1) :=
        (congrArg r.getVert (by omega : 1 = r.length)).trans r.getVert_length
      have hc01_edges : c01.edges = (walkOfSeq seq (m + p) hseq_adj).edges := by
        simp [c01]
      rw [hr0, hr1, hc01_edges, walkOfSeq_mem_edges_iff] at hmem_c
      obtain ⟨t, ht, hsym⟩ := hmem_c
      have hnot_inl : ∀ k, k ≤ m + p → k ≠ 0 → k ≠ m → k ≠ m + p →
          ∀ b : Fin 2, seq k ≠ f (Sum.inl b) := by
        intro k hk hk0 hkm hkmp b heq'
        dsimp only [seq] at heq'
        split_ifs at heq' with h1
        · have hpre := f.injective heq'
          rw [hcw_int 0 k (by omega) (by simp; omega)] at hpre
          exact absurd hpre (by simp)
        · have hpre := f.injective heq'
          rw [hcw_int 1 (m + p - k) (by omega) (by simp; omega)] at hpre
          exact absurd hpre (by simp)
      have hbad : ∀ k, k ≤ m + p →
          seq k = f (Sum.inl 0) ∨ seq k = f (Sum.inl 1) →
          k = 0 ∨ k = m ∨ k = m + p := by
        intro k hk hdis
        by_contra hnone
        push Not at hnone
        rcases hdis with h0 | h1
        · exact hnot_inl k hk hnone.1 hnone.2.1 hnone.2.2 0 h0
        · exact hnot_inl k hk hnone.1 hnone.2.1 hnone.2.2 1 h1
      rw [Sym2.eq_iff] at hsym
      have hk1 : t = 0 ∨ t = m ∨ t = m + p :=
        hbad t (by omega) (hsym.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
      have hk2 : t + 1 = 0 ∨ t + 1 = m ∨ t + 1 = m + p :=
        hbad (t + 1) (by omega) (hsym.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2))
      omega
    · have hv := Walk.snd_mem_support_of_mem_edges c01 hmem_c
      exact hint 1 (by decide) (by omega) hv
  exact not_exists_ear_of_cyclesMutuallyDisjoint hDisj hc01 ha_supp hb_supp
    (fun h ↦ absurd (Sum.inl.inj (f.injective h)) (by decide)) hr_path hint hedge

/-- Every finite connected graph `G` with at least `|V| + 1` edges whose cycles are mutually
vertex-disjoint contains an induced copy of some dumbbell bicyclic graph `dumbbellBicyclic m p q`
(`3 ≤ m`, `1 ≤ p`, `3 ≤ q`), realized by choosing a dumbbell subgraph of minimum bridge length. -/
theorem exists_induced_dumbbellBicyclic_of_cyclesMutuallyDisjoint {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hEdges : Fintype.card V + 1 ≤ G.edgeFinset.card)
    (hDisj : CyclesMutuallyDisjoint G) :
    ∃ m p q, 3 ≤ m ∧ 1 ≤ p ∧ 3 ≤ q ∧
      ∃ f : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) ↪ V,
        ∀ x y, G.Adj (f x) (f y) ↔ (dumbbellBicyclic m p q).Adj x y := by
  classical
  have hex_dumb : ∃ p, 1 ≤ p ∧ ∃ m q, 3 ≤ m ∧ 3 ≤ q ∧
      ContainsSubgraph G (dumbbellBicyclic m p q) := by
    rcases exists_bicyclic_base_subgraph hConn hEdges with
      ⟨m, q, hm, hq, hC⟩ | ⟨m, p, q, hval, hP⟩ | ⟨m, p, q, hm, hp, hq, hB⟩
    · exact absurd hC (not_containsSubgraph_coalescedCycles_of_cyclesMutuallyDisjoint hDisj hm hq)
    · exact absurd hP (not_containsSubgraph_thetaBicyclic_of_cyclesMutuallyDisjoint hDisj hval)
    · exact ⟨p, hp, m, q, hm, hq, hB⟩
  let p := Nat.find hex_dumb
  have hp_spec : 1 ≤ p ∧ ∃ m q, 3 ≤ m ∧ 3 ≤ q ∧
      ContainsSubgraph G (dumbbellBicyclic m p q) := Nat.find_spec hex_dumb
  have hp_min : ∀ p' < p, ¬ (1 ≤ p' ∧ ∃ m q, 3 ≤ m ∧ 3 ≤ q ∧
      ContainsSubgraph G (dumbbellBicyclic m p' q)) := fun p' hlt ↦ Nat.find_min hex_dumb hlt
  obtain ⟨hp, m, q, hm, hq, hB⟩ := hp_spec
  obtain ⟨f, hf⟩ := containsSubgraph_iff.mp hB
  refine ⟨m, p, q, hm, hp, hq, f, fun x y ↦ ⟨fun hGxy ↦ ?_, map_embedding_le_iff.mp hf x y⟩⟩
  by_contra hnBxy
  have hno_C0_chord : ∀ {m₀ q₀ : ℕ} (hm₀ : 3 ≤ m₀) (hq₀ : 3 ≤ q₀)
      (g : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m₀, p, q₀] e - 1)) ↪ V)
      (_hg : (dumbbellBicyclic m₀ p q₀).map g ≤ G),
      ∀ u v, G.Adj (g u) (g v) → ¬ (dumbbellBicyclic m₀ p q₀).Adj u v →
        (∃ i : Fin (m₀ - 1), u = Sum.inr ⟨0, i⟩) → False := by
    intro m₀ q₀ hm₀ hq₀ g hg u v hGuv hnBuv ⟨iu, hu_eq⟩
    subst hu_eq
    have hSub := isSimpleSubdivision_dumbbell_iff.mpr ⟨hm₀, hp, hq₀⟩
    have hgd : ∀ a b, (dumbbellBicyclic m₀ p q₀).Adj a b → G.Adj (g a) (g b) :=
      map_embedding_le_iff.mp hg
    let hom : chainGraph (![0, 0, 1] : Fin 3 → Fin 2) ![0, 1, 1] ![m₀, p, q₀] →g G :=
      ⟨g, fun h ↦ hgd _ _ h⟩
    have hinj : Function.Injective hom := g.injective
    let cw (e : Fin 3) := chainWalk hSub e
    have hcw_len : ∀ e, (cw e).length = ![m₀, p, q₀] e := fun e ↦ chainWalk_length hSub e
    have hcw_int : ∀ (e : Fin 3) (t : ℕ) (ht0 : 0 < t) (htl : t < ![m₀, p, q₀] e),
        (cw e).getVert t = Sum.inr ⟨e, ⟨t - 1, by omega⟩⟩ := fun e t ht0 htl ↦
      chainWalk_getVert_of_pos_of_lt hSub e ht0 htl
    have hloop0 : (![0, 0, 1] : Fin 3 → Fin 2) 0 = ![0, 1, 1] 0 := by decide
    have hhom0 : hom (Sum.inl ((![0, 0, 1] : Fin 3 → Fin 2) 0)) = g (Sum.inl 0) := rfl
    let c0 : G.Walk (g (Sum.inl 0)) (g (Sum.inl 0)) :=
      (((cw 0).copy rfl (congrArg Sum.inl hloop0.symm)).map hom).copy hhom0 hhom0
    have hc0 : c0.IsCycle := walk_isCycle_copy ((chainWalk_isCycle hSub 0 hloop0).map hinj) hhom0
    have hc0_len : c0.length = m₀ := by
      simp only [c0, Walk.length_copy, Walk.length_map, hcw_len]; rfl
    have hc0_get : ∀ k, c0.getVert k = g ((cw 0).getVert k) := fun k ↦ by
      simp only [c0, Walk.getVert_copy, Walk.getVert_map]; rfl
    have hc0_supp_iff : ∀ z : Fin 2 ⊕ Σ e : Fin 3, Fin (![m₀, p, q₀] e - 1),
        g z ∈ c0.support ↔ z = Sum.inl 0 ∨ ∃ i, z = Sum.inr ⟨0, i⟩ := by
      intro z
      constructor
      · intro hz
        rw [Walk.mem_support_iff_exists_getVert] at hz
        obtain ⟨k, hk_eq, hk_le⟩ := hz
        rw [hc0_len] at hk_le
        rw [hc0_get] at hk_eq
        have hpre := g.injective hk_eq
        rcases eq_or_ne k 0 with rfl | hk0
        · left; rw [Walk.getVert_zero] at hpre; exact hpre.symm
        · rcases eq_or_lt_of_le hk_le with hkm0 | hklt
          · left
            have h0end : (cw 0).getVert m₀ = Sum.inl 0 :=
              (congrArg (cw 0).getVert (hcw_len 0).symm).trans (Walk.getVert_length _)
            rw [hkm0, h0end] at hpre
            exact hpre.symm
          · right; rw [hcw_int 0 k (by omega) (by change k < m₀; exact hklt)] at hpre
            exact ⟨⟨k - 1, by simp; omega⟩, hpre.symm⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact Walk.start_mem_support c0
        · rw [Walk.mem_support_iff_exists_getVert]
          refine ⟨i.1 + 1, ?_, ?_⟩
          · rw [hc0_get, hcw_int 0 (i.1 + 1) (by omega) (by have := i.2; simp at this ⊢; omega)]
            rfl
          · rw [hc0_len]; have := i.2; simp at this ⊢; omega
    have hu_supp : g (Sum.inr ⟨0, iu⟩) ∈ c0.support := (hc0_supp_iff _).mpr (Or.inr ⟨iu, rfl⟩)
    have h0_supp : g (Sum.inl 0) ∈ c0.support := Walk.start_mem_support c0
    have hcw1_0 : (cw 1).getVert 0 = Sum.inl 0 := Walk.getVert_zero (cw 1)
    have hcw1_p : (cw 1).getVert p = Sum.inl 1 :=
      (congrArg (cw 1).getVert (hcw_len 1).symm).trans (Walk.getVert_length _)
    have hcw2_0 : (cw 2).getVert 0 = Sum.inl 1 := Walk.getVert_zero (cw 2)
    have hcw1_adj : ∀ t < p, G.Adj (g ((cw 1).getVert t)) (g ((cw 1).getVert (t + 1))) :=
      fun t ht ↦ hgd _ _ ((cw 1).adj_getVert_succ (by rw [hcw_len]; simpa using ht))
    have hcw2_adj : ∀ t < q₀, G.Adj (g ((cw 2).getVert t)) (g ((cw 2).getVert (t + 1))) :=
      fun t ht ↦ hgd _ _ ((cw 2).adj_getVert_succ (by rw [hcw_len]; simpa using ht))
    have hcw1_not_c0 : ∀ t, 0 < t → t ≤ p → g ((cw 1).getVert t) ∉ c0.support := by
      intro t ht0 htp hmem
      rw [hc0_supp_iff] at hmem
      rcases eq_or_lt_of_le htp with htp_eq | htlt
      · rw [htp_eq, hcw1_p] at hmem
        rcases hmem with h | ⟨_, h⟩
        · exact absurd (Sum.inl.inj h) (by decide)
        · exact absurd h (by simp)
      · rw [hcw_int 1 t ht0 (by change t < p; exact htlt)] at hmem
        rcases hmem with h | ⟨_, h⟩
        · exact absurd h (by simp)
        · exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1 (by decide)
    have hcw2_not_c0 : ∀ t, t < q₀ → g ((cw 2).getVert t) ∉ c0.support := by
      intro t ht hmem
      rw [hc0_supp_iff] at hmem
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [hcw2_0] at hmem
        rcases hmem with h | ⟨_, h⟩
        · exact absurd (Sum.inl.inj h) (by decide)
        · exact absurd h (by simp)
      · rw [hcw_int 2 t (by omega) (by change t < q₀; exact ht)] at hmem
        rcases hmem with h | ⟨_, h⟩
        · exact absurd h (by simp)
        · exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).1 (by decide)
    have hcw1_ear : ∀ (t : ℕ) (ht0 : 0 < t) (htp : t ≤ p),
        G.Adj (g (Sum.inr ⟨0, iu⟩)) (g ((cw 1).getVert t)) → False := by
      intro t ht0 htp hadj_t
      let seq : ℕ → V := fun r ↦
        if r = 0 then g (Sum.inr ⟨0, iu⟩) else g ((cw 1).getVert (t + 1 - r))
      have hseq_adj : ∀ r < t + 1, G.Adj (seq r) (seq (r + 1)) := by
        intro r hr
        dsimp only [seq]
        rcases eq_or_ne r 0 with rfl | hr0
        · simpa using hadj_t
        · simp only [hr0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          have hstep := hcw1_adj (t + 1 - (r + 1)) (by omega)
          rw [show t + 1 - (r + 1) + 1 = t + 1 - r by omega] at hstep
          exact hstep.symm
      have hseq_inj : ∀ r₁ r₂, r₁ ≤ t + 1 → r₂ ≤ t + 1 → seq r₁ = seq r₂ → r₁ = r₂ := by
        intro r₁ r₂ hr₁ hr₂ heq
        dsimp only [seq] at heq
        split_ifs at heq with h1 h2 h2
        · omega
        · rcases eq_or_lt_of_le hr₂ with rfl | hr2lt
          · rw [Nat.sub_self, hcw1_0] at heq; exact absurd (g.injective heq) (by simp)
          · exact absurd (heq ▸ hu_supp) (hcw1_not_c0 (t + 1 - r₂) (by omega) (by omega))
        · rcases eq_or_lt_of_le hr₁ with rfl | hr1lt
          · rw [Nat.sub_self, hcw1_0] at heq; exact absurd (g.injective heq) (by simp)
          · exact absurd (heq.symm ▸ hu_supp) (hcw1_not_c0 (t + 1 - r₁) (by omega) (by omega))
        · have := (chainWalk_isPath hSub 1 (by decide)).getVert_injOn
            (by rw [chainWalk_length]; simp; omega) (by rw [chainWalk_length]; simp; omega)
            (g.injective heq)
          omega
      let w : G.Walk (g (Sum.inr ⟨0, iu⟩)) (g (Sum.inl 0)) :=
        (walkOfSeq seq (t + 1) hseq_adj).copy rfl
          (by
            simp only [seq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.sub_self]
            exact congrArg g hcw1_0)
      have hw_path : w.IsPath :=
        walk_isPath_copy (walkOfSeq_isPath seq (t + 1) hseq_adj hseq_inj) _ _
      have hw_len : w.length = t + 1 := by simp [w]
      have hint : ∀ k, 0 < k → k < w.length → w.getVert k ∉ c0.support := by
        intro k hk0 hkl
        rw [hw_len] at hkl
        simp only [w, Walk.getVert_copy, walkOfSeq_getVert seq (t + 1) hseq_adj (le_of_lt hkl),
          seq, show k ≠ 0 by omega, ↓reduceIte]
        exact hcw1_not_c0 (t + 1 - k) (by omega) (by omega)
      have hedge : ∃ e ∈ w.edges, e ∉ c0.edges := by
        have hmem := List.getElem_mem (l := w.edges) (n := 0)
          (by rw [Walk.length_edges, hw_len]; omega)
        rw [Walk.getElem_edges] at hmem
        exact ⟨_, hmem, fun hc ↦ hint 1 (by decide) (by omega)
          (Walk.snd_mem_support_of_mem_edges c0 hc)⟩
      exact not_exists_ear_of_cyclesMutuallyDisjoint hDisj hc0 hu_supp h0_supp
        (fun h ↦ absurd (g.injective h) (by simp)) hw_path hint hedge
    rcases v with bv | ⟨ev, jv⟩
    · fin_cases bv
      · let w : G.Walk (g (Sum.inr ⟨0, iu⟩)) (g (Sum.inl 0)) := Walk.cons hGuv .nil
        have hw_path : w.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp)
        have hn_edge : s(g (Sum.inr ⟨0, iu⟩), g (Sum.inl 0)) ∉ c0.edges := by
          intro hmem
          simp only [c0, Walk.edges_copy, Walk.edges_map, List.mem_map] at hmem
          obtain ⟨e, he, heq⟩ := hmem
          rcases e with ⟨a, b⟩
          have hadj_e := (cw 0).adj_of_mem_edges he
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [hinj ha, hinj hb] at hadj_e; exact hnBuv hadj_e
          · rw [hinj ha, hinj hb] at hadj_e; exact hnBuv hadj_e.symm
        exact not_exists_ear_of_cyclesMutuallyDisjoint hDisj hc0 hu_supp h0_supp
          (fun h ↦ absurd (g.injective h) (by simp)) hw_path
          (fun _ h1 h2 ↦ by simp [w] at h2; omega) ⟨_, List.mem_singleton_self _, hn_edge⟩
      · exact hcw1_ear p hp le_rfl (by rw [hcw1_p]; exact hGuv)
    · fin_cases ev
      · have hv_supp : g (Sum.inr ⟨0, jv⟩) ∈ c0.support := (hc0_supp_iff _).mpr (Or.inr ⟨jv, rfl⟩)
        let w : G.Walk (g (Sum.inr ⟨0, iu⟩)) (g (Sum.inr ⟨0, jv⟩)) := Walk.cons hGuv .nil
        have hw_path : w.IsPath := Walk.IsPath.cons Walk.IsPath.nil
          (fun h ↦ hGuv.ne (List.mem_singleton.mp h))
        have hn_edge : s(g (Sum.inr ⟨0, iu⟩), g (Sum.inr ⟨0, jv⟩)) ∉ c0.edges := by
          intro hmem
          simp only [c0, Walk.edges_copy, Walk.edges_map, List.mem_map] at hmem
          obtain ⟨e, he, heq⟩ := hmem
          rcases e with ⟨a, b⟩
          have hadj_e := (cw 0).adj_of_mem_edges he
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [hinj ha, hinj hb] at hadj_e; exact hnBuv hadj_e
          · rw [hinj ha, hinj hb] at hadj_e; exact hnBuv hadj_e.symm
        exact not_exists_ear_of_cyclesMutuallyDisjoint hDisj hc0 hu_supp hv_supp hGuv.ne hw_path
          (fun _ h1 h2 ↦ by simp [w] at h2; omega) ⟨_, List.mem_singleton_self _, hn_edge⟩
      · have hjv := jv.2; simp at hjv
        have hv_eq : (cw 1).getVert (jv.1 + 1) = Sum.inr ⟨1, jv⟩ := by
          rw [hcw_int 1 (jv.1 + 1) (by omega) (by simp; omega)]
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_sub_cancel jv.1 1))))
        exact hcw1_ear (jv.1 + 1) (by omega) (by omega) (by rw [hv_eq]; exact hGuv)
      · have hjv := jv.2; simp at hjv
        let s₂ := jv.1 + 1
        have hv_eq : (cw 2).getVert s₂ = Sum.inr ⟨2, jv⟩ := by
          rw [hcw_int 2 s₂ (by omega) (by simp [s₂]; omega)]
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_sub_cancel jv.1 1))))
        let N := s₂ + p + 1
        let seq : ℕ → V := fun r ↦
          if r = 0 then g (Sum.inr ⟨0, iu⟩)
          else if r ≤ s₂ + 1 then g ((cw 2).getVert (s₂ + 1 - r))
          else g ((cw 1).getVert (N - r))
        have hseq_adj : ∀ r < N, G.Adj (seq r) (seq (r + 1)) := by
          intro r hr
          dsimp only [seq]
          rcases eq_or_ne r 0 with rfl | hr0
          · simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              show 1 ≤ s₂ + 1 by omega, Nat.add_sub_cancel]
            rw [hv_eq]; exact hGuv
          · simp only [hr0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
            split_ifs with h1 h2 h2
            · have hstep := hcw2_adj (s₂ + 1 - (r + 1)) (by omega)
              rw [show s₂ + 1 - (r + 1) + 1 = s₂ + 1 - r by omega] at hstep
              exact hstep.symm
            · obtain rfl : r = s₂ + 1 := by omega
              have hstep := hcw1_adj (p - 1) (by omega)
              rw [show p - 1 + 1 = p by omega, hcw1_p] at hstep
              rw [Nat.sub_self, hcw2_0, show N - (s₂ + 1 + 1) = p - 1 by omega]
              exact hstep.symm
            · omega
            · have hstep := hcw1_adj (N - (r + 1)) (by omega)
              rw [show N - (r + 1) + 1 = N - r by omega] at hstep
              exact hstep.symm
        have hseq_inj : ∀ r₁ r₂, r₁ ≤ N → r₂ ≤ N → seq r₁ = seq r₂ → r₁ = r₂ := by
          intro r₁ r₂ hr₁ hr₂ heq
          have hmem_c2_not_c1 : ∀ a b, 0 < a → a < q₀ → b < p →
              g ((cw 2).getVert a) ≠ g ((cw 1).getVert b) := by
            intro a b ha0 haq hbp h
            have hpre := g.injective h
            rw [hcw_int 2 a ha0 (by simpa using haq)] at hpre
            rcases eq_or_ne b 0 with rfl | hb0
            · rw [hcw1_0] at hpre; exact absurd hpre (by simp)
            · rw [hcw_int 1 b (by omega) (by simp; omega)] at hpre
              exact absurd (Sigma.mk.inj_iff.mp (Sum.inr.inj hpre)).1 (by decide)
          have hinl1_not_c1 : ∀ b, b < p → g (Sum.inl 1) ≠ g ((cw 1).getVert b) := by
            intro b hbp h
            have hpre := g.injective h
            rcases eq_or_ne b 0 with rfl | hb0
            · rw [hcw1_0] at hpre; exact absurd (Sum.inl.inj hpre) (by decide)
            · rw [hcw_int 1 b (by omega) (by simp; omega)] at hpre
              exact absurd hpre (by simp)
          dsimp only [seq] at heq
          split_ifs at heq
          · omega
          · exact absurd (heq ▸ hu_supp) (hcw2_not_c0 (s₂ + 1 - r₂) (by omega))
          · rcases eq_or_lt_of_le hr₂ with rfl | hr2lt
            · rw [Nat.sub_self, hcw1_0] at heq; exact absurd (g.injective heq) (by simp)
            · exact absurd (heq ▸ hu_supp) (hcw1_not_c0 (N - r₂) (by omega) (by omega))
          · exact absurd (heq.symm ▸ hu_supp) (hcw2_not_c0 (s₂ + 1 - r₁) (by omega))
          · have hloop2 : (![0, 0, 1] : Fin 3 → Fin 2) 2 = ![0, 1, 1] 2 := by decide
            have hcyc2 := chainWalk_isCycle hSub 2 hloop2
            have h2len : ((chainWalk hSub 2).copy rfl (congrArg Sum.inl hloop2.symm)).length =
                q₀ := by
              rw [Walk.length_copy, chainWalk_length]; rfl
            have := isCycle_getVert_inj hcyc2 (i := s₂ + 1 - r₁) (j := s₂ + 1 - r₂)
              (by rw [h2len]; omega) (by rw [h2len]; omega)
              (by rw [Walk.getVert_copy, Walk.getVert_copy]; exact g.injective heq)
            omega
          · rcases eq_or_lt_of_le (‹r₁ ≤ s₂ + 1›) with rfl | hr1lt
            · rw [Nat.sub_self, hcw2_0] at heq
              exact absurd heq (hinl1_not_c1 (N - r₂) (by omega))
            · exact absurd heq (hmem_c2_not_c1 (s₂ + 1 - r₁) (N - r₂) (by omega) (by omega)
                (by omega))
          · rcases eq_or_lt_of_le hr₁ with rfl | hr1lt
            · rw [Nat.sub_self, hcw1_0] at heq; exact absurd (g.injective heq) (by simp)
            · exact absurd (heq.symm ▸ hu_supp) (hcw1_not_c0 (N - r₁) (by omega) (by omega))
          · rcases eq_or_lt_of_le (‹r₂ ≤ s₂ + 1›) with rfl | hr2lt
            · rw [Nat.sub_self, hcw2_0] at heq
              exact absurd heq.symm (hinl1_not_c1 (N - r₁) (by omega))
            · exact absurd heq.symm (hmem_c2_not_c1 (s₂ + 1 - r₂) (N - r₁) (by omega) (by omega)
                (by omega))
          · have h1len : (chainWalk hSub 1).length = p := chainWalk_length hSub 1
            have := (chainWalk_isPath hSub 1 (by decide)).getVert_injOn
              (by change N - r₁ ≤ (chainWalk hSub 1).length; rw [h1len]; omega)
              (by change N - r₂ ≤ (chainWalk hSub 1).length; rw [h1len]; omega)
              (g.injective heq)
            omega
        let w : G.Walk (g (Sum.inr ⟨0, iu⟩)) (g (Sum.inl 0)) :=
          (walkOfSeq seq N hseq_adj).copy rfl
            (by
              dsimp only [seq]
              rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
                ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.sub_self, hcw1_0])
        have hw_path : w.IsPath :=
          walk_isPath_copy (walkOfSeq_isPath seq N hseq_adj hseq_inj) _ _
        have hw_len : w.length = N := by simp [w]
        have hint : ∀ k, 0 < k → k < w.length → w.getVert k ∉ c0.support := by
          intro k hk0 hkl
          rw [hw_len] at hkl
          simp only [w, Walk.getVert_copy, walkOfSeq_getVert seq N hseq_adj (le_of_lt hkl), seq,
            show k ≠ 0 by omega, ↓reduceIte]
          split_ifs with hks
          · exact hcw2_not_c0 (s₂ + 1 - k) (by omega)
          · exact hcw1_not_c0 (N - k) (by omega) (by omega)
        have hedge : ∃ e ∈ w.edges, e ∉ c0.edges := by
          have hmem := List.getElem_mem (l := w.edges) (n := 0)
            (by rw [Walk.length_edges, hw_len]; omega)
          rw [Walk.getElem_edges] at hmem
          exact ⟨_, hmem, fun hc ↦ hint 1 (by decide) (by omega)
            (Walk.snd_mem_support_of_mem_edges c0 hc)⟩
        exact not_exists_ear_of_cyclesMutuallyDisjoint hDisj hc0 hu_supp h0_supp
          (fun h ↦ absurd (g.injective h) (by simp)) hw_path hint hedge
  have hno_C2_chord : ∀ u v, G.Adj (f u) (f v) → ¬ (dumbbellBicyclic m p q).Adj u v →
      (∃ i : Fin (q - 1), u = Sum.inr ⟨2, i⟩) → False := by
    intro u v hGuv hnBuv ⟨iu, hu_eq⟩
    let iso : dumbbellBicyclic q p m ≃g dumbbellBicyclic m p q := dumbbellBicyclicSymmIso q p m
    let g : (Fin 2 ⊕ Σ e : Fin 3, Fin (![q, p, m] e - 1)) ↪ V := iso.toEquiv.toEmbedding.trans f
    have hg : (dumbbellBicyclic q p m).map g ≤ G :=
      map_embedding_le_iff.mpr fun a b hab ↦
        map_embedding_le_iff.mp hf (iso a) (iso b) (iso.map_rel_iff.mpr hab)
    have hgu : g (iso.symm u) = f u := by simp [g]
    have hgv : g (iso.symm v) = f v := by simp [g]
    have hG' : G.Adj (g (iso.symm u)) (g (iso.symm v)) := by rwa [hgu, hgv]
    have hnB' : ¬ (dumbbellBicyclic q p m).Adj (iso.symm u) (iso.symm v) := by
      rwa [← iso.map_rel_iff, iso.apply_symm_apply, iso.apply_symm_apply]
    have hiso_u : ∃ i' : Fin (q - 1), iso.symm u = Sum.inr ⟨0, i'⟩ := by
      refine ⟨iu, ?_⟩
      apply iso.injective
      rw [iso.apply_symm_apply, hu_eq]
      rfl
    exact hno_C0_chord hq hm g hg (iso.symm u) (iso.symm v) hG' hnB' hiso_u
  have hno_P1_chord : ∀ (s t : ℕ), s < t → t ≤ p →
      let hSub := isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩
      G.Adj (f ((chainWalk hSub 1).getVert s)) (f ((chainWalk hSub 1).getVert t)) →
      ¬ (dumbbellBicyclic m p q).Adj ((chainWalk hSub 1).getVert s)
        ((chainWalk hSub 1).getVert t) → False := by
    intro s t hst htp hSub hG_st hnB_st
    have hcw1_len : (chainWalk hSub 1).length = p := chainWalk_length hSub 1
    have hcw1_end : (chainWalk hSub 1).getVert p = Sum.inl 1 :=
      (congrArg (chainWalk hSub 1).getVert hcw1_len.symm).trans (Walk.getVert_length _)
    have hgap : s + 2 ≤ t := by
      by_contra hlt
      obtain rfl : t = s + 1 := by omega
      exact hnB_st ((chainWalk hSub 1).adj_getVert_succ (by omega))
    let p' := s + 1 + (p - t)
    have hSub_adj : ∀ a b, (dumbbellBicyclic m p q).Adj a b → G.Adj (f a) (f b) :=
      map_embedding_le_iff.mp hf
    let hom : chainGraph (![0, 0, 1] : Fin 3 → Fin 2) ![0, 1, 1] ![m, p, q] →g G :=
      ⟨f, fun h ↦ hSub_adj _ _ h⟩
    have hinj : Function.Injective hom := f.injective
    let seq1 : ℕ → V := fun r ↦
      if r ≤ s then f ((chainWalk hSub 1).getVert r)
      else f ((chainWalk hSub 1).getVert (t + (r - s - 1)))
    have hseq1_adj : ∀ r < p', G.Adj (seq1 r) (seq1 (r + 1)) := by
      intro r hr
      dsimp only [seq1]
      split_ifs with h1 h2 h2
      · exact hSub_adj _ _ ((chainWalk hSub 1).adj_getVert_succ (by omega))
      · obtain rfl : r = s := by omega
        simpa using hG_st
      · omega
      · have hstep := (chainWalk hSub 1).adj_getVert_succ (i := t + (r - s - 1)) (by omega)
        rw [show t + (r - s - 1) + 1 = t + (r + 1 - s - 1) by omega] at hstep
        exact hSub_adj _ _ hstep
    have hcw1_inj : ∀ a b, a ≤ p → b ≤ p →
        (chainWalk hSub 1).getVert a = (chainWalk hSub 1).getVert b → a = b := fun a b ha hb h ↦
      (chainWalk_isPath hSub 1 (by decide)).getVert_injOn
        (by rw [chainWalk_length]; simpa using ha) (by rw [chainWalk_length]; simpa using hb) h
    have hseq1_inj : ∀ r₁ r₂, r₁ ≤ p' → r₂ ≤ p' → seq1 r₁ = seq1 r₂ → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂ heq
      dsimp only [seq1] at heq
      split_ifs at heq with h1 h2 h2
      · exact hcw1_inj r₁ r₂ (by omega) (by omega) (f.injective heq)
      · have := hcw1_inj r₁ (t + (r₂ - s - 1)) (by omega) (by omega) (f.injective heq); omega
      · have := hcw1_inj (t + (r₁ - s - 1)) r₂ (by omega) (by omega) (f.injective heq); omega
      · have := hcw1_inj (t + (r₁ - s - 1)) (t + (r₂ - s - 1)) (by omega) (by omega)
          (f.injective heq)
        omega
    have hloop0 : (![0, 0, 1] : Fin 3 → Fin 2) 0 = ![0, 1, 1] 0 := by decide
    have hloop2 : (![0, 0, 1] : Fin 3 → Fin 2) 2 = ![0, 1, 1] 2 := by decide
    have hhom0 : hom (Sum.inl ((![0, 0, 1] : Fin 3 → Fin 2) 0)) = f (Sum.inl 0) := rfl
    have hhom2 : hom (Sum.inl ((![0, 0, 1] : Fin 3 → Fin 2) 2)) = f (Sum.inl 1) := rfl
    let w0 : G.Walk (f (Sum.inl 0)) (f (Sum.inl 0)) :=
      (((chainWalk hSub 0).copy rfl (congrArg Sum.inl hloop0.symm)).map hom).copy hhom0 hhom0
    let w1 : G.Walk (f (Sum.inl 0)) (f (Sum.inl 1)) :=
      (walkOfSeq seq1 p' hseq1_adj).copy
        (by simp only [seq1, Nat.zero_le, ↓reduceIte]; exact congrArg f (Walk.getVert_zero _))
        (by
          dsimp only [seq1]
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega), show t + (p' - s - 1) = p by omega,
            hcw1_end])
    let w2 : G.Walk (f (Sum.inl 1)) (f (Sum.inl 1)) :=
      (((chainWalk hSub 2).copy rfl (congrArg Sum.inl hloop2.symm)).map hom).copy hhom2 hhom2
    have hw0_len : w0.length = m := by
      simp only [w0, Walk.length_copy, Walk.length_map, chainWalk_length]; rfl
    have hw1_len : w1.length = p' := by simp [w1]
    have hw2_len : w2.length = q := by
      simp only [w2, Walk.length_copy, Walk.length_map, chainWalk_length]; rfl
    have hw0_get : ∀ k, w0.getVert k = f ((chainWalk hSub 0).getVert k) := fun k ↦ by
      simp only [w0, Walk.getVert_copy, Walk.getVert_map]; rfl
    have hw1_get : ∀ k ≤ p', w1.getVert k = seq1 k := fun k hk ↦ by
      simp only [w1, Walk.getVert_copy]
      exact walkOfSeq_getVert seq1 p' hseq1_adj hk
    have hw2_get : ∀ k, w2.getVert k = f ((chainWalk hSub 2).getVert k) := fun k ↦ by
      simp only [w2, Walk.getVert_copy, Walk.getVert_map]; rfl
    let bMap : Fin 2 ↪ V := ⟨fun b ↦ f (Sum.inl b), fun a b h ↦ Sum.inl.inj (f.injective h)⟩
    let walks : ∀ e : Fin 3, G.Walk (bMap (![0, 0, 1] e)) (bMap (![0, 1, 1] e)) := fun e ↦
      match e with
      | ⟨0, _⟩ => w0
      | ⟨1, _⟩ => w1
      | ⟨2, _⟩ => w2
    have hget_int : ∀ (e : Fin 3) (k : ℕ), 0 < k → k < ![m, p', q] e →
        ∃ z, (walks e).getVert k = f (Sum.inr ⟨e, z⟩) := by
      intro e k hk0 hkl
      rcases e with ⟨_ | _ | _ | _, he⟩
      · change k < m at hkl
        rw [show (walks ⟨0, he⟩).getVert k = w0.getVert k from rfl, hw0_get,
          chainWalk_getVert_of_pos_of_lt hSub 0 hk0 (by simpa using hkl)]
        exact ⟨⟨k - 1, by simp; omega⟩, rfl⟩
      · change k < p' at hkl
        rw [show (walks ⟨1, he⟩).getVert k = w1.getVert k from rfl, hw1_get k (le_of_lt hkl)]
        dsimp only [seq1]
        split_ifs with hks
        · rw [chainWalk_getVert_of_pos_of_lt hSub 1 hk0 (by simp; omega)]
          exact ⟨⟨k - 1, by simp; omega⟩, rfl⟩
        · rw [chainWalk_getVert_of_pos_of_lt hSub 1 (by omega) (by simp; omega)]
          exact ⟨⟨t + (k - s - 1) - 1, by simp; omega⟩, rfl⟩
      · change k < q at hkl
        rw [show (walks ⟨2, he⟩).getVert k = w2.getVert k from rfl, hw2_get,
          chainWalk_getVert_of_pos_of_lt hSub 2 hk0 (by simpa using hkl)]
        exact ⟨⟨k - 1, by simp; omega⟩, rfl⟩
      · omega
    have hCont : ContainsSubgraph G (dumbbellBicyclic m p' q) := by
      rw [dumbbellBicyclic_def]
      refine containsSubgraph_chainGraph_of_walks ![m, p', q] bMap walks
        (fun e ↦ by
          rcases e with ⟨_ | _ | _ | _, he⟩
          · exact hw0_len
          · exact hw1_len
          · exact hw2_len
          · omega)
        (fun e i j hi0 hil hj0 hjl heq ↦ by
          rcases e with ⟨_ | _ | _ | _, he⟩
          · change i < m at hil; change j < m at hjl
            have hcyc0 : w0.IsCycle :=
              walk_isCycle_copy ((chainWalk_isCycle hSub 0 hloop0).map hinj) hhom0
            exact isCycle_getVert_inj hcyc0 (by rw [hw0_len]; omega) (by rw [hw0_len]; omega) heq
          · change i < p' at hil; change j < p' at hjl
            rw [show (walks ⟨1, he⟩).getVert i = w1.getVert i from rfl,
              show (walks ⟨1, he⟩).getVert j = w1.getVert j from rfl,
              hw1_get i (le_of_lt hil), hw1_get j (le_of_lt hjl)] at heq
            exact hseq1_inj i j (le_of_lt hil) (le_of_lt hjl) heq
          · change i < q at hil; change j < q at hjl
            have hcyc2 : w2.IsCycle :=
              walk_isCycle_copy ((chainWalk_isCycle hSub 2 hloop2).map hinj) hhom2
            exact isCycle_getVert_inj hcyc2 (by rw [hw2_len]; omega) (by rw [hw2_len]; omega) heq
          · omega)
        (fun e i b hi0 hil heq ↦ by
          obtain ⟨_, h⟩ := hget_int e i hi0 hil
          rw [h] at heq
          exact absurd (f.injective heq) (by simp))
        (fun e₁ e₂ i j hne hi0 hil hj0 hjl heq ↦ by
          obtain ⟨_, h1⟩ := hget_int e₁ i hi0 hil
          obtain ⟨_, h2⟩ := hget_int e₂ j hj0 hjl
          rw [h1, h2] at heq
          exact hne (Sigma.mk.inj_iff.mp (Sum.inr.inj (f.injective heq))).1)
    exact hp_min p' (by omega) ⟨by omega, m, q, hm, hq, hCont⟩
  have hSub := isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩
  have hcw1_0 : (chainWalk hSub 1).getVert 0 = Sum.inl 0 := Walk.getVert_zero _
  have hcw1_p : (chainWalk hSub 1).getVert p = Sum.inl 1 :=
    (congrArg (chainWalk hSub 1).getVert (chainWalk_length hSub 1).symm).trans
      (Walk.getVert_length _)
  have hcw1_get : ∀ i : Fin (p - 1), (chainWalk hSub 1).getVert (i.1 + 1) = Sum.inr ⟨1, i⟩ := by
    intro i
    have hi := i.2
    exact (chainWalk_getVert_of_pos_of_lt hSub 1 (k := i.1 + 1) (by omega) (by simp; omega)).trans
      (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_sub_cancel i.1 1)))))
  rcases x with bx | ⟨ex, ix⟩ <;> rcases y with by_ | ⟨ey, jy⟩
  · fin_cases bx <;> fin_cases by_
    · exact (G.loopless.irrefl _ hGxy).elim
    · exact hno_P1_chord 0 p hp le_rfl (by rw [hcw1_0, hcw1_p]; exact hGxy)
        (by rw [hcw1_0, hcw1_p]; exact hnBxy)
    · exact hno_P1_chord 0 p hp le_rfl (by rw [hcw1_0, hcw1_p]; exact hGxy.symm)
        (by rw [hcw1_0, hcw1_p]; exact fun h ↦ hnBxy h.symm)
    · exact (G.loopless.irrefl _ hGxy).elim
  · fin_cases ey
    · exact hno_C0_chord hm hq f hf (Sum.inr ⟨0, jy⟩) (Sum.inl bx) hGxy.symm
        (fun h ↦ hnBxy h.symm) ⟨jy, rfl⟩
    · have hjy := jy.2; simp at hjy
      have hjyeq := hcw1_get jy
      fin_cases bx
      · exact hno_P1_chord 0 (jy.1 + 1) (by omega) (by omega)
          (by rw [hcw1_0, hjyeq]; exact hGxy) (by rw [hcw1_0, hjyeq]; exact hnBxy)
      · exact hno_P1_chord (jy.1 + 1) p (by omega) le_rfl
          (by rw [hcw1_p, hjyeq]; exact hGxy.symm)
          (by rw [hcw1_p, hjyeq]; exact fun h ↦ hnBxy h.symm)
    · exact hno_C2_chord (Sum.inr ⟨2, jy⟩) (Sum.inl bx) hGxy.symm (fun h ↦ hnBxy h.symm) ⟨jy, rfl⟩
  · fin_cases ex
    · exact hno_C0_chord hm hq f hf (Sum.inr ⟨0, ix⟩) (Sum.inl by_) hGxy hnBxy ⟨ix, rfl⟩
    · have hix := ix.2; simp at hix
      have hixeq := hcw1_get ix
      fin_cases by_
      · exact hno_P1_chord 0 (ix.1 + 1) (by omega) (by omega)
          (by rw [hcw1_0, hixeq]; exact hGxy.symm)
          (by rw [hcw1_0, hixeq]; exact fun h ↦ hnBxy h.symm)
      · exact hno_P1_chord (ix.1 + 1) p (by omega) le_rfl
          (by rw [hcw1_p, hixeq]; exact hGxy) (by rw [hcw1_p, hixeq]; exact hnBxy)
    · exact hno_C2_chord (Sum.inr ⟨2, ix⟩) (Sum.inl by_) hGxy hnBxy ⟨ix, rfl⟩
  · fin_cases ex
    · exact hno_C0_chord hm hq f hf (Sum.inr ⟨0, ix⟩) (Sum.inr ⟨ey, jy⟩) hGxy hnBxy ⟨ix, rfl⟩
    · fin_cases ey
      · exact hno_C0_chord hm hq f hf (Sum.inr ⟨0, jy⟩) (Sum.inr ⟨1, ix⟩) hGxy.symm
          (fun h ↦ hnBxy h.symm) ⟨jy, rfl⟩
      · have hix := ix.2; have hjy := jy.2; simp at hix hjy
        have hixeq := hcw1_get ix
        have hjyeq := hcw1_get jy
        rcases lt_trichotomy ix.1 jy.1 with hlt | heq | hgt'
        · exact hno_P1_chord (ix.1 + 1) (jy.1 + 1) (by omega) (by omega)
            (by rw [hixeq, hjyeq]; exact hGxy) (by rw [hixeq, hjyeq]; exact hnBxy)
        · exact (G.loopless.irrefl _ (by rw [Fin.ext heq] at hGxy; exact hGxy)).elim
        · exact hno_P1_chord (jy.1 + 1) (ix.1 + 1) (by omega) (by omega)
            (by rw [hixeq, hjyeq]; exact hGxy.symm)
            (by rw [hixeq, hjyeq]; exact fun h ↦ hnBxy h.symm)
      · exact hno_C2_chord (Sum.inr ⟨2, jy⟩) (Sum.inr ⟨1, ix⟩) hGxy.symm
          (fun h ↦ hnBxy h.symm) ⟨jy, rfl⟩
    · exact hno_C2_chord (Sum.inr ⟨2, ix⟩) (Sum.inr ⟨ey, jy⟩) hGxy hnBxy ⟨ix, rfl⟩

end MinimalBridgeInducedDumbbell

end Papers.arxiv_2304_06290
