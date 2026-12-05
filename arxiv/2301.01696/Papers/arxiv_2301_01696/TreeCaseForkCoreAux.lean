module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseForkObs
import Papers.arxiv_2301_01696.TreeCaseForkDefAPI

/-!
# Section 4.3 (`TreeCaseForkCoreAux`): Edge-Injectivity and 2-Block Fibre Lemmas

Helper lemmas factored out of `TreeCaseForkCore` for `forkCoreSpec_and_blocks`:
- `forkCore_edge_inj_aux`: linear 9-interval edge-injectivity classification on `T[C]`;
- `forkCore_numBlocks_aux`: every `forkQ` vertex has core-map fibre of cardinality `≤ 2`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

section ForkWitnessAux

/-- Linear 9-interval edge-injectivity classification for `forkCoreMap` on `T[C]`. -/
theorem forkCore_edge_inj_aux {T : Graph} {k a b : ℕ} {sources : List ℕ}
    {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hrA_0 : ∀ idx < 2 * (2 * k * (2 * k)),
      (raysA.getD idx []).getD 0 0 = sources.getD idx 0)
    (hrB_0 : ∀ idx < 2 * (2 * k * (2 * k)),
      (raysB.getD idx []).getD 0 0 = sources.getD idx 0)
    (hcv_s1 : ∀ v < 2 * k * (2 * k),
      coreVal (forkCoreMap k a b sources raysA raysB) (sources.getD (2 * v) 0) = forkV1 v)
    (hcv_s2 : ∀ v < 2 * k * (2 * k),
      coreVal (forkCoreMap k a b sources raysA raysB) (sources.getD (2 * v + 1) 0) = forkV2 v)
    (hcv_rA1 : ∀ v < 2 * k * (2 * k), ∀ t < a,
      coreVal (forkCoreMap k a b sources raysA raysB) ((raysA.getD (2 * v) []).getD (t + 1) 0) =
        if t + 1 < a then forkSInt k a v (t + 1) else forkMid k a b 0 v)
    (hcv_rB1 : ∀ v < 2 * k * (2 * k), ∀ t < b,
      coreVal (forkCoreMap k a b sources raysA raysB) ((raysB.getD (2 * v) []).getD (t + 1) 0) =
        if t + 1 < b then forkMInt k a b v (t + 1) else forkMid k a b 1 v)
    (hcv_rA2 : ∀ v < 2 * k * (2 * k), ∀ t < a,
      coreVal (forkCoreMap k a b sources raysA raysB)
        ((raysA.getD (2 * v + 1) []).getD (t + 1) 0) =
        if t + 1 < a then forkBInt k a b v (t + 1) else forkV1 v)
    (hcv_rB2 : ∀ v < 2 * k * (2 * k), ∀ t < b,
      coreVal (forkCoreMap k a b sources raysA raysB)
        ((raysB.getD (2 * v + 1) []).getD (t + 1) 0) =
        if t + 1 < b then forkLInt k a b v (t + 1) else forkMid k a b 2 v)
    (hedge_C_cases : ∀ x y, x ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) → T.toSimpleGraph.Adj x y →
      (∃ idx < 2 * (2 * k * (2 * k)), ∃ t < a,
        (x = (raysA.getD idx []).getD t 0 ∧ y = (raysA.getD idx []).getD (t + 1) 0) ∨
        (x = (raysA.getD idx []).getD (t + 1) 0 ∧ y = (raysA.getD idx []).getD t 0)) ∨
      (∃ idx < 2 * (2 * k * (2 * k)), ∃ t < b,
        (x = (raysB.getD idx []).getD t 0 ∧ y = (raysB.getD idx []).getD (t + 1) 0) ∨
        (x = (raysB.getD idx []).getD (t + 1) 0 ∧ y = (raysB.getD idx []).getD t 0))) :
    ∀ u₁ v₁ u₂ v₂,
      u₁ ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      v₁ ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      u₂ ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      v₂ ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj u₁ v₁ → T.toSimpleGraph.Adj u₂ v₂ →
      ordPair (coreVal (forkCoreMap k a b sources raysA raysB) u₁)
        (coreVal (forkCoreMap k a b sources raysA raysB) v₁) =
      ordPair (coreVal (forkCoreMap k a b sources raysA raysB) u₂)
        (coreVal (forkCoreMap k a b sources raysA raysB) v₂) →
      ordPair u₁ v₁ = ordPair u₂ v₂ := by
  set N := 2 * k * (2 * k) with hN
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  have hk := hw.hk
  have ha := hw.ha
  have hab := hw.hab
  have hb : 1 ≤ b := le_trans ha hab
  have hNa : (2 * k * (2 * k)) * (a - 1) = N * (a - 1) := by rw [hN]
  have hNb : (2 * k * (2 * k)) * (b - 1) = N * (b - 1) := by rw [hN]
  have h2a : 2 * (2 * k * (2 * k)) * (a - 1) = N * (a - 1) + N * (a - 1) := by rw [hN]; ring
  have h2b : 2 * (2 * k * (2 * k)) * (b - 1) = N * (b - 1) + N * (b - 1) := by rw [hN]; ring
  have h2Na : 2 * N * (a - 1) = N * (a - 1) + N * (a - 1) := by ring
  have h2Nb : 2 * N * (b - 1) = N * (b - 1) + N * (b - 1) := by ring
  intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2 hord
  have hord_sym : ∀ {x y : ℕ}, ordPair x y = ordPair y x := fun {x y} => by
    simp only [ordPair_def]; split_ifs <;> first | rfl | (ext <;> omega)
  have hord_lt : ∀ {x y : ℕ}, x < y → ordPair x y = (x, y) := fun {x y} h => by
    simp only [ordPair_def]; simp [h]
  have hord_gt : ∀ {x y : ℕ}, y < x → ordPair x y = (y, x) := fun {x y} h => by
    simp only [ordPair_def]; simp [Nat.not_lt_of_gt h]
  let B0 := 2 * N
  let B1 := B0 + N * (a - 1)
  let B2 := B1 + N * (b - 1)
  let B3 := B2 + N * (a - 1)
  let B4 := B3 + N * (b - 1)
  let knd (p : ℕ × ℕ) : ℕ :=
    if p.2 < B0 then 0
    else if p.2 < B1 then 1
    else if p.2 < B2 then 2
    else if p.2 < B3 then if p.1 < B0 ∧ p.1 % 2 = 0 then 3 else 4
    else if p.2 < B4 then 5
    else 6 + (p.2 - B4) % 3
  have hcv_A1_t : ∀ v (hv : v < N) t (ht : t < a),
      coreVal coreMap ((raysA.getD (2 * v) []).getD t 0) =
        if t = 0 then forkV1 v else forkSInt k a v t := fun v hv t ht => by
    split_ifs with ht0
    · subst ht0; rw [hrA_0 (2 * v) (by omega), hcv_s1 v hv]
    · have := hcv_rA1 v hv (t - 1) (by omega)
      simpa only [show t - 1 + 1 = t by omega, ht, ↓reduceIte] using this
  have hcv_B1_t : ∀ v (hv : v < N) t (ht : t < b),
      coreVal coreMap ((raysB.getD (2 * v) []).getD t 0) =
        if t = 0 then forkV1 v else forkMInt k a b v t := fun v hv t ht => by
    split_ifs with ht0
    · subst ht0; rw [hrB_0 (2 * v) (by omega), hcv_s1 v hv]
    · have := hcv_rB1 v hv (t - 1) (by omega)
      simpa only [show t - 1 + 1 = t by omega, ht, ↓reduceIte] using this
  have hcv_A2_t : ∀ v (hv : v < N) t (ht : t < a),
      coreVal coreMap ((raysA.getD (2 * v + 1) []).getD t 0) =
        if t = 0 then forkV2 v else forkBInt k a b v t := fun v hv t ht => by
    split_ifs with ht0
    · subst ht0; rw [hrA_0 (2 * v + 1) (by omega), hcv_s2 v hv]
    · have := hcv_rA2 v hv (t - 1) (by omega)
      simpa only [show t - 1 + 1 = t by omega, ht, ↓reduceIte] using this
  have hcv_B2_t : ∀ v (hv : v < N) t (ht : t < b),
      coreVal coreMap ((raysB.getD (2 * v + 1) []).getD t 0) =
        if t = 0 then forkV2 v else forkLInt k a b v t := fun v hv t ht => by
    split_ifs with ht0
    · subst ht0; rw [hrB_0 (2 * v + 1) (by omega), hcv_s2 v hv]
    · have := hcv_rB2 v hv (t - 1) (by omega)
      simpa only [show t - 1 + 1 = t by omega, ht, ↓reduceIte] using this
  have hmid_rem : ∀ c (hc : c < 3) v, (forkMid k a b c v - B4) % 3 = c := fun c hc v => by
    rw [forkMid_eq hc]
    have hsub : 2 * (2 * k * (2 * k)) + 2 * (2 * k * (2 * k)) * (a - 1) +
        2 * (2 * k * (2 * k)) * (b - 1) + 3 * min v (hexWallNbr k v ⟨c, hc⟩) + c - B4 =
        3 * min v (hexWallNbr k v ⟨c, hc⟩) + c := by
      dsimp only [B4, B3, B2, B1, B0]; omega
    rw [hsub]; omega
  have hclass : ∀ u w, u ∈ C → w ∈ C → T.toSimpleGraph.Adj u w →
      let P := ordPair (coreVal coreMap u) (coreVal coreMap w)
      (knd P = 0 ∧ ∃ v < N, P.1 = forkV1 v ∧
        ordPair u w = ordPair ((raysA.getD (2 * v + 1) []).getD 0 0)
          ((raysA.getD (2 * v + 1) []).getD 1 0)) ∨
      (knd P = 1 ∧ ∃ v < N, ∃ t < a, t + 1 < a ∧ P.2 = forkSInt k a v (t + 1) ∧
        ordPair u w = ordPair ((raysA.getD (2 * v) []).getD t 0)
          ((raysA.getD (2 * v) []).getD (t + 1) 0)) ∨
      (knd P = 2 ∧ ∃ v < N, ∃ t < b, t + 1 < b ∧ P.2 = forkMInt k a b v (t + 1) ∧
        ordPair u w = ordPair ((raysB.getD (2 * v) []).getD t 0)
          ((raysB.getD (2 * v) []).getD (t + 1) 0)) ∨
      (knd P = 3 ∧ ∃ v < N, P.1 = forkV1 v ∧
        ordPair u w = ordPair ((raysA.getD (2 * v + 1) []).getD (a - 1) 0)
          ((raysA.getD (2 * v + 1) []).getD a 0)) ∨
      (knd P = 4 ∧ ∃ v < N, ∃ t < a, t + 1 < a ∧ P.2 = forkBInt k a b v (t + 1) ∧
        ordPair u w = ordPair ((raysA.getD (2 * v + 1) []).getD t 0)
          ((raysA.getD (2 * v + 1) []).getD (t + 1) 0)) ∨
      (knd P = 5 ∧ ∃ v < N, ∃ t < b, t + 1 < b ∧ P.2 = forkLInt k a b v (t + 1) ∧
        ordPair u w = ordPair ((raysB.getD (2 * v + 1) []).getD t 0)
          ((raysB.getD (2 * v + 1) []).getD (t + 1) 0)) ∨
      (knd P = 6 ∧ ∃ v < N,
        P.1 = (if a = 1 then forkV1 v else forkSInt k a v (a - 1)) ∧
        ordPair u w = ordPair ((raysA.getD (2 * v) []).getD (a - 1) 0)
          ((raysA.getD (2 * v) []).getD a 0)) ∨
      (knd P = 7 ∧ ∃ v < N,
        P.1 = (if b = 1 then forkV1 v else forkMInt k a b v (b - 1)) ∧
        ordPair u w = ordPair ((raysB.getD (2 * v) []).getD (b - 1) 0)
          ((raysB.getD (2 * v) []).getD b 0)) ∨
      (knd P = 8 ∧ ∃ v < N,
        P.1 = (if b = 1 then forkV2 v else forkLInt k a b v (b - 1)) ∧
        ordPair u w = ordPair ((raysB.getD (2 * v + 1) []).getD (b - 1) 0)
          ((raysB.getD (2 * v + 1) []).getD b 0)) := by
    intro u w hu hw' huw
    have hstep_cls : ∀ x y, ordPair u w = ordPair x y →
        ordPair (coreVal coreMap u) (coreVal coreMap w) =
          ordPair (coreVal coreMap x) (coreVal coreMap y) := fun x y h => by
      rcases ordPair_eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hord_sym
    rcases hedge_C_cases u w hu hw' huw with ⟨idx, hidx, t, ht, hdir⟩ | ⟨idx, hidx, t, ht, hdir⟩
    · rcases Nat.even_or_odd' idx with ⟨v, rfl | rfl⟩
      · have heq_uw : ordPair u w = ordPair ((raysA.getD (2 * v) []).getD t 0)
            ((raysA.getD (2 * v) []).getD (t + 1) 0) := by
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hord_sym]
        have hP := hstep_cls _ _ heq_uw
        rw [hcv_A1_t v (by omega) t ht, hcv_rA1 v (by omega) t ht] at hP
        by_cases ht1 : t + 1 < a
        · simp only [ht1, ↓reduceIte] at hP
          have hlo_lt : (if t = 0 then forkV1 v else forkSInt k a v t) <
              forkSInt k a v (t + 1) := by
            split_ifs with ht0
            · have := forkV1_lt (k := k) (by omega : v < 2 * k * (2 * k))
              have := (forkSInt_bounds (k := k) (v := v) (by omega) (by omega) ht1).1; omega
            · simp only [forkSInt_def]; omega
          rw [hord_lt hlo_lt] at hP
          have hSb := forkSInt_bounds (k := k) (by omega : v < 2 * k * (2 * k)) (by omega) ht1
          right; left; refine ⟨?_, v, by omega, t, ht, ht1, by rw [hP], heq_uw⟩
          rw [hP]; dsimp only [knd, B0, B1]; split_ifs <;> omega
        · have hte : t = a - 1 := by omega
          subst hte
          simp only [ht1, ↓reduceIte] at hP
          have hlo_lt : (if a - 1 = 0 then forkV1 v else forkSInt k a v (a - 1)) <
              forkMid k a b 0 v := by
            have hM := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v)
            split_ifs with ha1
            · have := forkV1_lt (k := k) (by omega : v < 2 * k * (2 * k)); omega
            · have := (forkSInt_bounds (k := k) (v := v) (by omega) (by omega) ht).2; omega
          rw [hord_lt hlo_lt] at hP
          have hM := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v)
          right; right; right; right; right; right; left
          refine ⟨?_, v, by omega, ?_, by simpa [show a - 1 + 1 = a by omega] using heq_uw⟩
          · rw [hP]; dsimp only [knd]
            simp only [show ¬forkMid k a b 0 v < B0 by dsimp only [B0]; omega,
              show ¬forkMid k a b 0 v < B1 by dsimp only [B0, B1]; omega,
              show ¬forkMid k a b 0 v < B2 by dsimp only [B0, B1, B2]; omega,
              show ¬forkMid k a b 0 v < B3 by dsimp only [B0, B1, B2, B3]; omega,
              show ¬forkMid k a b 0 v < B4 by dsimp only [B0, B1, B2, B3, B4]; omega,
              ↓reduceIte, hmid_rem 0 (by omega) v]
          · rw [hP]; dsimp only; by_cases ha1 : a = 1 <;> simp [ha1, show a - 1 = 0 ↔
              a = 1 by omega]
      · have heq_uw : ordPair u w = ordPair ((raysA.getD (2 * v + 1) []).getD t 0)
            ((raysA.getD (2 * v + 1) []).getD (t + 1) 0) := by
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hord_sym]
        have hP := hstep_cls _ _ heq_uw
        rw [hcv_A2_t v (by omega) t ht, hcv_rA2 v (by omega) t ht] at hP
        by_cases ht1 : t + 1 < a
        · simp only [ht1, ↓reduceIte] at hP
          have hlo_lt : (if t = 0 then forkV2 v else forkBInt k a b v t) <
              forkBInt k a b v (t + 1) := by
            split_ifs with ht0
            · have := forkV2_lt (k := k) (by omega : v < 2 * k * (2 * k))
              have := (forkBInt_bounds (k := k) (b := b) (v := v) (by omega) (by omega) ht1).1
              omega
            · simp only [forkBInt_def]; omega
          rw [hord_lt hlo_lt] at hP
          have hBb := forkBInt_bounds (k := k) (b := b) (by omega : v < 2 * k * (2 * k))
            (by omega) ht1
          right; right; right; right; left
          refine ⟨?_, v, by omega, t, ht, ht1, by rw [hP], heq_uw⟩
          have hnot_ev : ¬((if t = 0 then forkV2 v else forkBInt k a b v t) < B0 ∧
              (if t = 0 then forkV2 v else forkBInt k a b v t) % 2 = 0) := by
            rintro ⟨hlt, hev⟩; split_ifs at hlt hev with ht0
            · simp only [forkV2_def] at hev; omega
            · have := (forkBInt_bounds (k := k) (b := b) (by omega : v < 2 * k * (2 * k))
                (by omega) ht).1
              dsimp only [B0] at hlt; omega
          rw [hP]; dsimp only [knd]
          simp only [show ¬forkBInt k a b v (t + 1) < B0 by dsimp only [B0]; omega,
            show ¬forkBInt k a b v (t + 1) < B1 by dsimp only [B0, B1]; omega,
            show ¬forkBInt k a b v (t + 1) < B2 by dsimp only [B0, B1, B2]; omega,
            show forkBInt k a b v (t + 1) < B3 by dsimp only [B0, B1, B2, B3]; omega,
            hnot_ev, ↓reduceIte]
        · have hte : t = a - 1 := by omega
          subst hte
          simp only [ht1, ↓reduceIte] at hP
          have hhi_gt : forkV1 v < (if a - 1 = 0 then forkV2 v else forkBInt k a b v (a - 1)) := by
            split_ifs with ha1
            · simp only [forkV1_def, forkV2_def]; omega
            · have := forkV1_lt (k := k) (by omega : v < 2 * k * (2 * k))
              have := (forkBInt_bounds (k := k) (b := b) (v := v) (by omega) (by omega) ht).1
              omega
          rw [hord_gt hhi_gt] at hP
          by_cases ha1 : a = 1
          · left
            refine ⟨?_, v, by omega, by rw [hP], ?_⟩
            · rw [hP]; simp only [show a - 1 = 0 by omega, ↓reduceIte, knd, B0]
              have := forkV2_lt (k := k) (by omega : v < 2 * k * (2 * k))
              simp only [show forkV2 v < 2 * N by omega, ↓reduceIte]
            · simpa [ha1] using heq_uw
          · right; right; right; left
            have hBb := forkBInt_bounds (k := k) (b := b) (by omega : v < 2 * k * (2 * k))
              (by omega : 1 ≤ a - 1) ht
            refine ⟨?_, v, by omega, by rw [hP],
              by simpa [show a - 1 + 1 = a by omega] using heq_uw⟩
            rw [hP]; simp only [show ¬(a - 1 = 0) by omega, ↓reduceIte, knd, B0, B1, B2, B3]
            have hV1 := forkV1_lt (k := k) (by omega : v < 2 * k * (2 * k))
            have hV1_ev : forkV1 v % 2 = 0 := by simp only [forkV1_def]; omega
            split_ifs <;> omega
    · rcases Nat.even_or_odd' idx with ⟨v, rfl | rfl⟩
      · have heq_uw : ordPair u w = ordPair ((raysB.getD (2 * v) []).getD t 0)
            ((raysB.getD (2 * v) []).getD (t + 1) 0) := by
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hord_sym]
        have hP := hstep_cls _ _ heq_uw
        rw [hcv_B1_t v (by omega) t ht, hcv_rB1 v (by omega) t ht] at hP
        by_cases ht1 : t + 1 < b
        · simp only [ht1, ↓reduceIte] at hP
          have hlo_lt : (if t = 0 then forkV1 v else forkMInt k a b v t) <
              forkMInt k a b v (t + 1) := by
            split_ifs with ht0
            · have := forkV1_lt (k := k) (by omega : v < 2 * k * (2 * k))
              have := (forkMInt_bounds (k := k) (a := a) (v := v) (by omega) (by omega) ht1).1
              omega
            · simp only [forkMInt_def]; omega
          rw [hord_lt hlo_lt] at hP
          have hMb := forkMInt_bounds (k := k) (a := a) (by omega : v < 2 * k * (2 * k))
            (by omega) ht1
          right; right; left; refine ⟨?_, v, by omega, t, ht, ht1, by rw [hP], heq_uw⟩
          rw [hP]; dsimp only [knd, B0, B1, B2]; split_ifs <;> omega
        · have hte : t = b - 1 := by omega
          subst hte
          simp only [ht1, ↓reduceIte] at hP
          have hlo_lt : (if b - 1 = 0 then forkV1 v else forkMInt k a b v (b - 1)) <
              forkMid k a b 1 v := by
            have hM := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v)
            split_ifs with hb1
            · have := forkV1_lt (k := k) (by omega : v < 2 * k * (2 * k)); omega
            · have := (forkMInt_bounds (k := k) (a := a) (v := v) (by omega) (by omega) ht).2
              omega
          rw [hord_lt hlo_lt] at hP
          have hM := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v)
          right; right; right; right; right; right; right; left
          refine ⟨?_, v, by omega, ?_, by simpa [show b - 1 + 1 = b by omega] using heq_uw⟩
          · rw [hP]; dsimp only [knd]
            simp only [show ¬forkMid k a b 1 v < B0 by dsimp only [B0]; omega,
              show ¬forkMid k a b 1 v < B1 by dsimp only [B0, B1]; omega,
              show ¬forkMid k a b 1 v < B2 by dsimp only [B0, B1, B2]; omega,
              show ¬forkMid k a b 1 v < B3 by dsimp only [B0, B1, B2, B3]; omega,
              show ¬forkMid k a b 1 v < B4 by dsimp only [B0, B1, B2, B3, B4]; omega,
              ↓reduceIte, hmid_rem 1 (by omega) v]
          · rw [hP]; dsimp only; by_cases hb1 : b = 1 <;> simp [hb1, show b - 1 = 0 ↔
              b = 1 by omega]
      · have heq_uw : ordPair u w = ordPair ((raysB.getD (2 * v + 1) []).getD t 0)
            ((raysB.getD (2 * v + 1) []).getD (t + 1) 0) := by
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hord_sym]
        have hP := hstep_cls _ _ heq_uw
        rw [hcv_B2_t v (by omega) t ht, hcv_rB2 v (by omega) t ht] at hP
        by_cases ht1 : t + 1 < b
        · simp only [ht1, ↓reduceIte] at hP
          have hlo_lt : (if t = 0 then forkV2 v else forkLInt k a b v t) <
              forkLInt k a b v (t + 1) := by
            split_ifs with ht0
            · have := forkV2_lt (k := k) (by omega : v < 2 * k * (2 * k))
              have := (forkLInt_bounds (k := k) (a := a) (v := v) (by omega) (by omega) ht1).1
              omega
            · simp only [forkLInt_def]; omega
          rw [hord_lt hlo_lt] at hP
          have hLb := forkLInt_bounds (k := k) (a := a) (by omega : v < 2 * k * (2 * k))
            (by omega) ht1
          right; right; right; right; right; left
          refine ⟨?_, v, by omega, t, ht, ht1, by rw [hP], heq_uw⟩
          rw [hP]; dsimp only [knd, B0, B1, B2, B3, B4]; split_ifs <;> omega
        · have hte : t = b - 1 := by omega
          subst hte
          simp only [ht1, ↓reduceIte] at hP
          have hlo_lt : (if b - 1 = 0 then forkV2 v else forkLInt k a b v (b - 1)) <
              forkMid k a b 2 v := by
            have hM := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v)
            split_ifs with hb1
            · have := forkV2_lt (k := k) (by omega : v < 2 * k * (2 * k)); omega
            · have := (forkLInt_bounds (k := k) (a := a) (v := v) (by omega) (by omega) ht).2
              omega
          rw [hord_lt hlo_lt] at hP
          have hM := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v)
          right; right; right; right; right; right; right; right
          refine ⟨?_, v, by omega, ?_, by simpa [show b - 1 + 1 = b by omega] using heq_uw⟩
          · rw [hP]; dsimp only [knd]
            simp only [show ¬forkMid k a b 2 v < B0 by dsimp only [B0]; omega,
              show ¬forkMid k a b 2 v < B1 by dsimp only [B0, B1]; omega,
              show ¬forkMid k a b 2 v < B2 by dsimp only [B0, B1, B2]; omega,
              show ¬forkMid k a b 2 v < B3 by dsimp only [B0, B1, B2, B3]; omega,
              show ¬forkMid k a b 2 v < B4 by dsimp only [B0, B1, B2, B3, B4]; omega,
              ↓reduceIte, hmid_rem 2 (by omega) v]
          · rw [hP]; dsimp only; by_cases hb1 : b = 1 <;> simp [hb1, show b - 1 = 0 ↔
              b = 1 by omega]
  have hc1 := hclass u₁ v₁ hu₁ hv₁ h1
  have hc2 := hclass u₂ v₂ hu₂ hv₂ h2
  change ordPair (coreVal coreMap u₁) (coreVal coreMap v₁) =
    ordPair (coreVal coreMap u₂) (coreVal coreMap v₂) at hord
  rw [hord] at hc1
  rcases hc1 with ⟨hk1, d1⟩ | ⟨hk1, d1⟩ | ⟨hk1, d1⟩ | ⟨hk1, d1⟩ | ⟨hk1, d1⟩ |
      ⟨hk1, d1⟩ | ⟨hk1, d1⟩ | ⟨hk1, d1⟩ | ⟨hk1, d1⟩ <;>
    rcases hc2 with ⟨hk2, d2⟩ | ⟨hk2, d2⟩ | ⟨hk2, d2⟩ | ⟨hk2, d2⟩ | ⟨hk2, d2⟩ |
      ⟨hk2, d2⟩ | ⟨hk2, d2⟩ | ⟨hk2, d2⟩ | ⟨hk2, d2⟩
  all_goals try omega
  · rcases d1 with ⟨w₁, _, he₁, huw₁⟩; rcases d2 with ⟨w₂, _, he₂, huw₂⟩
    have he := he₁.symm.trans he₂; simp only [forkV1_def] at he
    have : w₁ = w₂ := by omega
    subst this; exact huw₁.trans huw₂.symm
  · rcases d1 with ⟨w₁, _, t₁, _, ht₁, he₁, huw₁⟩
    rcases d2 with ⟨w₂, _, t₂, _, ht₂, he₂, huw₂⟩
    obtain ⟨rfl, hte⟩ := forkSInt_inj (by omega) ht₁ (by omega) ht₂ (he₁.symm.trans he₂)
    have : t₁ = t₂ := by omega
    subst this; exact huw₁.trans huw₂.symm
  · rcases d1 with ⟨w₁, _, t₁, _, ht₁, he₁, huw₁⟩
    rcases d2 with ⟨w₂, _, t₂, _, ht₂, he₂, huw₂⟩
    obtain ⟨rfl, hte⟩ := forkMInt_inj (by omega) ht₁ (by omega) ht₂ (he₁.symm.trans he₂)
    have : t₁ = t₂ := by omega
    subst this; exact huw₁.trans huw₂.symm
  · rcases d1 with ⟨w₁, _, he₁, huw₁⟩; rcases d2 with ⟨w₂, _, he₂, huw₂⟩
    have he := he₁.symm.trans he₂; simp only [forkV1_def] at he
    have : w₁ = w₂ := by omega
    subst this; exact huw₁.trans huw₂.symm
  · rcases d1 with ⟨w₁, _, t₁, _, ht₁, he₁, huw₁⟩
    rcases d2 with ⟨w₂, _, t₂, _, ht₂, he₂, huw₂⟩
    obtain ⟨rfl, hte⟩ := forkBInt_inj (by omega) ht₁ (by omega) ht₂ (he₁.symm.trans he₂)
    have : t₁ = t₂ := by omega
    subst this; exact huw₁.trans huw₂.symm
  · rcases d1 with ⟨w₁, _, t₁, _, ht₁, he₁, huw₁⟩
    rcases d2 with ⟨w₂, _, t₂, _, ht₂, he₂, huw₂⟩
    obtain ⟨rfl, hte⟩ := forkLInt_inj (by omega) ht₁ (by omega) ht₂ (he₁.symm.trans he₂)
    have : t₁ = t₂ := by omega
    subst this; exact huw₁.trans huw₂.symm
  · rcases d1 with ⟨w₁, _, he₁, huw₁⟩; rcases d2 with ⟨w₂, _, he₂, huw₂⟩
    have he := he₁.symm.trans he₂
    split_ifs at he with ha1
    · simp only [forkV1_def] at he; have : w₁ = w₂ := by omega
      subst this; exact huw₁.trans huw₂.symm
    · obtain ⟨rfl, _⟩ := forkSInt_inj (by omega) (by omega) (by omega) (by omega) he
      exact huw₁.trans huw₂.symm
  · rcases d1 with ⟨w₁, _, he₁, huw₁⟩; rcases d2 with ⟨w₂, _, he₂, huw₂⟩
    have he := he₁.symm.trans he₂
    split_ifs at he with hb1
    · simp only [forkV1_def] at he; have : w₁ = w₂ := by omega
      subst this; exact huw₁.trans huw₂.symm
    · obtain ⟨rfl, _⟩ := forkMInt_inj (by omega) (by omega) (by omega) (by omega) he
      exact huw₁.trans huw₂.symm
  · rcases d1 with ⟨w₁, _, he₁, huw₁⟩; rcases d2 with ⟨w₂, _, he₂, huw₂⟩
    have he := he₁.symm.trans he₂
    split_ifs at he with hb1
    · simp only [forkV2_def] at he; have : w₁ = w₂ := by omega
      subst this; exact huw₁.trans huw₂.symm
    · obtain ⟨rfl, _⟩ := forkLInt_inj (by omega) (by omega) (by omega) (by omega) he
      exact huw₁.trans huw₂.symm

/-- Every vertex of `forkQ k a b` has fibre of cardinality `≤ 2` under `forkCoreMap`. -/
theorem forkCore_numBlocks_aux {T : Graph} {k a b : ℕ} {sources : List ℕ}
    {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hnodup : (coreVerts (forkCoreMap k a b sources raysA raysB)).Nodup)
    (hcv_s1 : ∀ v < 2 * k * (2 * k),
      coreVal (forkCoreMap k a b sources raysA raysB) (sources.getD (2 * v) 0) = forkV1 v)
    (hcv_s2 : ∀ v < 2 * k * (2 * k),
      coreVal (forkCoreMap k a b sources raysA raysB) (sources.getD (2 * v + 1) 0) = forkV2 v)
    (hcv_rA1 : ∀ v < 2 * k * (2 * k), ∀ t < a,
      coreVal (forkCoreMap k a b sources raysA raysB) ((raysA.getD (2 * v) []).getD (t + 1) 0) =
        if t + 1 < a then forkSInt k a v (t + 1) else forkMid k a b 0 v)
    (hcv_rB1 : ∀ v < 2 * k * (2 * k), ∀ t < b,
      coreVal (forkCoreMap k a b sources raysA raysB) ((raysB.getD (2 * v) []).getD (t + 1) 0) =
        if t + 1 < b then forkMInt k a b v (t + 1) else forkMid k a b 1 v)
    (hcv_rA2 : ∀ v < 2 * k * (2 * k), ∀ t < a,
      coreVal (forkCoreMap k a b sources raysA raysB)
        ((raysA.getD (2 * v + 1) []).getD (t + 1) 0) =
        if t + 1 < a then forkBInt k a b v (t + 1) else forkV1 v)
    (hcv_rB2 : ∀ v < 2 * k * (2 * k), ∀ t < b,
      coreVal (forkCoreMap k a b sources raysA raysB)
        ((raysB.getD (2 * v + 1) []).getD (t + 1) 0) =
        if t + 1 < b then forkLInt k a b v (t + 1) else forkMid k a b 2 v) :
    ∀ q : {v // v ∈ (forkQ k a b).vertices}, (coreFracture hspec).numBlocks q ≤ 2 := by
  set N := 2 * k * (2 * k) with hN
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  have hk := hw.hk
  have hNa : (2 * k * (2 * k)) * (a - 1) = N * (a - 1) := by rw [hN]
  have hNb : (2 * k * (2 * k)) * (b - 1) = N * (b - 1) := by rw [hN]
  have h2a : 2 * (2 * k * (2 * k)) * (a - 1) = N * (a - 1) + N * (a - 1) := by rw [hN]; ring
  have h2b : 2 * (2 * k * (2 * k)) * (b - 1) = N * (b - 1) + N * (b - 1) := by rw [hN]; ring
  have h2Na : 2 * N * (a - 1) = N * (a - 1) + N * (a - 1) := by ring
  have h2Nb : 2 * N * (b - 1) = N * (b - 1) + N * (b - 1) := by ring
  refine coreFracture_numBlocks_le hspec fun q _ => ?_
  have hval_rng : ∀ u ∈ C,
      (∃ v < N, coreVal coreMap u = forkV1 v ∧
        (u = sources.getD (2 * v) 0 ∨ u = (raysA.getD (2 * v + 1) []).getD a 0)) ∨
      (∃ v < N, coreVal coreMap u = forkV2 v ∧ u = sources.getD (2 * v + 1) 0) ∨
      (∃ v < N, ∃ t, 1 ≤ t ∧ t < a ∧ coreVal coreMap u = forkSInt k a v t ∧
        u = (raysA.getD (2 * v) []).getD t 0) ∨
      (∃ v < N, ∃ t, 1 ≤ t ∧ t < b ∧ coreVal coreMap u = forkMInt k a b v t ∧
        u = (raysB.getD (2 * v) []).getD t 0) ∨
      (∃ v < N, ∃ t, 1 ≤ t ∧ t < a ∧ coreVal coreMap u = forkBInt k a b v t ∧
        u = (raysA.getD (2 * v + 1) []).getD t 0) ∨
      (∃ v < N, ∃ t, 1 ≤ t ∧ t < b ∧ coreVal coreMap u = forkLInt k a b v t ∧
        u = (raysB.getD (2 * v + 1) []).getD t 0) ∨
      (∃ v < N, ∃ c < 3, coreVal coreMap u = forkMid k a b c v ∧
        u = (if c = 0 then (raysA.getD (2 * v) []).getD a 0
          else if c = 1 then (raysB.getD (2 * v) []).getD b 0
          else (raysB.getD (2 * v + 1) []).getD b 0)) := by
    intro u hu
    rcases (forkWitness_mem_coreVerts_iff hw u).mp hu with
      ⟨v, hv, rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩
    · exact Or.inl ⟨v, hv, hcv_s1 v hv, Or.inl rfl⟩
    · by_cases h1 : t + 1 < a
      · exact Or.inr (Or.inr (Or.inl ⟨v, hv, t + 1, by omega, h1,
          by rw [hcv_rA1 v hv t ht]; simp only [h1, ↓reduceIte], rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, 0, by omega,
          by rw [hcv_rA1 v hv t ht]; simp only [h1, ↓reduceIte],
          by simp only [↓reduceIte]; rw [show t + 1 = a by omega]⟩)))))
    · by_cases h1 : t + 1 < b
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, t + 1, by omega, h1,
          by rw [hcv_rB1 v hv t ht]; simp only [h1, ↓reduceIte], rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, 1, by omega,
          by rw [hcv_rB1 v hv t ht]; simp only [h1, ↓reduceIte],
          by simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; rw [show t + 1 = b by omega]⟩)))))
    · exact Or.inr (Or.inl ⟨v, hv, hcv_s2 v hv, rfl⟩)
    · by_cases h1 : t + 1 < a
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, t + 1, by omega, h1,
          by rw [hcv_rA2 v hv t ht]; simp only [h1, ↓reduceIte], rfl⟩))))
      · exact Or.inl ⟨v, hv, by rw [hcv_rA2 v hv t ht]; simp only [h1, ↓reduceIte],
          Or.inr (by rw [show t + 1 = a by omega])⟩
    · by_cases h1 : t + 1 < b
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, t + 1, by omega, h1,
          by rw [hcv_rB2 v hv t ht]; simp only [h1, ↓reduceIte], rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v, hv, 2, by omega,
          by rw [hcv_rB2 v hv t ht]; simp only [h1, ↓reduceIte],
          by simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
             rw [show t + 1 = b by omega]⟩)))))
  let tipOf (c v' : ℕ) : ℕ :=
    if c = 0 then (raysA.getD (2 * v') []).getD a 0
    else if c = 1 then (raysB.getD (2 * v') []).getD b 0
    else (raysB.getD (2 * v' + 1) []).getD b 0
  have hpair : ∀ u₁ u₂ u₃, u₁ ∈ C → u₂ ∈ C → u₃ ∈ C →
      coreVal coreMap u₁ = q → coreVal coreMap u₂ = q → coreVal coreMap u₃ = q →
      u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃ := by
    intro u₁ u₂ u₃ h1 h2 h3 e1 e2 e3
    have hbd : ∀ u ∈ C, coreVal coreMap u = q →
        (q < 2 * N ∧ q % 2 = 0 →
          u = sources.getD (2 * (q / 2)) 0 ∨ u = (raysA.getD (2 * (q / 2) + 1) []).getD a 0) ∧
        (q < 2 * N ∧ q % 2 = 1 → u = sources.getD (2 * (q / 2) + 1) 0) ∧
        (2 * N ≤ q ∧ q < 2 * N + N * (a - 1) →
          ∃ v < N, ∃ t, 1 ≤ t ∧ t < a ∧ q = forkSInt k a v t ∧
            u = (raysA.getD (2 * v) []).getD t 0) ∧
        (2 * N + N * (a - 1) ≤ q ∧ q < 2 * N + N * (a - 1) + N * (b - 1) →
          ∃ v < N, ∃ t, 1 ≤ t ∧ t < b ∧ q = forkMInt k a b v t ∧
            u = (raysB.getD (2 * v) []).getD t 0) ∧
        (2 * N + N * (a - 1) + N * (b - 1) ≤ q ∧ q < 2 * N + 2 * N * (a - 1) + N * (b - 1) →
          ∃ v < N, ∃ t, 1 ≤ t ∧ t < a ∧ q = forkBInt k a b v t ∧
            u = (raysA.getD (2 * v + 1) []).getD t 0) ∧
        (2 * N + 2 * N * (a - 1) + N * (b - 1) ≤ q ∧ q < 2 * N + 2 * N * (a - 1) + 2 * N * (b - 1) →
          ∃ v < N, ∃ t, 1 ≤ t ∧ t < b ∧ q = forkLInt k a b v t ∧
            u = (raysB.getD (2 * v + 1) []).getD t 0) ∧
        (2 * N + 2 * N * (a - 1) + 2 * N * (b - 1) ≤ q →
          ∃ v < N, ∃ c < 3, q = forkMid k a b c v ∧ u = tipOf c v) := by
      intro u hu hcu
      rcases hval_rng u hu with ⟨v, hv, hcv, hmem⟩ | ⟨v, hv, hcv, hmem⟩ |
          ⟨v, hv, t, ht1, ht2, hcv, hmem⟩ | ⟨v, hv, t, ht1, ht2, hcv, hmem⟩ |
          ⟨v, hv, t, ht1, ht2, hcv, hmem⟩ | ⟨v, hv, t, ht1, ht2, hcv, hmem⟩ |
          ⟨v, hv, c, hc, hcv, hmem⟩
      · rw [hcu] at hcv; have := forkV1_lt hv
        refine ⟨fun _ => ?_, fun h => by simp only [forkV1_def] at hcv; omega,
          fun _ => by omega, fun _ => by omega, fun _ => by omega,
          fun _ => by omega, fun _ => by omega⟩
        have hvq : v = q / 2 := by simp only [forkV1_def] at hcv; omega
        rwa [← hvq]
      · rw [hcu] at hcv; have := forkV2_lt hv
        refine ⟨fun h => by simp only [forkV2_def] at hcv; omega, fun _ => ?_,
          fun _ => by omega, fun _ => by omega, fun _ => by omega,
          fun _ => by omega, fun _ => by omega⟩
        have hvq : v = q / 2 := by simp only [forkV2_def] at hcv; omega
        rwa [← hvq]
      · rw [hcu] at hcv; have := forkSInt_bounds hv ht1 ht2
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => ⟨v, hv, t, ht1, ht2, hcv, hmem⟩,
          fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
      · rw [hcu] at hcv; have := forkMInt_bounds (a := a) hv ht1 ht2
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega,
          fun _ => ⟨v, hv, t, ht1, ht2, hcv, hmem⟩,
          fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
      · rw [hcu] at hcv; have := forkBInt_bounds (b := b) hv ht1 ht2
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
          fun _ => ⟨v, hv, t, ht1, ht2, hcv, hmem⟩,
          fun _ => by omega, fun _ => by omega⟩
      · rw [hcu] at hcv; have := forkLInt_bounds (a := a) hv ht1 ht2
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
          fun _ => by omega, fun _ => ⟨v, hv, t, ht1, ht2, hcv, hmem⟩, fun _ => by omega⟩
      · rw [hcu] at hcv; have := forkMid_ge (k := k) (a := a) (b := b) (c := c) (v := v)
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
          fun _ => by omega, fun _ => by omega, fun _ => ⟨v, hv, c, hc, hcv, hmem⟩⟩
    have b1 := hbd u₁ h1 e1; have b2 := hbd u₂ h2 e2; have b3 := hbd u₃ h3 e3
    by_cases h0 : q < 2 * N
    · by_cases hp : q % 2 = 0
      · rcases b1.1 ⟨h0, hp⟩ with rfl | rfl <;> rcases b2.1 ⟨h0, hp⟩ with h | h <;>
          rcases b3.1 ⟨h0, hp⟩ with h' | h' <;> simp [h, h']
      · exact Or.inl ((b1.2.1 ⟨h0, by omega⟩).trans (b2.2.1 ⟨h0, by omega⟩).symm)
    · by_cases h1' : q < 2 * N + N * (a - 1)
      · obtain ⟨v₁, _, t₁, ht11, ht12, hq1, rfl⟩ := b1.2.2.1 ⟨by omega, h1'⟩
        obtain ⟨v₂, _, t₂, ht21, ht22, hq2, rfl⟩ := b2.2.2.1 ⟨by omega, h1'⟩
        obtain ⟨rfl, rfl⟩ := forkSInt_inj ht11 ht12 ht21 ht22 (hq1.symm.trans hq2); exact Or.inl rfl
      · by_cases h2' : q < 2 * N + N * (a - 1) + N * (b - 1)
        · obtain ⟨v₁, _, t₁, ht11, ht12, hq1, rfl⟩ := b1.2.2.2.1 ⟨by omega, h2'⟩
          obtain ⟨v₂, _, t₂, ht21, ht22, hq2, rfl⟩ := b2.2.2.2.1 ⟨by omega, h2'⟩
          obtain ⟨rfl, rfl⟩ :=
            forkMInt_inj ht11 ht12 ht21 ht22 (hq1.symm.trans hq2); exact Or.inl rfl
        · by_cases h3' : q < 2 * N + 2 * N * (a - 1) + N * (b - 1)
          · obtain ⟨v₁, _, t₁, ht11, ht12, hq1, rfl⟩ := b1.2.2.2.2.1 ⟨by omega, h3'⟩
            obtain ⟨v₂, _, t₂, ht21, ht22, hq2, rfl⟩ := b2.2.2.2.2.1 ⟨by omega, h3'⟩
            obtain ⟨rfl, rfl⟩ :=
              forkBInt_inj ht11 ht12 ht21 ht22 (hq1.symm.trans hq2); exact Or.inl rfl
          · by_cases h4' : q < 2 * N + 2 * N * (a - 1) + 2 * N * (b - 1)
            · obtain ⟨v₁, _, t₁, ht11, ht12, hq1, rfl⟩ := b1.2.2.2.2.2.1 ⟨by omega, h4'⟩
              obtain ⟨v₂, _, t₂, ht21, ht22, hq2, rfl⟩ := b2.2.2.2.2.2.1 ⟨by omega, h4'⟩
              obtain ⟨rfl, rfl⟩ :=
                forkLInt_inj ht11 ht12 ht21 ht22 (hq1.symm.trans hq2); exact Or.inl rfl
            · obtain ⟨v₁, hv₁, c₁, hc₁, hq1, rfl⟩ := b1.2.2.2.2.2.2 (by omega)
              obtain ⟨v₂, hv₂, c₂, hc₂, hq2, rfl⟩ := b2.2.2.2.2.2.2 (by omega)
              obtain ⟨v₃, hv₃, c₃, hc₃, hq3, rfl⟩ := b3.2.2.2.2.2.2 (by omega)
              obtain ⟨rfl, rfl | rfl⟩ := (forkMid_eq_iff hk hv₁ hv₂ hc₁ hc₂).mp (hq1.symm.trans hq2)
              · exact Or.inl rfl
              · obtain ⟨rfl, rfl | rfl⟩ :=
                  (forkMid_eq_iff hk hv₃ hv₂ hc₃ hc₂).mp (hq3.symm.trans hq2)
                · exact Or.inr (Or.inr rfl)
                · exact Or.inr (Or.inl rfl)
  by_contra hgt
  set fl := C.filter fun u => decide (coreVal coreMap u = q)
  have hnd : fl.Nodup := hnodup.filter _
  have hge3 : 3 ≤ fl.length := by omega
  have hm0 := List.mem_filter.mp (List.getElem_mem (show 0 < fl.length by omega))
  have hm1 := List.mem_filter.mp (List.getElem_mem (show 1 < fl.length by omega))
  have hm2 := List.mem_filter.mp (List.getElem_mem (show 2 < fl.length by omega))
  rcases hpair _ _ _ hm0.1 hm1.1 hm2.1 (decide_eq_true_eq.mp hm0.2)
      (decide_eq_true_eq.mp hm1.2) (decide_eq_true_eq.mp hm2.2) with h | h | h <;>
    have := hnd.getElem_inj_iff.mp h <;> omega

end ForkWitnessAux

end Papers.arxiv_2301_01696
