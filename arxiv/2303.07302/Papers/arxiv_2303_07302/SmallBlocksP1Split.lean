module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07302.SmallBlocksP1Base

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Bipartite `H_top × H_bot` Reduction, Reduced-Schubert Cells, and Pair-Swap Symmetries

This module builds on `SmallBlocksP1Base` to provide the algebraic reduction common to all three
`8`-qubit Problem 1 proofs (`grid2x4Pair ≤ 7`, `grid2x4DiagPair ≤ 6`,
`alteredGridDiagTurnPair ≤ 6`):

- `SplitSpec` and `SplitSpec.hCircuit`: depth-`2` bipartite CNOT circuits realizing the
  `16 × 16 = 256`-element abelian group `H_top × H_bot` on both `C_4 ⊔ C_4` and `K_4 ⊔ K_4`.
- `applyH8`, `applyH8_applyH8`, `SplitSpec.hCircuit_applyH8`, and
  `SplitSpec.solvesP1At_of_orbit_witness`: kernel-reflection bridge for `H_top × H_bot` orbits.
- `IsReducedRCEF8` and `exists_h_reduce_rcef8`: exact in-place reduction of every `IsRCEF8`
  matrix into one of `14,571` reduced Schubert cells without re-computing RCEF.
- `subMask` and `mem_subMask_iff`: exact bitmask enumeration of allowed and killed row values.
- `pairSwap8`, `rcef8_pair_swap_pivot`, and `rcef8_pair_swap_nonpiv`: zero-RCEF pair-swap
  automorphisms for `grid2x4DiagPair`.
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## Bipartite `H_top × H_bot` Subgroup -/

/-- A bipartite `(2+2) | (2+2)` split of `Fin 8` on `G`:
`pi 0, pi 1` (top sources) connect to `pi 4, pi 5` (top targets), and
`pi 2, pi 3` (bottom sources) connect to `pi 6, pi 7` (bottom targets). -/
structure SplitSpec (G : SimpleGraph (Fin 4 ⊕ Fin 4)) where
  /-- Permutation `0..7 ↦ (a0, a1, c0, c1, b0, b1, d0, d1)` of the 8 qubits. -/
  pi : Fin 8 ≃ Fin 8
  /-- Edge `a0 - b0`. -/
  adj_t00 : G.Adj (p1Equiv8 (pi 0)) (p1Equiv8 (pi 4))
  /-- Edge `a1 - b0`. -/
  adj_t10 : G.Adj (p1Equiv8 (pi 1)) (p1Equiv8 (pi 4))
  /-- Edge `a0 - b1`. -/
  adj_t01 : G.Adj (p1Equiv8 (pi 0)) (p1Equiv8 (pi 5))
  /-- Edge `a1 - b1`. -/
  adj_t11 : G.Adj (p1Equiv8 (pi 1)) (p1Equiv8 (pi 5))
  /-- Edge `c0 - d0`. -/
  adj_b00 : G.Adj (p1Equiv8 (pi 2)) (p1Equiv8 (pi 6))
  /-- Edge `c1 - d0`. -/
  adj_b10 : G.Adj (p1Equiv8 (pi 3)) (p1Equiv8 (pi 6))
  /-- Edge `c0 - d1`. -/
  adj_b01 : G.Adj (p1Equiv8 (pi 2)) (p1Equiv8 (pi 7))
  /-- Edge `c1 - d1`. -/
  adj_b11 : G.Adj (p1Equiv8 (pi 3)) (p1Equiv8 (pi 7))

/-- Apply `H_top(mt) × H_bot(mb)` directly to an `M8` matrix in `pi`-row order. -/
@[expose, inline] def applyH8 (mt mb : ℕ) (m : M8) : M8 :=
  p1ForceN (if Nat.beq (mt % 2) 1 then p1Xor4 m.r4 m.r0 else m.r4) fun r4a ↦
  p1ForceN (if Nat.beq ((mt / 2) % 2) 1 then p1Xor4 r4a m.r1 else r4a) fun r4' ↦
  p1ForceN (if Nat.beq ((mt / 4) % 2) 1 then p1Xor4 m.r5 m.r0 else m.r5) fun r5a ↦
  p1ForceN (if Nat.beq ((mt / 8) % 2) 1 then p1Xor4 r5a m.r1 else r5a) fun r5' ↦
  p1ForceN (if Nat.beq (mb % 2) 1 then p1Xor4 m.r6 m.r2 else m.r6) fun r6a ↦
  p1ForceN (if Nat.beq ((mb / 2) % 2) 1 then p1Xor4 r6a m.r3 else r6a) fun r6' ↦
  p1ForceN (if Nat.beq ((mb / 4) % 2) 1 then p1Xor4 m.r7 m.r2 else m.r7) fun r7a ↦
  p1ForceN (if Nat.beq ((mb / 8) % 2) 1 then p1Xor4 r7a m.r3 else r7a) fun r7' ↦
  ⟨m.r0, m.r1, m.r2, m.r3, r4', r5', r6', r7'⟩

private theorem cond_xor_lt16 (c : Bool) (a b : ℕ) (ha : a < 16) :
    (if c = true then p1Xor4 a b else a) < 16 := by
  cases c
  · exact ha
  · exact p1Xor4_lt _ _

theorem applyH8_lt16 (mt mb : ℕ) (m : M8) (hm : m.Lt16) : (applyH8 mt mb m).Lt16 := by
  rw [M8.lt16_iff] at hm ⊢
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold applyH8
  simp only [p1ForceN_eq]
  exact ⟨h0, h1, h2, h3,
    cond_xor_lt16 _ _ _ (cond_xor_lt16 _ _ _ h4),
    cond_xor_lt16 _ _ _ (cond_xor_lt16 _ _ _ h5),
    cond_xor_lt16 _ _ _ (cond_xor_lt16 _ _ _ h6),
    cond_xor_lt16 _ _ _ (cond_xor_lt16 _ _ _ h7)⟩

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

private theorem r4_ofNat_cond_xor (c : Bool) (a b : ℕ) (j : Fin 4) (ha : a < 16) (hb : b < 16) :
    (R4.ofNat (if c = true then p1Xor4 a b else a)).toVec j =
      (R4.ofNat a).toVec j + if c = true then (R4.ofNat b).toVec j else 0 := by
  cases c
  · simp
  · simp only [↓reduceIte, p1Xor4_eq a b ha hb, r4_ofNat_toNat, R4.toVec_xor]

private theorem xor4_bit_eq (m1 m2 : ℕ) (hm1 : m1 < 16) (hm2 : m2 < 16) (k : Fin 4) :
    (R4.ofNat (p1Xor4 m1 m2)).get k = ((R4.ofNat m1).get k ^^ (R4.ofNat m2).get k) := by
  rw [p1Xor4_eq m1 m2 hm1 hm2, r4_ofNat_toNat]
  fin_cases k <;> rfl

private theorem r4_get_eq_nat (m : ℕ) :
    (R4.ofNat m).get 0 = Nat.beq (m % 2) 1 ∧
    (R4.ofNat m).get 1 = Nat.beq ((m / 2) % 2) 1 ∧
    (R4.ofNat m).get 2 = Nat.beq ((m / 4) % 2) 1 ∧
    (R4.ofNat m).get 3 = Nat.beq ((m / 8) % 2) 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem add_two_cond (x a b : ZMod 2) (c1 c2 d1 d2 : Bool) :
    ((x + (if d1 = true then a else 0) + (if d2 = true then b else 0)) +
      (if c1 = true then a else 0) + (if c2 = true then b else 0)) =
    x + (if (c1 ^^ d1) = true then a else 0) + (if (c2 ^^ d2) = true then b else 0) := by
  fin_cases x <;> fin_cases a <;> fin_cases b <;>
    cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> rfl

theorem applyH8_applyH8 (mt1 mb1 mt2 mb2 : ℕ) (m : M8) (hm : m.Lt16)
    (ht1 : mt1 < 16) (hb1 : mb1 < 16) (ht2 : mt2 < 16) (hb2 : mb2 < 16) :
    applyH8 mt1 mb1 (applyH8 mt2 mb2 m) = applyH8 (p1Xor4 mt1 mt2) (p1Xor4 mb1 mb2) m := by
  have hpair : ∀ (x a b : ℕ) (c1 c2 d1 d2 : Bool), x < 16 → a < 16 → b < 16 →
      (if c2 = true then
          p1Xor4 (if c1 = true then
              p1Xor4 (if d2 = true then p1Xor4 (if d1 = true then p1Xor4 x a else x) b
                else (if d1 = true then p1Xor4 x a else x)) a
            else (if d2 = true then p1Xor4 (if d1 = true then p1Xor4 x a else x) b
              else (if d1 = true then p1Xor4 x a else x))) b
        else (if c1 = true then
            p1Xor4 (if d2 = true then p1Xor4 (if d1 = true then p1Xor4 x a else x) b
              else (if d1 = true then p1Xor4 x a else x)) a
          else (if d2 = true then p1Xor4 (if d1 = true then p1Xor4 x a else x) b
            else (if d1 = true then p1Xor4 x a else x)))) =
      (if (c2 ^^ d2) = true then p1Xor4 (if (c1 ^^ d1) = true then p1Xor4 x a else x) b
        else (if (c1 ^^ d1) = true then p1Xor4 x a else x)) := by
    intro x a b c1 c2 d1 d2 hx ha hb
    have hlt1 := cond_xor_lt16 d1 x a hx
    have hlt2 := cond_xor_lt16 d2 _ b hlt1
    have hlt3 := cond_xor_lt16 c1 _ a hlt2
    have hltL := cond_xor_lt16 c2 _ b hlt3
    have hltR1 := cond_xor_lt16 (c1 ^^ d1) x a hx
    have hltR := cond_xor_lt16 (c2 ^^ d2) _ b hltR1
    apply r4_eq_of_toVec hltL hltR
    intro j
    rw [r4_ofNat_cond_xor c2 _ b j hlt3 hb, r4_ofNat_cond_xor c1 _ a j hlt2 ha,
        r4_ofNat_cond_xor d2 _ b j hlt1 hb, r4_ofNat_cond_xor d1 x a j hx ha,
        r4_ofNat_cond_xor (c2 ^^ d2) _ b j hltR1 hb,
        r4_ofNat_cond_xor (c1 ^^ d1) x a j hx ha]
    exact add_two_cond _ _ _ c1 c2 d1 d2
  have hbits : ∀ m1 m2 : ℕ, m1 < 16 → m2 < 16 →
      Nat.beq (p1Xor4 m1 m2 % 2) 1 = (Nat.beq (m1 % 2) 1 ^^ Nat.beq (m2 % 2) 1) ∧
      Nat.beq ((p1Xor4 m1 m2 / 2) % 2) 1 =
        (Nat.beq ((m1 / 2) % 2) 1 ^^ Nat.beq ((m2 / 2) % 2) 1) ∧
      Nat.beq ((p1Xor4 m1 m2 / 4) % 2) 1 =
        (Nat.beq ((m1 / 4) % 2) 1 ^^ Nat.beq ((m2 / 4) % 2) 1) ∧
      Nat.beq ((p1Xor4 m1 m2 / 8) % 2) 1 =
        (Nat.beq ((m1 / 8) % 2) 1 ^^ Nat.beq ((m2 / 8) % 2) 1) := by
    intro m1 m2 hm1 hm2
    have g1 := r4_get_eq_nat m1; have g2 := r4_get_eq_nat m2
    have gx := r4_get_eq_nat (p1Xor4 m1 m2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← gx.1, ← g1.1, ← g2.1]; exact xor4_bit_eq m1 m2 hm1 hm2 0
    · rw [← gx.2.1, ← g1.2.1, ← g2.2.1]; exact xor4_bit_eq m1 m2 hm1 hm2 1
    · rw [← gx.2.2.1, ← g1.2.2.1, ← g2.2.2.1]; exact xor4_bit_eq m1 m2 hm1 hm2 2
    · rw [← gx.2.2.2, ← g1.2.2.2, ← g2.2.2.2]; exact xor4_bit_eq m1 m2 hm1 hm2 3
  have ht_bits := hbits mt1 mt2 ht1 ht2
  have hb_bits := hbits mb1 mb2 hb1 hb2
  rw [M8.lt16_iff] at hm
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold applyH8
  simp only [p1ForceN_eq, ht_bits.1, ht_bits.2.1, ht_bits.2.2.1, ht_bits.2.2.2,
    hb_bits.1, hb_bits.2.1, hb_bits.2.2.1, hb_bits.2.2.2]
  congr 1
  · exact hpair m.r4 m.r0 m.r1 _ _ _ _ h4 h0 h1
  · exact hpair m.r5 m.r0 m.r1 _ _ _ _ h5 h0 h1
  · exact hpair m.r6 m.r2 m.r3 _ _ _ _ h6 h2 h3
  · exact hpair m.r7 m.r2 m.r3 _ _ _ _ h7 h2 h3

/-- Build the depth-`2` circuit on `G` implementing `H_top(mt) × H_bot(mb)` for
`S : SplitSpec G`. -/
def SplitSpec.hCircuit {G : SimpleGraph (Fin 4 ⊕ Fin 4)} (S : SplitSpec G) (mt mb : ℕ) :
    CNOTCircuit G :=
  let g_t00 : CNOTGate G := ⟨p1Equiv8 (S.pi 0), p1Equiv8 (S.pi 4), S.adj_t00⟩
  let g_t11 : CNOTGate G := ⟨p1Equiv8 (S.pi 1), p1Equiv8 (S.pi 5), S.adj_t11⟩
  let g_b00 : CNOTGate G := ⟨p1Equiv8 (S.pi 2), p1Equiv8 (S.pi 6), S.adj_b00⟩
  let g_b11 : CNOTGate G := ⟨p1Equiv8 (S.pi 3), p1Equiv8 (S.pi 7), S.adj_b11⟩
  let g_t10 : CNOTGate G := ⟨p1Equiv8 (S.pi 1), p1Equiv8 (S.pi 4), S.adj_t10⟩
  let g_t01 : CNOTGate G := ⟨p1Equiv8 (S.pi 0), p1Equiv8 (S.pi 5), S.adj_t01⟩
  let g_b10 : CNOTGate G := ⟨p1Equiv8 (S.pi 3), p1Equiv8 (S.pi 6), S.adj_b10⟩
  let g_b01 : CNOTGate G := ⟨p1Equiv8 (S.pi 2), p1Equiv8 (S.pi 7), S.adj_b01⟩
  have hdisj : ∀ (a b c d : Fin 8), a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ∀ (hab : G.Adj (p1Equiv8 (S.pi a)) (p1Equiv8 (S.pi b)))
        (hcd : G.Adj (p1Equiv8 (S.pi c)) (p1Equiv8 (S.pi d))),
        (⟨p1Equiv8 (S.pi a), p1Equiv8 (S.pi b), hab⟩ : CNOTGate G).Disjoint
          ⟨p1Equiv8 (S.pi c), p1Equiv8 (S.pi d), hcd⟩ := by
    intro a b c d h1 h2 h3 h4 hab hcd
    rw [CNOTGate.disjoint_iff_support, Set.disjoint_left]
    intro v hv1 hv2
    rw [CNOTGate.support_eq] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact h1 (S.pi.injective (p1Equiv8.injective h))
    · exact h2 (S.pi.injective (p1Equiv8.injective h))
    · exact h3 (S.pi.injective (p1Equiv8.injective h))
    · exact h4 (S.pi.injective (p1Equiv8.injective h))
  let all1 : List (CNOTGate G) := [g_t00, g_t11, g_b00, g_b11]
  have hall1 : all1.Pairwise CNOTGate.Disjoint := by
    dsimp [all1, g_t00, g_t11, g_b00, g_b11]
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.pairwise_singleton _ _)))
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact hdisj _ _ _ _ (by decide) (by decide) (by decide) (by decide) _ _
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
        exact hdisj _ _ _ _ (by decide) (by decide) (by decide) (by decide) _ _
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact hdisj _ _ _ _ (by decide) (by decide) (by decide) (by decide) _ _
  let all2 : List (CNOTGate G) := [g_t10, g_t01, g_b10, g_b01]
  have hall2 : all2.Pairwise CNOTGate.Disjoint := by
    dsimp [all2, g_t10, g_t01, g_b10, g_b01]
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.pairwise_singleton _ _)))
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact hdisj _ _ _ _ (by decide) (by decide) (by decide) (by decide) _ _
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
        exact hdisj _ _ _ _ (by decide) (by decide) (by decide) (by decide) _ _
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact hdisj _ _ _ _ (by decide) (by decide) (by decide) (by decide) _ _
  let keep1 : CNOTGate G → Bool := fun g ↦
    if g.tgt = p1Equiv8 (S.pi 4) then Nat.beq (mt % 2) 1
    else if g.tgt = p1Equiv8 (S.pi 5) then Nat.beq ((mt / 8) % 2) 1
    else if g.tgt = p1Equiv8 (S.pi 6) then Nat.beq (mb % 2) 1
    else Nat.beq ((mb / 8) % 2) 1
  let keep2 : CNOTGate G → Bool := fun g ↦
    if g.tgt = p1Equiv8 (S.pi 4) then Nat.beq ((mt / 2) % 2) 1
    else if g.tgt = p1Equiv8 (S.pi 5) then Nat.beq ((mt / 4) % 2) 1
    else if g.tgt = p1Equiv8 (S.pi 6) then Nat.beq ((mb / 2) % 2) 1
    else Nat.beq ((mb / 4) % 2) 1
  ⟨[⟨all1.filter keep1, hall1.filter keep1⟩, ⟨all2.filter keep2, hall2.filter keep2⟩]⟩

theorem SplitSpec.depth_hCircuit {G : SimpleGraph (Fin 4 ⊕ Fin 4)} (S : SplitSpec G)
    (mt mb : ℕ) : (S.hCircuit mt mb).depth = 2 := by
  unfold SplitSpec.hCircuit
  rw [CNOTCircuit.depth_cons, CNOTCircuit.depth_cons, CNOTCircuit.depth_nil]

private theorem layer_filter_apply_bool {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    (S : SplitSpec G) (L : CNOTLayer G) (B : Matrix (Fin 4 ⊕ Fin 4) (Fin 4) (ZMod 2))
    (r : Fin 8) (j : Fin 4) (g : CNOTGate G) (b : Bool)
    (hg_tgt : g.tgt = p1Equiv8 (S.pi r))
    (hmem_iff : g ∈ L.gates ↔ b = true)
    (huniq : ∀ g' ∈ L.gates, g'.tgt = p1Equiv8 (S.pi r) → g' = g) :
    (L.toMatrix * B) (p1Equiv8 (S.pi r)) j =
      if b = true then B (p1Equiv8 (S.pi r)) j + B g.ctrl j
      else B (p1Equiv8 (S.pi r)) j := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine L.toMatrix_mul_apply_of_not_tgt B (p1Equiv8 (S.pi r)) j fun g' hg' heq ↦ ?_
    have hg : g ∈ L.gates := huniq g' hg' heq.symm ▸ hg'
    exact Bool.false_ne_true (hmem_iff.mp hg)
  · simp only [↓reduceIte]
    rw [← hg_tgt]
    exact L.toMatrix_mul_apply_of_mem B (hmem_iff.mpr rfl) j

private theorem uniq_of_four {G : SimpleGraph (Fin 4 ⊕ Fin 4)} (S : SplitSpec G)
    {g4 g5 g6 g7 : CNOTGate G} {keep : CNOTGate G → Bool}
    (ht4 : g4.tgt = p1Equiv8 (S.pi 4)) (ht5 : g5.tgt = p1Equiv8 (S.pi 5))
    (ht6 : g6.tgt = p1Equiv8 (S.pi 6)) (ht7 : g7.tgt = p1Equiv8 (S.pi 7))
    (r : Fin 8) (g : CNOTGate G)
    (hg : (r = 4 ∧ g = g4) ∨ (r = 5 ∧ g = g5) ∨ (r = 6 ∧ g = g6) ∨ (r = 7 ∧ g = g7)) :
    ∀ g' ∈ ([g4, g5, g6, g7].filter keep), g'.tgt = p1Equiv8 (S.pi r) → g' = g := by
  have hpi_ne : ∀ a b : Fin 8, a ≠ b → p1Equiv8 (S.pi a) ≠ p1Equiv8 (S.pi b) :=
    fun a b hab h ↦ hab (S.pi.injective (p1Equiv8.injective h))
  intro g' hg' ht
  have hm := (List.mem_filter.mp hg').1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hm with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd (ht4.symm.trans ht) (hpi_ne _ _ (by decide))
    | exact absurd (ht5.symm.trans ht) (hpi_ne _ _ (by decide))
    | exact absurd (ht6.symm.trans ht) (hpi_ne _ _ (by decide))
    | exact absurd (ht7.symm.trans ht) (hpi_ne _ _ (by decide))

theorem SplitSpec.hCircuit_applyH8 {G : SimpleGraph (Fin 4 ⊕ Fin 4)} (S : SplitSpec G)
    (mt mb : ℕ) (m : M8) (hm : m.Lt16) :
    ((S.hCircuit mt mb).toMatrix *
      (m.toMatrix.submatrix S.pi.symm id).submatrix p1Equiv8.symm id).submatrix
        (S.pi.trans p1Equiv8) id = (applyH8 mt mb m).toMatrix := by
  have hpi_ne : ∀ a b : Fin 8, a ≠ b → p1Equiv8 (S.pi a) ≠ p1Equiv8 (S.pi b) :=
    fun a b hab h ↦ hab (S.pi.injective (p1Equiv8.injective h))
  let B : Matrix (Fin 4 ⊕ Fin 4) (Fin 4) (ZMod 2) :=
    (m.toMatrix.submatrix S.pi.symm id).submatrix p1Equiv8.symm id
  have hB : ∀ r : Fin 8, ∀ j : Fin 4, B (p1Equiv8 (S.pi r)) j = m.toMatrix r j := fun r j ↦ by
    simp [B]
  unfold SplitSpec.hCircuit
  dsimp only
  set g_t00 : CNOTGate G := ⟨p1Equiv8 (S.pi 0), p1Equiv8 (S.pi 4), S.adj_t00⟩
  set g_t11 : CNOTGate G := ⟨p1Equiv8 (S.pi 1), p1Equiv8 (S.pi 5), S.adj_t11⟩
  set g_b00 : CNOTGate G := ⟨p1Equiv8 (S.pi 2), p1Equiv8 (S.pi 6), S.adj_b00⟩
  set g_b11 : CNOTGate G := ⟨p1Equiv8 (S.pi 3), p1Equiv8 (S.pi 7), S.adj_b11⟩
  set g_t10 : CNOTGate G := ⟨p1Equiv8 (S.pi 1), p1Equiv8 (S.pi 4), S.adj_t10⟩
  set g_t01 : CNOTGate G := ⟨p1Equiv8 (S.pi 0), p1Equiv8 (S.pi 5), S.adj_t01⟩
  set g_b10 : CNOTGate G := ⟨p1Equiv8 (S.pi 3), p1Equiv8 (S.pi 6), S.adj_b10⟩
  set g_b01 : CNOTGate G := ⟨p1Equiv8 (S.pi 2), p1Equiv8 (S.pi 7), S.adj_b01⟩
  set keep1 : CNOTGate G → Bool := fun g ↦
    if g.tgt = p1Equiv8 (S.pi 4) then Nat.beq (mt % 2) 1
    else if g.tgt = p1Equiv8 (S.pi 5) then Nat.beq ((mt / 8) % 2) 1
    else if g.tgt = p1Equiv8 (S.pi 6) then Nat.beq (mb % 2) 1
    else Nat.beq ((mb / 8) % 2) 1
  set keep2 : CNOTGate G → Bool := fun g ↦
    if g.tgt = p1Equiv8 (S.pi 4) then Nat.beq ((mt / 2) % 2) 1
    else if g.tgt = p1Equiv8 (S.pi 5) then Nat.beq ((mt / 4) % 2) 1
    else if g.tgt = p1Equiv8 (S.pi 6) then Nat.beq ((mb / 2) % 2) 1
    else Nat.beq ((mb / 4) % 2) 1
  set L1 : CNOTLayer G := ⟨[g_t00, g_t11, g_b00, g_b11].filter keep1, _⟩
  set L2 : CNOTLayer G := ⟨[g_t10, g_t01, g_b10, g_b01].filter keep2, _⟩
  have hC : (⟨[L1, L2]⟩ : CNOTCircuit G).toMatrix = L2.toMatrix * L1.toMatrix := by
    rw [CNOTCircuit.toMatrix_cons, CNOTCircuit.toMatrix_cons, CNOTCircuit.toMatrix_nil,
      Matrix.one_mul]
  rw [hC, Matrix.mul_assoc]
  have hsrc : ∀ (L : CNOTLayer G) (M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4) (ZMod 2))
      (r : Fin 8) (j : Fin 4),
      (∀ g ∈ L.gates, g.tgt ≠ p1Equiv8 (S.pi r)) →
      (L.toMatrix * M) (p1Equiv8 (S.pi r)) j = M (p1Equiv8 (S.pi r)) j :=
    fun L M r j h ↦ L.toMatrix_mul_apply_of_not_tgt M _ j (fun g hg heq ↦ h g hg heq.symm)
  have hL1_src : ∀ r : Fin 8, r.val < 4 → ∀ g ∈ L1.gates, g.tgt ≠ p1Equiv8 (S.pi r) := by
    intro r hr g hg
    have hmem := (List.mem_filter.mp hg).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      exact hpi_ne _ r (by intro heq; subst heq; omega)
  have hL2_src : ∀ r : Fin 8, r.val < 4 → ∀ g ∈ L2.gates, g.tgt ≠ p1Equiv8 (S.pi r) := by
    intro r hr g hg
    have hmem := (List.mem_filter.mp hg).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      exact hpi_ne _ r (by intro heq; subst heq; omega)
  have h45 : ∀ (a b c : ℕ) (f1 f2 : Bool) (j : Fin 4), a < 16 → b < 16 → c < 16 →
      (if f2 = true then (if f1 = true then (R4.ofNat a).toVec j + (R4.ofNat b).toVec j
          else (R4.ofNat a).toVec j) + (R4.ofNat c).toVec j
        else (if f1 = true then (R4.ofNat a).toVec j + (R4.ofNat b).toVec j
          else (R4.ofNat a).toVec j)) =
      (R4.ofNat (if f2 = true then p1Xor4 (if f1 = true then p1Xor4 a b else a) c
        else (if f1 = true then p1Xor4 a b else a))).toVec j := by
    intro a b c f1 f2 j ha hb hc
    have hlt1 := cond_xor_lt16 f1 a b ha
    rw [r4_ofNat_cond_xor f2 _ c j hlt1 hc, r4_ofNat_cond_xor f1 a b j ha hb]
    cases f1 <;> cases f2 <;> simp
  have h45_swap : ∀ (a b c : ℕ) (f1 f2 : Bool) (j : Fin 4), a < 16 → b < 16 → c < 16 →
      (if f1 = true then (if f2 = true then (R4.ofNat a).toVec j + (R4.ofNat c).toVec j
          else (R4.ofNat a).toVec j) + (R4.ofNat b).toVec j
        else (if f2 = true then (R4.ofNat a).toVec j + (R4.ofNat c).toVec j
          else (R4.ofNat a).toVec j)) =
      (R4.ofNat (if f2 = true then p1Xor4 (if f1 = true then p1Xor4 a b else a) c
        else (if f1 = true then p1Xor4 a b else a))).toVec j := by
    intro a b c f1 f2 j ha hb hc
    rw [← h45 a b c f1 f2 j ha hb hc]
    cases f1 <;> cases f2 <;> simp [add_right_comm]
  rw [M8.lt16_iff] at hm
  rcases hm with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  ext i j
  simp only [Matrix.submatrix_apply, Equiv.trans_apply, id_eq, M8.toMatrix_apply]
  fin_cases i
  · change (L2.toMatrix * (L1.toMatrix * B)) (p1Equiv8 (S.pi 0)) j = _
    rw [hsrc L2 _ 0 j (hL2_src 0 (by decide)), hsrc L1 _ 0 j (hL1_src 0 (by decide)), hB,
      M8.toMatrix_apply]
    simp [applyH8, M8.row_0, p1ForceN_eq]
  · change (L2.toMatrix * (L1.toMatrix * B)) (p1Equiv8 (S.pi 1)) j = _
    rw [hsrc L2 _ 1 j (hL2_src 1 (by decide)), hsrc L1 _ 1 j (hL1_src 1 (by decide)), hB,
      M8.toMatrix_apply]
    simp [applyH8, M8.row_1, p1ForceN_eq]
  · change (L2.toMatrix * (L1.toMatrix * B)) (p1Equiv8 (S.pi 2)) j = _
    rw [hsrc L2 _ 2 j (hL2_src 2 (by decide)), hsrc L1 _ 2 j (hL1_src 2 (by decide)), hB,
      M8.toMatrix_apply]
    simp [applyH8, M8.row_2, p1ForceN_eq]
  · change (L2.toMatrix * (L1.toMatrix * B)) (p1Equiv8 (S.pi 3)) j = _
    rw [hsrc L2 _ 3 j (hL2_src 3 (by decide)), hsrc L1 _ 3 j (hL1_src 3 (by decide)), hB,
      M8.toMatrix_apply]
    simp [applyH8, M8.row_3, p1ForceN_eq]
  · change (L2.toMatrix * (L1.toMatrix * B)) (p1Equiv8 (S.pi 4)) j = _
    have hm1 : g_t00 ∈ L1.gates ↔ Nat.beq (mt % 2) 1 = true := by simp [L1, keep1, g_t00]
    have hm2 : g_t10 ∈ L2.gates ↔ Nat.beq ((mt / 2) % 2) 1 = true := by simp [L2, keep2, g_t10]
    rw [layer_filter_apply_bool S L2 _ 4 j g_t10 _ rfl hm2
        (uniq_of_four S rfl rfl rfl rfl 4 _ (Or.inl ⟨rfl, rfl⟩)),
      layer_filter_apply_bool S L1 _ 4 j g_t00 _ rfl hm1
        (uniq_of_four S rfl rfl rfl rfl 4 _ (Or.inl ⟨rfl, rfl⟩)),
      hsrc L1 B 1 j (hL1_src 1 (by decide)), hB 4 j, hB 0 j, hB 1 j]
    simp only [applyH8, M8.row_0, M8.row_1, M8.row_4, p1ForceN_eq, M8.toMatrix_apply]
    exact h45 m.r4 m.r0 m.r1 _ _ j h4 h0 h1
  · change (L2.toMatrix * (L1.toMatrix * B)) (p1Equiv8 (S.pi 5)) j = _
    have hm1 : g_t11 ∈ L1.gates ↔ Nat.beq ((mt / 8) % 2) 1 = true := by
      simp [L1, keep1, g_t11, hpi_ne 5 4 (by decide)]
    have hm2 : g_t01 ∈ L2.gates ↔ Nat.beq ((mt / 4) % 2) 1 = true := by
      simp [L2, keep2, g_t01, hpi_ne 5 4 (by decide)]
    rw [layer_filter_apply_bool S L2 _ 5 j g_t01 _ rfl hm2
        (uniq_of_four S rfl rfl rfl rfl 5 _ (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      layer_filter_apply_bool S L1 _ 5 j g_t11 _ rfl hm1
        (uniq_of_four S rfl rfl rfl rfl 5 _ (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      hsrc L1 B 0 j (hL1_src 0 (by decide)), hB 5 j, hB 0 j, hB 1 j]
    simp only [applyH8, M8.row_0, M8.row_1, M8.row_5, p1ForceN_eq, M8.toMatrix_apply]
    exact h45_swap m.r5 m.r0 m.r1 _ _ j h5 h0 h1
  · change (L2.toMatrix * (L1.toMatrix * B)) (p1Equiv8 (S.pi 6)) j = _
    have hm1 : g_b00 ∈ L1.gates ↔ Nat.beq (mb % 2) 1 = true := by
      simp [L1, keep1, g_b00, hpi_ne 6 4 (by decide), hpi_ne 6 5 (by decide)]
    have hm2 : g_b10 ∈ L2.gates ↔ Nat.beq ((mb / 2) % 2) 1 = true := by
      simp [L2, keep2, g_b10, hpi_ne 6 4 (by decide), hpi_ne 6 5 (by decide)]
    rw [layer_filter_apply_bool S L2 _ 6 j g_b10 _ rfl hm2
        (uniq_of_four S rfl rfl rfl rfl 6 _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      layer_filter_apply_bool S L1 _ 6 j g_b00 _ rfl hm1
        (uniq_of_four S rfl rfl rfl rfl 6 _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      hsrc L1 B 3 j (hL1_src 3 (by decide)), hB 6 j, hB 2 j, hB 3 j]
    simp only [applyH8, M8.row_2, M8.row_3, M8.row_6, p1ForceN_eq, M8.toMatrix_apply]
    exact h45 m.r6 m.r2 m.r3 _ _ j h6 h2 h3
  · change (L2.toMatrix * (L1.toMatrix * B)) (p1Equiv8 (S.pi 7)) j = _
    have hm1 : g_b11 ∈ L1.gates ↔ Nat.beq ((mb / 8) % 2) 1 = true := by
      simp [L1, keep1, g_b11, hpi_ne 7 4 (by decide), hpi_ne 7 5 (by decide),
        hpi_ne 7 6 (by decide)]
    have hm2 : g_b01 ∈ L2.gates ↔ Nat.beq ((mb / 4) % 2) 1 = true := by
      simp [L2, keep2, g_b01, hpi_ne 7 4 (by decide), hpi_ne 7 5 (by decide),
        hpi_ne 7 6 (by decide)]
    rw [layer_filter_apply_bool S L2 _ 7 j g_b01 _ rfl hm2
        (uniq_of_four S rfl rfl rfl rfl 7 _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
      layer_filter_apply_bool S L1 _ 7 j g_b11 _ rfl hm1
        (uniq_of_four S rfl rfl rfl rfl 7 _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
      hsrc L1 B 2 j (hL1_src 2 (by decide)), hB 7 j, hB 2 j, hB 3 j]
    simp only [applyH8, M8.row_2, M8.row_3, M8.row_7, p1ForceN_eq, M8.toMatrix_apply]
    exact h45_swap m.r7 m.r2 m.r3 _ _ j h7 h2 h3

/-- If `m_red` in `pi`-order has a witness `(mt', mb', cs)` (depth `≤ cs.length`) after applying
`H(mt', mb')`, then EVERY matrix `applyH8 mt mb m_red` in its `H_top × H_bot`-orbit is solved in
depth `≤ 2 + cs.length`. -/
theorem SplitSpec.solvesP1At_of_orbit_witness {G : SimpleGraph (Fin 4 ⊕ Fin 4)}
    (S : SplitSpec G) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin 8, adj u.val v.val = true → G.Adj (p1Equiv8 u) (p1Equiv8 v))
    (m_red : M8) (hm : m_red.Lt16)
    (mt mb mt' mb' : ℕ) (hmt : mt < 16) (hmb : mb < 16) (hmt' : mt' < 16) (hmb' : mb' < 16)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, validOpCode adj c = true)
    (m_unp : M8) (hm_unp : m_unp.Lt16)
    (hunp : m_unp.toMatrix = (applyH8 mt' mb' m_red).toMatrix.submatrix S.pi.symm id)
    (hz : (cs.foldl (fun acc c ↦ applyOpCode8 c acc) m_unp).botZero = true) :
    SolvesP1At G ((applyH8 mt mb m_red).toMatrix.submatrix S.pi.symm id) (2 + cs.length) := by
  have hsol_unp : SolvesP1At G ((applyH8 mt' mb' m_red).toMatrix.submatrix S.pi.symm id)
      cs.length := by
    rw [← hunp]
    exact solvesP1At_of_opCodeList adj hadj cs hcs m_unp hm_unp hz
  let dmt := p1Xor4 mt' mt
  let dmb := p1Xor4 mb' mb
  refine solvesP1At_of_circuit_pre (d₀ := 2) (S.hCircuit dmt dmb)
    (le_of_eq (S.depth_hCircuit dmt dmb)) ?_
  have hact := S.hCircuit_applyH8 dmt dmb (applyH8 mt mb m_red) (applyH8_lt16 mt mb m_red hm)
  have hgrp : applyH8 dmt dmb (applyH8 mt mb m_red) = applyH8 mt' mb' m_red := by
    rw [applyH8_applyH8 dmt dmb mt mb m_red hm (p1Xor4_lt _ _) (p1Xor4_lt _ _) hmt hmb]
    have ht : p1Xor4 dmt mt = mt' := by
      dsimp [dmt]; rw [p1Xor4_assoc mt' mt mt hmt' hmt hmt, p1Xor4_self mt hmt,
        p1Xor4_zero_right mt' hmt']
    have hb : p1Xor4 dmb mb = mb' := by
      dsimp [dmb]; rw [p1Xor4_assoc mb' mb mb hmb' hmb hmb, p1Xor4_self mb hmb,
        p1Xor4_zero_right mb' hmb']
    rw [ht, hb]
  rw [hgrp] at hact
  have hmat :
      ((S.hCircuit dmt dmb).toMatrix *
        ((applyH8 mt mb m_red).toMatrix.submatrix S.pi.symm id).submatrix
          p1Equiv8.symm id).submatrix p1Equiv8 id =
        (applyH8 mt' mb' m_red).toMatrix.submatrix S.pi.symm id := by
    ext x j
    have hx := congrFun (congrFun hact (S.pi.symm x)) j
    simpa [Matrix.submatrix_apply, Equiv.trans_apply] using hx
  rw [hmat]
  exact hsol_unp

/-! ## Reduced-Schubert Normal Form and Submask Enumeration -/

/-- Reduced-Schubert predicate in `pi`-order: `IsRCEF8 M piv`, rows `4, 5` vanish in pivot columns
from `{0, 1}`, and rows `6, 7` vanish in pivot columns from `{2, 3}`. -/
def IsReducedRCEF8 (M : Matrix (Fin 8) (Fin 4) (ZMod 2)) (piv : Fin 4 → Fin 8) : Prop :=
  IsRCEF8 M piv ∧
  (∀ (t : Fin 8), (t = 4 ∨ t = 5) → ∀ j : Fin 4, (piv j = 0 ∨ piv j = 1) → M t j = 0) ∧
  (∀ (t : Fin 8), (t = 6 ∨ t = 7) → ∀ j : Fin 4, (piv j = 2 ∨ piv j = 3) → M t j = 0)

theorem isReducedRCEF8_iff {M : Matrix (Fin 8) (Fin 4) (ZMod 2)} {piv : Fin 4 → Fin 8} :
    IsReducedRCEF8 M piv ↔
      IsRCEF8 M piv ∧
      (∀ (t : Fin 8), (t = 4 ∨ t = 5) → ∀ j : Fin 4, (piv j = 0 ∨ piv j = 1) → M t j = 0) ∧
      (∀ (t : Fin 8), (t = 6 ∨ t = 7) → ∀ j : Fin 4, (piv j = 2 ∨ piv j = 3) → M t j = 0) :=
  Iff.rfl

/-- Given any `IsRCEF8` matrix `M` in `pi`-order, there exist masks `mt, mb < 16` such that
`m_red = applyH8 mt mb (M8.ofMatrix M)` satisfies `IsReducedRCEF8 m_red.toMatrix piv`,
`M8.ofMatrix M = applyH8 mt mb m_red`, and `M` differs from `m_red` ONLY at killed entries. -/
theorem exists_h_reduce_rcef8 (M : Matrix (Fin 8) (Fin 4) (ZMod 2)) (piv : Fin 4 → Fin 8)
    (hM : IsRCEF8 M piv) :
    ∃ (mt mb : ℕ) (m_red : M8),
      mt < 16 ∧ mb < 16 ∧ m_red.Lt16 ∧
      IsReducedRCEF8 m_red.toMatrix piv ∧
      M8.ofMatrix M = applyH8 mt mb m_red ∧
      (∀ (i : Fin 8) (j : Fin 4),
        ¬(((i = 4 ∨ i = 5) ∧ (piv j = 0 ∨ piv j = 1)) ∨
          ((i = 6 ∨ i = 7) ∧ (piv j = 2 ∨ piv j = 3))) →
        M i j = m_red.toMatrix i j) := by
  classical
  rw [isRCEF8_iff] at hM
  rcases hM with ⟨hstrict, hpiv_id, habove⟩
  let hasBit (t s : Fin 8) : ℕ :=
    if h : ∃ j : Fin 4, piv j = s then (if M t h.choose = 1 then 1 else 0) else 0
  let mt : ℕ := hasBit 4 0 + 2 * hasBit 4 1 + 4 * hasBit 5 0 + 8 * hasBit 5 1
  let mb : ℕ := hasBit 6 2 + 2 * hasBit 6 3 + 4 * hasBit 7 2 + 8 * hasBit 7 3
  have hbit_le : ∀ t s, hasBit t s ≤ 1 := fun t s ↦ by dsimp [hasBit]; split_ifs <;> omega
  have hmt : mt < 16 := by
    have := hbit_le 4 0; have := hbit_le 4 1; have := hbit_le 5 0; have := hbit_le 5 1; omega
  have hmb : mb < 16 := by
    have := hbit_le 6 2; have := hbit_le 6 3; have := hbit_le 7 2; have := hbit_le 7 3; omega
  let m_exp : M8 := M8.ofMatrix M
  have hm_exp : m_exp.Lt16 := M8.ofMatrix_lt16 M
  let m_red : M8 := applyH8 mt mb m_exp
  have hm_red : m_red.Lt16 := applyH8_lt16 mt mb m_exp hm_exp
  have hback : m_exp = applyH8 mt mb m_red := by
    dsimp [m_red]
    rw [applyH8_applyH8 mt mb mt mb m_exp hm_exp hmt hmb hmt hmb,
      p1Xor4_self mt hmt, p1Xor4_self mb hmb]
    unfold applyH8; simp [p1ForceN_eq]
  have hrow_eq : ∀ i : Fin 8, ∀ j : Fin 4, (R4.ofNat (m_exp.row i)).toVec j = M i j := fun i j ↦
    (M8.toMatrix_apply m_exp i j).symm.trans (congrFun (congrFun (M8.toMatrix_ofMatrix M) i) j)
  have hbits_mt :
      (Nat.beq (mt % 2) 1 = true ↔ hasBit 4 0 = 1) ∧
      (Nat.beq ((mt / 2) % 2) 1 = true ↔ hasBit 4 1 = 1) ∧
      (Nat.beq ((mt / 4) % 2) 1 = true ↔ hasBit 5 0 = 1) ∧
      (Nat.beq ((mt / 8) % 2) 1 = true ↔ hasBit 5 1 = 1) := by
    have := hbit_le 4 0; have := hbit_le 4 1; have := hbit_le 5 0; have := hbit_le 5 1
    simp only [Nat.beq_eq, mt]; omega
  have hbits_mb :
      (Nat.beq (mb % 2) 1 = true ↔ hasBit 6 2 = 1) ∧
      (Nat.beq ((mb / 2) % 2) 1 = true ↔ hasBit 6 3 = 1) ∧
      (Nat.beq ((mb / 4) % 2) 1 = true ↔ hasBit 7 2 = 1) ∧
      (Nat.beq ((mb / 8) % 2) 1 = true ↔ hasBit 7 3 = 1) := by
    have := hbit_le 6 2; have := hbit_le 6 3; have := hbit_le 7 2; have := hbit_le 7 3
    simp only [Nat.beq_eq, mb]; omega
  have hterm : ∀ (t s : Fin 8) (j : Fin 4),
      (if hasBit t s = 1 then M s j else 0) = if piv j = s then M t j else 0 := by
    intro t s j
    by_cases hex : ∃ k : Fin 4, piv k = s
    · have hk_eq : piv hex.choose = s := hex.choose_spec
      have hhb : hasBit t s = if M t hex.choose = 1 then 1 else 0 := by
        simp only [hasBit, hex, ↓reduceDIte]
      rw [hhb]
      by_cases hjk : j = hex.choose
      · subst hjk
        have hMs : M s hex.choose = 1 := by
          have := hpiv_id hex.choose hex.choose
          rw [hk_eq] at this
          simpa using this
        simp only [hk_eq, ↓reduceIte, hMs]
        generalize M t hex.choose = z
        fin_cases z <;> rfl
      · have hne : piv j ≠ s := fun heq ↦ hjk (hstrict.injective (heq.trans hk_eq.symm))
        have hMs : M s j = 0 := by
          have := hpiv_id hex.choose j
          rw [hk_eq] at this
          simpa [Ne.symm hjk] using this
        simp [hne, hMs]
    · have hhb : hasBit t s = 0 := by simp only [hasBit, hex, ↓reduceDIte]
      have hne : piv j ≠ s := fun heq ↦ hex ⟨j, heq⟩
      simp [hhb, hne]
  have hm_entry : ∀ (i : Fin 8) (j : Fin 4),
      m_red.toMatrix i j =
        if (i = 4 ∨ i = 5) ∧ (piv j = 0 ∨ piv j = 1) then 0
        else if (i = 6 ∨ i = 7) ∧ (piv j = 2 ∨ piv j = 3) then 0
        else M i j := by
    intro i j
    rw [M8.lt16_iff] at hm_exp
    rcases hm_exp with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have ht_step : ∀ (t s0 s1 : Fin 8) (ht_lt : m_exp.row t < 16)
        (hs0_lt : m_exp.row s0 < 16) (hs1_lt : m_exp.row s1 < 16)
        (f1 f2 : Bool) (hf1 : f1 = true ↔ hasBit t s0 = 1) (hf2 : f2 = true ↔ hasBit t s1 = 1)
        (hne_s : s0 ≠ s1),
        (R4.ofNat (if f2 = true then
              p1Xor4 (if f1 = true then p1Xor4 (m_exp.row t) (m_exp.row s0) else m_exp.row t)
                (m_exp.row s1)
          else (if f1 = true then p1Xor4 (m_exp.row t) (m_exp.row s0) else m_exp.row t))).toVec j =
        if piv j = s0 ∨ piv j = s1 then 0 else M t j := by
      intro t s0 s1 ht_lt hs0_lt hs1_lt f1 f2 hf1 hf2 hne_s
      have hlt1 := cond_xor_lt16 f1 (m_exp.row t) (m_exp.row s0) ht_lt
      rw [r4_ofNat_cond_xor f2 _ _ j hlt1 hs1_lt, r4_ofNat_cond_xor f1 _ _ j ht_lt hs0_lt,
        hrow_eq t j, hrow_eq s0 j, hrow_eq s1 j]
      simp only [hf1, hf2, hterm]
      by_cases hjs0 : piv j = s0
      · simp [hjs0, hne_s, zmod2_add_self]
      · by_cases hjs1 : piv j = s1
        · simp [hjs1, hne_s.symm, zmod2_add_self]
        · simp [hjs0, hjs1]
    rw [M8.toMatrix_apply]
    fin_cases i
    · simp only [m_red, applyH8, p1ForceN_eq]; simpa [M8.row_0] using hrow_eq 0 j
    · simp only [m_red, applyH8, p1ForceN_eq]; simpa [M8.row_1] using hrow_eq 1 j
    · simp only [m_red, applyH8, p1ForceN_eq]; simpa [M8.row_2] using hrow_eq 2 j
    · simp only [m_red, applyH8, p1ForceN_eq]; simpa [M8.row_3] using hrow_eq 3 j
    · change (R4.ofNat (applyH8 mt mb m_exp).r4).toVec j = _
      have h := ht_step 4 0 1 h4 h0 h1 _ _ hbits_mt.1 hbits_mt.2.1 (by decide)
      simpa [applyH8, M8.row_0, M8.row_1, M8.row_4, p1ForceN_eq] using h
    · change (R4.ofNat (applyH8 mt mb m_exp).r5).toVec j = _
      have h := ht_step 5 0 1 h5 h0 h1 _ _ hbits_mt.2.2.1 hbits_mt.2.2.2 (by decide)
      simpa [applyH8, M8.row_0, M8.row_1, M8.row_5, p1ForceN_eq] using h
    · change (R4.ofNat (applyH8 mt mb m_exp).r6).toVec j = _
      have h := ht_step 6 2 3 h6 h2 h3 _ _ hbits_mb.1 hbits_mb.2.1 (by decide)
      simpa [applyH8, M8.row_2, M8.row_3, M8.row_6, p1ForceN_eq] using h
    · change (R4.ofNat (applyH8 mt mb m_exp).r7).toVec j = _
      have h := ht_step 7 2 3 h7 h2 h3 _ _ hbits_mb.2.2.1 hbits_mb.2.2.2 (by decide)
      simpa [applyH8, M8.row_2, M8.row_3, M8.row_7, p1ForceN_eq] using h
  refine ⟨mt, mb, m_red, hmt, hmb, hm_red, ⟨?_, ?_, ?_⟩, hback, ?_⟩
  · rw [isRCEF8_iff]
    refine ⟨hstrict, ?_, ?_⟩
    · intro j k
      rw [hm_entry (piv j) k]
      by_cases h1 : (piv j = 4 ∨ piv j = 5) ∧ (piv k = 0 ∨ piv k = 1)
      · have hne : j ≠ k := fun h ↦ by subst h; rcases h1 with ⟨ha | ha, hb | hb⟩ <;> simp_all
        simp [h1, hne]
      · by_cases h2 : (piv j = 6 ∨ piv j = 7) ∧ (piv k = 2 ∨ piv k = 3)
        · have hne : j ≠ k := fun h ↦ by subst h; rcases h2 with ⟨ha | ha, hb | hb⟩ <;> simp_all
          simp [h1, h2, hne]
        · simp only [h1, h2, ↓reduceIte]; exact hpiv_id j k
    · intro i j hij
      rw [hm_entry i j]
      split_ifs
      · rfl
      · rfl
      · exact habove i j hij
  · intro t ht j hj
    rw [hm_entry t j]; simp [ht, hj]
  · intro t ht j hj
    rw [hm_entry t j]
    have hnot : ¬((t = 4 ∨ t = 5) ∧ (piv j = 0 ∨ piv j = 1)) := by
      rintro ⟨h1, _⟩
      rcases ht with rfl | rfl <;> rcases h1 with h | h <;> exact absurd h (by decide)
    simp [hnot, ht, hj]
  · intro i j hnot
    rw [hm_entry i j]
    have h1 : ¬((i = 4 ∨ i = 5) ∧ (piv j = 0 ∨ piv j = 1)) := fun h ↦ hnot (Or.inl h)
    have h2 : ¬((i = 6 ∨ i = 7) ∧ (piv j = 2 ∨ piv j = 3)) := fun h ↦ hnot (Or.inr h)
    simp [h1, h2]

/-- All 4-bit values `v < 16` supported on the bitmask `mask < 16`. -/
@[expose] def subMask : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 2]
  | 3 => [0, 1, 2, 3]
  | 4 => [0, 4]
  | 5 => [0, 1, 4, 5]
  | 6 => [0, 2, 4, 6]
  | 7 => [0, 1, 2, 3, 4, 5, 6, 7]
  | 8 => [0, 8]
  | 9 => [0, 1, 8, 9]
  | 10 => [0, 2, 8, 10]
  | 11 => [0, 1, 2, 3, 8, 9, 10, 11]
  | 12 => [0, 4, 8, 12]
  | 13 => [0, 1, 4, 5, 8, 9, 12, 13]
  | 14 => [0, 2, 4, 6, 8, 10, 12, 14]
  | _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem mem_subMask_lt16 {mask v : ℕ} (hv : v ∈ subMask mask) : v < 16 := by
  by_cases hm : mask < 15
  · interval_cases mask <;> simp [subMask] at hv <;> omega
  · have : subMask mask = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
      cases mask with
      | zero => omega
      | succ n =>
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => omega
        | _ + 14 => rfl
    rw [this] at hv; simp at hv; omega

theorem mem_subMask_iff (mask v : ℕ) (hm : mask < 16) (hv : v < 16) :
    v ∈ subMask mask ↔ ∀ j : Fin 4, (R4.ofNat mask).get j = false → (R4.ofNat v).toVec j = 0 := by
  interval_cases mask <;> interval_cases v <;> decide

/-! ## Zero-RCEF Pair-Swap Symmetries (for `grid2x4DiagPair`) -/

/-- Swap two adjacent rows `2k ↔ 2k + 1` of `Fin 8`. -/
@[expose] def pairSwap8 (k : Fin 4) : Equiv.Perm (Fin 8) :=
  Equiv.swap ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩

theorem pairSwap8_apply_even (k : Fin 4) :
    pairSwap8 k ⟨2 * k.val, by omega⟩ = ⟨2 * k.val + 1, by omega⟩ :=
  Equiv.swap_apply_left _ _

theorem pairSwap8_apply_odd (k : Fin 4) :
    pairSwap8 k ⟨2 * k.val + 1, by omega⟩ = ⟨2 * k.val, by omega⟩ :=
  Equiv.swap_apply_right _ _

theorem pairSwap8_apply_of_ne (k : Fin 4) (i : Fin 8)
    (h0 : i ≠ ⟨2 * k.val, by omega⟩) (h1 : i ≠ ⟨2 * k.val + 1, by omega⟩) :
    pairSwap8 k i = i :=
  Equiv.swap_apply_of_ne_of_ne h0 h1

theorem pairSwap8_apply (k : Fin 4) (i : Fin 8) :
    pairSwap8 k i =
      if i = ⟨2 * k.val, by omega⟩ then ⟨2 * k.val + 1, by omega⟩
      else if i = ⟨2 * k.val + 1, by omega⟩ then ⟨2 * k.val, by omega⟩
      else i :=
  Equiv.swap_apply_def _ _ _

/-- If `IsRCEF8 M piv` has a non-pivot at `2k` and a pivot at `2k + 1 = piv j₀`, then swapping rows
`2k ↔ 2k + 1` preserves `IsRCEF8` in place with `piv' j₀ = 2k` (zero re-RCEF needed). -/
theorem rcef8_pair_swap_pivot {M : Matrix (Fin 8) (Fin 4) (ZMod 2)} {piv : Fin 4 → Fin 8}
    (hM : IsRCEF8 M piv) (k : Fin 4) (j₀ : Fin 4)
    (h0 : ∀ j : Fin 4, piv j ≠ ⟨2 * k.val, by omega⟩)
    (h1 : piv j₀ = ⟨2 * k.val + 1, by omega⟩) :
    IsRCEF8 (M.submatrix (pairSwap8 k) id)
      (Function.update piv j₀ ⟨2 * k.val, by omega⟩) := by
  rw [isRCEF8_iff] at hM ⊢
  rcases hM with ⟨hstrict, hpiv_id, habove⟩
  let e0 : Fin 8 := ⟨2 * k.val, by omega⟩
  let e1 : Fin 8 := ⟨2 * k.val + 1, by omega⟩
  let piv' : Fin 4 → Fin 8 := Function.update piv j₀ e0
  have hle : ∀ j, piv' j ≤ piv j := by
    intro j
    by_cases hj : j = j₀
    · subst hj; simp [piv', h1, Fin.le_iff_val_le_val, e0]
    · simp [piv', hj]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = j₀
    · subst ha
      have hne : b ≠ a := ne_of_gt hab
      simp only [Function.update_self, Function.update_of_ne hne]
      have hlt : piv a < piv b := hstrict hab
      rw [h1] at hlt
      exact lt_trans (by change (2 * k.val : ℕ) < 2 * k.val + 1; omega) hlt
    · by_cases hb : b = j₀
      · subst hb
        simp only [Function.update_self, Function.update_of_ne ha]
        have hlt : piv a < piv b := hstrict hab
        rw [h1] at hlt
        have hne0 : piv a ≠ e0 := h0 a
        have hv : (piv a).val < 2 * k.val + 1 := hlt
        have hvne : (piv a).val ≠ 2 * k.val := fun heq ↦ hne0 (Fin.ext heq)
        change (piv a).val < 2 * k.val
        omega
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb]
        exact hstrict hab
  · intro j c
    simp only [Matrix.submatrix_apply, id_eq]
    by_cases hj : j = j₀
    · subst hj
      simp only [Function.update_self]
      rw [pairSwap8_apply_even k, ← h1]
      exact hpiv_id j c
    · simp only [Function.update_of_ne hj]
      have hne0 : piv j ≠ e0 := h0 j
      have hne1 : piv j ≠ e1 := fun heq ↦ hj (hstrict.injective (heq.trans h1.symm))
      rw [pairSwap8_apply_of_ne k (piv j) hne0 hne1]
      exact hpiv_id j c
  · intro i j hij
    simp only [Matrix.submatrix_apply, id_eq]
    by_cases hi0 : i = e0
    · subst hi0
      rw [pairSwap8_apply_even k, ← h1]
      have hlt : piv' j₀ < piv' j := by simpa [piv'] using hij
      have hne : j₀ ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
      rw [hpiv_id j₀ j]
      simp [hne]
    · by_cases hi1 : i = e1
      · subst hi1
        rw [pairSwap8_apply_odd k]
        have hlt : e0 < piv j := lt_trans (by change (2 * k.val : ℕ) < 2 * k.val + 1; omega)
          (lt_of_lt_of_le hij (hle j))
        exact habove e0 j hlt
      · rw [pairSwap8_apply_of_ne k i hi0 hi1]
        exact habove i j (lt_of_lt_of_le hij (hle j))

/-- If neither `2k` nor `2k + 1` is a pivot row of `IsRCEF8 M piv`, then swapping rows
`2k ↔ 2k + 1` preserves `IsRCEF8 M' piv` with the exact same pivots. -/
theorem rcef8_pair_swap_nonpiv {M : Matrix (Fin 8) (Fin 4) (ZMod 2)} {piv : Fin 4 → Fin 8}
    (hM : IsRCEF8 M piv) (k : Fin 4)
    (h0 : ∀ j : Fin 4, piv j ≠ ⟨2 * k.val, by omega⟩)
    (h1 : ∀ j : Fin 4, piv j ≠ ⟨2 * k.val + 1, by omega⟩) :
    IsRCEF8 (M.submatrix (pairSwap8 k) id) piv := by
  rw [isRCEF8_iff] at hM ⊢
  rcases hM with ⟨hstrict, hpiv_id, habove⟩
  let e0 : Fin 8 := ⟨2 * k.val, by omega⟩
  let e1 : Fin 8 := ⟨2 * k.val + 1, by omega⟩
  refine ⟨hstrict, fun j c ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Matrix.submatrix_apply, id_eq]
    rw [pairSwap8_apply_of_ne k (piv j) (h0 j) (h1 j)]
    exact hpiv_id j c
  · simp only [Matrix.submatrix_apply, id_eq]
    by_cases hi0 : i = e0
    · subst hi0
      rw [pairSwap8_apply_even k]
      have hne1 : piv j ≠ e1 := h1 j
      have hv : 2 * k.val < (piv j).val := hij
      have hvne : (piv j).val ≠ 2 * k.val + 1 := fun heq ↦ hne1 (Fin.ext heq)
      exact habove e1 j (by change 2 * k.val + 1 < (piv j).val; omega)
    · by_cases hi1 : i = e1
      · subst hi1
        rw [pairSwap8_apply_odd k]
        exact habove e0 j (lt_trans (by change (2 * k.val : ℕ) < 2 * k.val + 1; omega) hij)
      · rw [pairSwap8_apply_of_ne k i hi0 hi1]
        exact habove i j hij

end Papers.arxiv_2303_07302

end
