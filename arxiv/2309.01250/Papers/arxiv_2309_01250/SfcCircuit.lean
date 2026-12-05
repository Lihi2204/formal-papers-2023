module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Longest Common Substring and Longest Palindromic Substring in
   $\tilde{\mathcal{O}}(\sqrt{n})$ Time", arXiv:2309.01250, https://arxiv.org/abs/2309.01250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01250.StatsMerge
import Mathlib.Tactic.NormNum

/-!
# String Factor Check Circuit (`SFC`)

This module constructs the balanced binary `RunStats` reduction tree and the full Bennett-uncomputed
String Factor Check subroutine `SFC` (`arXiv:2309.01250`, Section 4, `main.tex:383-393`, Table 2):

- `sfcTreeAncSize`, `sfcTreeCircuit`: balanced binary reduction tree of height `h` evaluating
  `RunStats.evalPow h` in depth `≤ 4 + h * mergeDepth q`.
- `sfcAncSize`, `sfcCircuit`: full `SFC` circuit computing `psiPred x y 0 d` (for `d ≤ 2^p`) in
  depth `≤ 72 * p^2 + 264 * p + 2 ⌈log₂ w⌉ + 223 = O(log² n + log w)`, improving on the
  `O(log³ n)` / `O(log⁴ n)` Table 2 upper bounds.
-/

namespace Papers.arxiv_2309_01250

open Cslib.Quantum

public section

/-! ### Balanced Binary Reduction Tree (`sfcTreeCircuit`) -/

/-- Number of scratch ancillas for a height-`h` balanced `RunStats` tree on `q`-bit counters. -/
def sfcTreeAncSize (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => statsSize q + statsSize q + sfcTreeAncSize q h + sfcTreeAncSize q h + mergeAncSize q

/-- Internal height-`h` balanced binary reduction tree paired with its wire-set invariant. -/
private noncomputable def sfcTreeCircuitAux {m q : ℕ} (hq : 1 ≤ q) :
    (h : ℕ) → (leaves : Fin (2 ^ h) ↪ Fin m) → (out : Fin (statsSize q) ↪ Fin m) →
    (anc : Fin (sfcTreeAncSize q h) ↪ Fin m) →
    Disjoint (Finset.univ.image leaves) (Finset.univ.image out) →
    Disjoint (Finset.univ.image leaves) (Finset.univ.image anc) →
    Disjoint (Finset.univ.image out) (Finset.univ.image anc) →
    { C : LayeredCircuit m //
        C.wireSet ⊆ Finset.univ.image leaves ∪ Finset.univ.image out ∪ Finset.univ.image anc }
  | 0, leaves, out, _, hlo, _, _ =>
    ⟨leafStatsCircuit hq (leaves ⟨0, by simp⟩) out
      (fun hm ↦ Finset.disjoint_left.mp hlo (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm),
     by
      intro j hj
      have hm := wireSet_leafStatsCircuit_subset hq _ out _ hj
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)⟩
  | h + 1, leaves, out, anc, _, hla, hoa =>
    let S := statsSize q
    let A := sfcTreeAncSize q h
    have h2 : 2 ^ h + 2 ^ h = 2 ^ (h + 1) := by rw [pow_succ]; omega
    have hp1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    let leavesL : Fin (2 ^ h) ↪ Fin m := embSlice leaves 0 (by omega)
    let leavesR : Fin (2 ^ h) ↪ Fin m := embSlice leaves (2 ^ h) (by omega)
    let outL : Fin S ↪ Fin m := embSlice anc 0 (by dsimp only [sfcTreeAncSize, S, A]; omega)
    let outR : Fin S ↪ Fin m := embSlice anc S (by dsimp only [sfcTreeAncSize, S, A]; omega)
    let ancL : Fin A ↪ Fin m := embSlice anc (S + S) (by dsimp only [sfcTreeAncSize, S, A]; omega)
    let ancR : Fin A ↪ Fin m :=
      embSlice anc (S + S + A) (by dsimp only [sfcTreeAncSize, S, A]; omega)
    let mAnc : Fin (mergeAncSize q) ↪ Fin m :=
      embSlice anc (S + S + A + A) (by dsimp only [sfcTreeAncSize, S, A]; omega)
    let cL := sfcTreeCircuitAux hq h leavesL outL ancL
      (Disjoint.mono (image_embSlice_subset leaves _ _) (image_embSlice_subset anc _ _) hla)
      (Disjoint.mono (image_embSlice_subset leaves _ _) (image_embSlice_subset anc _ _) hla)
      (disjoint_embSlice anc (off₁ := 0) (B₁ := S) (off₂ := S + S) (B₂ := A) _ _ (by omega))
    let cR := sfcTreeCircuitAux hq h leavesR outR ancR
      (Disjoint.mono (image_embSlice_subset leaves _ _) (image_embSlice_subset anc _ _) hla)
      (Disjoint.mono (image_embSlice_subset leaves _ _) (image_embSlice_subset anc _ _) hla)
      (disjoint_embSlice anc (off₁ := S) (B₁ := S) (off₂ := S + S + A) (B₂ := A) _ _ (by omega))
    let cM := mergeStatsCircuit outL outR out mAnc
      (disjoint_embSlice anc (off₁ := 0) (B₁ := S) (off₂ := S) (B₂ := S) _ _ (by omega))
      (Disjoint.mono (image_embSlice_subset anc _ _) le_rfl hoa.symm)
      (disjoint_embSlice anc (off₁ := 0) (B₁ := S) (off₂ := S + S + A + A)
        (B₂ := mergeAncSize q) _ _ (by omega))
      (Disjoint.mono (image_embSlice_subset anc _ _) le_rfl hoa.symm)
      (disjoint_embSlice anc (off₁ := S) (B₁ := S) (off₂ := S + S + A + A)
        (B₂ := mergeAncSize q) _ _ (by omega))
      (Disjoint.mono le_rfl (image_embSlice_subset anc _ _) hoa)
    have hLR : Disjoint cL.val.wireSet cR.val.wireSet := by
      refine Disjoint.mono cL.property cR.property ?_
      refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      simp only [Finset.mem_union] at hz1 hz2
      rcases hz1 with (h1 | h1) | h1 <;> rcases hz2 with (h2' | h2') | h2'
      · exact Finset.disjoint_left.mp (disjoint_embSlice leaves (off₁ := 0) (B₁ := 2 ^ h)
          (off₂ := 2 ^ h) (B₂ := 2 ^ h) _ _ (by omega)) h1 h2'
      · exact Finset.disjoint_left.mp hla (image_embSlice_subset leaves _ _ h1)
          (image_embSlice_subset anc _ _ h2')
      · exact Finset.disjoint_left.mp hla (image_embSlice_subset leaves _ _ h1)
          (image_embSlice_subset anc _ _ h2')
      · exact Finset.disjoint_left.mp hla (image_embSlice_subset leaves _ _ h2')
          (image_embSlice_subset anc _ _ h1)
      · exact Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := 0) (B₁ := S)
          (off₂ := S) (B₂ := S) _ _ (by omega)) h1 h2'
      · exact Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := 0) (B₁ := S)
          (off₂ := S + S + A) (B₂ := A) _ _ (by omega)) h1 h2'
      · exact Finset.disjoint_left.mp hla (image_embSlice_subset leaves _ _ h2')
          (image_embSlice_subset anc _ _ h1)
      · exact Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := S) (B₁ := S)
          (off₂ := S + S) (B₂ := A) _ _ (by omega)) h2' h1
      · exact Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := S + S) (B₁ := A)
          (off₂ := S + S + A) (B₂ := A) _ _ (by omega)) h1 h2'
    ⟨LayeredCircuit.seq (LayeredCircuit.par cL.val cR.val hLR) cM, by
      intro j hj
      simp only [LayeredCircuit.wireSet_seq, LayeredCircuit.wireSet_par,
        Finset.mem_union] at hj ⊢
      rcases hj with (hL | hR) | hM
      · have hm := cL.property hL
        simp only [Finset.mem_union] at hm
        rcases hm with (h1 | h1) | h1
        · exact Or.inl (Or.inl (image_embSlice_subset leaves _ _ h1))
        · exact Or.inr (image_embSlice_subset anc _ _ h1)
        · exact Or.inr (image_embSlice_subset anc _ _ h1)
      · have hm := cR.property hR
        simp only [Finset.mem_union] at hm
        rcases hm with (h1 | h1) | h1
        · exact Or.inl (Or.inl (image_embSlice_subset leaves _ _ h1))
        · exact Or.inr (image_embSlice_subset anc _ _ h1)
        · exact Or.inr (image_embSlice_subset anc _ _ h1)
      · have hm := wireSet_mergeStatsCircuit_subset _ _ _ _ _ _ _ _ _ _ hM
        simp only [Finset.mem_union] at hm
        rcases hm with ((h1 | h1) | h1) | h1
        · exact Or.inr (image_embSlice_subset anc _ _ h1)
        · exact Or.inr (image_embSlice_subset anc _ _ h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (image_embSlice_subset anc _ _ h1)⟩

/-- Balanced binary reduction tree of height `h` (`depth ≤ 4 + h * mergeDepth q`): evaluates
`RunStats.evalPow h` on `2^h` input leaf wires into clean `out` using clean `anc`, leaving
`leaves` and all external wires untouched. -/
noncomputable def sfcTreeCircuit {m q : ℕ} (hq : 1 ≤ q) (h : ℕ)
    (leaves : Fin (2 ^ h) ↪ Fin m) (out : Fin (statsSize q) ↪ Fin m)
    (anc : Fin (sfcTreeAncSize q h) ↪ Fin m)
    (hlo : Disjoint (Finset.univ.image leaves) (Finset.univ.image out))
    (hla : Disjoint (Finset.univ.image leaves) (Finset.univ.image anc))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image anc)) : LayeredCircuit m :=
  (sfcTreeCircuitAux hq h leaves out anc hlo hla hoa).val

theorem depth_sfcTreeCircuit_le {m q : ℕ} (hq : 1 ≤ q) (h : ℕ)
    (leaves : Fin (2 ^ h) ↪ Fin m) (out : Fin (statsSize q) ↪ Fin m)
    (anc : Fin (sfcTreeAncSize q h) ↪ Fin m)
    (hlo : Disjoint (Finset.univ.image leaves) (Finset.univ.image out))
    (hla : Disjoint (Finset.univ.image leaves) (Finset.univ.image anc))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image anc)) :
    (sfcTreeCircuit hq h leaves out anc hlo hla hoa).depth ≤ 4 + h * mergeDepth q := by
  induction h generalizing out with
  | zero =>
    simp [sfcTreeCircuit, sfcTreeCircuitAux, depth_leafStatsCircuit]
  | succ h ih =>
    simp only [sfcTreeCircuit, sfcTreeCircuitAux, LayeredCircuit.depth_seq,
      LayeredCircuit.depth_par]
    simp only [sfcTreeCircuit] at ih
    have hmul : (h + 1) * mergeDepth q = h * mergeDepth q + mergeDepth q := Nat.succ_mul h _
    calc _ ≤ (4 + h * mergeDepth q) + mergeDepth q :=
          Nat.add_le_add (max_le (ih ..) (ih ..)) (depth_mergeStatsCircuit_le ..)
      _ = 4 + (h + 1) * mergeDepth q := by omega

theorem wireSet_sfcTreeCircuit_subset {m q : ℕ} (hq : 1 ≤ q) (h : ℕ)
    (leaves : Fin (2 ^ h) ↪ Fin m) (out : Fin (statsSize q) ↪ Fin m)
    (anc : Fin (sfcTreeAncSize q h) ↪ Fin m)
    (hlo : Disjoint (Finset.univ.image leaves) (Finset.univ.image out))
    (hla : Disjoint (Finset.univ.image leaves) (Finset.univ.image anc))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image anc)) :
    (sfcTreeCircuit hq h leaves out anc hlo hla hoa).wireSet ⊆
      Finset.univ.image leaves ∪ Finset.univ.image out ∪ Finset.univ.image anc :=
  (sfcTreeCircuitAux hq h leaves out anc hlo hla hoa).property

theorem eval_sfcTreeCircuit_ket {m q : ℕ} (hq : 1 ≤ q) (h : ℕ) (hfit : 2 ^ h < 2 ^ q)
    (leaves : Fin (2 ^ h) ↪ Fin m) (out : Fin (statsSize q) ↪ Fin m)
    (anc : Fin (sfcTreeAncSize q h) ↪ Fin m)
    (hlo : Disjoint (Finset.univ.image leaves) (Finset.univ.image out))
    (hla : Disjoint (Finset.univ.image leaves) (Finset.univ.image anc))
    (hoa : Disjoint (Finset.univ.image out) (Finset.univ.image anc))
    (x : Fin m → Bool)
    (hcleanO : ∀ i : Fin (statsSize q), x (out i) = false)
    (hcleanA : ∀ i : Fin (sfcTreeAncSize q h), x (anc i) = false) :
    ∃ y : Fin m → Bool,
      (sfcTreeCircuit hq h leaves out anc hlo hla hoa).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image out → j ∉ Finset.univ.image anc → y j = x j) ∧
      encodesStats y out (RunStats.evalPow h (x ∘ leaves)) := by
  induction h generalizing out x with
  | zero =>
    obtain ⟨y, hy_eval, hy_off, hy_enc⟩ := eval_leafStatsCircuit_ket hq (leaves ⟨0, by simp⟩) out
      (fun hm ↦ Finset.disjoint_left.mp hlo (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm)
      x hcleanO
    rw [RunStats.evalPow_zero]
    exact ⟨y, hy_eval, fun j hO _ ↦ hy_off j hO, hy_enc⟩
  | succ h ih =>
    let S := statsSize q
    let A := sfcTreeAncSize q h
    have h2 : 2 ^ h + 2 ^ h = 2 ^ (h + 1) := by rw [pow_succ]; omega
    have hp1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hfit' : 2 ^ h < 2 ^ q := by omega
    let leavesL : Fin (2 ^ h) ↪ Fin m := embSlice leaves 0 (by omega)
    let leavesR : Fin (2 ^ h) ↪ Fin m := embSlice leaves (2 ^ h) (by omega)
    let outL : Fin S ↪ Fin m := embSlice anc 0 (by dsimp only [sfcTreeAncSize, S, A]; omega)
    let outR : Fin S ↪ Fin m := embSlice anc S (by dsimp only [sfcTreeAncSize, S, A]; omega)
    let ancL : Fin A ↪ Fin m := embSlice anc (S + S) (by dsimp only [sfcTreeAncSize, S, A]; omega)
    let ancR : Fin A ↪ Fin m :=
      embSlice anc (S + S + A) (by dsimp only [sfcTreeAncSize, S, A]; omega)
    let mAnc : Fin (mergeAncSize q) ↪ Fin m :=
      embSlice anc (S + S + A + A) (by dsimp only [sfcTreeAncSize, S, A]; omega)
    obtain ⟨y1, hy1_eval, hy1_off, hy1_enc⟩ := ih hfit' leavesL outL ancL
      (Disjoint.mono (image_embSlice_subset leaves _ _) (image_embSlice_subset anc _ _) hla)
      (Disjoint.mono (image_embSlice_subset leaves _ _) (image_embSlice_subset anc _ _) hla)
      (disjoint_embSlice anc (off₁ := 0) (B₁ := S) (off₂ := S + S) (B₂ := A) _ _ (by omega))
      x (fun i ↦ by rw [embSlice_apply]; exact hcleanA _)
      (fun i ↦ by rw [embSlice_apply]; exact hcleanA _)
    have hy1_outR : ∀ i : Fin S, y1 (outR i) = false := fun i ↦ by
      rw [hy1_off _ (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := 0) (B₁ := S)
            (off₂ := S) (B₂ := S) _ _ (by omega)) hm
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := S) (B₁ := S)
            (off₂ := S + S) (B₂ := A) _ _ (by omega))
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm), embSlice_apply, hcleanA _]
    have hy1_ancR : ∀ i : Fin A, y1 (ancR i) = false := fun i ↦ by
      rw [hy1_off _ (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := 0) (B₁ := S)
            (off₂ := S + S + A) (B₂ := A) _ _ (by omega)) hm
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := S + S) (B₁ := A)
            (off₂ := S + S + A) (B₂ := A) _ _ (by omega)) hm
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))), embSlice_apply, hcleanA _]
    obtain ⟨y2, hy2_eval, hy2_off, hy2_enc⟩ := ih hfit' leavesR outR ancR
      (Disjoint.mono (image_embSlice_subset leaves _ _) (image_embSlice_subset anc _ _) hla)
      (Disjoint.mono (image_embSlice_subset leaves _ _) (image_embSlice_subset anc _ _) hla)
      (disjoint_embSlice anc (off₁ := S) (B₁ := S) (off₂ := S + S + A) (B₂ := A) _ _ (by omega))
      y1 hy1_outR hy1_ancR
    have hy2_outL : encodesStats y2 outL (RunStats.evalPow h (x ∘ leavesL)) :=
      encodesStats_of_eq_on (fun i ↦ hy2_off _
        (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := 0) (B₁ := S)
          (off₂ := S) (B₂ := S) _ _ (by omega))
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)
        (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := 0) (B₁ := S)
          (off₂ := S + S + A) (B₂ := A) _ _ (by omega))
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm)) hy1_enc
    have hy1_leavesR : y1 ∘ leavesR = x ∘ leavesR := funext fun i ↦ hy1_off _
      (fun hm ↦ Finset.disjoint_left.mp hla
        (image_embSlice_subset leaves _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (image_embSlice_subset anc _ _ hm))
      (fun hm ↦ Finset.disjoint_left.mp hla
        (image_embSlice_subset leaves _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (image_embSlice_subset anc _ _ hm))
    rw [hy1_leavesR] at hy2_enc
    have hy2_notA : ∀ j, j ∉ Finset.univ.image anc → y2 j = x j := fun j hj ↦ by
      rw [hy2_off j (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))
            (fun hm ↦ hj (image_embSlice_subset anc _ _ hm)),
        hy1_off j (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))
          (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))]
    have hy2_out : ∀ i : Fin S, y2 (out i) = false := fun i ↦ by
      rw [hy2_notA _ fun hm ↦ Finset.disjoint_left.mp hoa
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm, hcleanO i]
    have hy2_mAnc : ∀ i : Fin (mergeAncSize q), y2 (mAnc i) = false := fun i ↦ by
      rw [hy2_off _ (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := S) (B₁ := S)
            (off₂ := S + S + A + A) (B₂ := mergeAncSize q) _ _ (by omega)) hm
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := S + S + A) (B₁ := A)
            (off₂ := S + S + A + A) (B₂ := mergeAncSize q) _ _ (by omega)) hm
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
        hy1_off _ (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := 0) (B₁ := S)
            (off₂ := S + S + A + A) (B₂ := mergeAncSize q) _ _ (by omega)) hm
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := S + S) (B₁ := A)
            (off₂ := S + S + A + A) (B₂ := mergeAncSize q) _ _ (by omega)) hm
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
        embSlice_apply, hcleanA _]
    have hLbd := RunStats.evalPow_bounds h (x ∘ leavesL)
    have hRbd := RunStats.evalPow_bounds h (x ∘ leavesR)
    obtain ⟨y3, hy3_eval, hy3_off, hy3_enc⟩ := eval_mergeStatsCircuit_ket outL outR out mAnc
      (disjoint_embSlice anc (off₁ := 0) (B₁ := S) (off₂ := S) (B₂ := S) _ _ (by omega))
      (Disjoint.mono (image_embSlice_subset anc _ _) le_rfl hoa.symm)
      (disjoint_embSlice anc (off₁ := 0) (B₁ := S) (off₂ := S + S + A + A)
        (B₂ := mergeAncSize q) _ _ (by omega))
      (Disjoint.mono (image_embSlice_subset anc _ _) le_rfl hoa.symm)
      (disjoint_embSlice anc (off₁ := S) (B₁ := S) (off₂ := S + S + A + A)
        (B₂ := mergeAncSize q) _ _ (by omega))
      (Disjoint.mono le_rfl (image_embSlice_subset anc _ _) hoa)
      y2 _ _ hy2_outL hy2_enc hy2_out hy2_mAnc (by omega) (by omega) (by omega)
    refine ⟨y3, ?_, ?_, ?_⟩
    · dsimp only [sfcTreeCircuit, sfcTreeCircuitAux]
      simp only [LayeredCircuit.eval_seq, LayeredCircuit.eval_par]
      simp only [sfcTreeCircuit] at hy1_eval hy2_eval
      rw [hy1_eval, hy2_eval, hy3_eval]
    · intro j hO hA
      rw [hy3_off j hO (fun hm ↦ hA (image_embSlice_subset anc _ _ hm)), hy2_notA j hA]
    · have hLf : x ∘ leavesL = fun i : Fin (2 ^ h) ↦ (x ∘ leaves) ⟨i.val, by omega⟩ :=
        funext fun i ↦ by simp [leavesL, embSlice_apply]
      have hRf : x ∘ leavesR = fun i : Fin (2 ^ h) ↦ (x ∘ leaves) ⟨2 ^ h + i.val, by omega⟩ :=
        funext fun i ↦ by simp [leavesR, embSlice_apply]
      rw [RunStats.evalPow_succ]
      simpa [hLf, hRf] using hy3_enc

/-! ### String Factor Check (`sfcCompute` and `sfcCircuit`) -/

/-- Per-position character-equality scratch size for `sfcCircuit`. -/
def sfcEqRowSize (w : ℕ) : ℕ := w + (w - 1)

/-- Total scratch ancillas for `sfcCircuit` on length-`2^p` strings over `w`-bit characters. -/
def sfcAncSize (p w : ℕ) : ℕ :=
  2 ^ p * sfcEqRowSize w + 2 ^ (p + 1) + statsSize (p + 2) +
    sfcTreeAncSize (p + 2) (p + 1) + 1 + (p + 3)

private def sfcOutWire {m p w : ℕ} (anc : Fin (sfcAncSize p w) ↪ Fin m) : Fin m :=
  anc ⟨2 ^ p * sfcEqRowSize w + 2 ^ (p + 1) + statsSize (p + 2) +
    sfcTreeAncSize (p + 2) (p + 1) + 1 + (p + 2), by dsimp only [sfcAncSize]; omega⟩

/-- Forward (uncomputed) body of `SFC`: computes `psiPred x y 0 d` into `sfcOutWire anc`. -/
private noncomputable def sfcCompute {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (anc : Fin (sfcAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc)) :
    LayeredCircuit m :=
  let o1 := 2 ^ p * sfcEqRowSize w
  let o2 := o1 + 2 ^ (p + 1)
  let o3 := o2 + statsSize (p + 2)
  let o4 := o3 + sfcTreeAncSize (p + 2) (p + 1)
  let o5 := o4 + 1
  let eqPool : Fin (2 ^ p * sfcEqRowSize w) ↪ Fin m :=
    embSlice anc 0 (by
      have : 1 ≤ 2 ^ (p + 1) := Nat.one_le_two_pow; dsimp only [sfcAncSize]; omega)
  let leaves : Fin (2 ^ (p + 1)) ↪ Fin m :=
    embSlice anc o1 (by dsimp only [sfcAncSize, o1]; omega)
  let rootStats : Fin (statsSize (p + 2)) ↪ Fin m :=
    embSlice anc o2 (by dsimp only [sfcAncSize, o1, o2]; omega)
  let treeAnc : Fin (sfcTreeAncSize (p + 2) (p + 1)) ↪ Fin m :=
    embSlice anc o3 (by dsimp only [sfcAncSize, o1, o2, o3]; omega)
  let dZero : Fin m := anc ⟨o4, by dsimp only [sfcAncSize, o1, o2, o3, o4]; omega⟩
  let leCarry : Fin (p + 3) ↪ Fin m :=
    embSlice anc o5 (by dsimp only [sfcAncSize, o1, o2, o3, o4, o5]; omega)
  let rowCirc : Fin (2 ^ p) → LayeredCircuit m := fun k ↦
    let r := embRow eqPool k
    let eqAnc : Fin w ↪ Fin m := embSlice r 0 (by dsimp only [sfcEqRowSize]; omega)
    let eqTree : Fin (w - 1) ↪ Fin m := embSlice r w (by dsimp only [sfcEqRowSize]; omega)
    let eqOut := andTreeOut w hw eqAnc eqTree
    have h2p : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ]; omega
    let lv1 := leaves ⟨k.val, by omega⟩
    let lv2 := leaves ⟨2 ^ p + k.val, by omega⟩
    have heq_in : eqOut ∈ Finset.univ.image r := by
      rcases Finset.mem_union.mp (mem_andTreeOut w hw eqAnc eqTree) with h1 | h2
      · exact image_embSlice_subset r _ _ h1
      · exact image_embSlice_subset r _ _ h2
    have hr_lv : Disjoint (Finset.univ.image r) (Finset.univ.image leaves) :=
      Disjoint.mono_left (image_embRow_subset eqPool k)
        (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o1) (B₂ := 2 ^ (p + 1))
          _ _ (by omega))
    have hne1 : eqOut ≠ lv1 := fun h ↦
      Finset.disjoint_left.mp hr_lv heq_in (h ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    have hne2 : eqOut ≠ lv2 := fun h ↦
      Finset.disjoint_left.mp hr_lv heq_in (h ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    LayeredCircuit.seq
      (eqBitsCircuit hw (embRow xStr k) (embRow yStr k) eqAnc eqTree
        (Disjoint.mono (image_embRow_subset xStr k) (image_embRow_subset yStr k) hxy)
        (Disjoint.mono (image_embRow_subset xStr k)
          ((image_embSlice_subset r _ _).trans
            ((image_embRow_subset eqPool k).trans (image_embSlice_subset anc _ _))) hxa)
        (Disjoint.mono (image_embRow_subset yStr k)
          ((image_embSlice_subset r _ _).trans
            ((image_embRow_subset eqPool k).trans (image_embSlice_subset anc _ _))) hya)
        (disjoint_embSlice r (off₁ := 0) (B₁ := w) (off₂ := w) (B₂ := w - 1) _ _ (by omega)))
      (LayeredCircuit.seq (cnotGate eqOut lv1 hne1) (cnotGate eqOut lv2 hne2))
  have hrowWs : ∀ k : Fin (2 ^ p), (rowCirc k).wireSet ⊆
      Finset.univ.image (embRow xStr k) ∪ Finset.univ.image (embRow yStr k) ∪
        Finset.univ.image (embRow eqPool k) ∪
        {leaves ⟨k.val, by rw [pow_succ]; omega⟩,
         leaves ⟨2 ^ p + k.val, by rw [pow_succ]; omega⟩} := by
    intro k z hz
    simp only [rowCirc, LayeredCircuit.wireSet_seq, Finset.mem_union] at hz
    rcases hz with h1 | (h2 | h3)
    · have hm := wireSet_eqBitsCircuit_subset hw _ _ _ _ _ _ _ _ h1
      simp only [Finset.mem_union] at hm
      rcases hm with ((h | h) | h) | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
    · rw [wireSet_cnotGate] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · rcases Finset.mem_union.mp (mem_andTreeOut w hw _ _) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · rw [wireSet_cnotGate] at h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl
      · rcases Finset.mem_union.mp (mem_andTreeOut w hw _ _) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hrowDisj : (List.ofFn rowCirc).Pairwise (fun c₁ c₂ ↦ Disjoint c₁.wireSet c₂.wireSet) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    set k₁ : Fin (2 ^ p) := ⟨i, by simpa using hi⟩
    set k₂ : Fin (2 ^ p) := ⟨j, by simpa using hj⟩
    have hne : k₁ ≠ k₂ := fun h ↦ by have := Fin.mk.inj h; omega
    refine Disjoint.mono (hrowWs k₁) (hrowWs k₂) ?_
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    have heq_lv : Disjoint (Finset.univ.image eqPool) (Finset.univ.image leaves) :=
      disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o1) (B₂ := 2 ^ (p + 1)) _ _ (by omega)
    rcases hz₁ with ((h1 | h1) | h1) | (rfl | rfl) <;>
      rcases hz₂ with ((h2 | h2) | h2) | (h2 | h2)
    · exact Finset.disjoint_left.mp (disjoint_embRow xStr hne) h1 h2
    · exact Finset.disjoint_left.mp hxy (image_embRow_subset xStr k₁ h1)
        (image_embRow_subset yStr k₂ h2)
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₁ h1)
        (image_embSlice_subset anc _ _ (image_embRow_subset eqPool k₂ h2))
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₁ h1)
        (h2 ▸ image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₁ h1)
        (h2 ▸ image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hxy (image_embRow_subset xStr k₂ h2)
        (image_embRow_subset yStr k₁ h1)
    · exact Finset.disjoint_left.mp (disjoint_embRow yStr hne) h1 h2
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₁ h1)
        (image_embSlice_subset anc _ _ (image_embRow_subset eqPool k₂ h2))
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₁ h1)
        (h2 ▸ image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₁ h1)
        (h2 ▸ image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₂ h2)
        (image_embSlice_subset anc _ _ (image_embRow_subset eqPool k₁ h1))
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₂ h2)
        (image_embSlice_subset anc _ _ (image_embRow_subset eqPool k₁ h1))
    · exact Finset.disjoint_left.mp (disjoint_embRow eqPool hne) h1 h2
    · exact Finset.disjoint_left.mp heq_lv (image_embRow_subset eqPool k₁ h1)
        (h2 ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    · exact Finset.disjoint_left.mp heq_lv (image_embRow_subset eqPool k₁ h1)
        (h2 ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₂ h2)
        (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₂ h2)
        (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp heq_lv (image_embRow_subset eqPool k₂ h2)
        (Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    · have := Fin.mk.inj (leaves.injective h2); omega
    · have := Fin.mk.inj (leaves.injective h2); have := k₁.isLt; omega
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₂ h2)
        (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₂ h2)
        (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp heq_lv (image_embRow_subset eqPool k₂ h2)
        (Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    · have := Fin.mk.inj (leaves.injective h2); have := k₂.isLt; omega
    · have := Fin.mk.inj (leaves.injective h2); omega
  let stage1 := LayeredCircuit.parList (List.ofFn rowCirc) hrowDisj
  let stage2 := sfcTreeCircuit (q := p + 2) (by omega) (p + 1) leaves rootStats treeAnc
    (disjoint_embSlice anc (off₁ := o1) (B₁ := 2 ^ (p + 1)) (off₂ := o2) (B₂ := statsSize (p + 2))
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := o1) (B₁ := 2 ^ (p + 1)) (off₂ := o3)
      (B₂ := sfcTreeAncSize (p + 2) (p + 1)) _ _ (by omega))
    (disjoint_embSlice anc (off₁ := o2) (B₁ := statsSize (p + 2)) (off₂ := o3)
      (B₂ := sfcTreeAncSize (p + 2) (p + 1)) _ _ (by omega))
  have hdZero : dZero ∉ Finset.univ.image dReg := fun hm ↦
    Finset.disjoint_left.mp hda hm (Finset.mem_image_of_mem anc (Finset.mem_univ _))
  let dPad : Fin (p + 2) ↪ Fin m := embSnoc dReg dZero hdZero
  have hdPad_best : Disjoint (Finset.univ.image dPad)
      (Finset.univ.image (statsBest rootStats)) := by
    rw [image_embSnoc]
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have hz2' := image_statsBest_subset rootStats hz2
    rcases Finset.mem_insert.mp hz1 with rfl | hz1
    · rcases Finset.mem_image.mp hz2' with ⟨i, _, hi⟩
      rw [embSlice_apply] at hi
      have := Fin.mk.inj (anc.injective hi)
      dsimp only [o2, o3, o4] at this
      have := i.isLt
      omega
    · exact Finset.disjoint_left.mp hda hz1 (image_embSlice_subset anc _ _ hz2')
  have hdPad_car : Disjoint (Finset.univ.image dPad) (Finset.univ.image leCarry) := by
    rw [image_embSnoc]
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rcases Finset.mem_insert.mp hz1 with rfl | hz1
    · rcases Finset.mem_image.mp hz2 with ⟨i, _, hi⟩
      rw [embSlice_apply] at hi
      have := Fin.mk.inj (anc.injective hi)
      dsimp only [o5] at this
      omega
    · exact Finset.disjoint_left.mp hda hz1 (image_embSlice_subset anc _ _ hz2)
  have hbest_car : Disjoint (Finset.univ.image (statsBest rootStats))
      (Finset.univ.image leCarry) :=
    Disjoint.mono_left (image_statsBest_subset rootStats)
      (disjoint_embSlice anc (off₁ := o2) (B₁ := statsSize (p + 2)) (off₂ := o5) (B₂ := p + 3)
        _ _ (by dsimp only [o2, o3, o4, o5]; omega))
  let stage3 := leCircuit dPad (statsBest rootStats) leCarry hdPad_best hdPad_car hbest_car
  let _ := hxd; let _ := hyd
  LayeredCircuit.seq stage1 (LayeredCircuit.seq stage2 stage3)

private theorem depth_sfcCompute_le {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (anc : Fin (sfcAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc)) :
    (sfcCompute hw xStr yStr dReg anc hxy hxd hxa hyd hya hda).depth ≤
      36 * p ^ 2 + 132 * p + Nat.clog 2 w + 111 := by
  simp only [sfcCompute, LayeredCircuit.depth_seq, depth_leCircuit]
  have hmd : mergeDepth (p + 2) ≤ 36 * p + 91 := mergeDepth_add_two_le p
  have hmul : (p + 1) * mergeDepth (p + 2) ≤ (p + 1) * (36 * p + 91) :=
    Nat.mul_le_mul_left (p + 1) hmd
  have hsq : (p + 1) * (36 * p + 91) = 36 * p ^ 2 + 127 * p + 91 := by ring
  calc _ ≤ (Nat.clog 2 w + 5) + ((4 + (p + 1) * mergeDepth (p + 2)) + (5 * (p + 2) + 1)) :=
        Nat.add_le_add
          (LayeredCircuit.depth_parList_le _ _ (d := Nat.clog 2 w + 5) fun C hC ↦ by
            rcases List.mem_ofFn.mp hC with ⟨k, rfl⟩
            simp only [LayeredCircuit.depth_seq, depth_cnotGate]
            calc _ ≤ (Nat.clog 2 w + 3) + (1 + 1) :=
                  Nat.add_le_add (depth_eqBitsCircuit_le hw ..) le_rfl
              _ = Nat.clog 2 w + 5 := by omega)
          (Nat.add_le_add (depth_sfcTreeCircuit_le (q := p + 2) (by omega) (p + 1) ..) le_rfl)
    _ ≤ 36 * p ^ 2 + 132 * p + Nat.clog 2 w + 111 := by omega

private theorem wireSet_sfcCompute_subset {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (anc : Fin (sfcAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc)) :
    (sfcCompute hw xStr yStr dReg anc hxy hxd hxa hyd hya hda).wireSet ⊆
      Finset.univ.image xStr ∪ Finset.univ.image yStr ∪
        Finset.univ.image dReg ∪ Finset.univ.image anc := by
  intro j hj
  simp only [sfcCompute, LayeredCircuit.wireSet_seq, LayeredCircuit.mem_wireSet_parList,
    Finset.mem_union] at hj
  rcases hj with ⟨C, hC, hjC⟩ | (hj2 | hj3)
  · rcases List.mem_ofFn.mp hC with ⟨k, rfl⟩
    simp only [LayeredCircuit.wireSet_seq, Finset.mem_union] at hjC
    rcases hjC with h1 | (h2 | h3)
    · have hm := wireSet_eqBitsCircuit_subset hw _ _ _ _ _ _ _ _ h1
      simp only [Finset.mem_union] at hm
      rcases hm with ((h | h) | h) | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (image_embRow_subset xStr k h)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (image_embRow_subset yStr k h)))
      · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
          (image_embRow_subset _ k (image_embSlice_subset _ _ _ h)))
      · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
          (image_embRow_subset _ k (image_embSlice_subset _ _ _ h)))
    · rw [wireSet_cnotGate] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · rcases Finset.mem_union.mp (mem_andTreeOut w hw _ _) with h | h
        · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
            (image_embRow_subset _ k (image_embSlice_subset _ _ _ h)))
        · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
            (image_embRow_subset _ k (image_embSlice_subset _ _ _ h)))
      · exact Finset.mem_union_right _
          (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · rw [wireSet_cnotGate] at h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl
      · rcases Finset.mem_union.mp (mem_andTreeOut w hw _ _) with h | h
        · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
            (image_embRow_subset _ k (image_embSlice_subset _ _ _ h)))
        · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _
            (image_embRow_subset _ k (image_embSlice_subset _ _ _ h)))
      · exact Finset.mem_union_right _
          (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · have hm := wireSet_sfcTreeCircuit_subset (by omega) (p + 1) _ _ _ _ _ _ hj2
    simp only [Finset.mem_union] at hm
    rcases hm with (h | h) | h
    · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _ h)
    · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _ h)
    · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _ h)
  · have hm := wireSet_leCircuit_subset _ _ _ _ _ _ hj3
    simp only [Finset.mem_union] at hm
    rcases hm with (h | h) | h
    · rw [image_embSnoc, Finset.mem_insert] at h
      rcases h with rfl | h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem anc (Finset.mem_univ _))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _
        (image_embSlice_subset anc _ _ (image_statsBest_subset _ h))
    · exact Finset.mem_union_right _ (image_embSlice_subset anc _ _ h)

private theorem eval_sfcCompute_ket {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (anc : Fin (sfcAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (x : Fin m → Bool) (hclean : ∀ i : Fin (sfcAncSize p w), x (anc i) = false)
    (hd : decodeBits (x ∘ dReg) ≤ 2 ^ p) :
    ∃ y : Fin m → Bool,
      (sfcCompute hw xStr yStr dReg anc hxy hxd hxa hyd hya hda).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image anc → y j = x j) ∧
      y (sfcOutWire anc) =
        psiPred (readStr x xStr) (readStr x yStr) 0 (decodeBits (x ∘ dReg)) := by
  let o1 := 2 ^ p * sfcEqRowSize w
  let o2 := o1 + 2 ^ (p + 1)
  let o3 := o2 + statsSize (p + 2)
  let o4 := o3 + sfcTreeAncSize (p + 2) (p + 1)
  let o5 := o4 + 1
  let eqPool : Fin (2 ^ p * sfcEqRowSize w) ↪ Fin m :=
    embSlice anc 0 (by
      have : 1 ≤ 2 ^ (p + 1) := Nat.one_le_two_pow; dsimp only [sfcAncSize]; omega)
  let leaves : Fin (2 ^ (p + 1)) ↪ Fin m :=
    embSlice anc o1 (by dsimp only [sfcAncSize, o1]; omega)
  let rootStats : Fin (statsSize (p + 2)) ↪ Fin m :=
    embSlice anc o2 (by dsimp only [sfcAncSize, o1, o2]; omega)
  let treeAnc : Fin (sfcTreeAncSize (p + 2) (p + 1)) ↪ Fin m :=
    embSlice anc o3 (by dsimp only [sfcAncSize, o1, o2, o3]; omega)
  let dZero : Fin m := anc ⟨o4, by dsimp only [sfcAncSize, o1, o2, o3, o4]; omega⟩
  let leCarry : Fin (p + 3) ↪ Fin m :=
    embSlice anc o5 (by dsimp only [sfcAncSize, o1, o2, o3, o4, o5]; omega)
  have h2p : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ]; omega
  let cs1 : Fin (2 ^ p) → LayeredCircuit m := fun k ↦
    let r := embRow eqPool k
    let eqAnc : Fin w ↪ Fin m := embSlice r 0 (by dsimp only [sfcEqRowSize]; omega)
    let eqTree : Fin (w - 1) ↪ Fin m := embSlice r w (by dsimp only [sfcEqRowSize]; omega)
    let eqOut := andTreeOut w hw eqAnc eqTree
    let lv1 := leaves ⟨k.val, by omega⟩
    let lv2 := leaves ⟨2 ^ p + k.val, by omega⟩
    have heq_in : eqOut ∈ Finset.univ.image r := by
      rcases Finset.mem_union.mp (mem_andTreeOut w hw eqAnc eqTree) with h1 | h2
      · exact image_embSlice_subset r _ _ h1
      · exact image_embSlice_subset r _ _ h2
    have hr_lv : Disjoint (Finset.univ.image r) (Finset.univ.image leaves) :=
      Disjoint.mono_left (image_embRow_subset eqPool k)
        (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o1) (B₂ := 2 ^ (p + 1))
          _ _ (by omega))
    have hne1 : eqOut ≠ lv1 := fun h ↦
      Finset.disjoint_left.mp hr_lv heq_in (h ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    have hne2 : eqOut ≠ lv2 := fun h ↦
      Finset.disjoint_left.mp hr_lv heq_in (h ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    LayeredCircuit.seq
      (eqBitsCircuit hw (embRow xStr k) (embRow yStr k) eqAnc eqTree
        (Disjoint.mono (image_embRow_subset xStr k) (image_embRow_subset yStr k) hxy)
        (Disjoint.mono (image_embRow_subset xStr k)
          ((image_embSlice_subset r _ _).trans
            ((image_embRow_subset eqPool k).trans (image_embSlice_subset anc _ _))) hxa)
        (Disjoint.mono (image_embRow_subset yStr k)
          ((image_embSlice_subset r _ _).trans
            ((image_embRow_subset eqPool k).trans (image_embSlice_subset anc _ _))) hya)
        (disjoint_embSlice r (off₁ := 0) (B₁ := w) (off₂ := w) (B₂ := w - 1) _ _ (by omega)))
      (LayeredCircuit.seq (cnotGate eqOut lv1 hne1) (cnotGate eqOut lv2 hne2))
  let W1 : Fin (2 ^ p) → Finset (Fin m) := fun k ↦
    Finset.univ.image (embRow xStr k) ∪ Finset.univ.image (embRow yStr k) ∪
      Finset.univ.image (embRow eqPool k) ∪
      {leaves ⟨k.val, by omega⟩, leaves ⟨2 ^ p + k.val, by omega⟩}
  have hW1_sub : ∀ k, (cs1 k).wireSet ⊆ W1 k := fun k z hz ↦ by
    simp only [cs1, LayeredCircuit.wireSet_seq, Finset.mem_union] at hz
    rcases hz with h1 | (h2 | h3)
    · have hm := wireSet_eqBitsCircuit_subset hw _ _ _ _ _ _ _ _ h1
      simp only [Finset.mem_union] at hm
      rcases hm with ((h | h) | h) | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
    · rw [wireSet_cnotGate] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · rcases Finset.mem_union.mp (mem_andTreeOut w hw _ _) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · rw [wireSet_cnotGate] at h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl
      · rcases Finset.mem_union.mp (mem_andTreeOut w hw _ _) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (image_embSlice_subset _ _ _ h))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hW1_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (W1 k₁) (W1 k₂) := fun k₁ k₂ hne ↦ by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    simp only [W1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    have heq_lv : Disjoint (Finset.univ.image eqPool) (Finset.univ.image leaves) :=
      disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o1) (B₂ := 2 ^ (p + 1)) _ _ (by omega)
    rcases hz₁ with ((h1 | h1) | h1) | (rfl | rfl) <;>
      rcases hz₂ with ((h2 | h2) | h2) | (h2 | h2)
    · exact Finset.disjoint_left.mp (disjoint_embRow xStr hne) h1 h2
    · exact Finset.disjoint_left.mp hxy (image_embRow_subset xStr k₁ h1)
        (image_embRow_subset yStr k₂ h2)
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₁ h1)
        (image_embSlice_subset anc _ _ (image_embRow_subset eqPool k₂ h2))
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₁ h1)
        (h2 ▸ image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₁ h1)
        (h2 ▸ image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hxy (image_embRow_subset xStr k₂ h2)
        (image_embRow_subset yStr k₁ h1)
    · exact Finset.disjoint_left.mp (disjoint_embRow yStr hne) h1 h2
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₁ h1)
        (image_embSlice_subset anc _ _ (image_embRow_subset eqPool k₂ h2))
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₁ h1)
        (h2 ▸ image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₁ h1)
        (h2 ▸ image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₂ h2)
        (image_embSlice_subset anc _ _ (image_embRow_subset eqPool k₁ h1))
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₂ h2)
        (image_embSlice_subset anc _ _ (image_embRow_subset eqPool k₁ h1))
    · exact Finset.disjoint_left.mp (disjoint_embRow eqPool hne) h1 h2
    · exact Finset.disjoint_left.mp heq_lv (image_embRow_subset eqPool k₁ h1)
        (h2 ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    · exact Finset.disjoint_left.mp heq_lv (image_embRow_subset eqPool k₁ h1)
        (h2 ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₂ h2)
        (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₂ h2)
        (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp heq_lv (image_embRow_subset eqPool k₂ h2)
        (Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    · have := Fin.mk.inj (leaves.injective h2); omega
    · have := Fin.mk.inj (leaves.injective h2); have := k₁.isLt; omega
    · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k₂ h2)
        (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k₂ h2)
        (image_embSlice_subset anc _ _ (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
    · exact Finset.disjoint_left.mp heq_lv (image_embRow_subset eqPool k₂ h2)
        (Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    · have := Fin.mk.inj (leaves.injective h2); have := k₂.isLt; omega
    · have := Fin.mk.inj (leaves.injective h2); omega
  have hrow_eval : ∀ k : Fin (2 ^ p), ∃ z_k : Fin m → Bool,
      (cs1 k).eval (ket x) = ket z_k ∧
      (∀ j, j ∉ Finset.univ.image (embRow eqPool k) →
        j ≠ leaves ⟨k.val, by omega⟩ → j ≠ leaves ⟨2 ^ p + k.val, by omega⟩ → z_k j = x j) ∧
      z_k (leaves ⟨k.val, by omega⟩) = decide (readStr x xStr k = readStr x yStr k) ∧
      z_k (leaves ⟨2 ^ p + k.val, by omega⟩) = decide (readStr x xStr k = readStr x yStr k) := by
    intro k
    let r := embRow eqPool k
    let eqAnc : Fin w ↪ Fin m := embSlice r 0 (by dsimp only [sfcEqRowSize]; omega)
    let eqTree : Fin (w - 1) ↪ Fin m := embSlice r w (by dsimp only [sfcEqRowSize]; omega)
    let eqOut := andTreeOut w hw eqAnc eqTree
    let lv1 := leaves ⟨k.val, by omega⟩
    let lv2 := leaves ⟨2 ^ p + k.val, by omega⟩
    have hr_lv : Disjoint (Finset.univ.image r) (Finset.univ.image leaves) :=
      Disjoint.mono_left (image_embRow_subset eqPool k)
        (disjoint_embSlice anc (off₁ := 0) (B₁ := o1) (off₂ := o1) (B₂ := 2 ^ (p + 1))
          _ _ (by omega))
    have heq_in : eqOut ∈ Finset.univ.image r := by
      rcases Finset.mem_union.mp (mem_andTreeOut w hw eqAnc eqTree) with h1 | h2
      · exact image_embSlice_subset r _ _ h1
      · exact image_embSlice_subset r _ _ h2
    have hne1 : eqOut ≠ lv1 := fun h ↦
      Finset.disjoint_left.mp hr_lv heq_in (h ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    have hne2 : eqOut ≠ lv2 := fun h ↦
      Finset.disjoint_left.mp hr_lv heq_in (h ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
    have hlv12 : lv1 ≠ lv2 := fun h ↦ by have := Fin.mk.inj (leaves.injective h); omega
    have hcl_r : ∀ i : Fin (sfcEqRowSize w), x (r i) = false := fun i ↦ by
      have hm : r i ∈ Finset.univ.image anc :=
        image_embSlice_subset anc _ _ (image_embRow_subset eqPool k (Finset.mem_image_of_mem _
          (Finset.mem_univ i)))
      rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
      rw [← ha]; exact hclean a
    obtain ⟨u, hu_eval, hu_off, hu_out⟩ := eval_eqBitsCircuit_ket hw (embRow xStr k) (embRow yStr k)
      eqAnc eqTree
      (Disjoint.mono (image_embRow_subset xStr k) (image_embRow_subset yStr k) hxy)
      (Disjoint.mono (image_embRow_subset xStr k)
        ((image_embSlice_subset r _ _).trans
          ((image_embRow_subset eqPool k).trans (image_embSlice_subset anc _ _))) hxa)
      (Disjoint.mono (image_embRow_subset yStr k)
        ((image_embSlice_subset r _ _).trans
          ((image_embRow_subset eqPool k).trans (image_embSlice_subset anc _ _))) hya)
      (disjoint_embSlice r (off₁ := 0) (B₁ := w) (off₂ := w) (B₂ := w - 1) _ _ (by omega))
      x (fun i ↦ by rw [embSlice_apply]; exact hcl_r _)
      (fun i ↦ by rw [embSlice_apply]; exact hcl_r _)
    have hu_lv1 : u lv1 = false := by
      rw [hu_off _ (fun hm ↦ Finset.disjoint_left.mp hr_lv (image_embSlice_subset r _ _ hm)
            (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
          (fun hm ↦ Finset.disjoint_left.mp hr_lv (image_embSlice_subset r _ _ hm)
            (Finset.mem_image_of_mem leaves (Finset.mem_univ _))),
        embSlice_apply, hclean _]
    have hu_lv2 : u lv2 = false := by
      rw [hu_off _ (fun hm ↦ Finset.disjoint_left.mp hr_lv (image_embSlice_subset r _ _ hm)
            (Finset.mem_image_of_mem leaves (Finset.mem_univ _)))
          (fun hm ↦ Finset.disjoint_left.mp hr_lv (image_embSlice_subset r _ _ hm)
            (Finset.mem_image_of_mem leaves (Finset.mem_univ _))),
        embSlice_apply, hclean _]
    let z_k := Function.update (Function.update u lv1 (u lv1 ^^ u eqOut)) lv2
      ((Function.update u lv1 (u lv1 ^^ u eqOut)) lv2 ^^
        (Function.update u lv1 (u lv1 ^^ u eqOut)) eqOut)
    refine ⟨z_k, ?_, ?_, ?_, ?_⟩
    · dsimp only [cs1]
      simp only [LayeredCircuit.eval_seq]
      rw [hu_eval, eval_cnotGate_ket, eval_cnotGate_ket]
    · intro j hjr h1 h2
      dsimp only [z_k]
      rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact hu_off j (fun hm ↦ hjr (image_embSlice_subset r _ _ hm))
        (fun hm ↦ hjr (image_embSlice_subset r _ _ hm))
    · change z_k lv1 = _
      dsimp only [z_k]
      rw [Function.update_of_ne hlv12, Function.update_self, hu_lv1, Bool.false_xor]
      exact hu_out
    · change z_k lv2 = _
      dsimp only [z_k]
      rw [Function.update_self, Function.update_of_ne hlv12.symm,
        Function.update_of_ne hne1, hu_lv2, Bool.false_xor]
      exact hu_out
  unfold sfcCompute
  simp only [LayeredCircuit.eval_seq]
  obtain ⟨y1, hy1_eval, hy1_off, hy1_in⟩ := eval_parList_disjoint_ket cs1 _ W1 hW1_sub hW1_disj x
    (fun k ↦ by
      obtain ⟨zk, h1, h2, _, _⟩ := hrow_eval k
      exact ⟨zk, h1, fun j hj ↦ h2 j
        (fun hm ↦ hj (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
        (fun hm ↦ hj (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl hm))))
        (fun hm ↦ hj (Finset.mem_union_right _
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hm)))))⟩)
  rw [hy1_eval]
  have hy1_notA : ∀ j, j ∉ Finset.univ.image anc → y1 j = x j := fun j hj ↦ by
    by_cases hW : ∃ k, j ∈ W1 k
    · rcases hW with ⟨k, hjk⟩
      obtain ⟨zk, hzk_eval, hy1_eq⟩ := hy1_in k j hjk
      obtain ⟨zk', hzk'_eval, hzk'_off, _, _⟩ := hrow_eval k
      rw [hy1_eq, congrFun (ket_injective (hzk_eval.symm.trans hzk'_eval)) j]
      exact hzk'_off j
        (fun hm ↦ hj (image_embSlice_subset anc _ _ (image_embRow_subset eqPool k hm)))
        (fun hm ↦ hj (hm ▸ image_embSlice_subset anc _ _
          (Finset.mem_image_of_mem leaves (Finset.mem_univ _))))
        (fun hm ↦ hj (hm ▸ image_embSlice_subset anc _ _
          (Finset.mem_image_of_mem leaves (Finset.mem_univ _))))
    · push Not at hW
      exact hy1_off j hW
  have hy1_ge : ∀ (off B : ℕ) (h : off + B ≤ sfcAncSize p w), o2 ≤ off →
      ∀ i : Fin B, y1 (embSlice anc off h i) = false := fun off B h hoff i ↦ by
    have hnot : ∀ k : Fin (2 ^ p), embSlice anc off h i ∉ W1 k := fun k hm ↦ by
      have hmA : embSlice anc off h i ∈ Finset.univ.image anc :=
        image_embSlice_subset anc _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp only [W1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with ((h1 | h1) | h1) | (h1 | h1)
      · exact Finset.disjoint_left.mp hxa (image_embRow_subset xStr k h1) hmA
      · exact Finset.disjoint_left.mp hya (image_embRow_subset yStr k h1) hmA
      · exact Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := 0) (B₁ := o1)
          (off₂ := off) (B₂ := B) _ h (by dsimp only [o1, o2] at hoff ⊢; omega))
          (image_embRow_subset eqPool k h1) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := o1) (B₁ := 2 ^ (p + 1))
          (off₂ := off) (B₂ := B) _ h (by dsimp only [o1, o2] at hoff ⊢; omega))
          (h1 ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := o1) (B₁ := 2 ^ (p + 1))
          (off₂ := off) (B₂ := B) _ h (by dsimp only [o1, o2] at hoff ⊢; omega))
          (h1 ▸ Finset.mem_image_of_mem leaves (Finset.mem_univ _))
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hy1_off _ hnot, embSlice_apply, hclean _]
  have hy1_leaves : y1 ∘ leaves = fun j : Fin (2 ^ (p + 1)) ↦
      decide (readStr x xStr ⟨j.val % 2 ^ p, Nat.mod_lt _ (by positivity)⟩ =
        readStr x yStr ⟨j.val % 2 ^ p, Nat.mod_lt _ (by positivity)⟩) := by
    funext j
    simp only [Function.comp_apply]
    by_cases hj : j.val < 2 ^ p
    · let k : Fin (2 ^ p) := ⟨j.val, hj⟩
      have hj_eq : j = ⟨k.val, by omega⟩ := Fin.ext rfl
      have hmod : j.val % 2 ^ p = k.val := Nat.mod_eq_of_lt hj
      have hfin : (⟨j.val % 2 ^ p, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ p)) = k := Fin.ext hmod
      obtain ⟨zk, hzk_eval, hy1_eq⟩ := hy1_in k (leaves ⟨k.val, by omega⟩)
        (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      obtain ⟨zk', hzk'_eval, _, hzk'_1, _⟩ := hrow_eval k
      rw [hfin, hj_eq, hy1_eq, congrFun (ket_injective (hzk_eval.symm.trans hzk'_eval)) _, hzk'_1]
    · let k : Fin (2 ^ p) := ⟨j.val - 2 ^ p, by omega⟩
      have hj_eq : j = ⟨2 ^ p + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hmod : j.val % 2 ^ p = k.val := by
        rw [show j.val = k.val + 2 ^ p by dsimp [k]; omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt k.isLt]
      have hfin : (⟨j.val % 2 ^ p, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ p)) = k := Fin.ext hmod
      obtain ⟨zk, hzk_eval, hy1_eq⟩ := hy1_in k (leaves ⟨2 ^ p + k.val, by omega⟩)
        (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      obtain ⟨zk', hzk'_eval, _, _, hzk'_2⟩ := hrow_eval k
      rw [hfin, hj_eq, hy1_eq, congrFun (ket_injective (hzk_eval.symm.trans hzk'_eval)) _, hzk'_2]
  -- Stage 2: balanced RunStats tree over doubled leaves
  have hfit : 2 ^ (p + 1) < 2 ^ (p + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨y2, hy2_eval, hy2_off, hy2_enc⟩ := eval_sfcTreeCircuit_ket (q := p + 2) (by omega)
    (p + 1) hfit leaves rootStats treeAnc
    (disjoint_embSlice anc (off₁ := o1) (B₁ := 2 ^ (p + 1)) (off₂ := o2) (B₂ := statsSize (p + 2))
      _ _ (by omega))
    (disjoint_embSlice anc (off₁ := o1) (B₁ := 2 ^ (p + 1)) (off₂ := o3)
      (B₂ := sfcTreeAncSize (p + 2) (p + 1)) _ _ (by omega))
    (disjoint_embSlice anc (off₁ := o2) (B₁ := statsSize (p + 2)) (off₂ := o3)
      (B₂ := sfcTreeAncSize (p + 2) (p + 1)) _ _ (by omega))
    y1 (hy1_ge o2 (statsSize (p + 2)) _ le_rfl)
    (hy1_ge o3 (sfcTreeAncSize (p + 2) (p + 1)) _ (by dsimp only [o2, o3]; omega))
  rw [hy2_eval]
  have hy2_notA : ∀ j, j ∉ Finset.univ.image anc → y2 j = x j := fun j hj ↦ by
    rw [hy2_off j (fun hm ↦ hj (image_embSlice_subset anc _ _ hm))
          (fun hm ↦ hj (image_embSlice_subset anc _ _ hm)), hy1_notA j hj]
  have hy2_dZero : y2 dZero = false := by
    have hnotR : dZero ∉ Finset.univ.image rootStats := fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
      rw [embSlice_apply] at hi
      have := Fin.mk.inj (anc.injective hi); dsimp only [o2, o3, o4] at this
      have := i.isLt; omega
    have hnotT : dZero ∉ Finset.univ.image treeAnc := fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
      rw [embSlice_apply] at hi
      have := Fin.mk.inj (anc.injective hi); dsimp only [o3, o4] at this
      have := i.isLt; omega
    rw [hy2_off _ hnotR hnotT]
    exact hy1_ge o4 1 (by dsimp only [sfcAncSize, o1, o2, o3, o4]; omega)
      (by dsimp only [o2, o3, o4]; omega) ⟨0, by omega⟩
  have hy2_car : ∀ i : Fin (p + 3), y2 (leCarry i) = false := fun i ↦ by
    rw [hy2_off _ (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := o2)
          (B₁ := statsSize (p + 2)) (off₂ := o5) (B₂ := p + 3) _ _
          (by dsimp only [o2, o3, o4, o5]; omega)) hm
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (fun hm ↦ Finset.disjoint_left.mp (disjoint_embSlice anc (off₁ := o3)
          (B₁ := sfcTreeAncSize (p + 2) (p + 1)) (off₂ := o5) (B₂ := p + 3) _ _
          (by dsimp only [o3, o4, o5]; omega)) hm
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    exact hy1_ge o5 (p + 3) _ (by dsimp only [o2, o3, o4, o5]; omega) i
  -- Stage 3: compare dPad ≤ best
  have hdZero : dZero ∉ Finset.univ.image dReg := fun hm ↦
    Finset.disjoint_left.mp hda hm (Finset.mem_image_of_mem anc (Finset.mem_univ _))
  let dPad : Fin (p + 2) ↪ Fin m := embSnoc dReg dZero hdZero
  have hdPad_best : Disjoint (Finset.univ.image dPad)
      (Finset.univ.image (statsBest rootStats)) := by
    rw [image_embSnoc]
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have hz2' := image_statsBest_subset rootStats hz2
    rcases Finset.mem_insert.mp hz1 with rfl | hz1
    · rcases Finset.mem_image.mp hz2' with ⟨i, _, hi⟩
      rw [embSlice_apply] at hi
      have := Fin.mk.inj (anc.injective hi); dsimp only [o2, o3, o4] at this
      have := i.isLt; omega
    · exact Finset.disjoint_left.mp hda hz1 (image_embSlice_subset anc _ _ hz2')
  have hdPad_car : Disjoint (Finset.univ.image dPad) (Finset.univ.image leCarry) := by
    rw [image_embSnoc]
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rcases Finset.mem_insert.mp hz1 with rfl | hz1
    · rcases Finset.mem_image.mp hz2 with ⟨i, _, hi⟩
      rw [embSlice_apply] at hi
      have := Fin.mk.inj (anc.injective hi); dsimp only [o5] at this; omega
    · exact Finset.disjoint_left.mp hda hz1 (image_embSlice_subset anc _ _ hz2)
  have hbest_car : Disjoint (Finset.univ.image (statsBest rootStats))
      (Finset.univ.image leCarry) :=
    Disjoint.mono_left (image_statsBest_subset rootStats)
      (disjoint_embSlice anc (off₁ := o2) (B₁ := statsSize (p + 2)) (off₂ := o5) (B₂ := p + 3)
        _ _ (by dsimp only [o2, o3, o4, o5]; omega))
  obtain ⟨y3, hy3_eval, hy3_off, hy3_le⟩ := eval_leCircuit_ket dPad (statsBest rootStats) leCarry
    hdPad_best hdPad_car hbest_car y2 hy2_car
  refine ⟨y3, hy3_eval, ?_, ?_⟩
  · intro j hj
    rw [hy3_off j (fun hm ↦ hj (image_embSlice_subset anc _ _ hm)), hy2_notA j hj]
  · change y3 (leCarry ⟨p + 2, Nat.lt_succ_self (p + 2)⟩) = _
    rw [hy3_le, decodeBits_embSnoc_false y2 dReg dZero hdZero hy2_dZero]
    have hd_eq : y2 ∘ dReg = x ∘ dReg := funext fun i ↦
      hy2_notA _ fun hm ↦ Finset.disjoint_left.mp hda
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hm
    rw [hd_eq, encodesStats_best hy2_enc, hy1_leaves]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, psiPred_eq_true_iff]
    let e : Fin (2 ^ p) → Bool := fun k ↦ decide (readStr x xStr k = readStr x yStr k)
    have hcirc := RunStats.circ_run_iff_doubled_best_ge e hd
    rw [← hcirc]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, (phiPred_eq_true_iff (by positivity) _ _ _ _ _).mpr fun t ↦ ?_⟩
      have h1 := hi t.val t.isLt
      simp only [e, decide_eq_true_eq] at h1
      simpa [rotRight_zero] using h1
    · rintro ⟨i, hi⟩
      refine ⟨i, fun t ht ↦ ?_⟩
      have h1 := (phiPred_eq_true_iff (by positivity) _ _ _ _ _).mp hi ⟨t, ht⟩
      simp only [e, decide_eq_true_eq]
      simpa [rotRight_zero] using h1

/-- **String Factor Check `SFC`** (`arXiv:2309.01250`, Section 4, `main.tex:383-393`, Table 2):
cleanly XORs `psiPred x y 0 d` into target qubit `out` (for `d ≤ 2^p`) and uncomputes all
`sfcAncSize p w` scratch ancillas. -/
noncomputable def sfcCircuit {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (out : Fin m) (anc : Fin (sfcAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hxo : out ∉ Finset.univ.image xStr) (hyo : out ∉ Finset.univ.image yStr)
    (hdo : out ∉ Finset.univ.image dReg) (hao : out ∉ Finset.univ.image anc) :
    LayeredCircuit m :=
  have hne : sfcOutWire anc ≠ out := fun h ↦
    hao (h ▸ Finset.mem_image_of_mem anc (Finset.mem_univ _))
  let _ := hxo; let _ := hyo; let _ := hdo
  bennettOracle (sfcCompute hw xStr yStr dReg anc hxy hxd hxa hyd hya hda)
    (sfcOutWire anc) out hne

/-- Depth of `sfcCircuit` (`O(log² n + log w)`), beating Table 2's `O(log³ n)` / `O(log⁴ n)`. -/
theorem depth_sfcCircuit_le {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (out : Fin m) (anc : Fin (sfcAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hxo : out ∉ Finset.univ.image xStr) (hyo : out ∉ Finset.univ.image yStr)
    (hdo : out ∉ Finset.univ.image dReg) (hao : out ∉ Finset.univ.image anc) :
    (sfcCircuit hw xStr yStr dReg out anc hxy hxd hxa hyd hya hda hxo hyo hdo hao).depth ≤
      72 * p ^ 2 + 264 * p + 2 * Nat.clog 2 w + 223 := by
  simp only [sfcCircuit, depth_bennettOracle]
  have hc := depth_sfcCompute_le hw xStr yStr dReg anc hxy hxd hxa hyd hya hda
  omega

/-- Wire-set containment of `sfcCircuit`. -/
theorem wireSet_sfcCircuit_subset {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (out : Fin m) (anc : Fin (sfcAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hxo : out ∉ Finset.univ.image xStr) (hyo : out ∉ Finset.univ.image yStr)
    (hdo : out ∉ Finset.univ.image dReg) (hao : out ∉ Finset.univ.image anc) :
    (sfcCircuit hw xStr yStr dReg out anc hxy hxd hxa hyd hya hda hxo hyo hdo hao).wireSet ⊆
      insert out (Finset.univ.image xStr ∪ Finset.univ.image yStr ∪
        Finset.univ.image dReg ∪ Finset.univ.image anc) := by
  intro j hj
  simp only [sfcCircuit, wireSet_bennettOracle, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hj
  rcases hj with hj | (rfl | rfl)
  · exact Finset.mem_insert_of_mem
      (wireSet_sfcCompute_subset hw xStr yStr dReg anc hxy hxd hxa hyd hya hda hj)
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem anc (Finset.mem_univ _)))
  · exact Finset.mem_insert_self _ _

/-- **Exact basis action of `sfcCircuit` (`SFC`)**: for `d ≤ 2^p` and clean ancillas, cleanly XORs
`psiPred x y 0 d` into `out` and restores every other wire (including all ancillas) identically. -/
theorem eval_sfcCircuit_ket {m p w : ℕ} (hw : 1 ≤ w)
    (xStr yStr : Fin (2 ^ p * w) ↪ Fin m) (dReg : Fin (p + 1) ↪ Fin m)
    (out : Fin m) (anc : Fin (sfcAncSize p w) ↪ Fin m)
    (hxy : Disjoint (Finset.univ.image xStr) (Finset.univ.image yStr))
    (hxd : Disjoint (Finset.univ.image xStr) (Finset.univ.image dReg))
    (hxa : Disjoint (Finset.univ.image xStr) (Finset.univ.image anc))
    (hyd : Disjoint (Finset.univ.image yStr) (Finset.univ.image dReg))
    (hya : Disjoint (Finset.univ.image yStr) (Finset.univ.image anc))
    (hda : Disjoint (Finset.univ.image dReg) (Finset.univ.image anc))
    (hxo : out ∉ Finset.univ.image xStr) (hyo : out ∉ Finset.univ.image yStr)
    (hdo : out ∉ Finset.univ.image dReg) (hao : out ∉ Finset.univ.image anc)
    (x : Fin m → Bool) (hclean : ∀ i : Fin (sfcAncSize p w), x (anc i) = false)
    (hd : decodeBits (x ∘ dReg) ≤ 2 ^ p) :
    (sfcCircuit hw xStr yStr dReg out anc hxy hxd hxa hyd hya hda hxo hyo hdo hao).eval (ket x) =
      ket (Function.update x out
        (x out ^^ psiPred (readStr x xStr) (readStr x yStr) 0 (decodeBits (x ∘ dReg)))) := by
  obtain ⟨y, hy_eval, _, hy_out⟩ := eval_sfcCompute_ket hw xStr yStr dReg anc
    hxy hxd hxa hyd hya hda x hclean hd
  have hnot_out : out ∉ (sfcCompute hw xStr yStr dReg anc hxy hxd hxa hyd hya hda).wireSet := by
    intro hm
    have hs := wireSet_sfcCompute_subset hw xStr yStr dReg anc hxy hxd hxa hyd hya hda hm
    simp only [Finset.mem_union] at hs
    rcases hs with ((h | h) | h) | h
    · exact hxo h
    · exact hyo h
    · exact hdo h
    · exact hao h
  have hben := eval_bennettOracle_ket
    (sfcCompute hw xStr yStr dReg anc hxy hxd hxa hyd hya hda)
    (sfcOutWire anc) out (fun h ↦ hao (h ▸ Finset.mem_image_of_mem anc (Finset.mem_univ _)))
    hnot_out hy_eval
  simpa [sfcCircuit, hy_out] using hben

end

end Papers.arxiv_2309_01250
