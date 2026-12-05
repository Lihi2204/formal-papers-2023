module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Wu Lvzhou Li, "Asymptotically optimal
   synthesis of reversible circuits", arXiv:2302.06074, https://arxiv.org/abs/2302.06074, DOI:
   https://doi.org/10.1016/j.ic.2024.105235. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06074.OptimalSynthesis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Distinct-Pair Selection and Batched Iteration Step (Lemma 10)

This module formalizes **Lemma 10** (`\label{lemma_distinct}`, `main.tex:661-667`) together with
the self-inverse block encoder `P_e`, batched groups-of-16 `P_{map}`, and single-iteration main
swap step (`sec4_step_blocks`) used to prove the Section 4 rest-part synthesis theorem in
`Papers.arxiv_2302_06074.RestPart`.

## Main results

* `Papers.arxiv_2302_06074.select_distinct_pairs`: **Lemma 10** (`\label{lemma_distinct}`,
  `main.tex:661-667`).
* `Papers.arxiv_2302_06074.sec4_step_blocks`: single Section 4 iteration reducing `|S_f|` by at
  least `2^{m - 1}` in at most `2^{m - 1} * (4 * n + 19 * m + 1699)` elementary gates.
-/

namespace Papers.arxiv_2302_06074

open Cslib.Quantum

public section

private lemma stdBasisBitVec_apply {n : ℕ} (t i : Fin n) :
    stdBasisBitVec t i = decide (i = t) := by
  have h := congrFun (bitVecEquiv_stdBasisBitVec t) i
  rw [bitVecEquiv_apply] at h
  apply boolEquivZMod2.injective
  by_cases hit : i = t
  · subst hit; simp [h, boolEquivZMod2_true]
  · simp [h, hit, boolEquivZMod2_false]

/-! ### Self-inverse block sequences for exact-length circuit inversion -/

private structure InvBlock (n : ℕ) (B : Set (Σ k, Gate k)) where
  circ : Circuit n
  perm : Equiv.Perm (Fin n → Bool)
  isOver : circ.IsOver B
  computes : ComputesPerm circ perm
  involution : perm * perm = 1

private def blocksCircuit {n : ℕ} {B : Set (Σ k, Gate k)} : List (InvBlock n B) → Circuit n
  | [] => []
  | b :: bs => b.circ ++ blocksCircuit bs

private def blocksRevCircuit {n : ℕ} {B : Set (Σ k, Gate k)} : List (InvBlock n B) → Circuit n
  | [] => []
  | b :: bs => blocksRevCircuit bs ++ b.circ

private def blocksPerm {n : ℕ} {B : Set (Σ k, Gate k)} :
    List (InvBlock n B) → Equiv.Perm (Fin n → Bool)
  | [] => 1
  | b :: bs => blocksPerm bs * b.perm

private lemma blocksCircuit_isOver {n : ℕ} {B : Set (Σ k, Gate k)} (bs : List (InvBlock n B)) :
    (blocksCircuit bs).IsOver B := by
  induction bs with
  | nil => simp [blocksCircuit, Circuit.IsOver]
  | cons b bs ih => exact isOver_append b.isOver ih

private lemma blocksRevCircuit_isOver {n : ℕ} {B : Set (Σ k, Gate k)} (bs : List (InvBlock n B)) :
    (blocksRevCircuit bs).IsOver B := by
  induction bs with
  | nil => simp [blocksRevCircuit, Circuit.IsOver]
  | cons b bs ih => exact isOver_append ih b.isOver

private lemma blocksRevCircuit_length {n : ℕ} {B : Set (Σ k, Gate k)} (bs : List (InvBlock n B)) :
    (blocksRevCircuit bs).length = (blocksCircuit bs).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [blocksCircuit, blocksRevCircuit, ih, add_comm]

private lemma blocksCircuit_append {n : ℕ} {B : Set (Σ k, Gate k)}
    (bs₁ bs₂ : List (InvBlock n B)) :
    blocksCircuit (bs₁ ++ bs₂) = blocksCircuit bs₁ ++ blocksCircuit bs₂ := by
  induction bs₁ with
  | nil => rfl
  | cons b bs ih => simp [blocksCircuit, ih, List.append_assoc]

private lemma blocksPerm_append {n : ℕ} {B : Set (Σ k, Gate k)}
    (bs₁ bs₂ : List (InvBlock n B)) :
    blocksPerm (bs₁ ++ bs₂) = blocksPerm bs₂ * blocksPerm bs₁ := by
  induction bs₁ with
  | nil => simp [blocksPerm]
  | cons b bs ih => simp [blocksPerm, ih, mul_assoc]

private lemma blocksCircuit_computes {n : ℕ} {B : Set (Σ k, Gate k)} (bs : List (InvBlock n B)) :
    ComputesPerm (blocksCircuit bs) (blocksPerm bs) := by
  induction bs with
  | nil => exact computesPerm_nil n
  | cons b bs ih => exact b.computes.append ih

private lemma blocksRevCircuit_computes {n : ℕ} {B : Set (Σ k, Gate k)}
    (bs : List (InvBlock n B)) :
    ComputesPerm (blocksRevCircuit bs) (blocksPerm bs)⁻¹ := by
  induction bs with
  | nil => simpa [blocksRevCircuit, blocksPerm] using computesPerm_nil n
  | cons b bs ih =>
    have hbinv : b.perm = b.perm⁻¹ := eq_inv_of_mul_eq_one_left b.involution
    have hmul : b.perm * (blocksPerm bs)⁻¹ = (blocksPerm bs * b.perm)⁻¹ := by
      rw [_root_.mul_inv_rev, ← hbinv]
    simpa only [blocksRevCircuit, blocksPerm, ← hmul] using ih.append b.computes

private lemma cnotPerm_sq {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    cnotPerm c t h * cnotPerm c t h = 1 := by
  apply Equiv.ext; intro x; ext i
  change cnotPerm c t h (cnotPerm c t h x) i = x i
  by_cases hi : i = t
  · subst hi; simp [cnotPerm_apply, h]
  · simp [cnotPerm_apply, hi]

private lemma toffoliPerm_sq {n : ℕ} (c₁ c₂ t : Fin n) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    toffoliPerm c₁ c₂ t h₁ h₂ * toffoliPerm c₁ c₂ t h₁ h₂ = 1 := by
  apply Equiv.ext; intro x; ext i
  change toffoliPerm c₁ c₂ t h₁ h₂ (toffoliPerm c₁ c₂ t h₁ h₂ x) i = x i
  by_cases hi : i = t
  · subst hi; simp [toffoliPerm_apply, h₁, h₂]
  · simp [toffoliPerm_apply, hi]

private lemma cnotTargetList_blocks {n : ℕ} {B : Set (Σ k, Gate k)}
    (hCnot : (⟨2, Gate.cnot⟩ : Σ k, Gate k) ∈ B)
    (c : Fin n) (targets : List (Fin n)) (hnd : targets.Nodup) (hc : c ∉ targets) :
    ∃ bs : List (InvBlock n B),
      (blocksCircuit bs).length = targets.length ∧
      ∀ (x : Fin n → Bool) (i : Fin n),
        blocksPerm bs x i = xor (x i) (x c && decide (i ∈ targets)) := by
  induction targets with
  | nil =>
    exact ⟨[], rfl, fun x i ↦ by simp [blocksPerm]⟩
  | cons s rest ih =>
    have hnod := List.nodup_cons.mp hnd
    have hcs : c ≠ s := fun h ↦ hc (h ▸ List.mem_cons_self ..)
    have hcr : c ∉ rest := fun h ↦ hc (List.mem_cons_of_mem s h)
    rcases ih hnod.2 hcr with ⟨bsr, hlenr, hactr⟩
    let blk : InvBlock n B :=
      { circ := [placeCnot c s hcs]
        perm := cnotPerm c s hcs
        isOver := fun u hu ↦ by rw [List.mem_singleton.mp hu, placeCnot_sig]; exact hCnot
        computes := computesPerm_singleton (eval_placeCnot_ket c s hcs)
        involution := cnotPerm_sq c s hcs }
    refine ⟨blk :: bsr, by simp [blocksCircuit, blk, hlenr], fun x i ↦ ?_⟩
    change blocksPerm bsr (cnotPerm c s hcs x) i = _
    rw [hactr]
    have hxc : cnotPerm c s hcs x c = x c := by simp [cnotPerm_apply, hcs]
    rw [hxc]
    by_cases his : i = s
    · subst his; simp [cnotPerm_apply, hnod.1]
    · simp [cnotPerm_apply, his]

/-! ### Lemma 10 (`\label{lemma_distinct}`, `main.tex:661-667`) -/

/-- **Lemma 10 (`\label{lemma_distinct}`, `main.tex:661-667`)**: for any `n`-bit permutation `f`
and integer `m` with `3 * 2 ^ (m - 1) - 3 < (changedSet f).card`, there exist `2 ^ (m - 1)`
inputs `pairs t ∈ changedSet f` such that all `2 ^ m` elements `pairs t` and `f (pairs t)` are
pairwise distinct. -/
theorem select_distinct_pairs {n m : ℕ}
    (f : Equiv.Perm (Fin n → Bool))
    (hcard : 3 * 2 ^ (m - 1) - 3 < (changedSet f).card) :
    ∃ pairs : Fin (2 ^ (m - 1)) → (Fin n → Bool),
      (∀ t, pairs t ∈ changedSet f) ∧
      Function.Injective pairs ∧
      ∀ t₁ t₂, pairs t₁ ≠ f (pairs t₂) := by
  classical
  have hrec : ∀ k : ℕ, k ≤ 2 ^ (m - 1) →
      ∃ pairs : Fin k → (Fin n → Bool),
        (∀ t, pairs t ∈ changedSet f) ∧
        Function.Injective pairs ∧
        ∀ t₁ t₂, pairs t₁ ≠ f (pairs t₂) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩
    | succ k ih =>
      intro hk_le
      rcases ih (by omega) with ⟨pairs, hmem, hinj, hdisj⟩
      let s1 : Finset (Fin n → Bool) := Finset.univ.image pairs
      let s2 : Finset (Fin n → Bool) := Finset.univ.image (fun t ↦ f (pairs t))
      let s3 : Finset (Fin n → Bool) := Finset.univ.image (fun t ↦ f.symm (pairs t))
      let bad : Finset (Fin n → Bool) := (s1 ∪ s2) ∪ s3
      have hbad : bad.card ≤ 3 * k := by
        have h1 : s1.card ≤ k := le_trans Finset.card_image_le (by simp)
        have h2 : s2.card ≤ k := le_trans Finset.card_image_le (by simp)
        have h3 : s3.card ≤ k := le_trans Finset.card_image_le (by simp)
        have hu1 := Finset.card_union_le (s1 ∪ s2) s3
        have hu2 := Finset.card_union_le s1 s2
        dsimp only [bad]; omega
      have hlt : bad.card < (changedSet f).card := by omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨a, ha_mem, ha_notbad⟩
      have ha_ne1 : ∀ i : Fin k, a ≠ pairs i := fun i h ↦ ha_notbad
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, h.symm⟩)))
      have ha_ne2 : ∀ i : Fin k, a ≠ f (pairs i) := fun i h ↦ ha_notbad
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, h.symm⟩)))
      have hfa_ne1 : ∀ i : Fin k, f a ≠ pairs i := fun i h ↦ ha_notbad
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, by rw [← h, Equiv.symm_apply_apply]⟩))
      refine ⟨Fin.snoc (α := fun _ ↦ Fin n → Bool) pairs a, ?_, ?_, ?_⟩
      · intro t
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simpa using ha_mem
        · simpa using hmem i
      · intro t₁ t₂ heq
        revert heq
        refine Fin.lastCases ?_ (fun i₁ ↦ ?_) t₁
        · refine Fin.lastCases (fun _ ↦ rfl) (fun i₂ h ↦ ?_) t₂
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact False.elim (ha_ne1 i₂ h)
        · refine Fin.lastCases (fun h ↦ ?_) (fun i₂ h ↦ ?_) t₂
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
            exact False.elim (ha_ne1 i₁ h.symm)
          · simp only [Fin.snoc_castSucc] at h
            rw [hinj h]
      · intro t₁ t₂
        refine Fin.lastCases ?_ (fun i₁ ↦ ?_) t₁
        · refine Fin.lastCases ?_ (fun i₂ ↦ ?_) t₂
          · simpa using ((mem_changedSet_iff f a).mp ha_mem).symm
          · simpa using ha_ne2 i₂
        · refine Fin.lastCases ?_ (fun i₂ ↦ ?_) t₂
          · simpa using (hfa_ne1 i₁).symm
          · simpa using hdisj i₁ i₂
  exact hrec (2 ^ (m - 1)) le_rfl

/-! ### Section 4 `P_e` construction (`main.tex:679-688`) -/

private lemma construct_Pe_blocks {n M : ℕ} {B : Set (Σ k, Gate k)}
    (hCnot : (⟨2, Gate.cnot⟩ : Σ k, Gate k) ∈ B)
    (hToff : ∀ c₁ c₂ t : Fin n, c₁ ≠ c₂ → ∀ (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t),
      ∃ C : Circuit n, C.IsOver B ∧ C.length ≤ 7 ∧ ComputesPerm C (toffoliPerm c₁ c₂ t h₁ h₂))
    (hM : M ≤ n) (v : Fin M → (Fin n → Bool))
    (hv_inj : Function.Injective v) (hv_nz : ∀ j : Fin M, v j ≠ fun _ ↦ false) :
    ∃ bs : List (InvBlock n B),
      (blocksCircuit bs).length ≤ M * (n + 6) ∧
      blocksPerm bs (fun _ ↦ false) = (fun _ ↦ false) ∧
      ∀ j : Fin M, blocksPerm bs (v j) = stdBasisBitVec ⟨j.val, by omega⟩ := by
  have hrec : ∀ k : ℕ, (hk : k ≤ M) →
      ∃ bs : List (InvBlock n B),
        (blocksCircuit bs).length ≤ k * (n + 6) ∧
        blocksPerm bs (fun _ ↦ false) = (fun _ ↦ false) ∧
        ∀ j : Fin M, j.val < k → blocksPerm bs (v j) = stdBasisBitVec ⟨j.val, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], by simp [blocksCircuit], rfl, fun j hj ↦ by omega⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨bs, hlen, hfix0, hdone⟩
      let p := blocksPerm bs
      let t : Fin n := ⟨k, by omega⟩
      let w : Fin n → Bool := p (v ⟨k, by omega⟩)
      have hw_nz : w ≠ fun _ ↦ false := fun h ↦ by
        apply hv_nz ⟨k, by omega⟩
        exact p.injective (h.trans hfix0.symm)
      have hex1 : ∃ t₁ : Fin n, w t₁ = true := by
        by_contra h
        push Not at h
        apply hw_nz; ext s; exact Bool.eq_false_iff.mpr (h s)
      have hstepA : ∃ bsA : List (InvBlock n B),
          (blocksCircuit bsA).length ≤ 7 ∧
          blocksPerm bsA (fun _ ↦ false) = (fun _ ↦ false) ∧
          (∀ j : Fin M, j.val < k →
            blocksPerm bsA (stdBasisBitVec ⟨j.val, by omega⟩) =
              stdBasisBitVec ⟨j.val, by omega⟩) ∧
          blocksPerm bsA w t = true := by
        by_cases hwt : w t = true
        · exact ⟨[], by simp [blocksCircuit], rfl, fun _ _ ↦ rfl, hwt⟩
        · rcases hex1 with ⟨t₁, hwt₁⟩
          have ht₁t : t₁ ≠ t := fun h ↦ hwt (h ▸ hwt₁)
          by_cases hex2 : ∃ t₂ : Fin n, t₂ ≠ t₁ ∧ w t₂ = true
          · rcases hex2 with ⟨t₂, ht₂₁, hwt₂⟩
            have ht₂t : t₂ ≠ t := fun h ↦ hwt (h ▸ hwt₂)
            rcases hToff t₁ t₂ t ht₂₁.symm ht₁t ht₂t with ⟨C, hLC, hlenC, hcompC⟩
            let blk : InvBlock n B :=
              { circ := C, perm := toffoliPerm t₁ t₂ t ht₁t ht₂t,
                isOver := hLC, computes := hcompC,
                involution := toffoliPerm_sq t₁ t₂ t ht₁t ht₂t }
            refine ⟨[blk], by simpa [blocksCircuit, blk] using hlenC, ?_, ?_, ?_⟩
            · ext s
              change toffoliPerm t₁ t₂ t ht₁t ht₂t (fun _ ↦ false) s = false
              rw [toffoliPerm_apply]
              by_cases hst : s = t
              · subst hst; simp
              · simp [hst]
            · intro j hjk
              ext s
              change toffoliPerm t₁ t₂ t ht₁t ht₂t (stdBasisBitVec ⟨j.val, by omega⟩) s =
                stdBasisBitVec ⟨j.val, by omega⟩ s
              rw [toffoliPerm_apply]
              by_cases hst : s = t
              · subst hst
                have hprod : (stdBasisBitVec ⟨j.val, by omega⟩ t₁ &&
                    stdBasisBitVec ⟨j.val, by omega⟩ t₂) = false := by
                  rw [stdBasisBitVec_apply, stdBasisBitVec_apply]
                  by_cases h1 : t₁ = ⟨j.val, by omega⟩
                  · have h2 : t₂ ≠ ⟨j.val, by omega⟩ := fun h ↦ ht₂₁ (h.trans h1.symm)
                    simp [h1, h2]
                  · simp [h1]
                simp [hprod]
              · simp [hst]
            · change toffoliPerm t₁ t₂ t ht₁t ht₂t w t = true
              rw [toffoliPerm_apply, Function.update_self, hwt₁, hwt₂,
                Bool.eq_false_iff.mpr hwt]
              rfl
          · push Not at hex2
            have hw_eq : w = stdBasisBitVec t₁ := by
              ext s
              rw [stdBasisBitVec_apply]
              by_cases hs : s = t₁
              · subst hs; simp [hwt₁]
              · simp [hs, Bool.eq_false_iff.mpr (hex2 s hs)]
            have ht₁_ge : k ≤ t₁.val := by
              by_contra hlt
              have hjlt : t₁.val < k := by omega
              have heq := hdone ⟨t₁.val, by omega⟩ hjlt
              have hv_eq : v ⟨k, by omega⟩ = v ⟨t₁.val, by omega⟩ := p.injective (by
                change w = p (v ⟨t₁.val, by omega⟩)
                rw [hw_eq, heq])
              have hidx := congrArg Fin.val (hv_inj hv_eq)
              dsimp at hidx
              omega
            let blk : InvBlock n B :=
              { circ := [placeCnot t₁ t ht₁t]
                perm := cnotPerm t₁ t ht₁t
                isOver := fun u hu ↦ by rw [List.mem_singleton.mp hu, placeCnot_sig]; exact hCnot
                computes := computesPerm_singleton (eval_placeCnot_ket t₁ t ht₁t)
                involution := cnotPerm_sq t₁ t ht₁t }
            refine ⟨[blk], by norm_num [blocksCircuit, blk], ?_, ?_, ?_⟩
            · ext s
              change cnotPerm t₁ t ht₁t (fun _ ↦ false) s = false
              rw [cnotPerm_apply]
              by_cases hst : s = t
              · subst hst; simp
              · simp [hst]
            · intro j hjk
              ext s
              change cnotPerm t₁ t ht₁t (stdBasisBitVec ⟨j.val, by omega⟩) s =
                stdBasisBitVec ⟨j.val, by omega⟩ s
              rw [cnotPerm_apply]
              by_cases hst : s = t
              · subst hst
                have hne : t₁ ≠ ⟨j.val, by omega⟩ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [stdBasisBitVec_apply, hne]
              · simp [hst]
            · change cnotPerm t₁ t ht₁t w t = true
              rw [cnotPerm_apply, Function.update_self, hwt₁, Bool.eq_false_iff.mpr hwt]
              rfl
      rcases hstepA with ⟨bsA, hlenA, hfix0A, hfixEA, hw't⟩
      let w' := blocksPerm bsA w
      let targets : List (Fin n) := (List.finRange n).filter (fun s ↦ decide (s ≠ t) && w' s)
      have hnd : targets.Nodup := (List.nodup_finRange n).filter _
      have ht_not : t ∉ targets := by simp [targets]
      have hlen_targets : targets.length ≤ n - 1 := by
        have hsub : targets.toFinset ⊆ Finset.univ.erase t := by
          intro s hs
          rw [List.mem_toFinset] at hs
          rw [Finset.mem_erase]
          simp only [targets, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
            decide_eq_true_eq] at hs
          exact ⟨hs.1, Finset.mem_univ s⟩
        have hcard1 := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnd, Finset.card_erase_of_mem (Finset.mem_univ t),
          Finset.card_univ, Fintype.card_fin] at hcard1
        exact hcard1
      rcases cnotTargetList_blocks hCnot t targets hnd ht_not with ⟨bsB, hlenB, hactB⟩
      refine ⟨bs ++ bsA ++ bsB, ?_, ?_, ?_⟩
      · rw [blocksCircuit_append, blocksCircuit_append, List.length_append, List.length_append]
        have hmul : (k + 1) * (n + 6) = k * (n + 6) + (n + 6) := by ring
        omega
      · rw [blocksPerm_append, blocksPerm_append]
        change blocksPerm bsB (blocksPerm bsA (p (fun _ ↦ false))) = fun _ ↦ false
        rw [hfix0, hfix0A]
        ext s; rw [hactB]; simp
      · intro j hjk
        rw [blocksPerm_append, blocksPerm_append]
        change blocksPerm bsB (blocksPerm bsA (p (v j))) = stdBasisBitVec ⟨j.val, by omega⟩
        by_cases hlt : j.val < k
        · rw [hdone j hlt, hfixEA j hlt]
          ext s
          rw [hactB]
          have hne : t ≠ ⟨j.val, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [t] at this; omega
          simp [stdBasisBitVec_apply, hne]
        · have hjk_eq : j = ⟨k, by omega⟩ := Fin.ext (show j.val = k by omega)
          rw [hjk_eq]
          ext s
          change blocksPerm bsB w' s = stdBasisBitVec t s
          change w' t = true at hw't
          rw [hactB, hw't, Bool.true_and, stdBasisBitVec_apply]
          by_cases hst : s = t
          · subst hst; simp [ht_not, hw't]
          · have hmem : s ∈ targets ↔ w' s = true := by
              simp [targets, hst]
            cases hws : w' s
            · have hnot : s ∉ targets := by rw [hmem, hws]; decide
              simp [hst, hnot]
            · have hyes : s ∈ targets := hmem.mpr hws
              simp [hst, hyes]
  rcases hrec M le_rfl with ⟨bs, h1, h2, h3⟩
  exact ⟨bs, h1, h2, fun j ↦ h3 j j.isLt⟩

/-! ### Batched groups-of-16 `P_{map}` for Section 4 (`n ≥ 64`) -/

private lemma generalMcnot_half_block {n k : ℕ} {B : Set (Σ a, Gate a)}
    (hNot : (⟨1, Gate.not⟩ : Σ a, Gate a) ∈ B)
    (hCnot : (⟨2, Gate.cnot⟩ : Σ a, Gate a) ∈ B)
    (hToff : ∀ c₁ c₂ w : Fin n, c₁ ≠ c₂ → ∀ (h₁ : c₁ ≠ w) (h₂ : c₂ ≠ w),
      ∃ C : Circuit n, C.IsOver B ∧ C.length ≤ 7 ∧ ComputesPerm C (toffoliPerm c₁ c₂ w h₁ h₂))
    (hk : 1 ≤ k) (hcap : 2 * k - 1 ≤ n)
    (cs : Fin k ↪ Fin n) (pol : Fin k → Bool) (t : Fin n) (ht : t ∉ Set.range cs) :
    ∃ blk : InvBlock n B, blk.circ.length ≤ 30 * k ∧
      blk.perm = generalMcnotPerm cs pol t ht := by
  by_cases hk1 : k = 1
  · subst hk1
    have hct : cs 0 ≠ t := fun h ↦ ht ⟨0, h⟩
    have hC1 : ComputesPerm [placeCnot (cs 0) t hct] (mcnotPerm cs t ht) := by
      apply computesPerm_singleton
      intro x
      rw [eval_placeCnot_ket]
      congr 1; ext i
      by_cases hi : i = t
      · subst hi
        rw [cnotPerm_apply, Function.update_self, mcnotPerm_apply, Function.update_self]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨fun h j ↦ by fin_cases j; exact h, fun h ↦ h 0⟩
      · rw [cnotPerm_apply, Function.update_of_ne hi, mcnotPerm_apply, Function.update_of_ne hi]
    have hL1 : Circuit.IsOver B [placeCnot (cs 0) t hct] := fun u hu ↦ by
      rw [List.mem_singleton.mp hu, placeCnot_sig]; exact hCnot
    rcases generalMcnot_of_mcnot hNot cs pol t ht hL1 hC1 with ⟨D, hLD, hlenD, hcompD⟩
    exact ⟨⟨D, generalMcnotPerm cs pol t ht, hLD, hcompD, generalMcnotPerm_sq cs pol t ht⟩,
      by change D.length ≤ 30 * 1; simp at hlenD; omega, rfl⟩
  · rcases mcnot_cost_half_ancilla hNot hCnot hToff cs t ht hcap with ⟨C, hLC, hlenC, hcompC⟩
    have hnot1 : ¬k ≤ 1 := by omega
    simp only [hnot1, ↓reduceIte] at hlenC
    rcases generalMcnot_of_mcnot hNot cs pol t ht hLC hcompC with ⟨D, hLD, hlenD, hcompD⟩
    exact ⟨⟨D, generalMcnotPerm cs pol t ht, hLD, hcompD, generalMcnotPerm_sq cs pol t ht⟩,
      by change D.length ≤ 30 * k; omega, rfl⟩

private lemma testBit_sixteen_mul_add (u v d : ℕ) (hv : v < 16) :
    Nat.testBit (16 * u + v) d =
      if d < 4 then Nat.testBit v d else Nat.testBit u (d - 4) := by
  by_cases hd : d < 4
  · simp only [hd, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    interval_cases d <;> (apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega)
  · simp only [hd, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ d = 16 * 2 ^ (d - 4) := by
      have : d = (d - 4) + 4 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (16 * u + v) / 16 = u := by omega
    rw [hdiv]

private lemma construct_Pmap_batched_blocks {n : ℕ} {B : Set (Σ a, Gate a)}
    (hNot : (⟨1, Gate.not⟩ : Σ a, Gate a) ∈ B)
    (hCnot : (⟨2, Gate.cnot⟩ : Σ a, Gate a) ∈ B)
    (hToff : ∀ c₁ c₂ w : Fin n, c₁ ≠ c₂ → ∀ (h₁ : c₁ ≠ w) (h₂ : c₂ ≠ w),
      ∃ C : Circuit n, C.IsOver B ∧ C.length ≤ 7 ∧ ComputesPerm C (toffoliPerm c₁ c₂ w h₁ h₂))
    (hn : 64 ≤ n) :
    let m := Nat.log 2 n - 1
    ∃ bs : List (InvBlock n B),
      (blocksCircuit bs).length ≤ 2 ^ (m - 4) * (76 * m + 4816) ∧
      ∀ j : Fin (2 ^ m),
        blocksPerm bs (stdBasisBitVec ⟨j.val, by
          have hlog6 : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
          have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
          have hsp : 2 ^ Nat.log 2 n = 2 * 2 ^ m := by
            have : Nat.log 2 n = m + 1 := by dsimp [m]; omega
            rw [this, pow_succ']
          have hj := j.isLt; omega⟩) = yVec n m j.val := by
  intro m
  have hlog6 : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hm5 : 5 ≤ m := by dsimp [m]; omega
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2m_half : 2 ^ m ≤ n / 2 := by
    have hsp : 2 ^ Nat.log 2 n = 2 * 2 ^ m := by
      have : Nat.log 2 n = m + 1 := by dsimp [m]; omega
      rw [this, pow_succ']
    omega
  have hm_lt_2m : m + 1 ≤ 2 ^ m := by
    have h32 : 32 ≤ 2 ^ m := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm5
    have hlt : ∀ l : ℕ, 5 ≤ l → l + 1 ≤ 2 ^ l := by
      intro l
      induction l with
      | zero => omega
      | succ l ih =>
        intro hl
        by_cases h5 : 5 ≤ l
        · have := ih h5; rw [pow_succ']; omega
        · have : l = 4 := by omega
          subst this; norm_num
    exact hlt m hm5
  have h2m_anc : 2 ^ m + 1 ≤ n - m := by omega
  have h2m_split : 16 * 2 ^ (m - 4) = 2 ^ m := by
    have : m = (m - 4) + 4 := by omega
    conv_rhs => rw [this, pow_add]
    ring
  let w : Fin n := ⟨2 ^ m, by omega⟩
  let csTop : Fin (m - 4) ↪ Fin n :=
    ⟨fun r ↦ ⟨n - m + r.val, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hcsTop_val : ∀ r : Fin (m - 4), (csTop r).val = n - m + r.val := fun _ ↦ rfl
  have hw_not_top : w ∉ Set.range csTop := by
    rintro ⟨r, hr⟩
    have hval := congrArg Fin.val hr
    rw [hcsTop_val] at hval; dsimp [w] at hval; omega
  let csBot : Fin 5 ↪ Fin n :=
    ⟨fun r ↦ if r.val = 0 then w else ⟨n - 5 + r.val, by omega⟩, by
      intro a b h
      have hval := congrArg Fin.val h
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · exact Fin.ext (by omega)
      · simp only [ha, hb, ↓reduceIte] at hval; dsimp [w] at hval; omega
      · simp only [ha, hb, ↓reduceIte] at hval; dsimp [w] at hval; omega
      · simp only [ha, hb, ↓reduceIte] at hval; exact Fin.ext (by omega)⟩
  have hcsBot_zero : csBot 0 = w := by apply Fin.ext; simp [csBot]
  have hcsBot_succ : ∀ r : Fin 4, csBot ⟨r.val + 1, by omega⟩ = ⟨n - 4 + r.val, by omega⟩ := by
    intro r
    apply Fin.ext
    have hne : (⟨r.val + 1, by omega⟩ : Fin 5).val ≠ 0 := by dsimp; omega
    change (if (⟨r.val + 1, by omega⟩ : Fin 5).val = 0 then w else
      (⟨n - 5 + (r.val + 1), by omega⟩ : Fin n)).val = n - 4 + r.val
    simp only [hne, ↓reduceIte]
    omega
  have hgroup : ∀ (u : ℕ) (hu : u < 2 ^ (m - 4)),
      ∃ bsG : List (InvBlock n B),
        (blocksCircuit bsG).length ≤ 76 * m + 4816 ∧
        (∀ v : ℕ, (hv : v < 16) → 1 ≤ 16 * u + v →
          blocksPerm bsG (stdBasisBitVec ⟨16 * u + v, by omega⟩) = yVec n m (16 * u + v)) ∧
        (∀ i : ℕ, 16 * (u + 1) ≤ i → (hi : i < 2 ^ m) →
          blocksPerm bsG (stdBasisBitVec ⟨i, by omega⟩) = stdBasisBitVec ⟨i, by omega⟩) ∧
        (∀ i : ℕ, i < 16 * u → blocksPerm bsG (yVec n m i) = yVec n m i) ∧
        (u = 0 → blocksPerm bsG (yVec n m 0) = yVec n m 0) := by
    intro u hu
    -- Phase 1: CNOT fanouts for v ∈ {0..15} with 16 * u + v ≥ 1
    have hphase1 : ∀ k : ℕ, (hk16 : k ≤ 16) →
        ∃ bs1 : List (InvBlock n B),
          (blocksCircuit bs1).length ≤ k * (m + 1) ∧
          (∀ v : ℕ, (hv : v < k) → 1 ≤ 16 * u + v →
            ∀ s : Fin n, blocksPerm bs1 (stdBasisBitVec ⟨16 * u + v, by omega⟩) s =
              if s.val = 16 * u + v then true
              else if s.val = 0 then true
              else if s.val < n - m then false
              else Nat.testBit (16 * u + v) (n - 1 - s.val)) ∧
          (∀ i : ℕ, 16 * u + k ≤ i → (hi : i < 2 ^ m) →
            blocksPerm bs1 (stdBasisBitVec ⟨i, by omega⟩) = stdBasisBitVec ⟨i, by omega⟩) ∧
          (∀ i : ℕ, i < 2 ^ m → blocksPerm bs1 (yVec n m i) = yVec n m i) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨[], by simp [blocksCircuit], fun _ hv ↦ by omega, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      | succ k ih =>
        intro hk16
        rcases ih (by omega) with ⟨bs1, hlen1, hu_done, he_todo, hy_fix⟩
        by_cases hj0 : 16 * u + k = 0
        · refine ⟨bs1, le_trans hlen1 (Nat.mul_le_mul_right _ (by omega)), ?_, ?_, hy_fix⟩
          · intro v hv hpos
            have hvk : v < k := by omega
            exact hu_done v hvk hpos
          · intro i hi hi2m
            exact he_todo i (by omega) hi2m
        · let j := 16 * u + k
          have hj1 : 1 ≤ j := by omega
          have hj2m : j < 2 ^ m := by omega
          let qj : Fin n := ⟨j, by omega⟩
          let lastTargets : List (Fin n) :=
            ((List.finRange m).filter (fun r ↦ Nat.testBit j (m - 1 - r.val))).map
              (fun r ↦ ⟨n - m + r.val, by omega⟩)
          let targets : List (Fin n) := ⟨0, by omega⟩ :: lastTargets
          have hlt_nd : lastTargets.Nodup := by
            apply List.Nodup.map
            · intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            · exact (List.nodup_finRange m).filter _
          have h0_not : (⟨0, by omega⟩ : Fin n) ∉ lastTargets := by
            simp only [lastTargets, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
            rintro ⟨r, _, hr⟩
            have := congrArg Fin.val hr; dsimp at this; omega
          have hnd : targets.Nodup := List.nodup_cons.mpr ⟨h0_not, hlt_nd⟩
          have hqj_not : qj ∉ targets := by
            simp only [targets, lastTargets, List.mem_cons, List.mem_map, List.mem_filter,
              List.mem_finRange, true_and]
            rintro (h | ⟨r, _, hr⟩)
            · have := congrArg Fin.val h; dsimp [qj] at this; omega
            · have := congrArg Fin.val hr; dsimp [qj] at this; omega
          have hmem_t : ∀ s : Fin n, s ∈ targets ↔
              s.val = 0 ∨ (n - m ≤ s.val ∧ Nat.testBit j (n - 1 - s.val) = true) := by
            intro s
            simp only [targets, lastTargets, List.mem_cons, List.mem_map, List.mem_filter,
              List.mem_finRange, true_and]
            constructor
            · rintro (rfl | ⟨r, hrbit, rfl⟩)
              · exact Or.inl rfl
              · right; refine ⟨show n - m ≤ n - m + r.val by omega, ?_⟩
                have hidx : n - 1 - (n - m + r.val) = m - 1 - r.val := by omega
                simpa [hidx] using hrbit
            · rintro (hs0 | ⟨hsge, hsbit⟩)
              · exact Or.inl (Fin.ext hs0)
              · right
                refine ⟨⟨s.val - (n - m), by omega⟩, ?_,
                  Fin.ext (show n - m + (s.val - (n - m)) = s.val by omega)⟩
                have hidx : m - 1 - (s.val - (n - m)) = n - 1 - s.val := by omega
                simpa [hidx] using hsbit
          rcases cnotTargetList_blocks hCnot qj targets hnd hqj_not with ⟨bsJ, hlenJ, hactJ⟩
          have hlenJ_le : (blocksCircuit bsJ).length ≤ m + 1 := by
            rw [hlenJ]
            simp only [targets, lastTargets, List.length_cons, List.length_map]
            have hflt := List.length_filter_le
              (fun r : Fin m ↦ Nat.testBit j (m - 1 - r.val)) (List.finRange m)
            rw [List.length_finRange] at hflt; omega
          refine ⟨bs1 ++ bsJ, ?_, ?_, ?_, ?_⟩
          · rw [blocksCircuit_append, List.length_append]
            have hmul : (k + 1) * (m + 1) = k * (m + 1) + (m + 1) := by ring
            omega
          · intro v hv hpos s
            rw [blocksPerm_append]
            change blocksPerm bsJ (blocksPerm bs1 (stdBasisBitVec ⟨16 * u + v, by omega⟩)) s = _
            rw [hactJ]
            by_cases hvk : v < k
            · have hqj0 : blocksPerm bs1 (stdBasisBitVec ⟨16 * u + v, by omega⟩) qj = false := by
                rw [hu_done v hvk hpos qj]
                have h1 : qj.val ≠ 16 * u + v := by dsimp [qj, j]; omega
                have h2 : qj.val ≠ 0 := by dsimp [qj, j]; omega
                have h3 : qj.val < n - m := by dsimp [qj, j]; omega
                simp [h1, h2, h3]
              rw [hqj0, Bool.false_and, Bool.xor_false, hu_done v hvk hpos s]
            · have hveq : v = k := by omega
              subst v
              rw [he_todo (16 * u + k) le_rfl (by omega)]
              have hqjt : stdBasisBitVec ⟨j, by omega⟩ qj = true := by
                simp [stdBasisBitVec_apply, qj]
              rw [hqjt, Bool.true_and]
              by_cases hsj : s.val = 16 * u + k
              · have hsq : s = qj := Fin.ext hsj
                subst hsq
                simp [stdBasisBitVec_apply, hqj_not, qj, j]
              · have hne : s ≠ ⟨j, by omega⟩ := fun h ↦ hsj (congrArg Fin.val h)
                rw [stdBasisBitVec_apply, decide_eq_false hne, Bool.false_xor]
                by_cases hs0 : s.val = 0
                · have hm' : s ∈ targets := (hmem_t s).mpr (Or.inl hs0)
                  simp [hs0, hm']
                · by_cases hlt : s.val < n - m
                  · have hnm : s ∉ targets := by
                      rw [hmem_t]; push Not; exact ⟨hs0, fun h ↦ by omega⟩
                    simp [hsj, hs0, hlt, hnm]
                  · simp only [hsj, hs0, hlt, ↓reduceIte]
                    apply Bool.eq_iff_iff.mpr
                    rw [decide_eq_true_iff, hmem_t]
                    exact ⟨fun h ↦ h.elim (fun h0 ↦ False.elim (hs0 h0)) (fun h ↦ h.2),
                      fun h ↦ Or.inr ⟨by omega, h⟩⟩
          · intro i hi hi2m
            rw [blocksPerm_append]
            change blocksPerm bsJ (blocksPerm bs1 (stdBasisBitVec ⟨i, by omega⟩)) = _
            rw [he_todo i (by omega) hi2m]
            ext s; rw [hactJ]
            have hne : qj ≠ ⟨i, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp [qj, j] at this; omega
            simp [stdBasisBitVec_apply, hne]
          · intro i hi2m
            rw [blocksPerm_append]
            change blocksPerm bsJ (blocksPerm bs1 (yVec n m i)) = yVec n m i
            rw [hy_fix i hi2m]
            ext s; rw [hactJ]
            have hqjf : yVec n m i qj = false :=
              yVec_bit_lt (by dsimp [qj, j]; omega) (by dsimp [qj, j]; omega)
            simp [hqjf]
    rcases hphase1 16 le_rfl with ⟨bs1, hlen1, hu_done, he_todo, hy_fix⟩
    -- Phase 2: dirty-ancilla batched uncomputation G_u ; H_u ; G_u ; H_u
    let polTop : Fin (m - 4) → Bool := fun r ↦ Nat.testBit u (m - 5 - r.val)
    rcases generalMcnot_half_block hNot hCnot hToff (k := m - 4) (by omega) (by omega)
        csTop polTop w hw_not_top with ⟨blkG, hlenG, hpermG⟩
    have hHlist : ∀ k : ℕ, k ≤ 16 →
        ∃ bsH : List (InvBlock n B),
          (blocksCircuit bsH).length ≤ k * 150 ∧
          ∀ (x : Fin n → Bool) (s : Fin n),
            blocksPerm bsH x s =
              if 16 * u ≤ s.val ∧ s.val < 16 * u + k ∧ 1 ≤ s.val then
                xor (x s) (decide (x w = true ∧
                  ∀ r : Fin 4, x ⟨n - 4 + r.val, by omega⟩ =
                    Nat.testBit (s.val - 16 * u) (3 - r.val)))
              else x s := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨[], by simp [blocksCircuit], fun x s ↦ ?_⟩
        have hnot : ¬(16 * u ≤ s.val ∧ s.val < 16 * u + 0 ∧ 1 ≤ s.val) := by omega
        simp only [blocksPerm, hnot, ↓reduceIte]
        rfl
      | succ k ih =>
        intro hk16
        rcases ih (by omega) with ⟨bsH, hlenH, hactH⟩
        by_cases hj0 : 16 * u + k = 0
        · refine ⟨bsH, le_trans hlenH (Nat.mul_le_mul_right _ (by omega)), fun x s ↦ ?_⟩
          rw [hactH]
          have hiff : (16 * u ≤ s.val ∧ s.val < 16 * u + k ∧ 1 ≤ s.val) ↔
              (16 * u ≤ s.val ∧ s.val < 16 * u + (k + 1) ∧ 1 ≤ s.val) := by omega
          by_cases hc : 16 * u ≤ s.val ∧ s.val < 16 * u + k ∧ 1 ≤ s.val
          · simp only [hc, hiff.mp hc, and_self, ↓reduceIte]
          · simp only [hc, mt hiff.mpr hc, ↓reduceIte]
        · let qt : Fin n := ⟨16 * u + k, by omega⟩
          have hqt_not : qt ∉ Set.range csBot := by
            rintro ⟨r, hr⟩
            have hval := congrArg Fin.val hr
            by_cases hr0 : r.val = 0
            · have : csBot r = w := by rw [show r = 0 from Fin.ext hr0, hcsBot_zero]
              rw [this] at hr
              have h' := congrArg Fin.val hr; dsimp [w, qt] at h'; omega
            · have : csBot r = ⟨n - 4 + (r.val - 1), by omega⟩ := by
                have hreq : r = ⟨(r.val - 1) + 1, by omega⟩ :=
                  Fin.ext (show r.val = (r.val - 1) + 1 by omega)
                conv_lhs => rw [hreq]
                rw [hcsBot_succ ⟨r.val - 1, by omega⟩]
              rw [this] at hr
              have h' := congrArg Fin.val hr; dsimp [qt] at h'; omega
          let polBot : Fin 5 → Bool := fun r ↦
            if r.val = 0 then true else Nat.testBit k (4 - r.val)
          rcases generalMcnot_half_block hNot hCnot hToff (k := 5) (by omega) (by omega)
              csBot polBot qt hqt_not with ⟨blkH, hlenblk, hpermblk⟩
          refine ⟨bsH ++ [blkH], ?_, fun x s ↦ ?_⟩
          · rw [blocksCircuit_append, List.length_append]
            have h1 : (blocksCircuit [blkH]).length = blkH.circ.length := by simp [blocksCircuit]
            rw [h1]
            have hmul : (k + 1) * 150 = k * 150 + 150 := by ring
            omega
          · rw [blocksPerm_append]
            change blkH.perm (blocksPerm bsH x) s = _
            rw [hpermblk, generalMcnotPerm_apply]
            have hbot_eq : ∀ r : Fin 5, blocksPerm bsH x (csBot r) = x (csBot r) := fun r ↦ by
              rw [hactH]
              have hnot : ¬(16 * u ≤ (csBot r).val ∧ (csBot r).val < 16 * u + k ∧
                  1 ≤ (csBot r).val) := by
                by_cases hr0 : r.val = 0
                · rw [show r = 0 from Fin.ext hr0, hcsBot_zero]; dsimp [w]; omega
                · have hreq : r = ⟨(r.val - 1) + 1, by omega⟩ :=
                    Fin.ext (show r.val = (r.val - 1) + 1 by omega)
                  rw [hreq, hcsBot_succ ⟨r.val - 1, by omega⟩]; dsimp; omega
              simp [hnot]
            have hcond_iff : (∀ r : Fin 5, x (csBot r) = polBot r) ↔
                (x w = true ∧ ∀ r : Fin 4,
                  x ⟨n - 4 + r.val, by omega⟩ = Nat.testBit k (3 - r.val)) := by
              constructor
              · intro hall
                refine ⟨by simpa [hcsBot_zero, polBot] using hall 0, fun r ↦ ?_⟩
                have hr := hall ⟨r.val + 1, by omega⟩
                rw [hcsBot_succ r] at hr
                have hne : (⟨r.val + 1, by omega⟩ : Fin 5).val ≠ 0 := by dsimp; omega
                have hsub : 4 - (r.val + 1) = 3 - r.val := by omega
                simpa [polBot, hne, hsub] using hr
              · rintro ⟨hw1, h4⟩ r
                by_cases hr0 : r.val = 0
                · rw [show r = 0 from Fin.ext hr0, hcsBot_zero]; simpa [polBot] using hw1
                · have hreq : r = ⟨(r.val - 1) + 1, by omega⟩ :=
                    Fin.ext (show r.val = (r.val - 1) + 1 by omega)
                  rw [hreq, hcsBot_succ ⟨r.val - 1, by omega⟩]
                  have hne : (⟨r.val - 1 + 1, by omega⟩ : Fin 5).val ≠ 0 := by dsimp; omega
                  have hsub : 4 - (r.val - 1 + 1) = 3 - (r.val - 1) := by omega
                  simpa [polBot, hne, hsub] using h4 ⟨r.val - 1, by omega⟩
            by_cases hsqt : s = qt
            · subst hsqt
              rw [Function.update_self, hactH]
              have hnot_lt : ¬qt.val < 16 * u + k := by dsimp [qt]; omega
              have hyes_new : 16 * u ≤ qt.val ∧ qt.val < 16 * u + (k + 1) ∧ 1 ≤ qt.val := by
                dsimp [qt]; omega
              simp only [hnot_lt, hyes_new, and_false, false_and, and_self, ↓reduceIte]
              congr 1
              apply Bool.eq_iff_iff.mpr
              simp only [hbot_eq, decide_eq_true_eq, hcond_iff]
              have hsub : qt.val - 16 * u = k := by dsimp [qt]; omega
              rw [hsub]
            · rw [Function.update_of_ne hsqt, hactH]
              have hsne : s.val ≠ 16 * u + k := fun h ↦ hsqt (Fin.ext h)
              have hiff : (16 * u ≤ s.val ∧ s.val < 16 * u + k ∧ 1 ≤ s.val) ↔
                  (16 * u ≤ s.val ∧ s.val < 16 * u + (k + 1) ∧ 1 ≤ s.val) := by omega
              by_cases hc : 16 * u ≤ s.val ∧ s.val < 16 * u + k ∧ 1 ≤ s.val
              · simp only [hc, hiff.mp hc, and_self, ↓reduceIte]
              · simp only [hc, mt hiff.mpr hc, ↓reduceIte]
    rcases hHlist 16 le_rfl with ⟨bsH, hlenH, hactH⟩
    let bs2 : List (InvBlock n B) := [blkG] ++ bsH ++ [blkG] ++ bsH
    have hp2_act : ∀ (x : Fin n → Bool) (s : Fin n),
        blocksPerm bs2 x s =
          if 16 * u ≤ s.val ∧ s.val < 16 * (u + 1) ∧ 1 ≤ s.val then
            xor (x s) (decide (∀ r : Fin m,
              x ⟨n - m + r.val, by omega⟩ = Nat.testBit s.val (m - 1 - r.val)))
          else x s := by
      intro x s
      simp only [bs2, blocksPerm_append, blocksPerm, one_mul]
      change blocksPerm bsH (blkG.perm (blocksPerm bsH (blkG.perm x))) s = _
      have hG_top : ∀ y : Fin n → Bool, ∀ r : Fin (m - 4), blkG.perm y (csTop r) = y (csTop r) := by
        intro y r
        rw [hpermG, generalMcnotPerm_apply, Function.update_of_ne (fun h ↦ hw_not_top ⟨r, h⟩)]
      have hG_bot4 : ∀ y : Fin n → Bool, ∀ r : Fin 4,
          blkG.perm y ⟨n - 4 + r.val, by omega⟩ = y ⟨n - 4 + r.val, by omega⟩ := by
        intro y r
        have hne : (⟨n - 4 + r.val, by omega⟩ : Fin n) ≠ w := fun h ↦ by
          have := congrArg Fin.val h; dsimp [w] at this; omega
        rw [hpermG, generalMcnotPerm_apply, Function.update_of_ne hne]
      have hH_w : ∀ y : Fin n → Bool, blocksPerm bsH y w = y w := fun y ↦ by
        rw [hactH]; have hnot : ¬(16 * u ≤ w.val ∧ w.val < 16 * u + 16 ∧ 1 ≤ w.val) := by
          dsimp [w]; omega
        simp [hnot]
      have hH_top : ∀ y : Fin n → Bool, ∀ r : Fin (m - 4),
          blocksPerm bsH y (csTop r) = y (csTop r) := fun y r ↦ by
        rw [hactH]
        have hnot : ¬(16 * u ≤ (csTop r).val ∧ (csTop r).val < 16 * u + 16 ∧
            1 ≤ (csTop r).val) := by rw [hcsTop_val]; omega
        simp [hnot]
      have hH_bot4 : ∀ y : Fin n → Bool, ∀ r : Fin 4,
          blocksPerm bsH y ⟨n - 4 + r.val, by omega⟩ = y ⟨n - 4 + r.val, by omega⟩ := fun y r ↦ by
        rw [hactH]
        have hnot : ¬(16 * u ≤ (⟨n - 4 + r.val, by omega⟩ : Fin n).val ∧
            (⟨n - 4 + r.val, by omega⟩ : Fin n).val < 16 * u + 16 ∧
            1 ≤ (⟨n - 4 + r.val, by omega⟩ : Fin n).val) := by dsimp; omega
        simp [hnot]
      have hGw : ∀ y : Fin n → Bool, blkG.perm y w =
          xor (y w) (decide (∀ r : Fin (m - 4), y (csTop r) = polTop r)) := fun y ↦ by
        rw [hpermG, generalMcnotPerm_apply, Function.update_self]
      by_cases hsw : s = w
      · subst hsw
        have hnot : ¬(16 * u ≤ w.val ∧ w.val < 16 * (u + 1) ∧ 1 ≤ w.val) := by dsimp [w]; omega
        simp only [hnot, ↓reduceIte]
        rw [hH_w, hGw, hH_w, hGw]
        simp only [hH_top, hG_top, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · have hG_s : ∀ y : Fin n → Bool, blkG.perm y s = y s := fun y ↦ by
          rw [hpermG, generalMcnotPerm_apply, Function.update_of_ne hsw]
        by_cases hc : 16 * u ≤ s.val ∧ s.val < 16 * (u + 1) ∧ 1 ≤ s.val
        · have hc' : 16 * u ≤ s.val ∧ s.val < 16 * u + 16 ∧ 1 ≤ s.val := by omega
          simp only [hc, and_self, ↓reduceIte]
          rw [hactH]
          simp only [hc', and_self, ↓reduceIte]
          rw [hG_s, hactH]
          simp only [hc', and_self, ↓reduceIte]
          rw [hG_s, hGw, hGw, hH_w, hGw]
          simp only [hG_top, hH_top, hG_bot4, hH_bot4, Bool.xor_assoc, Bool.xor_self,
            Bool.xor_false]
          set bA : Bool := decide (∀ r : Fin (m - 4), x (csTop r) = polTop r)
          set bB : Bool := decide (∀ r : Fin 4,
            x ⟨n - 4 + r.val, by omega⟩ = Nat.testBit (s.val - 16 * u) (3 - r.val))
          have hdec1 : decide (xor (x w) bA = true ∧
              ∀ r : Fin 4, x ⟨n - 4 + r.val, by omega⟩ = Nat.testBit (s.val - 16 * u) (3 - r.val)) =
              (xor (x w) bA && bB) := by
            apply Bool.eq_iff_iff.mpr; simp [bB]
          have hdec2 : decide (x w = true ∧
              ∀ r : Fin 4, x ⟨n - 4 + r.val, by omega⟩ = Nat.testBit (s.val - 16 * u) (3 - r.val)) =
              (x w && bB) := by
            apply Bool.eq_iff_iff.mpr; simp [bB]
          have hAB : (bA && bB) = decide (∀ r : Fin m,
              x ⟨n - m + r.val, by omega⟩ = Nat.testBit s.val (m - 1 - r.val)) := by
            apply Bool.eq_iff_iff.mpr
            simp only [bA, bB, Bool.and_eq_true, decide_eq_true_eq]
            have hs_eq : s.val = 16 * u + (s.val - 16 * u) := by omega
            have hv_lt : s.val - 16 * u < 16 := by omega
            constructor
            · rintro ⟨h1, h2⟩ r
              rw [hs_eq, testBit_sixteen_mul_add u (s.val - 16 * u) (m - 1 - r.val) hv_lt]
              by_cases hlt4 : m - 1 - r.val < 4
              · simp only [hlt4, ↓reduceIte]
                let r4 : Fin 4 := ⟨r.val - (m - 4), by omega⟩
                have hr4 := h2 r4
                have hidx1 : (⟨n - m + r.val, by omega⟩ : Fin n) = ⟨n - 4 + r4.val, by omega⟩ :=
                  Fin.ext (show n - m + r.val = n - 4 + (r.val - (m - 4)) by omega)
                have hidx2 : 3 - r4.val = m - 1 - r.val := by dsimp [r4]; omega
                rw [hidx1, ← hidx2]; exact hr4
              · simp only [hlt4, ↓reduceIte]
                let rT : Fin (m - 4) := ⟨r.val, by omega⟩
                have hrT := h1 rT
                have hidx1 : csTop rT = ⟨n - m + r.val, by omega⟩ := Fin.ext (hcsTop_val rT)
                have hidx2 : m - 5 - rT.val = m - 1 - r.val - 4 := by dsimp [rT]; omega
                rw [hidx1] at hrT
                simpa [polTop, hidx2] using hrT
            · intro hall
              refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
              · have h1 := hall ⟨r.val, by omega⟩
                have hidx1 : csTop r = ⟨n - m + r.val, by omega⟩ := Fin.ext (hcsTop_val r)
                rw [hidx1, h1, hs_eq, testBit_sixteen_mul_add u (s.val - 16 * u) _ hv_lt]
                have hnot4 : ¬m - 1 - r.val < 4 := by omega
                have hsub : m - 1 - r.val - 4 = m - 5 - r.val := by omega
                simp [hnot4, polTop, hsub]
              · have h1 := hall ⟨m - 4 + r.val, by omega⟩
                have hidx1 : (⟨n - m + (m - 4 + r.val), by omega⟩ : Fin n) =
                    ⟨n - 4 + r.val, by omega⟩ :=
                  Fin.ext (show n - m + (m - 4 + r.val) = n - 4 + r.val by omega)
                rw [hidx1] at h1
                rw [h1, hs_eq, testBit_sixteen_mul_add u (s.val - 16 * u) _ hv_lt]
                have hsub : m - 1 - (m - 4 + r.val) = 3 - r.val := by omega
                have hlt3 : 3 - r.val < 4 := by omega
                simp [hsub, hlt3]
          rw [hdec1, hdec2, ← hAB]
          cases x s <;> cases x w <;> cases bA <;> cases bB <;> rfl
        · have hc' : ¬(16 * u ≤ s.val ∧ s.val < 16 * u + 16 ∧ 1 ≤ s.val) := by omega
          simp only [hc, ↓reduceIte]
          rw [hactH]; simp only [hc', ↓reduceIte]
          rw [hG_s, hactH]; simp only [hc', ↓reduceIte]
          rw [hG_s]
    refine ⟨bs1 ++ bs2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [blocksCircuit_append, List.length_append]
      have hlen2 : (blocksCircuit bs2).length ≤ 2 * (30 * m) + 2 * (16 * 150) := by
        simp only [bs2, blocksCircuit_append, blocksCircuit, List.length_append, List.length_nil,
          add_zero]
        omega
      omega
    · intro v hv hpos
      rw [blocksPerm_append]
      change blocksPerm bs2 (blocksPerm bs1 (stdBasisBitVec ⟨16 * u + v, by omega⟩)) =
        yVec n m (16 * u + v)
      ext s
      rw [hp2_act]
      by_cases hc : 16 * u ≤ s.val ∧ s.val < 16 * (u + 1) ∧ 1 ≤ s.val
      · simp only [hc, and_self, ↓reduceIte]
        have hbits : ∀ r : Fin m,
            blocksPerm bs1 (stdBasisBitVec ⟨16 * u + v, by omega⟩) ⟨n - m + r.val, by omega⟩ =
              Nat.testBit (16 * u + v) (m - 1 - r.val) := by
          intro r
          rw [hu_done v hv hpos]
          have h1 : n - m + r.val ≠ 16 * u + v := by omega
          have h2 : n - m + r.val ≠ 0 := by omega
          have h3 : ¬n - m + r.val < n - m := by omega
          have h4 : n - 1 - (n - m + r.val) = m - 1 - r.val := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte]
        by_cases hseq : s.val = 16 * u + v
        · rw [hu_done v hv hpos s]
          simp only [hseq, ↓reduceIte, hbits, Bool.true_xor]
          rw [yVec_apply]
          have hne0 : s.val ≠ 0 := by omega
          have hlt : s.val < n - m := by omega
          simp [hne0, hlt]
        · have hnot : ¬∀ r : Fin m,
              blocksPerm bs1 (stdBasisBitVec ⟨16 * u + v, by omega⟩) ⟨n - m + r.val, by omega⟩ =
                Nat.testBit s.val (m - 1 - r.val) := by
            intro hall
            apply hseq
            have hlast : ∀ r : Fin m,
                yVec n m (16 * u + v) ⟨n - m + r.val, by omega⟩ =
                  yVec n m s.val ⟨n - m + r.val, by omega⟩ := by
              intro r
              have hne0 : n - m + r.val ≠ 0 := by omega
              have hnotlt : ¬n - m + r.val < n - m := by omega
              have hidx : n - 1 - (n - m + r.val) = m - 1 - r.val := by omega
              simp only [yVec_apply, hne0, hnotlt, ↓reduceIte, hidx]
              rw [← hbits r, hall r]
            exact ((yVec_last_bits_eq_iff (by omega) (by omega) (by omega)).mp hlast).symm
          rw [decide_eq_false hnot, Bool.xor_false, hu_done v hv hpos s, yVec_apply]
          have hne0 : s.val ≠ 0 := by omega
          have hlt : s.val < n - m := by omega
          simp [hseq, hne0, hlt]
      · simp only [hc, ↓reduceIte]
        rw [hu_done v hv hpos s, yVec_apply]
        have hne : s.val ≠ 16 * u + v := by omega
        simp [hne]
    · intro i hi hi2m
      rw [blocksPerm_append]
      change blocksPerm bs2 (blocksPerm bs1 (stdBasisBitVec ⟨i, by omega⟩)) = _
      rw [he_todo i (by omega) hi2m]
      ext s; rw [hp2_act]
      by_cases hc : 16 * u ≤ s.val ∧ s.val < 16 * (u + 1) ∧ 1 ≤ s.val
      · simp only [hc, and_self, ↓reduceIte]
        have hnot : ¬∀ r : Fin m,
            stdBasisBitVec (⟨i, by omega⟩ : Fin n) ⟨n - m + r.val, by omega⟩ =
              Nat.testBit s.val (m - 1 - r.val) := by
          intro hall
          have hpos : 0 < s.val := by omega
          have hlt2m : s.val < 2 ^ m := by omega
          have hex : ∃ r : Fin m, Nat.testBit s.val (m - 1 - r.val) = true := by
            by_contra hno; push Not at hno
            have hs0 : s.val = 0 := by
              apply Nat.eq_of_testBit_eq; intro b
              by_cases hb : b < m
              · have h1 := hno ⟨m - 1 - b, by omega⟩
                have hidx : m - 1 - (m - 1 - b) = b := by omega
                rw [hidx] at h1; simpa using Bool.eq_false_iff.mpr h1
              · rw [Nat.testBit_eq_decide_div_mod_eq]
                have hpowb : 2 ^ m ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
                have hdiv : s.val / 2 ^ b = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt2m hpowb)
                simp [hdiv]
            omega
          rcases hex with ⟨r, hr⟩
          have h1 := hall r
          have hne : (⟨n - m + r.val, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [stdBasisBitVec_apply, decide_eq_false hne, hr] at h1
          exact Bool.noConfusion h1
        simp [hnot]
      · simp only [hc, ↓reduceIte]
    · intro i hi
      rw [blocksPerm_append]
      change blocksPerm bs2 (blocksPerm bs1 (yVec n m i)) = yVec n m i
      rw [hy_fix i (by omega)]
      ext s; rw [hp2_act]
      by_cases hc : 16 * u ≤ s.val ∧ s.val < 16 * (u + 1) ∧ 1 ≤ s.val
      · simp only [hc, and_self, ↓reduceIte]
        have hnot : ¬∀ r : Fin m,
            yVec n m i ⟨n - m + r.val, by omega⟩ = Nat.testBit s.val (m - 1 - r.val) := by
          intro hall
          have hlast : ∀ r : Fin m,
              yVec n m i ⟨n - m + r.val, by omega⟩ =
                yVec n m s.val ⟨n - m + r.val, by omega⟩ := by
            intro r
            have hne0 : n - m + r.val ≠ 0 := by omega
            have hnotlt : ¬n - m + r.val < n - m := by omega
            have hidx : n - 1 - (n - m + r.val) = m - 1 - r.val := by omega
            rw [hall r, yVec_apply]
            simp only [hne0, hnotlt, hidx, ↓reduceIte]
          have heq := (yVec_last_bits_eq_iff (by omega) (by omega) (by omega)).mp hlast
          omega
        simp [hnot]
      · simp only [hc, ↓reduceIte]
    · intro hu0
      rw [blocksPerm_append]
      change blocksPerm bs2 (blocksPerm bs1 (yVec n m 0)) = yVec n m 0
      rw [hy_fix 0 (by omega)]
      ext s; rw [hp2_act]
      by_cases hc : 16 * u ≤ s.val ∧ s.val < 16 * (u + 1) ∧ 1 ≤ s.val
      · simp only [hc, and_self, ↓reduceIte]
        have hnot : ¬∀ r : Fin m,
            yVec n m 0 ⟨n - m + r.val, by omega⟩ = Nat.testBit s.val (m - 1 - r.val) := by
          intro hall
          have hlast : ∀ r : Fin m,
              yVec n m 0 ⟨n - m + r.val, by omega⟩ =
                yVec n m s.val ⟨n - m + r.val, by omega⟩ := by
            intro r
            have hne0 : n - m + r.val ≠ 0 := by omega
            have hnotlt : ¬n - m + r.val < n - m := by omega
            have hidx : n - 1 - (n - m + r.val) = m - 1 - r.val := by omega
            rw [hall r, yVec_apply]
            simp only [hne0, hnotlt, hidx, ↓reduceIte]
          have heq := (yVec_last_bits_eq_iff (by omega) (by omega) (by omega)).mp hlast
          omega
        simp [hnot]
      · simp only [hc, ↓reduceIte]
  -- Assemble all 2^(m - 4) groups by induction
  have hall_groups : ∀ g : ℕ, (hg : g ≤ 2 ^ (m - 4)) →
      ∃ bs : List (InvBlock n B),
        (blocksCircuit bs).length ≤ g * (76 * m + 4816) ∧
        (∀ i : ℕ, (hi : i < 16 * g) →
          blocksPerm bs (stdBasisBitVec ⟨i, by omega⟩) = yVec n m i) ∧
        (∀ i : ℕ, 16 * g ≤ i → (hi : i < 2 ^ m) →
          blocksPerm bs (stdBasisBitVec ⟨i, by omega⟩) = stdBasisBitVec ⟨i, by omega⟩) := by
    intro g
    induction g with
    | zero =>
      intro _
      exact ⟨[], by simp [blocksCircuit], fun _ hi ↦ by omega, fun _ _ _ ↦ rfl⟩
    | succ g ih =>
      intro hg
      rcases ih (by omega) with ⟨bs, hlen, hdone, htodo⟩
      rcases hgroup g (by omega) with ⟨bsG, hlenG, hGcur, hGe, hGy, hGy0⟩
      refine ⟨bs ++ bsG, ?_, ?_, ?_⟩
      · rw [blocksCircuit_append, List.length_append]
        have hmul : (g + 1) * (76 * m + 4816) = g * (76 * m + 4816) + (76 * m + 4816) := by ring
        omega
      · intro i hi
        rw [blocksPerm_append]
        change blocksPerm bsG (blocksPerm bs (stdBasisBitVec ⟨i, by omega⟩)) = yVec n m i
        by_cases hlt : i < 16 * g
        · rw [hdone i hlt, hGy i hlt]
        · by_cases hi0 : i = 0
          · subst hi0
            have hg0 : g = 0 := by omega
            rw [htodo 0 (by omega) (by omega), ← yVec_zero (by omega), hGy0 hg0]
          · rw [htodo i (by omega) (by omega)]
            have hcur := hGcur (i - 16 * g) (by omega) (by omega)
            have hieq : 16 * g + (i - 16 * g) = i := by omega
            simpa [hieq] using hcur
      · intro i hi hi2m
        rw [blocksPerm_append]
        change blocksPerm bsG (blocksPerm bs (stdBasisBitVec ⟨i, by omega⟩)) = _
        rw [htodo i (by omega) hi2m, hGe i hi hi2m]
  rcases hall_groups (2 ^ (m - 4)) le_rfl with ⟨bs, hlen, hdone, _⟩
  exact ⟨bs, hlen, fun j ↦ hdone j.val (by omega)⟩

/-! ### Section 4 iteration step and Theorem 3 (`main.tex:669-721`) -/

/-- Single Section 4 iteration step (`n ≥ 64`, `m = Nat.log 2 n - 1`): whenever
`0 ∉ changedSet f` and `3 * 2^(m - 1) - 3 < (changedSet f).card`, constructs a circuit `Q` over
any library `B` containing `NOT`, `CNOT`, and a `≤ 7`-gate Toffoli gadget that preserves
`0 ∉ changedSet`, reduces `(changedSet f).card` by at least `2^(m - 1)`, and has length at most
`2^(m - 1) * (4 * n + 19 * m + 1699)`. -/
theorem sec4_step_blocks {n : ℕ} {B : Set (Σ a, Gate a)}
    (hNot : (⟨1, Gate.not⟩ : Σ a, Gate a) ∈ B)
    (hCnot : (⟨2, Gate.cnot⟩ : Σ a, Gate a) ∈ B)
    (hToff : ∀ c₁ c₂ w : Fin n, c₁ ≠ c₂ → ∀ (h₁ : c₁ ≠ w) (h₂ : c₂ ≠ w),
      ∃ C : Circuit n, C.IsOver B ∧ C.length ≤ 7 ∧ ComputesPerm C (toffoliPerm c₁ c₂ w h₁ h₂))
    (hn : 64 ≤ n) (f : Equiv.Perm (Fin n → Bool))
    (hfix0 : (fun _ ↦ false) ∉ changedSet f)
    (hcard : 3 * 2 ^ (Nat.log 2 n - 1 - 1) - 3 < (changedSet f).card) :
    let m := Nat.log 2 n - 1
    ∃ (Q : Circuit n) (q : Equiv.Perm (Fin n → Bool)),
      Q.IsOver B ∧
      ComputesPerm Q q ∧
      (fun _ ↦ false) ∉ changedSet (q * f) ∧
      (changedSet (q * f)).card + 2 ^ (m - 1) ≤ (changedSet f).card ∧
      Q.length ≤ 2 ^ (m - 1) * (4 * n + 19 * m + 1699) := by
  intro m
  have hlog6 : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hm5 : 5 ≤ m := by dsimp [m]; omega
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2m_half : 2 ^ m ≤ n / 2 := by
    have hsp : 2 ^ Nat.log 2 n = 2 * 2 ^ m := by
      have : Nat.log 2 n = m + 1 := by dsimp [m]; omega
      rw [this, pow_succ']
    omega
  have hm_lt_n : m < n := by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  have h2m_eq : 2 * 2 ^ (m - 1) = 2 ^ m := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  have h2m_split : 8 * 2 ^ (m - 4) = 2 ^ (m - 1) := by
    have : m - 1 = (m - 4) + 3 := by omega
    conv_rhs => rw [this, pow_add]
    ring
  have hn_lt_8 : n < 8 * 2 ^ (m - 1) := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hsp : 2 ^ (Nat.log 2 n + 1) = 8 * 2 ^ (m - 1) := by
      have : Nat.log 2 n + 1 = (m - 1) + 3 := by dsimp [m]; omega
      rw [this, pow_add]; ring
    omega
  change 3 * 2 ^ (m - 1) - 3 < (changedSet f).card at hcard
  rcases select_distinct_pairs (n := n) (m := m) f hcard with
    ⟨pairs, hmem, hinj, hdisj⟩
  let v : Fin (2 ^ m) → (Fin n → Bool) := fun j ↦
    if j.val % 2 = 0 then pairs ⟨j.val / 2, by omega⟩
    else f (pairs ⟨j.val / 2, by omega⟩)
  have hv_inj : Function.Injective v := by
    intro a b hab
    dsimp only [v] at hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · simp only [ha, hb, ↓reduceIte] at hab
      have h' := congrArg Fin.val (hinj hab); dsimp at h'; exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceIte] at hab
      exact False.elim (hdisj _ _ hab)
    · simp only [ha, hb, ↓reduceIte] at hab
      exact False.elim (hdisj _ _ hab.symm)
    · simp only [ha, hb, ↓reduceIte] at hab
      have h' := congrArg Fin.val (hinj (f.injective hab)); dsimp at h'; exact Fin.ext (by omega)
  have hv_nz : ∀ j : Fin (2 ^ m), v j ≠ fun _ ↦ false := by
    intro j h0
    dsimp only [v] at h0
    by_cases hj : j.val % 2 = 0
    · simp only [hj, ↓reduceIte] at h0
      exact hfix0 (h0 ▸ hmem _)
    · simp only [hj, ↓reduceIte] at h0
      exact hfix0 (h0 ▸ apply_mem_changedSet (hmem _))
  rcases construct_Pe_blocks hCnot hToff (by omega : 2 ^ m ≤ n) v hv_inj hv_nz with
    ⟨bsPe, hlenPe, _, hpe⟩
  rcases construct_Pmap_batched_blocks hNot hCnot hToff hn with ⟨bsPmap, hlenPmap, hpmap⟩
  change (blocksCircuit bsPmap).length ≤ 2 ^ (m - 4) * (76 * m + 4816) at hlenPmap
  change ∀ j : Fin (2 ^ m),
    blocksPerm bsPmap (stdBasisBitVec ⟨j.val, by omega⟩) = yVec n m j.val at hpmap
  let pe := blocksPerm bsPe
  let pmap := blocksPerm bsPmap
  let csPrefix : Fin (n - m) ↪ Fin n :=
    ⟨fun r ↦ ⟨r.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hcsPrefix_val : ∀ r : Fin (n - m), (csPrefix r).val = r.val := fun _ ↦ rfl
  let lastWire : Fin n := ⟨n - 1, by omega⟩
  have hlast_not : lastWire ∉ Set.range csPrefix := by
    rintro ⟨r, hr⟩
    have hval := congrArg Fin.val hr
    rw [hcsPrefix_val] at hval; dsimp [lastWire] at hval; omega
  let polPrefix : Fin (n - m) → Bool := fun r ↦ decide (r.val = 0)
  rcases mcnot_cost_linear (K := 7) (by omega) hNot hCnot hToff csPrefix lastWire hlast_not
      (by omega) with ⟨Tms0, hLTms0, hlenTms0, hcompTms0⟩
  rcases generalMcnot_of_mcnot hNot csPrefix polPrefix lastWire hlast_not hLTms0 hcompTms0 with
    ⟨Tms, hLTms, hlenTms, hcompTms⟩
  let tms := generalMcnotPerm csPrefix polPrefix lastWire hlast_not
  let Q : Circuit n :=
    blocksCircuit bsPe ++ blocksCircuit bsPmap ++ Tms ++
    blocksRevCircuit bsPmap ++ blocksRevCircuit bsPe
  let q : Equiv.Perm (Fin n → Bool) := pe⁻¹ * pmap⁻¹ * tms * pmap * pe
  have hLQ : Q.IsOver B :=
    isOver_append
      (isOver_append
        (isOver_append (isOver_append (blocksCircuit_isOver bsPe) (blocksCircuit_isOver bsPmap))
          hLTms)
        (blocksRevCircuit_isOver bsPmap))
      (blocksRevCircuit_isOver bsPe)
  have hcompQ : ComputesPerm Q q := by
    have h1 :=
      ((((blocksCircuit_computes bsPe).append (blocksCircuit_computes bsPmap)).append
        hcompTms).append (blocksRevCircuit_computes bsPmap)).append (blocksRevCircuit_computes bsPe)
    simpa only [q, pe, pmap, mul_assoc] using h1
  have hpe_even : ∀ t : Fin (2 ^ (m - 1)), pe (pairs t) = stdBasisBitVec ⟨2 * t.val, by omega⟩ := by
    intro t
    have h1 := hpe ⟨2 * t.val, by omega⟩
    have hev : (2 * t.val) % 2 = 0 := by omega
    have hdiv : (⟨(2 * t.val) / 2, by omega⟩ : Fin (2 ^ (m - 1))) = t :=
      Fin.ext (show (2 * t.val) / 2 = t.val by omega)
    simpa [pe, v, hev, hdiv] using h1
  have hpe_odd : ∀ t : Fin (2 ^ (m - 1)),
      pe (f (pairs t)) = stdBasisBitVec ⟨2 * t.val + 1, by omega⟩ := by
    intro t
    have h1 := hpe ⟨2 * t.val + 1, by omega⟩
    have hodd : ¬(2 * t.val + 1) % 2 = 0 := by omega
    have hdiv : (⟨(2 * t.val + 1) / 2, by omega⟩ : Fin (2 ^ (m - 1))) = t :=
      Fin.ext (show (2 * t.val + 1) / 2 = t.val by omega)
    simpa [pe, v, hodd, hdiv] using h1
  have htms_odd : ∀ t : Fin (2 ^ (m - 1)),
      tms (yVec n m (2 * t.val + 1)) = yVec n m (2 * t.val) := by
    intro t
    have hpref : ∀ r : Fin (n - m), yVec n m (2 * t.val + 1) (csPrefix r) = polPrefix r := by
      intro r
      rw [yVec_apply, hcsPrefix_val]
      dsimp only [polPrefix]
      by_cases hr0 : r.val = 0
      · simp [hr0]
      · simp [hr0, r.isLt]
    ext s
    rw [generalMcnotPerm_apply]
    have hflip :=
      congrFun (yVec_flip_last_odd (n := n) (m := m) (t := t.val) (by omega) (by omega)) s
    by_cases hsl : s = lastWire
    · subst hsl; simpa [lastWire, hpref] using hflip
    · simpa [lastWire, hsl] using hflip
  have htms_other : ∀ z : Fin n → Bool, (∀ j < 2 ^ m, z ≠ yVec n m j) → tms z = z := by
    intro z hnoty
    have hnotpref : ¬∀ r : Fin (n - m), z (csPrefix r) = polPrefix r := by
      intro hall
      have h0 : z ⟨0, by omega⟩ = true := by
        have hr := hall ⟨0, by omega⟩
        have hcs0 : csPrefix ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (hcsPrefix_val _)
        rw [hcs0] at hr; simpa [polPrefix] using hr
      have hmid : ∀ s : Fin n, 0 < s.val → s.val < n - m → z s = false := by
        intro s hs0 hslt
        have hs := hall ⟨s.val, hslt⟩
        have hcss : csPrefix ⟨s.val, hslt⟩ = s := Fin.ext (hcsPrefix_val _)
        rw [hcss] at hs
        have hne0 : s.val ≠ 0 := by omega
        simpa [polPrefix, hne0] using hs
      rcases eq_yVec_of_prefix (by omega) z h0 hmid with ⟨j, hjm, hzj⟩
      exact hnoty j hjm hzj
    ext s; rw [generalMcnotPerm_apply]
    by_cases hsl : s = lastWire
    · subst hsl; simp [hnotpref]
    · simp [hsl]
  have hqf_fix_pair : ∀ t : Fin (2 ^ (m - 1)), (q * f) (pairs t) = pairs t := by
    intro t
    change pe⁻¹ (pmap⁻¹ (tms (pmap (pe (f (pairs t)))))) = pairs t
    rw [hpe_odd t]
    have h1 : pmap (stdBasisBitVec ⟨2 * t.val + 1, by omega⟩) = yVec n m (2 * t.val + 1) :=
      hpmap ⟨2 * t.val + 1, by omega⟩
    have h2 : pmap (stdBasisBitVec ⟨2 * t.val, by omega⟩) = yVec n m (2 * t.val) :=
      hpmap ⟨2 * t.val, by omega⟩
    rw [h1, htms_odd t, ← h2]
    change pe.symm (pmap.symm (pmap (stdBasisBitVec ⟨2 * t.val, by omega⟩))) = pairs t
    rw [Equiv.symm_apply_apply, ← hpe_even t, Equiv.symm_apply_apply]
  have hq_fix_unchanged : ∀ x : Fin n → Bool, x ∉ changedSet f → (q * f) x = x := by
    intro x hx
    have hfx : f x = x := by
      by_contra hne; exact hx ((mem_changedSet_iff f x).mpr hne)
    change pe⁻¹ (pmap⁻¹ (tms (pmap (pe (f x))))) = x
    rw [hfx]
    have hnoty : ∀ j < 2 ^ m, pmap (pe x) ≠ yVec n m j := by
      intro j hjm heq
      have hje : pmap (pe x) = pmap (stdBasisBitVec ⟨j, by omega⟩) := by
        rw [heq, ← hpmap ⟨j, hjm⟩]
      have hpe_x : pe x = stdBasisBitVec ⟨j, by omega⟩ := pmap.injective hje
      by_cases heven : j % 2 = 0
      · let t : Fin (2 ^ (m - 1)) := ⟨j / 2, by omega⟩
        have hidx : (⟨2 * t.val, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
          Fin.ext (show 2 * (j / 2) = j by omega)
        have hx_eq : x = pairs t := pe.injective (by rw [hpe_x, ← hidx, ← hpe_even t])
        rw [hx_eq] at hx; exact hx (hmem t)
      · let t : Fin (2 ^ (m - 1)) := ⟨j / 2, by omega⟩
        have hidx : (⟨2 * t.val + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
          Fin.ext (show 2 * (j / 2) + 1 = j by omega)
        have hx_eq : x = f (pairs t) := pe.injective (by rw [hpe_x, ← hidx, ← hpe_odd t])
        rw [hx_eq] at hx; exact hx (apply_mem_changedSet (hmem t))
    rw [htms_other _ hnoty]
    change pe.symm (pmap.symm (pmap (pe x))) = x
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let img : Finset (Fin n → Bool) := Finset.univ.image pairs
  have himg_sub : img ⊆ changedSet f := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact hmem t
  have himg_card : img.card = 2 ^ (m - 1) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsub : changedSet (q * f) ⊆ changedSet f \ img := by
    intro x hx
    rw [Finset.mem_sdiff]
    constructor
    · by_contra hnot
      exact (mem_changedSet_iff (q * f) x).mp hx (hq_fix_unchanged x hnot)
    · intro hxin
      rcases Finset.mem_image.mp hxin with ⟨t, _, rfl⟩
      exact (mem_changedSet_iff (q * f) (pairs t)).mp hx (hqf_fix_pair t)
  have hcard_red : (changedSet (q * f)).card + 2 ^ (m - 1) ≤ (changedSet f).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, himg_card] at h1
    have hle := Finset.card_le_card himg_sub
    rw [himg_card] at hle
    omega
  have hfix0' : (fun _ ↦ false) ∉ changedSet (q * f) := fun h ↦
    (mem_changedSet_iff (q * f) _).mp h (hq_fix_unchanged _ hfix0)
  refine ⟨Q, q, hLQ, hcompQ, hfix0', hcard_red, ?_⟩
  have hlenQ : Q.length = 2 * (blocksCircuit bsPe).length + 2 * (blocksCircuit bsPmap).length +
      Tms.length := by
    simp only [Q, List.length_append, blocksRevCircuit_length]; omega
  have hPe2 : 2 * (blocksCircuit bsPe).length ≤ 2 ^ (m - 1) * (4 * n + 24) := by
    calc 2 * (blocksCircuit bsPe).length
        ≤ 2 * (2 ^ m * (n + 6)) := by omega
      _ = 2 * ((2 * 2 ^ (m - 1)) * (n + 6)) := by rw [← h2m_eq]
      _ = 2 ^ (m - 1) * (4 * n + 24) := by ring
  have hPmap2 : 2 * (blocksCircuit bsPmap).length ≤ 2 ^ (m - 1) * (19 * m + 1204) := by
    calc 2 * (blocksCircuit bsPmap).length
        ≤ 2 * (2 ^ (m - 4) * (76 * m + 4816)) := by omega
      _ = (8 * 2 ^ (m - 4)) * (19 * m + 1204) := by ring
      _ = 2 ^ (m - 1) * (19 * m + 1204) := by rw [h2m_split]
  have hTms_bound : Tms.length ≤ 2 ^ (m - 1) * 471 := by
    have h1 : Tms.length ≤ 58 * n + 7 := by omega
    have h2 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  rw [hlenQ]
  calc 2 * (blocksCircuit bsPe).length + 2 * (blocksCircuit bsPmap).length + Tms.length
      ≤ 2 ^ (m - 1) * (4 * n + 24) + 2 ^ (m - 1) * (19 * m + 1204) + 2 ^ (m - 1) * 471 := by omega
    _ = 2 ^ (m - 1) * (4 * n + 19 * m + 1699) := by ring


end

end Papers.arxiv_2302_06074
