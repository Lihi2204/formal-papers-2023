module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.Complexity

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Fixed-Depth Trie Deduplicator on `URAM`

Given `m` input `d`-tuples (`d ≥ 1`) of positive integers in `inBank`, `dedupTuplesProg`
deduplicates them in worst-case `O(d · m)` `URAM` steps with zero hashing:
1. Pass 1 computes `S = 1 + max(1, max entry)` in `O(d · m)` steps.
2. Pass 2 inserts each tuple into a fixed-depth trie across `d` zero-initialized scratch banks
   `baseB, ..., baseB + d - 1`, indexing level `j` at `node * S + val` (collision-free since
   `0 < val < S`), and copies each unseen tuple into `outBank`.
-/

namespace Papers.arxiv_2310_04118

public section

section TrieDedup

/-- One internal trie descent step at level `j` (`0 ≤ j < d - 1`):
reads `v = nMem inBank (nReg 6 + j)`, computes `addr = nReg 5 * nReg 2 + v`, and either follows
the existing child pointer or allocates `nReg 4` and increments `nReg 4`. -/
@[expose] public def trieStepStmt (inBank baseB j : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst 8 j),
    .instr (.nBin .add 8 6 8),
    .instr (.nLoad 9 inBank 8),
    .instr (.nBin .mul 8 5 2),
    .instr (.nBin .add 8 8 9),
    .instr (.nLoad 10 (baseB + j) 8),
    .ifnz 10
      (.instr (.nCopy 5 10))
      (URAMStmt.seqList [
        .instr (.nStore (baseB + j) 8 4),
        .instr (.nCopy 5 4),
        .instr (.nConst 10 1),
        .instr (.nBin .add 4 4 10)
      ])
  ]

/-- Copy `d` tuple entries from `inBank[nReg 6 + j]` to `outBank[nReg 7 + j]`. -/
@[expose] public def copyTupleStmt (inBank outBank d : ℕ) : URAMStmt :=
  URAMStmt.seqList ((List.range d).map fun j =>
    URAMStmt.seqList [
      .instr (.nConst 8 j),
      .instr (.nBin .add 8 6 8),
      .instr (.nLoad 9 inBank 8),
      .instr (.nConst 8 j),
      .instr (.nBin .add 8 7 8),
      .instr (.nStore outBank 8 9)
    ])

/-- Fixed-depth trie deduplicator for `d`-tuples (`d ≥ 1`). -/
@[expose] public def dedupTuplesProg (d cntBank cntAddr inBank outCntBank outCntAddr outBank
    baseB : ℕ) : URAMStmt :=
  let pass1Body := URAMStmt.seqList [
    .instr (.nLoad 9 inBank 1),
    .instr (.nBin .lt 10 2 9),
    .ifnz 10 (.instr (.nCopy 2 9)) .skip,
    .instr (.nConst 10 1),
    .instr (.nBin .add 1 1 10),
    .instr (.nBin .lt 11 1 8)
  ]
  let leafStmt := URAMStmt.seqList [
    .instr (.nConst 8 (d - 1)),
    .instr (.nBin .add 8 6 8),
    .instr (.nLoad 9 inBank 8),
    .instr (.nBin .mul 8 5 2),
    .instr (.nBin .add 8 8 9),
    .instr (.nLoad 10 (baseB + (d - 1)) 8),
    .ifnz 10 .skip (URAMStmt.seqList [
      .instr (.nConst 10 1),
      .instr (.nStore (baseB + (d - 1)) 8 10),
      .instr (.nConst 7 d),
      .instr (.nBin .mul 7 3 7),
      copyTupleStmt inBank outBank d,
      .instr (.nConst 10 1),
      .instr (.nBin .add 3 3 10)
    ])
  ]
  let pass2Body := URAMStmt.seqList (
    [.instr (.nConst 6 d),
     .instr (.nBin .mul 6 1 6),
     .instr (.nConst 5 0)] ++
    ((List.range (d - 1)).map fun j => trieStepStmt inBank baseB j) ++
    [leafStmt,
     .instr (.nConst 10 1),
     .instr (.nBin .add 1 1 10),
     .instr (.nBin .lt 11 1 0)]
  )
  URAMStmt.seqList [
    .instr (.nConst 8 cntAddr),
    .instr (.nLoad 0 cntBank 8),
    .instr (.nConst 2 1),
    .instr (.nConst 8 d),
    .instr (.nBin .mul 8 0 8),
    .instr (.nConst 1 0),
    .instr (.nBin .lt 11 1 8),
    .whileNz 11 pass1Body,
    .instr (.nConst 10 1),
    .instr (.nBin .add 2 2 10),
    .instr (.nConst 3 0),
    .instr (.nConst 4 1),
    .instr (.nConst 1 0),
    .instr (.nBin .lt 11 1 0),
    .whileNz 11 pass2Body,
    .instr (.nConst 8 outCntAddr),
    .instr (.nStore outCntBank 8 3)
  ]

public theorem dedupTuplesProg_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (d cntBank cntAddr inBank outCntBank outCntAddr outBank baseB : ℕ) :
    (dedupTuplesProg d cntBank cntAddr inBank outCntBank outCntAddr outBank baseB).Valid ops := by
  have hcopy : (copyTupleStmt inBank outBank d).Valid ops :=
    URAMStmt.seqList_valid ops fun s hs => by
      rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; repeat constructor
  have hstep : ∀ j, (trieStepStmt inBank baseB j).Valid ops := fun _ => by repeat constructor
  apply URAMStmt.seqList_valid
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · repeat constructor
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · apply URAMStmt.seqList_valid
    intro s' hs'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hs'
    rcases hs' with ((rfl | rfl | rfl) | ⟨j, _, rfl⟩) | (rfl | rfl | rfl | rfl)
    · trivial
    · trivial
    · trivial
    · exact hstep j
    · refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      exact ⟨trivial, trivial, trivial, trivial, hcopy, trivial, trivial⟩
    · trivial
    · trivial
    · trivial
  · trivial
  · trivial

/-- Helper: execute `URAMStmt.seqList (s₁ ++ s₂)`. -/
private theorem exec_seqList_append {K : Type*} [CommSemiring K] {ops : URAMOps K}
    {s₁ s₂ : List URAMStmt} {a b c : URAMState K} {t₁ t₂ : ℕ}
    (h1 : URAMExec ops (URAMStmt.seqList s₁) a b t₁)
    (h2 : URAMExec ops (URAMStmt.seqList s₂) b c t₂) :
    URAMExec ops (URAMStmt.seqList (s₁ ++ s₂)) a c (t₁ + t₂) := by
  induction s₁ generalizing a t₁ with
  | nil => cases h1; simpa using h2
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases s₂ with
      | nil => cases h2; simpa using h1
      | cons y ys => exact .seq h1 h2
    | cons y ys =>
      cases h1 with
      | seq ha hb =>
        have hcomb := ih hb
        simpa [Nat.add_assoc] using URAMExec.seq ha hcomb

/-- Recursive trie node reached by the `k`-prefix of `x : Fin d → ℕ+` in state `σ`. -/
private def trieNode {K : Type*} (σ : URAMState K) (baseB S d : ℕ) (x : Fin d → ℕ+) :
    ∀ k ≤ d, ℕ
  | 0, _ => 0
  | k + 1, hk =>
    let parent := trieNode σ baseB S d x k (by omega)
    if k = 0 ∨ parent ≠ 0 then
      σ.nMem (baseB + k) (parent * S + (x ⟨k, hk⟩).val)
    else 0

/-- Trie invariant for `d`-tuples (`d ≥ 1`) with stride `S ≥ 2` and next-node counter `≥ 1`. -/
private def TrieInv {K : Type*} (baseB S d : ℕ) (seen : List (Fin d → ℕ+))
    (σ : URAMState K) : Prop :=
  1 ≤ σ.nReg 4 ∧
  -- 1. Freshness: all slots under node ids `≥ σ.nReg 4` are `0` at every level `j < d`
  (∀ j < d, ∀ node ≥ σ.nReg 4, ∀ v < S, σ.nMem (baseB + j) (node * S + v) = 0) ∧
  -- 2. Range: every stored internal child pointer at level `j < d - 1` is `< σ.nReg 4`
  (∀ j, j + 1 < d → ∀ a, σ.nMem (baseB + j) a < σ.nReg 4) ∧
  -- 3. Prefix injectivity: distinct `k`-prefixes (`1 ≤ k < d`) cannot collide on nonzero nodes
  (∀ k (hk : k < d), 1 ≤ k →
    ∀ x y : Fin d → ℕ+, (∀ r, (x r).val < S) → (∀ r, (y r).val < S) →
      trieNode σ baseB S d x k (by omega) ≠ 0 →
      trieNode σ baseB S d x k (by omega) = trieNode σ baseB S d y k (by omega) →
      ∀ r : Fin k, x ⟨r.val, by omega⟩ = y ⟨r.val, by omega⟩) ∧
  -- 4. Leaf membership: `trieNode σ x d ≠ 0 ↔ x ∈ seen`
  (∀ x : Fin d → ℕ+, (∀ r, (x r).val < S) →
    (trieNode σ baseB S d x d le_rfl ≠ 0 ↔ x ∈ seen))

/-- Collision-free address decoding `node * S + v` when `v < S`. -/
private theorem addr_inj {S n₁ n₂ v₁ v₂ : ℕ} (hv₁ : v₁ < S) (hv₂ : v₂ < S)
    (heq : n₁ * S + v₁ = n₂ * S + v₂) : n₁ = n₂ ∧ v₁ = v₂ := by
  have hS : 0 < S := by omega
  have hd : (n₁ * S + v₁) / S = (n₂ * S + v₂) / S := congrArg (· / S) heq
  have hm : (n₁ * S + v₁) % S = (n₂ * S + v₂) % S := congrArg (· % S) heq
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hv₁, Nat.zero_add,
      Nat.add_comm (n₂ * S), Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hv₂, Nat.zero_add] at hd
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv₁,
      Nat.add_comm (n₂ * S), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv₂] at hm
  exact ⟨hd, hm⟩

/-- Helper: `trieNode` depends only on banks `baseB .. baseB + k - 1`. -/
private theorem trieNode_congr {K : Type*} {σ₁ σ₂ : URAMState K} {baseB S d : ℕ}
    {x : Fin d → ℕ+} :
    ∀ k (hk : k ≤ d),
      (∀ j < k, σ₁.nMem (baseB + j) = σ₂.nMem (baseB + j)) →
      trieNode σ₁ baseB S d x k hk = trieNode σ₂ baseB S d x k hk
  | 0, _, _ => rfl
  | k + 1, hk, hmem => by
    simp only [trieNode]
    rw [trieNode_congr k (by omega) (fun j hj => hmem j (by omega)), hmem k (by omega)]

/-- Helper: `copyTupleStmt` copies `d` cells from `inBank[baseIn + j]` to `outBank[baseOut + j]`. -/
private theorem copyTupleStmt_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (inBank outBank d : ℕ) (hio : outBank ≠ inBank) (σ : URAMState K) :
    ∃ σ' t, URAMExec ops (copyTupleStmt inBank outBank d) σ σ' t ∧
      t ≤ 6 * d + 1 ∧
      σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ r, r ≠ 8 → r ≠ 9 → σ'.nReg r = σ.nReg r) ∧
      (∀ b, b ≠ outBank → σ'.nMem b = σ.nMem b) ∧
      (∀ j < d, σ'.nMem outBank (σ.nReg 7 + j) = σ.nMem inBank (σ.nReg 6 + j)) ∧
      (∀ a, (∀ j < d, a ≠ σ.nReg 7 + j) → σ'.nMem outBank a = σ.nMem outBank a) := by
  have haux : ∀ (k : ℕ) (s : URAMState K),
      ∃ s' t, URAMExec ops (URAMStmt.seqList ((List.range k).map fun j =>
        URAMStmt.seqList [.instr (.nConst 8 j), .instr (.nBin .add 8 6 8),
          .instr (.nLoad 9 inBank 8), .instr (.nConst 8 j),
          .instr (.nBin .add 8 7 8), .instr (.nStore outBank 8 9)])) s s' t ∧
        t ≤ 6 * k + 1 ∧ s'.kMem = s.kMem ∧ s'.kReg = s.kReg ∧
        (∀ r, r ≠ 8 → r ≠ 9 → s'.nReg r = s.nReg r) ∧
        (∀ b, b ≠ outBank → s'.nMem b = s.nMem b) ∧
        (∀ j < k, s'.nMem outBank (s.nReg 7 + j) = s.nMem inBank (s.nReg 6 + j)) ∧
        (∀ a, (∀ j < k, a ≠ s.nReg 7 + j) → s'.nMem outBank a = s.nMem outBank a) := by
    intro k
    induction k with
    | zero =>
      intro s
      exact ⟨s, 0, .skip _, by omega, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
        fun _ h => by omega, fun _ _ => rfl⟩
    | succ k ih =>
      intro s
      rcases ih s with ⟨s1, t1, hex1, ht1, hkm1, hkr1, hrg1, hnb1, hcp1, hoth1⟩
      let sa := (URAMInstr.nConst 8 k).step ops s1
      let sb := (URAMInstr.nBin .add 8 6 8).step ops sa
      let sc := (URAMInstr.nLoad 9 inBank 8).step ops sb
      let sd := (URAMInstr.nConst 8 k).step ops sc
      let se := (URAMInstr.nBin .add 8 7 8).step ops sd
      let sf := (URAMInstr.nStore outBank 8 9).step ops se
      have hstep : URAMExec ops (URAMStmt.seqList [URAMStmt.seqList [
          .instr (.nConst 8 k), .instr (.nBin .add 8 6 8), .instr (.nLoad 9 inBank 8),
          .instr (.nConst 8 k), .instr (.nBin .add 8 7 8), .instr (.nStore outBank 8 9)]])
          s1 sf 6 :=
        .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))
      have hcomb : URAMExec ops (URAMStmt.seqList ((List.range (k + 1)).map fun j =>
          URAMStmt.seqList [.instr (.nConst 8 j), .instr (.nBin .add 8 6 8),
            .instr (.nLoad 9 inBank 8), .instr (.nConst 8 j),
            .instr (.nBin .add 8 7 8), .instr (.nStore outBank 8 9)])) s sf (t1 + 6) := by
        rw [List.range_succ, List.map_append, List.map_singleton]
        exact exec_seqList_append hex1 hstep
      have h6_s1 : s1.nReg 6 = s.nReg 6 := hrg1 6 (by omega) (by omega)
      have h7_s1 : s1.nReg 7 = s.nReg 7 := hrg1 7 (by omega) (by omega)
      have hval9 : se.nReg 9 = s.nMem inBank (s.nReg 6 + k) := by
        simp [se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
          h6_s1, hnb1 inBank hio.symm]
      have had8 : se.nReg 8 = s.nReg 7 + k := by
        simp [se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h7_s1]
      refine ⟨sf, t1 + 6, hcomb, by omega, hkm1, hkr1, fun r hr8 hr9 => ?_, fun b hb => ?_,
        fun j hj => ?_, fun a ha => ?_⟩
      · simp [sf, se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
          hr8, hr9, hrg1 r hr8 hr9]
      · simp [sf, se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
          hb, hnb1 b hb]
      · by_cases hjk : j = k
        · subst hjk
          simp [sf, URAMInstr.step_eq, URAMState.setNMem_eq, had8, hval9]
        · have hjlt : j < k := by omega
          have hne : s.nReg 7 + j ≠ s.nReg 7 + k := by omega
          simp only [sf, URAMInstr.step_eq, URAMState.setNMem_eq, had8, Function.update_self,
            Function.update_of_ne hne]
          exact hcp1 j hjlt
      · have hne : a ≠ s.nReg 7 + k := ha k (by omega)
        simp only [sf, URAMInstr.step_eq, URAMState.setNMem_eq, had8, Function.update_self,
          Function.update_of_ne hne]
        exact hoth1 a (fun j hj => ha j (by omega))
  exact haux d σ

private theorem trieStepStmt_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {d : ℕ} (inBank baseB S j : ℕ) (hj : j + 1 < d)
    (xt : Fin d → ℕ+) (hxt_lt_S : ∀ r, (xt r).val < S)
    (seen : List (Fin d → ℕ+)) (s : URAMState K)
    (hxt_in : s.nMem inBank (s.nReg 6 + j) = (xt ⟨j, by omega⟩).val)
    (h2 : s.nReg 2 = S)
    (h50 : j = 0 → s.nReg 5 = 0)
    (h5p : 0 < j → s.nReg 5 = trieNode s baseB S d xt j (by omega) ∧ s.nReg 5 ≠ 0)
    (hinv : TrieInv baseB S d seen s) :
    ∃ s' t_s, URAMExec ops (trieStepStmt inBank baseB j) s s' t_s ∧ t_s ≤ 12 ∧
      s'.kMem = s.kMem ∧ s'.kReg = s.kReg ∧
      (∀ b, b ≠ baseB + j → s'.nMem b = s.nMem b) ∧
      (∀ r, r ≠ 4 → r ≠ 5 → r ≠ 8 → r ≠ 9 → r ≠ 10 → s'.nReg r = s.nReg r) ∧
      s'.nReg 5 = trieNode s' baseB S d xt (j + 1) (by omega) ∧ s'.nReg 5 ≠ 0 ∧
      TrieInv baseB S d seen s' := by
  rcases hinv with ⟨h4pos, hfresh, hrange, hinj, hleaf⟩
  have hpar_eq : s.nReg 5 = trieNode s baseB S d xt j (by omega) := by
    cases j with
    | zero => exact h50 rfl
    | succ j' => exact (h5p (Nat.succ_pos _)).1
  have hpar_cond : j = 0 ∨ trieNode s baseB S d xt j (by omega) ≠ 0 := by
    cases j with
    | zero => exact Or.inl rfl
    | succ j' => exact Or.inr (by rw [← hpar_eq]; exact (h5p (Nat.succ_pos _)).2)
  let sa := (URAMInstr.nConst 8 j).step ops s
  let sb := (URAMInstr.nBin .add 8 6 8).step ops sa
  let sc := (URAMInstr.nLoad 9 inBank 8).step ops sb
  let sd := (URAMInstr.nBin .mul 8 5 2).step ops sc
  let se := (URAMInstr.nBin .add 8 8 9).step ops sd
  let sf := (URAMInstr.nLoad 10 (baseB + j) 8).step ops se
  have hval9 : sf.nReg 9 = (xt ⟨j, by omega⟩).val := by
    simp [sf, se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hxt_in]
  have had8 : sf.nReg 8 = s.nReg 5 * S + (xt ⟨j, by omega⟩).val := by
    simp [sf, se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h2,
      hxt_in]
  have hch10 : sf.nReg 10 = s.nMem (baseB + j) (s.nReg 5 * S + (xt ⟨j, by omega⟩).val) := by
    simp [sf, se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h2,
      hxt_in]
  by_cases hch : sf.nReg 10 = 0
  · let s1 := (URAMInstr.nStore (baseB + j) 8 4).step ops sf
    let s2 := (URAMInstr.nCopy 5 4).step ops s1
    let s3 := (URAMInstr.nConst 10 1).step ops s2
    let s4 := (URAMInstr.nBin .add 4 4 10).step ops s3
    have hfull : URAMExec ops (trieStepStmt inBank baseB j) s s4 11 := by
      have hbr : URAMExec ops (.ifnz 10 (.instr (.nCopy 5 10)) (URAMStmt.seqList [
          .instr (.nStore (baseB + j) 8 4), .instr (.nCopy 5 4),
          .instr (.nConst 10 1), .instr (.nBin .add 4 4 10)])) sf s4 5 :=
        .ifnz_false hch (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))
      have hstep1 := URAMExec.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
        (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) hbr)))))
      simpa [trieStepStmt, Nat.add_assoc] using hstep1
    have hs4_4 : s4.nReg 4 = s.nReg 4 + 1 := by
      simp [s4, s3, s2, s1, sf, se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setNMem_eq, NBinOp.eval_eq]
    have hs4_5 : s4.nReg 5 = s.nReg 4 := by
      simp [s4, s3, s2, s1, sf, se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq,
        URAMState.setNMem_eq]
    have hs4_nb : ∀ b, b ≠ baseB + j → s4.nMem b = s.nMem b := fun b hb => by
      simp [s4, s3, s2, s1, sf, se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNMem_eq,
        URAMState.setNReg_eq, hb]
    have hs4_bj : ∀ a, s4.nMem (baseB + j) a =
        if a = s.nReg 5 * S + (xt ⟨j, by omega⟩).val then s.nReg 4
        else s.nMem (baseB + j) a := fun a => by
      have hsf4 : sf.nReg 4 = s.nReg 4 := by
        simp [sf, se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq]
      have hsf_mem : sf.nMem = s.nMem := rfl
      have hstep_m : s4.nMem (baseB + j) a =
          Function.update (s.nMem (baseB + j)) (s.nReg 5 * S + (xt ⟨j, by omega⟩).val)
            (s.nReg 4) a := by
        simp only [s4, s3, s2, s1, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
          Function.update_self, had8, hsf4, hsf_mem]
      rw [hstep_m]
      by_cases ha : a = s.nReg 5 * S + (xt ⟨j, by omega⟩).val
      · rw [ha, Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne ha, ite_eq_right ha]
    have htn_succ : ∀ (st : URAMState K) (x : Fin d → ℕ+) (k : ℕ) (hk : k + 1 ≤ d),
        trieNode st baseB S d x (k + 1) hk =
          if k = 0 ∨ trieNode st baseB S d x k (by omega) ≠ 0 then
            st.nMem (baseB + k) (trieNode st baseB S d x k (by omega) * S + (x ⟨k, hk⟩).val)
          else 0 := fun _ _ _ _ => rfl
    have htn_le : ∀ (x : Fin d → ℕ+) (k : ℕ) (hk : k ≤ j),
        trieNode s4 baseB S d x k (by omega) = trieNode s baseB S d x k (by omega) :=
      fun x k hk => trieNode_congr k (by omega) fun r hr => hs4_nb (baseB + r) (by omega)
    have htn_j1 : ∀ (x : Fin d → ℕ+), (∀ r, (x r).val < S) →
        trieNode s4 baseB S d x (j + 1) (by omega) =
          if (∀ r : Fin (j + 1), x ⟨r.val, by omega⟩ = xt ⟨r.val, by omega⟩) then s.nReg 4
          else trieNode s baseB S d x (j + 1) (by omega) := by
      intro x hxS
      rw [htn_succ s4 x j (by omega), htn_le x j le_rfl]
      by_cases hagree : ∀ r : Fin (j + 1), x ⟨r.val, by omega⟩ = xt ⟨r.val, by omega⟩
      · have hpar_x : trieNode s baseB S d x j (by omega) =
            trieNode s baseB S d xt j (by omega) := by
          have haux : ∀ k (hk : k ≤ j),
              trieNode s baseB S d x k (by omega) = trieNode s baseB S d xt k (by omega) := by
            intro k hk; induction k with
            | zero => rfl
            | succ k ih =>
              rw [htn_succ, htn_succ, ih (by omega), hagree ⟨k, by omega⟩]
          exact haux j le_rfl
        have hxj : x ⟨j, by omega⟩ = xt ⟨j, by omega⟩ := hagree ⟨j, by omega⟩
        rw [hpar_x, hxj, ite_eq_left hpar_cond, hs4_bj, ← hpar_eq, ite_eq_left rfl,
          ite_eq_left hagree]
      · rw [ite_eq_right hagree, htn_succ s x j (by omega)]
        split_ifs with hc
        · rw [hs4_bj]
          have hne : trieNode s baseB S d x j (by omega) * S + (x ⟨j, by omega⟩).val ≠
              s.nReg 5 * S + (xt ⟨j, by omega⟩).val := by
            intro heq
            rcases addr_inj (hxS ⟨j, by omega⟩) (hxt_lt_S ⟨j, by omega⟩) heq with ⟨hp, hv⟩
            apply hagree; intro ⟨r, hr⟩
            by_cases hrj : r = j
            · subst hrj; exact PNat.eq hv
            · cases j with
              | zero => omega
              | succ j' =>
                have hp' : trieNode s baseB S d xt (j' + 1) (by omega) =
                    trieNode s baseB S d x (j' + 1) (by omega) := by
                  rw [← hpar_eq, hp]
                exact (hinj (j' + 1) (by omega) (by omega) xt x hxt_lt_S hxS
                  (hpar_eq ▸ (h5p (Nat.succ_pos _)).2) hp' ⟨r, by omega⟩).symm
          rw [ite_eq_right hne]
        · rfl
    have htn_gt : ∀ (x : Fin d → ℕ+), (∀ r, (x r).val < S) → ∀ k (hk : k ≤ d), j + 1 < k →
        trieNode s4 baseB S d x k hk = trieNode s baseB S d x k hk := by
      intro x hxS k hk hgt
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hkj : k = j + 1
        · subst hkj
          rw [htn_succ s4 x (j + 1) hk, htn_succ s x (j + 1) hk, htn_j1 x hxS]
          by_cases hagree : ∀ r : Fin (j + 1), x ⟨r.val, by omega⟩ = xt ⟨r.val, by omega⟩
          · rw [ite_eq_left hagree]
            have hs4_j1 : s4.nMem (baseB + (j + 1)) = s.nMem (baseB + (j + 1)) :=
              hs4_nb _ (by omega)
            rw [hs4_j1, ite_eq_left (Or.inr (by omega)),
              hfresh (j + 1) (by omega) (s.nReg 4) le_rfl _ (hxS ⟨j + 1, by omega⟩)]
            have hold0 : trieNode s baseB S d x (j + 1) (by omega) = 0 := by
              have hpar_x : trieNode s baseB S d x j (by omega) =
                  trieNode s baseB S d xt j (by omega) := by
                have haux : ∀ k' (hk' : k' ≤ j),
                    trieNode s baseB S d x k' (by omega) =
                      trieNode s baseB S d xt k' (by omega) := by
                  intro k' hk'; induction k' with
                  | zero => rfl
                  | succ k' ih' => rw [htn_succ, htn_succ, ih' (by omega), hagree ⟨k', by omega⟩]
                exact haux j le_rfl
              rw [htn_succ, hpar_x, hagree ⟨j, by omega⟩, ite_eq_left hpar_cond, ← hpar_eq]
              exact hch10 ▸ hch
            rw [hold0]; simp
          · rw [ite_eq_right hagree, hs4_nb (baseB + (j + 1)) (by omega)]
        · have hgt' : j + 1 < k := by omega
          rw [htn_succ s4 x k hk, htn_succ s x k hk, ih (by omega) hgt',
            hs4_nb (baseB + k) (by omega)]
    have hs4_nreg_other : ∀ r, r ≠ 4 → r ≠ 5 → r ≠ 8 → r ≠ 9 → r ≠ 10 →
        s4.nReg r = s.nReg r := fun r h4 h5 h8 h9 h10 =>
      calc s4.nReg r = s3.nReg r := Function.update_of_ne h4 _ _
        _ = s2.nReg r := Function.update_of_ne h10 _ _
        _ = s1.nReg r := Function.update_of_ne h5 _ _
        _ = sf.nReg r := rfl
        _ = se.nReg r := Function.update_of_ne h10 _ _
        _ = sd.nReg r := Function.update_of_ne h8 _ _
        _ = sc.nReg r := Function.update_of_ne h8 _ _
        _ = sb.nReg r := Function.update_of_ne h9 _ _
        _ = sa.nReg r := Function.update_of_ne h8 _ _
        _ = s.nReg r := Function.update_of_ne h8 _ _
    refine ⟨s4, 11, hfull, by omega, rfl, rfl, hs4_nb, hs4_nreg_other,
      by rw [hs4_5, htn_j1 xt hxt_lt_S, ite_eq_left (fun _ => rfl)],
      by rw [hs4_5]; omega, ?_⟩
    refine ⟨by omega, fun r hr node hnode v hv => ?_, fun r hr a => ?_,
      fun k hk hk1 x y hxS hyS hxne heq r => ?_, fun x hxS => ?_⟩
    · by_cases hrj : r = j
      · subst hrj
        rw [hs4_bj]
        have hne : node * S + v ≠ s.nReg 5 * S + (xt ⟨r, by omega⟩).val := by
          intro h
          rcases addr_inj hv (hxt_lt_S ⟨r, by omega⟩) h with ⟨hn, _⟩
          have h5lt : s.nReg 5 < s.nReg 4 := by
            cases r with
            | zero => rw [h50 rfl]; omega
            | succ r' =>
              rw [hpar_eq, htn_succ]; split_ifs
              · exact hrange r' (by omega) _
              · omega
          omega
        simp only [hne, ↓reduceIte]
        exact hfresh r hr node (by omega) v hv
      · rw [hs4_nb (baseB + r) (by omega)]
        exact hfresh r hr node (by omega) v hv
    · by_cases hrj : r = j
      · subst hrj; rw [hs4_bj]; split_ifs
        · omega
        · exact lt_trans (hrange r hr a) (by omega)
      · rw [hs4_nb (baseB + r) (by omega)]
        exact lt_trans (hrange r hr a) (by omega)
    · by_cases hkle : k ≤ j
      · rw [htn_le x k hkle] at hxne heq
        rw [htn_le y k hkle] at heq
        exact hinj k hk hk1 x y hxS hyS hxne heq r
      · by_cases hkeq : k = j + 1
        · subst hkeq
          rw [htn_j1 x hxS] at hxne heq
          rw [htn_j1 y hyS] at heq
          by_cases hax : ∀ r' : Fin (j + 1), x ⟨r'.val, by omega⟩ = xt ⟨r'.val, by omega⟩
          · by_cases hay : ∀ r' : Fin (j + 1), y ⟨r'.val, by omega⟩ = xt ⟨r'.val, by omega⟩
            · exact (hax r).trans (hay r).symm
            · rw [ite_eq_left hax, ite_eq_right hay] at heq
              have hlt : trieNode s baseB S d y (j + 1) (by omega) < s.nReg 4 := by
                rw [htn_succ]; split_ifs
                · exact hrange j hj _
                · omega
              omega
          · by_cases hay : ∀ r' : Fin (j + 1), y ⟨r'.val, by omega⟩ = xt ⟨r'.val, by omega⟩
            · rw [ite_eq_right hax, ite_eq_left hay] at heq
              have hlt : trieNode s baseB S d x (j + 1) (by omega) < s.nReg 4 := by
                rw [htn_succ]; split_ifs
                · exact hrange j hj _
                · omega
              omega
            · rw [ite_eq_right hax] at hxne heq
              rw [ite_eq_right hay] at heq
              exact hinj (j + 1) hk hk1 x y hxS hyS hxne heq r
        · rw [htn_gt x hxS k (by omega) (by omega)] at hxne heq
          rw [htn_gt y hyS k (by omega) (by omega)] at heq
          exact hinj k hk hk1 x y hxS hyS hxne heq r
    · rw [htn_gt x hxS d le_rfl (by omega)]
      exact hleaf x hxS
  · let s1 := (URAMInstr.nCopy 5 10).step ops sf
    have hfull : URAMExec ops (trieStepStmt inBank baseB j) s s1 8 := by
      have hbr : URAMExec ops (.ifnz 10 (.instr (.nCopy 5 10)) (URAMStmt.seqList [
          .instr (.nStore (baseB + j) 8 4), .instr (.nCopy 5 4),
          .instr (.nConst 10 1), .instr (.nBin .add 4 4 10)])) sf s1 2 :=
        .ifnz_true hch (.instr _ _)
      have hstep1 := URAMExec.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
        (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) hbr)))))
      simpa [trieStepStmt, Nat.add_assoc] using hstep1
    have hs1_mem : s1.nMem = s.nMem := rfl
    have hs1_tn : ∀ (x : Fin d → ℕ+) (k : ℕ) (hk : k ≤ d),
        trieNode s1 baseB S d x k hk = trieNode s baseB S d x k hk :=
      fun x k hk => trieNode_congr k hk fun r _ => congrFun hs1_mem _
    have hs1_4 : s1.nReg 4 = s.nReg 4 := by
      simp [s1, sf, se, sd, sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq]
    have hs1_5 : s1.nReg 5 = trieNode s1 baseB S d xt (j + 1) (by omega) := by
      have h1' : s1.nReg 5 = sf.nReg 10 := by simp [s1, URAMInstr.step_eq, URAMState.setNReg_eq]
      rw [h1', hch10, hs1_tn xt (j + 1) (by omega)]
      change s.nMem (baseB + j) (s.nReg 5 * S + (xt ⟨j, by omega⟩).val) =
        if j = 0 ∨ trieNode s baseB S d xt j (by omega) ≠ 0 then
          s.nMem (baseB + j) (trieNode s baseB S d xt j (by omega) * S +
            (xt ⟨j, by omega⟩).val)
        else 0
      rw [ite_eq_left hpar_cond, ← hpar_eq]
    have hs1_nreg_other : ∀ r, r ≠ 4 → r ≠ 5 → r ≠ 8 → r ≠ 9 → r ≠ 10 →
        s1.nReg r = s.nReg r := fun r _ h5 h8 h9 h10 =>
      calc s1.nReg r = sf.nReg r := Function.update_of_ne h5 _ _
        _ = se.nReg r := Function.update_of_ne h10 _ _
        _ = sd.nReg r := Function.update_of_ne h8 _ _
        _ = sc.nReg r := Function.update_of_ne h8 _ _
        _ = sb.nReg r := Function.update_of_ne h9 _ _
        _ = sa.nReg r := Function.update_of_ne h8 _ _
        _ = s.nReg r := Function.update_of_ne h8 _ _
    refine ⟨s1, 8, hfull, by omega, rfl, rfl, fun _ _ => rfl, hs1_nreg_other, hs1_5,
      by rw [show s1.nReg 5 = sf.nReg 10 by simp [s1, URAMInstr.step_eq, URAMState.setNReg_eq]]
         exact hch, ?_⟩
    refine ⟨hs1_4 ▸ h4pos, hs1_4 ▸ hs1_mem ▸ hfresh, hs1_4 ▸ hs1_mem ▸ hrange,
      fun k hk hk1 x y hxS hyS hxne heq => ?_, fun x hxS => ?_⟩
    · rw [hs1_tn x k (by omega)] at hxne heq
      rw [hs1_tn y k (by omega)] at heq
      exact hinj k hk hk1 x y hxS hyS hxne heq
    · rw [hs1_tn x d le_rfl]
      exact hleaf x hxS

private theorem TrieInv.of_mem_eq {K : Type*} {baseB S d : ℕ} {seen : List (Fin d → ℕ+)}
    {s₁ s₂ : URAMState K} (hinv : TrieInv baseB S d seen s₁)
    (h4 : s₂.nReg 4 = s₁.nReg 4) (hm : s₂.nMem = s₁.nMem) :
    TrieInv baseB S d seen s₂ := by
  have htn : ∀ x k (hk : k ≤ d), trieNode s₂ baseB S d x k hk = trieNode s₁ baseB S d x k hk :=
    fun x k hk => trieNode_congr k hk fun r _ => congrFun hm _
  rcases hinv with ⟨a, b, c, d', e⟩
  exact ⟨h4 ▸ a, fun j hj n hn v hv => by rw [hm]; exact b j hj n (h4 ▸ hn) v hv,
    fun j hj a' => by rw [hm, h4]; exact c j hj a',
    fun k hk hk1 x y hx hy hne heq => d' k hk hk1 x y hx hy (htn x k (by omega) ▸ hne)
      ((htn x k (by omega)).symm.trans (heq.trans (htn y k (by omega)))),
    fun x hx => by rw [htn x d le_rfl]; exact e x hx⟩

private theorem trieNode_last {K : Type*} (s : URAMState K) (baseB S d : ℕ) (hd : 0 < d)
    (x : Fin d → ℕ+) :
    trieNode s baseB S d x d le_rfl =
      if d - 1 = 0 ∨ trieNode s baseB S d x (d - 1) (by omega) ≠ 0 then
        s.nMem (baseB + (d - 1))
          (trieNode s baseB S d x (d - 1) (by omega) * S + (x ⟨d - 1, by omega⟩).val)
      else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rfl

private theorem trieNode_lt_nReg4 {K : Type*} {baseB S d : ℕ} {seen : List (Fin d → ℕ+)}
    {s : URAMState K} (hinv : TrieInv baseB S d seen s)
    (x : Fin d → ℕ+) (k : ℕ) (hk : k < d) :
    trieNode s baseB S d x k (by omega) < s.nReg 4 := by
  cases k with
  | zero => exact hinv.1
  | succ k' =>
    simp only [trieNode]
    split_ifs
    · exact hinv.2.2.1 k' hk _
    · exact hinv.1

private theorem trieLeafStmt_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {d : ℕ} (hd : 0 < d) (inBank outBank baseB S : ℕ)
    (ho_in : outBank ≠ inBank) (hb_in : baseB + (d - 1) ≠ inBank)
    (hb_out : ∀ r < d, baseB + r ≠ outBank)
    (xt : Fin d → ℕ+) (hxt_lt_S : ∀ r, (xt r).val < S)
    (seen : List (Fin d → ℕ+)) (hnd : seen.Nodup) (sd : URAMState K)
    (hxt_in : ∀ r : Fin d, sd.nMem inBank (sd.nReg 6 + r.val) = (xt r).val)
    (h2_d : sd.nReg 2 = S) (h3_d : sd.nReg 3 = seen.length)
    (h50_d : d - 1 = 0 → sd.nReg 5 = 0)
    (h5p_d : 0 < d - 1 → sd.nReg 5 = trieNode sd baseB S d xt (d - 1) (by omega) ∧ sd.nReg 5 ≠ 0)
    (hout_d : ∀ (t' : Fin seen.length) (j : Fin d),
      sd.nMem outBank (t'.val * d + j.val) = (seen[t'] j).val)
    (hinv_d : TrieInv baseB S d seen sd) :
    let leafStmt := URAMStmt.seqList [
      .instr (.nConst 8 (d - 1)), .instr (.nBin .add 8 6 8), .instr (.nLoad 9 inBank 8),
      .instr (.nBin .mul 8 5 2), .instr (.nBin .add 8 8 9),
      .instr (.nLoad 10 (baseB + (d - 1)) 8),
      .ifnz 10 .skip (URAMStmt.seqList [
        .instr (.nConst 10 1), .instr (.nStore (baseB + (d - 1)) 8 10),
        .instr (.nConst 7 d), .instr (.nBin .mul 7 3 7),
        copyTupleStmt inBank outBank d,
        .instr (.nConst 10 1), .instr (.nBin .add 3 3 10)])]
    ∃ se t_lf seen',
      URAMExec ops leafStmt sd se t_lf ∧ t_lf ≤ 6 * d + 15 ∧
      se.kMem = sd.kMem ∧ se.kReg = sd.kReg ∧
      (∀ b, b ≠ outBank → b ≠ baseB + (d - 1) → se.nMem b = sd.nMem b) ∧
      se.nReg 0 = sd.nReg 0 ∧ se.nReg 1 = sd.nReg 1 ∧ se.nReg 2 = S ∧
      se.nReg 3 = seen'.length ∧
      seen'.Nodup ∧ (∀ x, x ∈ seen' ↔ x ∈ seen ∨ x = xt) ∧
      (∀ (t' : Fin seen'.length) (j : Fin d),
        se.nMem outBank (t'.val * d + j.val) = (seen'[t'] j).val) ∧
      TrieInv baseB S d seen' se := by
  intro leafStmt
  let l1 := (URAMInstr.nConst 8 (d - 1)).step ops sd
  let l2 := (URAMInstr.nBin .add 8 6 8).step ops l1
  let l3 := (URAMInstr.nLoad 9 inBank 8).step ops l2
  let l4 := (URAMInstr.nBin .mul 8 5 2).step ops l3
  let l5 := (URAMInstr.nBin .add 8 8 9).step ops l4
  let l6 := (URAMInstr.nLoad 10 (baseB + (d - 1)) 8).step ops l5
  have hpar_d : sd.nReg 5 = trieNode sd baseB S d xt (d - 1) (by omega) := by
    by_cases hdm : d - 1 = 0
    · rw [h50_d hdm]; simp [hdm, trieNode]
    · exact (h5p_d (by omega)).1
  have hcond_d : d - 1 = 0 ∨ trieNode sd baseB S d xt (d - 1) (by omega) ≠ 0 := by
    by_cases hdm : d - 1 = 0
    · exact Or.inl hdm
    · exact Or.inr (by rw [← hpar_d]; exact (h5p_d (by omega)).2)
  have had8_l : l6.nReg 8 = sd.nReg 5 * S + (xt ⟨d - 1, by omega⟩).val := by
    simp [l6, l5, l4, l3, l2, l1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
      h2_d, hxt_in ⟨d - 1, by omega⟩]
  have hl10_eq : l6.nReg 10 = trieNode sd baseB S d xt d le_rfl := by
    have h1' : l6.nReg 10 =
        sd.nMem (baseB + (d - 1)) (sd.nReg 5 * S + (xt ⟨d - 1, by omega⟩).val) := by
      simp [l6, l5, l4, l3, l2, l1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
        h2_d, hxt_in ⟨d - 1, by omega⟩]
    rw [h1', trieNode_last sd baseB S d hd xt, ite_eq_left hcond_d, ← hpar_d]
  by_cases hseen : l6.nReg 10 = 0
  · have hnot_in : xt ∉ seen := fun hin =>
      (hinv_d.2.2.2.2 xt hxt_lt_S).mpr hin (hl10_eq ▸ hseen)
    let c1 := (URAMInstr.nConst 10 1).step ops l6
    let c2 := (URAMInstr.nStore (baseB + (d - 1)) 8 10).step ops c1
    let c3 := (URAMInstr.nConst 7 d).step ops c2
    let c4 := (URAMInstr.nBin .mul 7 3 7).step ops c3
    rcases copyTupleStmt_exec ops inBank outBank d ho_in c4 with
      ⟨c5, t_cp, hex_cp, ht_cp, hkm5, hkr5, hrg5, hnb5, hcp5, hoth5⟩
    let c6 := (URAMInstr.nConst 10 1).step ops c5
    let c7 := (URAMInstr.nBin .add 3 3 10).step ops c6
    have hfull_lf : URAMExec ops leafStmt sd c7
        (1 + (1 + (1 + (1 + (1 + (1 + ((1 + (1 + (1 + (1 + (t_cp + (1 + 1)))))) + 1))))))) :=
      .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
        (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.ifnz_false hseen (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.seq (.instr _ _) (.seq hex_cp (.seq (.instr _ _) (.instr _ _)))))))))))))
    have hc4_reg : ∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → c4.nReg r = sd.nReg r :=
      fun r h7 h8 h9 h10 =>
        calc c4.nReg r = c3.nReg r := Function.update_of_ne h7 _ _
          _ = c2.nReg r := Function.update_of_ne h7 _ _
          _ = c1.nReg r := rfl
          _ = l6.nReg r := Function.update_of_ne h10 _ _
          _ = l5.nReg r := Function.update_of_ne h10 _ _
          _ = l4.nReg r := Function.update_of_ne h8 _ _
          _ = l3.nReg r := Function.update_of_ne h8 _ _
          _ = l2.nReg r := Function.update_of_ne h9 _ _
          _ = l1.nReg r := Function.update_of_ne h8 _ _
          _ = sd.nReg r := Function.update_of_ne h8 _ _
    have hc4_7 : c4.nReg 7 = seen.length * d := by
      have hc2_3 : c2.nReg 3 = seen.length := by
        simp [c2, c1, l6, l5, l4, l3, l2, l1, URAMInstr.step_eq, URAMState.setNReg_eq,
          URAMState.setNMem_eq,
          h3_d]
      simp only [c4, c3, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
        Function.update_self, Function.update_of_ne (show (3 : ℕ) ≠ 7 by omega), hc2_3]
    have hc4_nb : ∀ b, b ≠ baseB + (d - 1) → c4.nMem b = sd.nMem b := fun b hb => by
      simp only [c4, c3, c2, c1, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
        Function.update_of_ne hb]; rfl
    have hc7_nb : ∀ b, b ≠ outBank → b ≠ baseB + (d - 1) → c7.nMem b = sd.nMem b :=
      fun b hb1 hb2 => (hnb5 b hb1).trans (hc4_nb b hb2)
    have hc7_leaf : ∀ a, c7.nMem (baseB + (d - 1)) a =
        if a = sd.nReg 5 * S + (xt ⟨d - 1, by omega⟩).val then 1
        else sd.nMem (baseB + (d - 1)) a := fun a => by
      change c5.nMem (baseB + (d - 1)) a = _
      rw [hnb5 (baseB + (d - 1)) (hb_out (d - 1) (by omega))]
      have hm : c4.nMem (baseB + (d - 1)) a =
          Function.update (sd.nMem (baseB + (d - 1))) (l6.nReg 8) 1 a := by
        simp only [c4, c3, c2, c1, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
          Function.update_self, Function.update_of_ne (show (8 : ℕ) ≠ 10 by omega)]; rfl
      rw [hm, had8_l]
      by_cases ha : a = sd.nReg 5 * S + (xt ⟨d - 1, by omega⟩).val
      · rw [ha, Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne ha, ite_eq_right ha]
    have hc7_reg : ∀ r, r ≠ 3 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → c7.nReg r = sd.nReg r :=
      fun r h3 h7 h8 h9 h10 =>
        calc c7.nReg r = c6.nReg r := Function.update_of_ne h3 _ _
          _ = c5.nReg r := Function.update_of_ne h10 _ _
          _ = c4.nReg r := hrg5 r h8 h9
          _ = sd.nReg r := hc4_reg r h7 h8 h9 h10
    have hc7_3 : c7.nReg 3 = seen.length + 1 := by
      have h53 : c5.nReg 3 = seen.length :=
        (hrg5 3 (by omega) (by omega)).trans
          ((hc4_reg 3 (by omega) (by omega) (by omega) (by omega)).trans h3_d)
      simp only [c7, c6, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
        Function.update_self, Function.update_of_ne (show (3 : ℕ) ≠ 10 by omega), h53]
    let seen' := seen ++ [xt]
    refine ⟨c7, _, seen', hfull_lf, by omega, hkm5, hkr5, hc7_nb,
      hc7_reg 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      hc7_reg 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      (hc7_reg 2 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h2_d,
      by simp only [seen', List.length_append, List.length_singleton]; exact hc7_3,
      by rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
           simp only [List.mem_singleton] at hb; subst hb; exact fun h => hnot_in (h ▸ ha)⟩,
      fun x => by simp [seen'], fun ⟨t', ht'⟩ j => ?_, ?_⟩
    · by_cases ht_last : t' = seen.length
      · subst ht_last
        have hget : seen'[(⟨seen.length, ht'⟩ : Fin seen'.length)] = xt := by simp [seen']
        rw [hget]
        change c5.nMem outBank (seen.length * d + j.val) = _
        rw [← hc4_7, hcp5 j.val j.isLt, hc4_reg 6 (by omega) (by omega) (by omega) (by omega),
          hc4_nb inBank hb_in.symm, hxt_in j]
      · have ht_lt : t' < seen.length := by simp [seen'] at ht'; omega
        have hget : seen'[(⟨t', ht'⟩ : Fin seen'.length)] =
            seen[(⟨t', ht_lt⟩ : Fin seen.length)] := by
          simp [seen', List.getElem_append_left ht_lt]
        rw [hget]
        change c5.nMem outBank (t' * d + j.val) = _
        have hne : ∀ k < d, t' * d + j.val ≠ c4.nReg 7 + k := fun k hk => by
          rw [hc4_7]
          have h1' : t' * d + j.val < (t' + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
          have h2' : (t' + 1) * d ≤ seen.length * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hoth5 _ hne, hc4_nb outBank (hb_out (d - 1) (by omega)).symm]
        exact hout_d ⟨t', ht_lt⟩ j
    · have hc7_4 : c7.nReg 4 = sd.nReg 4 :=
        hc7_reg 4 (by omega) (by omega) (by omega) (by omega) (by omega)
      have htn_lt : ∀ x k (hk : k < d),
          trieNode c7 baseB S d x k (by omega) = trieNode sd baseB S d x k (by omega) :=
        fun x k hk => trieNode_congr k (by omega) fun r hr =>
          hc7_nb (baseB + r) (hb_out r (by omega)) (by omega)
      have h5lt : sd.nReg 5 < sd.nReg 4 := by
        rw [hpar_d]; exact trieNode_lt_nReg4 hinv_d xt (d - 1) (by omega)
      rcases hinv_d with ⟨h4p, hfr, hrg, hinj, hlf⟩
      refine ⟨hc7_4 ▸ h4p, fun r hr node hnode v hv => ?_, fun r hr a => ?_,
        fun k hk hk1 x y hxS hyS hxne heq r => ?_, fun x hxS => ?_⟩
      · rw [hc7_4] at hnode
        by_cases hr_last : r = d - 1
        · subst hr_last; rw [hc7_leaf]
          have hne : node * S + v ≠ sd.nReg 5 * S + (xt ⟨d - 1, by omega⟩).val := by
            intro h; rcases addr_inj hv (hxt_lt_S ⟨d - 1, by omega⟩) h with ⟨hn, _⟩; omega
          rw [ite_eq_right hne]; exact hfr (d - 1) (by omega) node hnode v hv
        · rw [hc7_nb (baseB + r) (hb_out r hr) (by omega)]
          exact hfr r hr node hnode v hv
      · rw [hc7_4, hc7_nb (baseB + r) (hb_out r (by omega)) (by omega)]
        exact hrg r hr a
      · rw [htn_lt x k hk] at hxne heq; rw [htn_lt y k hk] at heq
        exact hinj k hk hk1 x y hxS hyS hxne heq r
      · have htn_d : trieNode c7 baseB S d x d le_rfl =
            if x = xt then 1 else trieNode sd baseB S d x d le_rfl := by
          rw [trieNode_last c7 baseB S d hd x, trieNode_last sd baseB S d hd x,
            htn_lt x (d - 1) (by omega)]
          by_cases hx_eq : x = xt
          · subst hx_eq
            rw [ite_eq_left hcond_d, ← hpar_d, hc7_leaf, ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right hx_eq]
            split_ifs with hc'
            · rw [hc7_leaf]
              have hne : trieNode sd baseB S d x (d - 1) (by omega) * S +
                  (x ⟨d - 1, by omega⟩).val ≠
                  sd.nReg 5 * S + (xt ⟨d - 1, by omega⟩).val := by
                intro heq
                rcases addr_inj (hxS ⟨d - 1, by omega⟩) (hxt_lt_S ⟨d - 1, by omega⟩) heq
                  with ⟨hp, hv⟩
                apply hx_eq; funext ⟨r, hr⟩
                by_cases hrl : r = d - 1
                · subst hrl; exact PNat.eq hv
                · have hdm : 0 < d - 1 := by omega
                  have hp' : trieNode sd baseB S d xt (d - 1) (by omega) =
                      trieNode sd baseB S d x (d - 1) (by omega) := by
                    rw [← hpar_d, hp]
                  exact (hinj (d - 1) (by omega) (by omega) xt x hxt_lt_S hxS
                    (hpar_d ▸ (h5p_d hdm).2) hp' ⟨r, by omega⟩).symm
              rw [ite_eq_right hne]
            · rfl
        rw [htn_d]
        by_cases hx_eq : x = xt
        · rw [ite_eq_left hx_eq]; simp [seen', hx_eq]
        · rw [ite_eq_right hx_eq]; simp [seen', hx_eq, hlf x hxS]
  · have hin : xt ∈ seen := (hinv_d.2.2.2.2 xt hxt_lt_S).mp (hl10_eq ▸ hseen)
    have hfull_lf : URAMExec ops leafStmt sd l6 7 := by
      have h1' : URAMExec ops leafStmt sd l6 (1 + (1 + (1 + (1 + (1 + (1 + (0 + 1))))))) :=
        URAMExec.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.ifnz_true hseen (.skip _)))))))
      simpa using h1'
    have hl6_reg : ∀ r, r ≠ 8 → r ≠ 9 → r ≠ 10 → l6.nReg r = sd.nReg r := fun r h8 h9 h10 =>
      calc l6.nReg r = l5.nReg r := Function.update_of_ne h10 _ _
        _ = l4.nReg r := Function.update_of_ne h8 _ _
        _ = l3.nReg r := Function.update_of_ne h8 _ _
        _ = l2.nReg r := Function.update_of_ne h9 _ _
        _ = l1.nReg r := Function.update_of_ne h8 _ _
        _ = sd.nReg r := Function.update_of_ne h8 _ _
    refine ⟨l6, 7, seen, hfull_lf, by omega, rfl, rfl, fun _ _ _ => rfl,
      hl6_reg 0 (by omega) (by omega) (by omega),
      hl6_reg 1 (by omega) (by omega) (by omega),
      (hl6_reg 2 (by omega) (by omega) (by omega)).trans h2_d,
      (hl6_reg 3 (by omega) (by omega) (by omega)).trans h3_d,
      hnd, fun x => ⟨Or.inl, fun h => h.elim id (fun hx => hx ▸ hin)⟩, hout_d,
      hinv_d.of_mem_eq (hl6_reg 4 (by omega) (by omega) (by omega)) rfl⟩

/-- **Main Specification of `dedupTuplesProg`**: Given `m = ts.length` input `d`-tuples (`d ≥ 1`)
in `inBank`, `dedupTuplesProg` writes a duplicate-free list `outs` with the exact same elements
into `outBank` and its length into `outCntBank[outCntAddr]` in `≤ (25 * d + 25) * (m + 1)` steps,
modifying only `outCntBank`, `outBank`, and `baseB .. baseB + d - 1`. -/
public theorem dedupTuplesProg_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {d : ℕ} (hd : 0 < d) (cntBank cntAddr inBank outCntBank outCntAddr outBank baseB : ℕ)
    (hoc_in : outCntBank ≠ inBank) (hoc_out : outCntBank ≠ outBank)
    (ho_in : outBank ≠ inBank)
    (hb_in : ∀ j < d, baseB + j ≠ inBank)
    (hb_out : ∀ j < d, baseB + j ≠ outBank)
    (_hb_oc : ∀ j < d, baseB + j ≠ outCntBank)
    (ts : List (Fin d → ℕ+)) (σ : URAMState K)
    (hcnt : σ.nMem cntBank cntAddr = ts.length)
    (htups : ∀ (t : Fin ts.length) (j : Fin d), σ.nMem inBank (t.val * d + j.val) = (ts[t] j).val)
    (hzero : ∀ j < d, ∀ a, σ.nMem (baseB + j) a = 0) :
    ∃ (σ' : URAMState K) (t : ℕ) (outs : List (Fin d → ℕ+)),
      URAMExec ops (dedupTuplesProg d cntBank cntAddr inBank outCntBank outCntAddr outBank baseB)
        σ σ' t ∧
      t ≤ (30 * d + 30) * (ts.length + 1) ∧
      σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ b, b ≠ outCntBank → b ≠ outBank → (∀ j < d, b ≠ baseB + j) → σ'.nMem b = σ.nMem b) ∧
      outs.Nodup ∧
      (∀ x, x ∈ outs ↔ x ∈ ts) ∧
      σ'.nMem outCntBank outCntAddr = outs.length ∧
      (∀ (t' : Fin outs.length) (j : Fin d),
        σ'.nMem outBank (t'.val * d + j.val) = (outs[t'] j).val) := by
  let m := ts.length
  let total := m * d
  -- Pass 1 setup (7 instructions)
  let σ1 := (URAMInstr.nConst 8 cntAddr).step ops σ
  let σ2 := (URAMInstr.nLoad 0 cntBank 8).step ops σ1
  let σ3 := (URAMInstr.nConst 2 1).step ops σ2
  let σ4 := (URAMInstr.nConst 8 d).step ops σ3
  let σ5 := (URAMInstr.nBin .mul 8 0 8).step ops σ4
  let σ6 := (URAMInstr.nConst 1 0).step ops σ5
  let σ7 := (URAMInstr.nBin .lt 11 1 8).step ops σ6
  have hsetup1 : URAMExec ops (URAMStmt.seqList [
      .instr (.nConst 8 cntAddr), .instr (.nLoad 0 cntBank 8), .instr (.nConst 2 1),
      .instr (.nConst 8 d), .instr (.nBin .mul 8 0 8), .instr (.nConst 1 0),
      .instr (.nBin .lt 11 1 8)]) σ σ7 7 :=
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))))))
  let pass1Body := URAMStmt.seqList [
    .instr (.nLoad 9 inBank 1), .instr (.nBin .lt 10 2 9),
    .ifnz 10 (.instr (.nCopy 2 9)) .skip, .instr (.nConst 10 1),
    .instr (.nBin .add 1 1 10), .instr (.nBin .lt 11 1 8)]
  have hp1_loop : ∀ (rem : ℕ) (s : URAMState K),
      s.nMem = σ.nMem → s.kMem = σ.kMem → s.kReg = σ.kReg →
      s.nReg 0 = m → s.nReg 8 = total → s.nReg 1 + rem = total →
      s.nReg 11 = (if s.nReg 1 < total then 1 else 0) →
      ∃ s' t, URAMExec ops (.whileNz 11 pass1Body) s s' t ∧ t ≤ 9 * rem + 1 ∧
        s'.nMem = σ.nMem ∧ s'.kMem = σ.kMem ∧ s'.kReg = σ.kReg ∧
        s'.nReg 0 = m ∧ s.nReg 2 ≤ s'.nReg 2 ∧
        ∀ a, s.nReg 1 ≤ a → a < total → σ.nMem inBank a ≤ s'.nReg 2 := by
    intro rem
    induction rem with
    | zero =>
      intro s hnm hkm hkr h0 h8 h1 h11
      have h110 : s.nReg 11 = 0 := by rw [h11]; simp [show ¬ s.nReg 1 < total by omega]
      exact ⟨s, 1, .while_false h110, by omega, hnm, hkm, hkr, h0, le_rfl, fun _ _ _ => by omega⟩
    | succ rem ih =>
      intro s hnm hkm hkr h0 h8 h1 h11
      have hlt : s.nReg 1 < total := by omega
      have h111 : s.nReg 11 ≠ 0 := by rw [h11]; simp only [hlt, ↓reduceIte]; exact one_ne_zero
      let s1 := (URAMInstr.nLoad 9 inBank 1).step ops s
      let s2 := (URAMInstr.nBin .lt 10 2 9).step ops s1
      have hval9 : s2.nReg 9 = σ.nMem inBank (s.nReg 1) := by
        simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, hnm]
      have h10_eq : s2.nReg 10 = if s.nReg 2 < σ.nMem inBank (s.nReg 1) then 1 else 0 := by
        simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hnm]
      have hif : ∃ s3 t_if, URAMExec ops (.ifnz 10 (.instr (.nCopy 2 9)) .skip) s2 s3 t_if ∧
          t_if ≤ 2 ∧ s3.nMem = σ.nMem ∧ s3.kMem = σ.kMem ∧ s3.kReg = σ.kReg ∧
          s3.nReg 0 = m ∧ s3.nReg 1 = s.nReg 1 ∧ s3.nReg 8 = total ∧
          s.nReg 2 ≤ s3.nReg 2 ∧ σ.nMem inBank (s.nReg 1) ≤ s3.nReg 2 := by
        by_cases hc : s.nReg 2 < σ.nMem inBank (s.nReg 1)
        · let s3 := (URAMInstr.nCopy 2 9).step ops s2
          refine ⟨s3, 2, .ifnz_true (by rw [h10_eq]; simp only [hc, ↓reduceIte]; exact one_ne_zero)
            (.instr _ _), by omega, hnm, hkm, hkr,
            by simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, h0],
            by simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq],
            by simp [s3, s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, h8],
            by simp [s3, URAMInstr.step_eq, URAMState.setNReg_eq, hval9]; omega,
            by simp [s3, URAMInstr.step_eq, URAMState.setNReg_eq, hval9]⟩
        · refine ⟨s2, 1, .ifnz_false (by rw [h10_eq]; simp only [hc, ↓reduceIte]) (.skip _),
            by omega, hnm, hkm, hkr,
            by simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, h0],
            by simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq],
            by simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq, h8],
            by simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq],
            by simp [s2, s1, URAMInstr.step_eq, URAMState.setNReg_eq]; omega⟩
      rcases hif with ⟨s3, t_if, hex_if, htif, hnm3, hkm3, hkr3, h03, h13, h83, hge2, hgeCur⟩
      let s4 := (URAMInstr.nConst 10 1).step ops s3
      let s5 := (URAMInstr.nBin .add 1 1 10).step ops s4
      let s6 := (URAMInstr.nBin .lt 11 1 8).step ops s5
      have hbody : URAMExec ops pass1Body s s6 (2 + t_if + 3) := by
        have h1' : URAMExec ops pass1Body s s6 (1 + (1 + (t_if + (1 + (1 + 1))))) :=
          .seq (.instr _ _) (.seq (.instr _ _) (.seq hex_if
            (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))
        have heq : 1 + (1 + (t_if + (1 + (1 + 1)))) = 2 + t_if + 3 := by omega
        exact heq ▸ h1'
      have hs6_0 : s6.nReg 0 = m := by simp [s6, s5, s4, URAMInstr.step_eq, URAMState.setNReg_eq,
        h03]
      have hs6_2 : s6.nReg 2 = s3.nReg 2 := by simp [s6, s5, s4, URAMInstr.step_eq,
        URAMState.setNReg_eq]
      have hs6_8 : s6.nReg 8 = total := by simp [s6, s5, s4, URAMInstr.step_eq,
        URAMState.setNReg_eq, h83]
      have hs6_1 : s6.nReg 1 = s.nReg 1 + 1 := by
        simp [s6, s5, s4, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h13]
      have hs6_11 : s6.nReg 11 = if s6.nReg 1 < total then 1 else 0 := by
        simp [s6, s5, s4, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h13, h83]
      rcases ih s6 hnm3 hkm3 hkr3 hs6_0 hs6_8 (by omega) hs6_11 with
        ⟨s', t_r, hex_r, htr, hnm', hkm', hkr', h0', hge', hall'⟩
      refine ⟨s', (2 + t_if + 3) + t_r + 1, .while_true h111 hbody hex_r, by omega,
        hnm', hkm', hkr', h0', le_trans hge2 (hs6_2 ▸ hge'), fun a ha1 ha2 => ?_⟩
      by_cases haeq : a = s.nReg 1
      · subst haeq; exact le_trans hgeCur (hs6_2 ▸ hge')
      · exact hall' a (by omega) ha2
  rcases hp1_loop total σ7 rfl rfl rfl
      (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq, hcnt, m])
      (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
        hcnt, m, total])
      (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq])
      (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
        hcnt, m, total]) with
    ⟨σ8, t_p1, hex_p1, ht_p1, hnm8, hkm8, hkr8, h08, hge8, hall8⟩
  -- Between Pass 1 and Pass 2 (6 instructions)
  let σ9 := (URAMInstr.nConst 10 1).step ops σ8
  let σ10 := (URAMInstr.nBin .add 2 2 10).step ops σ9
  let σ11 := (URAMInstr.nConst 3 0).step ops σ10
  let σ12 := (URAMInstr.nConst 4 1).step ops σ11
  let σ13 := (URAMInstr.nConst 1 0).step ops σ12
  let σ14 := (URAMInstr.nBin .lt 11 1 0).step ops σ13
  let S := σ14.nReg 2
  have hS_eq : S = σ8.nReg 2 + 1 := by
    simp [S, σ14, σ13, σ12, σ11, σ10, σ9, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq]
  have hS_ge2 : 2 ≤ S := by
    have h1 : σ7.nReg 2 = 1 := by
      simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq]
    omega
  have hts_lt_S : ∀ (t : Fin m) (j : Fin d), (ts[t] j).val < S := fun t j => by
    have hlt : t.val * d + j.val < total := by
      have h1 : t.val * d + j.val < (t.val + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right d (by omega))
    have hle := hall8 (t.val * d + j.val) (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, URAMInstr.step_eq,
      URAMState.setNReg_eq]) hlt
    rw [htups t j] at hle; omega
  have hmid : URAMExec ops (URAMStmt.seqList [
      .instr (.nConst 10 1), .instr (.nBin .add 2 2 10), .instr (.nConst 3 0),
      .instr (.nConst 4 1), .instr (.nConst 1 0), .instr (.nBin .lt 11 1 0)]) σ8 σ14 6 :=
    .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))))
  -- Pass 2 internal descent step lemma (delegating to `trieStepStmt_exec`)
  have htrie_step : ∀ (j : ℕ) (hj : j + 1 < d) (t : Fin m) (seen : List (Fin d → ℕ+))
      (s : URAMState K),
      s.kMem = σ.kMem → s.kReg = σ.kReg →
      (∀ b, b ≠ outCntBank → b ≠ outBank → (∀ r < d, b ≠ baseB + r) → s.nMem b = σ.nMem b) →
      s.nReg 0 = m → s.nReg 1 = t.val → s.nReg 2 = S → s.nReg 3 = seen.length →
      s.nReg 6 = t.val * d →
      (j = 0 → s.nReg 5 = 0) →
      (0 < j → s.nReg 5 = trieNode s baseB S d ts[t] j (by omega) ∧ s.nReg 5 ≠ 0) →
      TrieInv baseB S d seen s →
      ∃ s' t_s, URAMExec ops (trieStepStmt inBank baseB j) s s' t_s ∧ t_s ≤ 12 ∧
        s'.kMem = σ.kMem ∧ s'.kReg = σ.kReg ∧
        (∀ b, b ≠ baseB + j → s'.nMem b = s.nMem b) ∧
        s'.nReg 0 = m ∧ s'.nReg 1 = t.val ∧ s'.nReg 2 = S ∧ s'.nReg 3 = seen.length ∧
        s'.nReg 6 = t.val * d ∧
        s'.nReg 5 = trieNode s' baseB S d ts[t] (j + 1) (by omega) ∧ s'.nReg 5 ≠ 0 ∧
        TrieInv baseB S d seen s' := by
    intro j hj t seen s hkm hkr hnb h0 h1 h2 h3 h6 h50 h5p hinv
    have hin_eq : s.nMem inBank = σ.nMem inBank :=
      hnb inBank hoc_in.symm ho_in.symm (fun r hr => (hb_in r hr).symm)
    rcases trieStepStmt_exec ops inBank baseB S j hj ts[t] (hts_lt_S t) seen s
        (by rw [h6, hin_eq]; exact htups t ⟨j, by omega⟩) h2 h50 h5p hinv with
      ⟨s', t_s, hex, ht, hkm', hkr', hnb', hrg', h5', h5ne', hinv'⟩
    exact ⟨s', t_s, hex, ht, hkm'.trans hkm, hkr'.trans hkr, hnb',
      (hrg' 0 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h0,
      (hrg' 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1,
      (hrg' 2 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h2,
      (hrg' 3 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h3,
      (hrg' 6 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h6,
      h5', h5ne', hinv'⟩
  -- Chain `d - 1` internal descent steps
  have htrie_descend : ∀ (k : ℕ) (hk : k ≤ d - 1) (t : Fin m) (seen : List (Fin d → ℕ+))
      (s : URAMState K),
      s.kMem = σ.kMem → s.kReg = σ.kReg →
      (∀ b, b ≠ outCntBank → b ≠ outBank → (∀ r < d, b ≠ baseB + r) → s.nMem b = σ.nMem b) →
      s.nReg 0 = m → s.nReg 1 = t.val → s.nReg 2 = S → s.nReg 3 = seen.length →
      s.nReg 5 = 0 → s.nReg 6 = t.val * d →
      TrieInv baseB S d seen s →
      ∃ s' t_d, URAMExec ops (URAMStmt.seqList ((List.range k).map fun j =>
          trieStepStmt inBank baseB j)) s s' t_d ∧ t_d ≤ 12 * k + 1 ∧
        s'.kMem = σ.kMem ∧ s'.kReg = σ.kReg ∧
        (∀ b, (∀ r < k, b ≠ baseB + r) → s'.nMem b = s.nMem b) ∧
        s'.nReg 0 = m ∧ s'.nReg 1 = t.val ∧ s'.nReg 2 = S ∧ s'.nReg 3 = seen.length ∧
        s'.nReg 6 = t.val * d ∧
        (k = 0 → s'.nReg 5 = 0) ∧
        (0 < k → s'.nReg 5 = trieNode s' baseB S d ts[t] k (by omega) ∧ s'.nReg 5 ≠ 0) ∧
        TrieInv baseB S d seen s' := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ s hkm hkr _ h0 h1 h2 h3 h5 h6 hinv
      exact ⟨s, 0, .skip _, by omega, hkm, hkr, fun _ _ => rfl, h0, h1, h2, h3, h6,
        fun _ => h5, fun h => by omega, hinv⟩
    | succ k ih =>
      intro hk t seen s hkm hkr hnb h0 h1 h2 h3 h5 h6 hinv
      rcases ih (by omega) t seen s hkm hkr hnb h0 h1 h2 h3 h5 h6 hinv with
        ⟨s1, t1, hex1, ht1, hkm1, hkr1, hnb1, h01, h11, h21, h31, h61, h501, h5p1, hinv1⟩
      have hnb1' : ∀ b, b ≠ outCntBank → b ≠ outBank → (∀ r < d, b ≠ baseB + r) →
          s1.nMem b = σ.nMem b := fun b h1' h2' h3' =>
        (hnb1 b fun r hr => h3' r (by omega)).trans (hnb b h1' h2' h3')
      rcases htrie_step k (by omega) t seen s1 hkm1 hkr1 hnb1' h01 h11 h21 h31 h61
          h501 h5p1 hinv1 with
        ⟨s2, t2, hex2, ht2, hkm2, hkr2, hnb2, h02, h12, h22, h32, h62, h52, h52ne, hinv2⟩
      have hcomb : URAMExec ops (URAMStmt.seqList ((List.range (k + 1)).map fun j =>
          trieStepStmt inBank baseB j)) s s2 (t1 + t2) := by
        rw [List.range_succ, List.map_append, List.map_singleton]
        exact exec_seqList_append hex1 hex2
      refine ⟨s2, t1 + t2, hcomb, by omega, hkm2, hkr2, fun b hb => ?_, h02, h12, h22, h32, h62,
        fun h => by omega, fun _ => ⟨h52, h52ne⟩, hinv2⟩
      rw [hnb2 b (hb k (by omega)), hnb1 b (fun r hr => hb r (by omega))]
  -- Pass 2 main loop
  let leafStmt := URAMStmt.seqList [
    .instr (.nConst 8 (d - 1)), .instr (.nBin .add 8 6 8), .instr (.nLoad 9 inBank 8),
    .instr (.nBin .mul 8 5 2), .instr (.nBin .add 8 8 9), .instr (.nLoad 10 (baseB + (d - 1)) 8),
    .ifnz 10 .skip (URAMStmt.seqList [
      .instr (.nConst 10 1), .instr (.nStore (baseB + (d - 1)) 8 10),
      .instr (.nConst 7 d), .instr (.nBin .mul 7 3 7),
      copyTupleStmt inBank outBank d,
      .instr (.nConst 10 1), .instr (.nBin .add 3 3 10)])]
  let pass2Body := URAMStmt.seqList (
    [.instr (.nConst 6 d), .instr (.nBin .mul 6 1 6), .instr (.nConst 5 0)] ++
    ((List.range (d - 1)).map fun j => trieStepStmt inBank baseB j) ++
    [leafStmt, .instr (.nConst 10 1), .instr (.nBin .add 1 1 10), .instr (.nBin .lt 11 1 0)])
  have hp2_loop : ∀ (rem : ℕ) (seen : List (Fin d → ℕ+)) (s : URAMState K),
      s.kMem = σ.kMem → s.kReg = σ.kReg →
      (∀ b, b ≠ outCntBank → b ≠ outBank → (∀ r < d, b ≠ baseB + r) → s.nMem b = σ.nMem b) →
      s.nReg 0 = m → s.nReg 1 + rem = m → s.nReg 2 = S → s.nReg 3 = seen.length →
      s.nReg 11 = (if s.nReg 1 < m then 1 else 0) →
      seen.Nodup → (∀ x, x ∈ seen ↔ x ∈ ts.take (s.nReg 1)) →
      (∀ (t' : Fin seen.length) (j : Fin d), s.nMem outBank (t'.val * d + j.val) =
        (seen[t'] j).val) →
      TrieInv baseB S d seen s →
      ∃ (s' : URAMState K) (t_l : ℕ) (outs : List (Fin d → ℕ+)),
        URAMExec ops (.whileNz 11 pass2Body) s s' t_l ∧
        t_l ≤ (18 * d + 20) * rem + 1 ∧
        s'.kMem = σ.kMem ∧ s'.kReg = σ.kReg ∧
        (∀ b, b ≠ outCntBank → b ≠ outBank → (∀ r < d, b ≠ baseB + r) → s'.nMem b = σ.nMem b) ∧
        outs.Nodup ∧ (∀ x, x ∈ outs ↔ x ∈ ts) ∧
        s'.nReg 3 = outs.length ∧
        (∀ (t' : Fin outs.length) (j : Fin d),
          s'.nMem outBank (t'.val * d + j.val) = (outs[t'] j).val) := by
    intro rem
    induction rem with
    | zero =>
      intro seen s hkm hkr hnb h0 h1 h2 h3 h11 hnd hmem hout _
      have h1m : s.nReg 1 = m := by omega
      have h110 : s.nReg 11 = 0 := by rw [h11]; simp [show ¬ s.nReg 1 < m by omega]
      refine ⟨s, 1, seen, .while_false h110, by omega, hkm, hkr, hnb, hnd, fun x => ?_, h3, hout⟩
      rw [hmem x, h1m]; simp [m]
    | succ rem ih =>
      intro seen s hkm hkr hnb h0 h1 h2 h3 h11 hnd hmem hout hinv
      have hlt : s.nReg 1 < m := by omega
      let tIdx : Fin m := ⟨s.nReg 1, hlt⟩
      have h111 : s.nReg 11 ≠ 0 := by rw [h11]; simp only [hlt, ↓reduceIte]; exact one_ne_zero
      -- Setup `r6 = t * d`, `r5 = 0`
      let sa := (URAMInstr.nConst 6 d).step ops s
      let sb := (URAMInstr.nBin .mul 6 1 6).step ops sa
      let sc := (URAMInstr.nConst 5 0).step ops sb
      have hpre3 : URAMExec ops (URAMStmt.seqList [
          .instr (.nConst 6 d), .instr (.nBin .mul 6 1 6), .instr (.nConst 5 0)]) s sc 3 :=
        .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))
      have hsc_inv : TrieInv baseB S d seen sc :=
        hinv.of_mem_eq (by simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq]) rfl
      rcases htrie_descend (d - 1) le_rfl tIdx seen sc hkm hkr hnb
          (by simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq, h0])
          (by simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq, tIdx])
          (by simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq, h2])
          (by simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq, h3])
          (by simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq])
          (by simp [sc, sb, sa, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, tIdx])
          hsc_inv with
        ⟨sd, t_d, hex_d, ht_d, hkm_d, hkr_d, hnb_d, h0_d, h1_d, h2_d, h3_d, h6_d,
          h50_d, h5p_d, hinv_d⟩
      have hnb_d' : ∀ b, b ≠ outCntBank → b ≠ outBank → (∀ r < d, b ≠ baseB + r) →
          sd.nMem b = σ.nMem b := fun b h1' h2' h3' =>
        (hnb_d b fun r hr => h3' r (by omega)).trans (hnb b h1' h2' h3')
      have hout_d : ∀ (t' : Fin seen.length) (j : Fin d),
          sd.nMem outBank (t'.val * d + j.val) = (seen[t'] j).val := fun t' j => by
        rw [hnb_d outBank (fun r hr => (hb_out r (by omega)).symm)]; exact hout t' j
      have hin_d : sd.nMem inBank = σ.nMem inBank :=
        hnb_d' inBank hoc_in.symm ho_in.symm (fun r hr => (hb_in r hr).symm)
      rcases trieLeafStmt_exec ops hd inBank outBank baseB S ho_in (hb_in (d - 1) (by omega))
          hb_out ts[tIdx] (hts_lt_S tIdx) seen hnd sd
          (fun r => by rw [h6_d, hin_d]; exact htups tIdx r) h2_d h3_d h50_d h5p_d hout_d hinv_d
        with ⟨se, t_lf, seen', hex_lf, ht_lf, hkm_e0, hkr_e0, hnb_e0,
          h0_e0, h1_e0, h2_e, h3_e, hnd', hmem_e0, hout', hinv'⟩
      have hkm_e : se.kMem = σ.kMem := hkm_e0.trans hkm_d
      have hkr_e : se.kReg = σ.kReg := hkr_e0.trans hkr_d
      have hnb_e : ∀ b, b ≠ outCntBank → b ≠ outBank → (∀ r < d, b ≠ baseB + r) →
          se.nMem b = σ.nMem b := fun b h1' h2' h3' =>
        (hnb_e0 b h2' (h3' (d - 1) (by omega))).trans (hnb_d' b h1' h2' h3')
      have h0_e : se.nReg 0 = m := h0_e0.trans h0_d
      have h1_e : se.nReg 1 = tIdx.val := h1_e0.trans h1_d
      have hmem' : ∀ x, x ∈ seen' ↔ x ∈ ts.take (tIdx.val + 1) := fun x => by
        rw [hmem_e0 x, List.take_succ_eq_append_getElem tIdx.isLt, List.mem_append,
          List.mem_singleton, hmem x]; rfl
      -- Increment `r1` and recompute loop condition `r11 = r1 < r0`
      let f1 := (URAMInstr.nConst 10 1).step ops se
      let f2 := (URAMInstr.nBin .add 1 1 10).step ops f1
      let f3 := (URAMInstr.nBin .lt 11 1 0).step ops f2
      have htail4 : URAMExec ops (URAMStmt.seqList [leafStmt,
          .instr (.nConst 10 1), .instr (.nBin .add 1 1 10), .instr (.nBin .lt 11 1 0)])
          sd f3 (t_lf + (1 + (1 + 1))) :=
        .seq hex_lf (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
      have hbody : URAMExec ops pass2Body s f3 (3 + t_d + (t_lf + (1 + (1 + 1)))) :=
        exec_seqList_append (exec_seqList_append hpre3 hex_d) htail4
      have hf3_inv : TrieInv baseB S d seen' f3 :=
        hinv'.of_mem_eq (by simp [f3, f2, f1, URAMInstr.step_eq, URAMState.setNReg_eq]) rfl
      rcases ih seen' f3 hkm_e hkr_e hnb_e
          (by simp [f3, f2, f1, URAMInstr.step_eq, URAMState.setNReg_eq, h0_e])
          (by
            simp [f3, f2, f1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h1_e,
              tIdx]; omega)
          (by simp [f3, f2, f1, URAMInstr.step_eq, URAMState.setNReg_eq, h2_e])
          (by simp [f3, f2, f1, URAMInstr.step_eq, URAMState.setNReg_eq, h3_e])
          (by simp [f3, f2, f1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h0_e,
            h1_e])
          hnd' (fun x => by
            simp [f3, f2, f1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h1_e,
              hmem' x])
          hout' hf3_inv with
        ⟨s', t_r, outs, hex_r, ht_r, hkm', hkr', hnb', hnd_o, hmem_o, h3_o, hout_o⟩
      refine ⟨s', (3 + t_d + (t_lf + (1 + (1 + 1)))) + t_r + 1, outs,
        .while_true h111 hbody hex_r, ?_, hkm', hkr', hnb', hnd_o, hmem_o, h3_o, hout_o⟩
      have h1' : (3 + t_d + (t_lf + (1 + (1 + 1)))) + 1 ≤ 18 * d + 20 := by omega
      have h2' : (18 * d + 20) * (rem + 1) = (18 * d + 20) * rem + (18 * d + 20) :=
        Nat.mul_succ _ _
      omega
  -- Initial `TrieInv baseB S d [] σ14`
  have hinv0 : TrieInv baseB S d [] σ14 := by
    have h4 : σ14.nReg 4 = 1 := by
      simp [σ14, σ13, σ12, σ11, σ10, σ9, URAMInstr.step_eq, URAMState.setNReg_eq]
    have hm14 : σ14.nMem = σ.nMem := hnm8
    have htn0 : ∀ (x : Fin d → ℕ+) k (hk : k ≤ d), 1 ≤ k → trieNode σ14 baseB S d x k hk = 0 := by
      intro x k hk hk1
      cases k with
      | zero => omega
      | succ k' =>
        simp only [trieNode, hm14]
        split_ifs
        · exact hzero k' (by omega) _
        · rfl
    refine ⟨by omega, fun j hj _ _ _ _ => by rw [hm14]; exact hzero j hj _,
      fun j hj _ => by rw [hm14, h4, hzero j (by omega)]; omega,
      fun k hk hk1 x _ _ _ hxne => absurd (htn0 x k (by omega) hk1) hxne,
      fun x _ => by simp [htn0 x d le_rfl hd]⟩
  rcases hp2_loop m [] σ14 hkm8 hkr8 (fun b _ _ _ => congrFun hnm8 b)
      (by simp [σ14, σ13, σ12, σ11, σ10, σ9, URAMInstr.step_eq, URAMState.setNReg_eq, h08])
      (by simp [σ14, σ13, σ12, σ11, σ10, σ9, URAMInstr.step_eq, URAMState.setNReg_eq])
      rfl (by simp [σ14, σ13, σ12, σ11, σ10, σ9, URAMInstr.step_eq, URAMState.setNReg_eq])
      (by simp [σ14, σ13, σ12, σ11, σ10, σ9, URAMInstr.step_eq, URAMState.setNReg_eq,
        NBinOp.eval_eq, h08])
      List.nodup_nil (fun x => by simp [σ14, σ13, σ12, σ11, σ10, σ9, URAMInstr.step_eq,
        URAMState.setNReg_eq]) (fun t' => nomatch t') hinv0 with
    ⟨σ15, t_p2, outs, hex_p2, ht_p2, hkm15, hkr15, hnb15, hnd_o, hmem_o, h3_o, hout_o⟩
  -- Final store `nMem outCntBank outCntAddr := nReg 3`
  let σ16 := (URAMInstr.nConst 8 outCntAddr).step ops σ15
  let σ17 := (URAMInstr.nStore outCntBank 8 3).step ops σ16
  have hend : URAMExec ops (URAMStmt.seqList [
      .instr (.nConst 8 outCntAddr), .instr (.nStore outCntBank 8 3)]) σ15 σ17 2 :=
    .seq (.instr _ _) (.instr _ _)
  have hfull : URAMExec ops
      (dedupTuplesProg d cntBank cntAddr inBank outCntBank outCntAddr outBank baseB)
      σ σ17 (7 + t_p1 + 6 + t_p2 + 2) := by
    have h1 := exec_seqList_append hsetup1
      (show URAMExec ops (URAMStmt.seqList [.whileNz 11 pass1Body]) σ7 σ8 t_p1 from hex_p1)
    have h2 := exec_seqList_append h1 hmid
    have h3 := exec_seqList_append h2
      (show URAMExec ops (URAMStmt.seqList [.whileNz 11 pass2Body]) σ14 σ15 t_p2 from hex_p2)
    simpa [dedupTuplesProg, pass1Body, pass2Body, leafStmt, Nat.add_assoc] using
      exec_seqList_append h3 hend
  refine ⟨σ17, 7 + t_p1 + 6 + t_p2 + 2, outs, hfull, ?_, hkm15, hkr15,
    fun b h1' h2' h3' =>
      (by simp [σ17, σ16, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, h1'] :
        σ17.nMem b = σ15.nMem b).trans (hnb15 b h1' h2' h3'),
    hnd_o, hmem_o,
    by simp [σ17, σ16, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, h3_o],
    fun t' j => by
      have hm : σ17.nMem outBank = σ15.nMem outBank := by
        simp [σ17, σ16, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, hoc_out.symm]
      rw [hm]; exact hout_o t' j⟩
  have ht1' : t_p1 ≤ 9 * (d * m) + 1 := by simpa [total, Nat.mul_comm] using ht_p1
  have ht2' : t_p2 ≤ (18 * d + 20) * m + 1 := ht_p2
  nlinarith

public theorem trieStepStmt_eq (inBank baseB j : ℕ) :
    trieStepStmt inBank baseB j =
      URAMStmt.seqList [
        .instr (.nConst 8 j), .instr (.nBin .add 8 6 8), .instr (.nLoad 9 inBank 8),
        .instr (.nBin .mul 8 5 2), .instr (.nBin .add 8 8 9), .instr (.nLoad 10 (baseB + j) 8),
        .ifnz 10 (.instr (.nCopy 5 10)) (URAMStmt.seqList [
          .instr (.nStore (baseB + j) 8 4), .instr (.nCopy 5 4),
          .instr (.nConst 10 1), .instr (.nBin .add 4 4 10)])] := rfl
public theorem copyTupleStmt_eq (inBank outBank d : ℕ) :
    copyTupleStmt inBank outBank d =
      URAMStmt.seqList ((List.range d).map fun j => URAMStmt.seqList [
        .instr (.nConst 8 j), .instr (.nBin .add 8 6 8), .instr (.nLoad 9 inBank 8),
        .instr (.nConst 8 j), .instr (.nBin .add 8 7 8), .instr (.nStore outBank 8 9)]) := rfl
public theorem dedupTuplesProg_eq (d cntBank cntAddr inBank outCntBank outCntAddr outBank
    baseB : ℕ) :
    dedupTuplesProg d cntBank cntAddr inBank outCntBank outCntAddr outBank baseB =
      let pass1Body := URAMStmt.seqList [
        .instr (.nLoad 9 inBank 1), .instr (.nBin .lt 10 2 9),
        .ifnz 10 (.instr (.nCopy 2 9)) .skip, .instr (.nConst 10 1),
        .instr (.nBin .add 1 1 10), .instr (.nBin .lt 11 1 8)]
      let leafStmt := URAMStmt.seqList [
        .instr (.nConst 8 (d - 1)), .instr (.nBin .add 8 6 8), .instr (.nLoad 9 inBank 8),
        .instr (.nBin .mul 8 5 2), .instr (.nBin .add 8 8 9),
        .instr (.nLoad 10 (baseB + (d - 1)) 8),
        .ifnz 10 .skip (URAMStmt.seqList [
          .instr (.nConst 10 1), .instr (.nStore (baseB + (d - 1)) 8 10),
          .instr (.nConst 7 d), .instr (.nBin .mul 7 3 7), copyTupleStmt inBank outBank d,
          .instr (.nConst 10 1), .instr (.nBin .add 3 3 10)])]
      let pass2Body := URAMStmt.seqList (
        [.instr (.nConst 6 d), .instr (.nBin .mul 6 1 6), .instr (.nConst 5 0)] ++
        ((List.range (d - 1)).map fun j => trieStepStmt inBank baseB j) ++
        [leafStmt, .instr (.nConst 10 1), .instr (.nBin .add 1 1 10),
         .instr (.nBin .lt 11 1 0)])
      URAMStmt.seqList [
        .instr (.nConst 8 cntAddr), .instr (.nLoad 0 cntBank 8), .instr (.nConst 2 1),
        .instr (.nConst 8 d), .instr (.nBin .mul 8 0 8), .instr (.nConst 1 0),
        .instr (.nBin .lt 11 1 8), .whileNz 11 pass1Body, .instr (.nConst 10 1),
        .instr (.nBin .add 2 2 10), .instr (.nConst 3 0), .instr (.nConst 4 1),
        .instr (.nConst 1 0), .instr (.nBin .lt 11 1 0), .whileNz 11 pass2Body,
        .instr (.nConst 8 outCntAddr), .instr (.nStore outCntBank 8 3)] := rfl

end TrieDedup

end

end Papers.arxiv_2310_04118
