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

public import Papers.arxiv_2310_04118.RAMIterators

import Mathlib.Tactic.Linarith

/-!
# Verified Box Odometers and Cartesian-Product / Post-Map `URAM` Combinators

This module provides the remaining generic `URAM` enumeration combinators needed in Section 6 and
Appendices B–C:

1. **Inequality Box Odometer (`boxInitProg`, `boxAdvanceProg`, `boxEnum_spec`)**: enumerates the
   Cartesian box `∏_{j < p} {1, ..., b j}` with constant scalar weight `w : K` in `O(p)` delay,
   writing zero memory banks.
2. **Cartesian-Product-with-Box Combinator (`prodBoxInit`, `prodBoxNext`, `prodBox_spec`)**:
   composes any `EnumTrace`-producing iterator (output arity `a₁`) with a `p`-dimensional box
   `∏_{j < p} {1, ..., b j}` and scalar multiplier `w : K` in `O(1)` delay, merging coordinates
   according to `mergePos : Fin outAr → Fin a₁ ⊕ Fin p`. Powers both
   `prop_relational_enum_implies_withIneq_enum` (Appendix B) and
   `prop_relational_maintain_implies_withIneq_maintain` (Appendix C).
3. **Output Reindexing / Weight-Projection Combinator (`enumPostMap_spec`)**: transforms an
   existing `EnumTrace` by remapping output coordinates and/or projecting weights to `1` in
   `BoolSemiring` in `O(1)` additional delay (used in all Appendix B & C lower-bound reductions).
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Lexicographic Box Enumeration (`boxList`, `boxInitProg`, `boxAdvanceProg`) -/

/-- Lexicographic list of all tuples `t : Fin p → ℕ+` satisfying `∀ j, (t j).val ≤ (b j).val`. -/
@[expose] public def boxList : ∀ {p : ℕ}, (Fin p → ℕ+) → List (Fin p → ℕ+)
  | 0, _ => [Fin.elim0]
  | _ + 1, b =>
    ((List.range (b 0).val).map Nat.succPNat).flatMap fun d =>
      (boxList (fun j => b j.succ)).map fun rest => Fin.cons d rest

public theorem boxList_nodup : ∀ {p : ℕ} (b : Fin p → ℕ+), (boxList b).Nodup
  | 0, _ => List.nodup_singleton _
  | _ + 1, b => by
    simp only [boxList]
    rw [List.nodup_flatMap]
    refine ⟨fun d _ => List.Nodup.map (fun r₁ r₂ h => ?_) (boxList_nodup _), ?_⟩
    · funext j
      have := congrFun h j.succ
      simpa using this
    · refine List.Pairwise.imp_of_mem ?_ (List.Nodup.map (fun _ _ h => by
        have := congrArg PNat.val h; simp only [Nat.succPNat_coe] at this; omega) List.nodup_range)
      intro d₁ d₂ _ _ hne t h1 h2
      rcases List.mem_map.mp h1 with ⟨r₁, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨r₂, _, heq⟩
      have h0 := congrFun heq 0
      simp only [Fin.cons_zero] at h0
      exact hne h0.symm

public theorem mem_boxList_iff : ∀ {p : ℕ} (b : Fin p → ℕ+) (t : Fin p → ℕ+),
    t ∈ boxList b ↔ ∀ j : Fin p, (t j).val ≤ (b j).val
  | 0, _, t => by
    simp only [boxList, List.mem_singleton]
    exact ⟨fun _ j => j.elim0, fun _ => funext fun j => j.elim0⟩
  | _ + 1, b, t => by
    simp only [boxList]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨d, hd, ht⟩
      rcases List.mem_map.mp hd with ⟨n, hn, rfl⟩
      rcases List.mem_map.mp ht with ⟨r, hr, rfl⟩
      have hlt : n < (b 0).val := List.mem_range.mp hn
      have hrest := (mem_boxList_iff (fun j => b j.succ) r).mp hr
      intro j
      cases j using Fin.cases with
      | zero => simp; omega
      | succ i => simpa using hrest i
    · intro hle
      have h0 : (t 0).val - 1 < (b 0).val := by have := (t 0).pos; have := hle 0; omega
      refine ⟨t 0, List.mem_map.mpr ⟨(t 0).val - 1, List.mem_range.mpr h0,
        PNat.eq (by simp only [Nat.succPNat_coe]; have := (t 0).pos; omega)⟩,
        List.mem_map.mpr ⟨fun i => t i.succ,
          (mem_boxList_iff _ _).mpr (fun i => hle i.succ), ?_⟩⟩
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ i => rfl

/-- Suffix of `boxList b` starting at `t` (in lexicographic order). -/
@[expose] public def boxSuffixFrom : ∀ {p : ℕ}, (Fin p → ℕ+) → (Fin p → ℕ+) → List (Fin p → ℕ+)
  | 0, _, _ => [Fin.elim0]
  | _ + 1, b, t =>
    (boxSuffixFrom (fun j => b j.succ) (fun j => t j.succ)).map (Fin.cons (t 0)) ++
    (((List.range ((b 0).val - (t 0).val)).map fun k =>
      Nat.succPNat ((t 0).val + k)).flatMap fun d =>
        (boxList (fun j => b j.succ)).map (Fin.cons d))

private theorem range_succ_eq_cons (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [List.range_succ, ih]
    conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]
    rfl

private theorem boxSuffixFrom_ones : ∀ {p : ℕ} (b : Fin p → ℕ+),
    boxSuffixFrom b (fun _ => 1) = boxList b
  | 0, _ => rfl
  | _ + 1, b => by
    simp only [boxSuffixFrom, boxList]
    rw [boxSuffixFrom_ones (fun j => b j.succ)]
    have hpos : 0 < (b 0).val := (b 0).pos
    have hrange : List.range (b 0).val = 0 :: (List.range ((b 0).val - 1)).map (· + 1) := by
      have hsucc : (b 0).val = ((b 0).val - 1) + 1 := by omega
      conv_lhs => rw [hsucc]
      exact range_succ_eq_cons ((b 0).val - 1)
    conv_rhs => rw [hrange]
    rw [List.map_cons, List.flatMap_cons, List.map_map]
    congr 1
    congr 1
    refine List.map_congr_left fun k _ => ?_
    apply PNat.eq; simp only [Function.comp_apply, Nat.succPNat_coe, PNat.val_ofNat]; omega

/-- Initialize box digits `boxRegs j := 1` for all `j : Fin p` and set `hasBoxReg := 1`.
Writes ZERO memory. -/
@[expose] public def boxInitProg {p : ℕ} (boxRegs : Fin p → ℕ) (hasBoxReg : ℕ) : URAMStmt :=
  .seq (URAMStmt.seqList ((List.finRange p).map fun j => .instr (.nConst (boxRegs j) 1)))
    (.instr (.nConst hasBoxReg 1))

/-- Advance box odometer from index `idx` downward: increment `boxRegs ⟨idx, _⟩`; if `≤ b[idx]`
keep `hasBoxReg := 1`, else reset `boxRegs ⟨idx, _⟩ := 1` and carry to `idx - 1`.
Bounds `b[j]` live in `nMem B_box j`. Uses scratch `s0, s0 + 1`. Writes ZERO memory. -/
@[expose] public def boxAdvanceFrom {p : ℕ} (B_box : ℕ) (boxRegs : Fin p → ℕ)
    (hasBoxReg s0 : ℕ) : ℕ → URAMStmt
  | 0 =>
    if h : 0 < p then
      let j : Fin p := ⟨0, h⟩
      URAMStmt.seqList [
        .instr (.nConst s0 1),
        .instr (.nBin .add (boxRegs j) (boxRegs j) s0),
        .instr (.nConst s0 0),
        .instr (.nLoad (s0 + 1) B_box s0),
        .instr (.nBin .le s0 (boxRegs j) (s0 + 1)),
        .ifnz s0 .skip (.instr (.nConst hasBoxReg 0))
      ]
    else
      .instr (.nConst hasBoxReg 0)
  | idx + 1 =>
    if h : idx + 1 < p then
      let j : Fin p := ⟨idx + 1, h⟩
      URAMStmt.seqList [
        .instr (.nConst s0 1),
        .instr (.nBin .add (boxRegs j) (boxRegs j) s0),
        .instr (.nConst s0 (idx + 1)),
        .instr (.nLoad (s0 + 1) B_box s0),
        .instr (.nBin .le s0 (boxRegs j) (s0 + 1)),
        .ifnz s0 .skip
          (.seq (.instr (.nConst (boxRegs j) 1))
            (boxAdvanceFrom B_box boxRegs hasBoxReg s0 idx))
      ]
    else
      boxAdvanceFrom B_box boxRegs hasBoxReg s0 idx

/-- Top-level box advance program. -/
@[expose] public def boxAdvanceProg {p : ℕ} (B_box : ℕ) (boxRegs : Fin p → ℕ)
    (hasBoxReg s0 : ℕ) : URAMStmt :=
  if p = 0 then .instr (.nConst hasBoxReg 0)
  else boxAdvanceFrom B_box boxRegs hasBoxReg s0 (p - 1)

public theorem boxInitProg_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {p : ℕ} (boxRegs : Fin p → ℕ) (hasBoxReg : ℕ) :
    (boxInitProg boxRegs hasBoxReg).Valid ops :=
  ⟨URAMStmt.seqList_valid ops fun s hs => by rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; trivial,
    trivial⟩

public theorem boxAdvanceFrom_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {p : ℕ} (B_box : ℕ) (boxRegs : Fin p → ℕ) (hasBoxReg s0 idx : ℕ) :
    (boxAdvanceFrom B_box boxRegs hasBoxReg s0 idx).Valid ops := by
  induction idx with
  | zero =>
    unfold boxAdvanceFrom; split_ifs
    · refine URAMStmt.seqList_valid ops fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> repeat constructor
    · trivial
  | succ k ih =>
    unfold boxAdvanceFrom; split_ifs
    · refine URAMStmt.seqList_valid ops fun s hs => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact trivial
      exact ⟨trivial, ⟨trivial, ih⟩⟩
    · exact ih

public theorem boxAdvanceProg_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {p : ℕ} (B_box : ℕ) (boxRegs : Fin p → ℕ) (hasBoxReg s0 : ℕ) :
    (boxAdvanceProg B_box boxRegs hasBoxReg s0).Valid ops := by
  unfold boxAdvanceProg; split_ifs
  · trivial
  · exact boxAdvanceFrom_valid ops _ _ _ _ _

/-- Execution of `boxInitProg`: sets `boxRegs j := 1` and `hasBoxReg := 1` in `p + 1` steps. -/
public theorem boxInitProg_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {p : ℕ} (boxRegs : Fin p → ℕ) (hasBoxReg : ℕ)
    (hinj : Function.Injective boxRegs) (hdisj : ∀ j, boxRegs j ≠ hasBoxReg)
    (σ : URAMState K) :
    ∃ σ', URAMExec ops (boxInitProg boxRegs hasBoxReg) σ σ' (p + 1) ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ j : Fin p, σ'.nReg (boxRegs j) = 1) ∧
      σ'.nReg hasBoxReg = 1 ∧
      (∀ r, r ≠ hasBoxReg → (∀ j, r ≠ boxRegs j) → σ'.nReg r = σ.nReg r) := by
  have haux : ∀ (js : List (Fin p)), js.Nodup → ∀ s : URAMState K,
      ∃ s', URAMExec ops (URAMStmt.seqList (js.map fun j => .instr (.nConst (boxRegs j) 1)))
          s s' js.length ∧
        s'.nMem = s.nMem ∧ s'.kMem = s.kMem ∧ s'.kReg = s.kReg ∧
        (∀ j ∈ js, s'.nReg (boxRegs j) = 1) ∧
        (∀ r, (∀ j ∈ js, r ≠ boxRegs j) → s'.nReg r = s.nReg r) := by
    intro js hnd; induction js with
    | nil => intro s; exact ⟨s, .skip s, rfl, rfl, rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
    | cons j rest ih =>
      intro s
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      let s₁ := (URAMInstr.nConst (boxRegs j) 1).step ops s
      cases rest with
      | nil =>
        refine ⟨s₁, .instr _ _, rfl, rfl, rfl, ?_, ?_⟩
        · intro j' hj'; simp only [List.mem_singleton] at hj'; subst hj'
          simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq]
        · intro r hr; simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (hr j List.mem_cons_self)]
      | cons j₂ rs =>
        rcases ih hnd' s₁ with ⟨s₂, hex₂, hnm₂, hkm₂, hkr₂, hone₂, hfr₂⟩
        have hlen : 1 + (j₂ :: rs).length = (j :: j₂ :: rs).length := by simp; omega
        refine ⟨s₂, ?_, hnm₂, hkm₂, hkr₂, ?_, ?_⟩
        · change URAMExec ops (.seq (.instr (.nConst (boxRegs j) 1))
            (URAMStmt.seqList ((j₂ :: rs).map fun j' => .instr (.nConst (boxRegs j') 1)))) s s₂ _
          rw [← hlen]; exact .seq (.instr _ _) hex₂
        · intro j' hj'
          rcases List.mem_cons.mp hj' with rfl | hjr
          · rw [hfr₂ _ (fun j'' hj'' heq => by have hjeq := hinj heq; subst hjeq; exact hnot hj'')]
            simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq]
          · exact hone₂ j' hjr
        · intro r hr
          rw [hfr₂ r (fun j'' hj'' => hr j'' (List.mem_cons_of_mem j hj''))]
          simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (hr j List.mem_cons_self)]
  rcases haux (List.finRange p) (List.nodup_finRange p) σ with
    ⟨σ₁, hex₁, hnm₁, hkm₁, hkr₁, hone₁, hfr₁⟩
  rw [List.length_finRange] at hex₁
  let σ₂ := (URAMInstr.nConst hasBoxReg 1).step ops σ₁
  refine ⟨σ₂, .seq hex₁ (.instr _ _), hnm₁, hkm₁, hkr₁, ?_, ?_, ?_⟩
  · intro j
    simp [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne (hdisj j),
      hone₁ j (List.mem_finRange j)]
  · simp [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq]
  · intro r hrh hrb
    simp [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hrh,
      hfr₁ r (fun j _ => hrb j)]

/-- Helper describing the lexicographic successor of `t` inside `boxList b`. -/
private theorem boxSuffixFrom_tail {p : ℕ} (b t : Fin p → ℕ+)
    (hle : ∀ j : Fin p, (t j).val ≤ (b j).val) :
    (∀ j : Fin p, (t j).val = (b j).val) ∧ boxSuffixFrom b t = [t] ∨
    ∃ (k : Fin p) (t' : Fin p → ℕ+),
      (∀ j : Fin p, k.val < j.val → (t j).val = (b j).val) ∧
      (t k).val < (b k).val ∧
      (∀ j : Fin p, j.val < k.val → t' j = t j) ∧
      (t' k).val = (t k).val + 1 ∧
      (∀ j : Fin p, k.val < j.val → t' j = 1) ∧
      (∀ j : Fin p, (t' j).val ≤ (b j).val) ∧
      boxSuffixFrom b t = t :: boxSuffixFrom b t' := by
  induction p with
  | zero =>
    left; refine ⟨fun j => j.elim0, ?_⟩
    simp only [boxSuffixFrom]; congr 1; funext j; exact j.elim0
  | succ p ih =>
    rcases ih (fun j => b j.succ) (fun j => t j.succ) (fun j => hle j.succ) with
      ⟨hall, hsuff⟩ | ⟨k, t'_rest, hgt, hlt, hlt_eq, hk_inc, hgt_one, hle', hsuff⟩
    · by_cases h0 : (t 0).val = (b 0).val
      · left
        refine ⟨fun j => Fin.cases h0 hall j, ?_⟩
        simp only [boxSuffixFrom]
        have hsub : (b 0).val - (t 0).val = 0 := by omega
        rw [hsuff, hsub, List.range_zero, List.map_nil, List.flatMap_nil, List.append_nil,
          List.map_singleton]
        congr 1; funext j; cases j using Fin.cases <;> rfl
      · right
        have hlt0 : (t 0).val < (b 0).val := by have := hle 0; omega
        let t' : Fin (p + 1) → ℕ+ := Fin.cons ⟨(t 0).val + 1, Nat.succ_pos _⟩ (fun _ => 1)
        refine ⟨0, t', fun j hj => by
          cases j using Fin.cases with
          | zero => simp only [Fin.val_zero, lt_self_iff_false] at hj
          | succ i => exact hall i, hlt0, fun j hj => by simp only [Fin.val_zero] at hj; omega,
          rfl, fun j hj => by
            cases j using Fin.cases with
            | zero => simp only [Fin.val_zero, lt_self_iff_false] at hj
            | succ i => rfl,
          fun j => by
            cases j using Fin.cases with
            | zero => change (t 0).val + 1 ≤ (b 0).val; omega
            | succ i => exact (b i.succ).pos, ?_⟩
        simp only [boxSuffixFrom]
        rw [hsuff, List.map_singleton]
        have hcons_t : Fin.cons (t 0) (fun j => t j.succ) = t := by
          funext j; cases j using Fin.cases <;> rfl
        rw [hcons_t]
        have hpos_diff : 0 < (b 0).val - (t 0).val := by omega
        have hrange : List.range ((b 0).val - (t 0).val) =
            0 :: (List.range ((b 0).val - ((t 0).val + 1))).map (· + 1) := by
          have hsucc : (b 0).val - (t 0).val = ((b 0).val - ((t 0).val + 1)) + 1 := by omega
          conv_lhs => rw [hsucc]
          exact range_succ_eq_cons _
        conv_lhs => rw [hrange]
        rw [List.map_cons, List.flatMap_cons, List.singleton_append]
        congr 1
        have htail_t' : (fun j : Fin p => t' j.succ) = (fun _ => 1) := rfl
        have h0_t' : t' 0 = ⟨(t 0).val + 1, Nat.succ_pos _⟩ := rfl
        rw [htail_t', h0_t', boxSuffixFrom_ones]
        congr 1
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun r _ => ?_
        apply PNat.eq
        simp only [Function.comp_apply, Nat.succPNat_coe, PNat.mk_coe]; omega
    · right
      let t' : Fin (p + 1) → ℕ+ := Fin.cons (t 0) t'_rest
      refine ⟨k.succ, t', ?_, hlt, ?_, hk_inc, ?_, ?_, ?_⟩
      · intro j hj
        cases j using Fin.cases with
        | zero => simp only [Fin.val_zero, Fin.val_succ] at hj; omega
        | succ i => exact hgt i (by simp only [Fin.val_succ] at hj; omega)
      · intro j hj
        cases j using Fin.cases with
        | zero => rfl
        | succ i => exact hlt_eq i (by simp only [Fin.val_succ] at hj; omega)
      · intro j hj
        cases j using Fin.cases with
        | zero => simp only [Fin.val_zero, Fin.val_succ] at hj; omega
        | succ i => exact hgt_one i (by simp only [Fin.val_succ] at hj; omega)
      · intro j
        cases j using Fin.cases with
        | zero => exact hle 0
        | succ i => exact hle' i
      · simp only [boxSuffixFrom]
        rw [hsuff, List.map_cons, List.cons_append]
        have hcons_t : Fin.cons (t 0) (fun j => t j.succ) = t := by
          funext j; cases j using Fin.cases <;> rfl
        rw [hcons_t]
        rfl

/-- Exact specification of `boxAdvanceProg`: advances `boxRegs` to the lexicographic successor of
`t` (keeping `hasBoxReg = 1`) or sets `hasBoxReg = 0` when `t = b`, in `≤ 9 * p + 2` steps,
writing ZERO memory and preserving all registers outside `boxRegs ∪ {hasBoxReg, s0, s0 + 1}`. -/
public theorem boxAdvanceProg_exec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {p : ℕ} {B_box : ℕ} {boxRegs : Fin p → ℕ} {hasBoxReg s0 : ℕ}
    (hinj : Function.Injective boxRegs)
    (hdisj_has : ∀ j, boxRegs j ≠ hasBoxReg)
    (hdisj_s0 : ∀ j, boxRegs j ≠ s0 ∧ boxRegs j ≠ s0 + 1)
    (hhas_s0 : hasBoxReg ≠ s0 ∧ hasBoxReg ≠ s0 + 1)
    {σ : URAMState K} {b t : Fin p → ℕ+}
    (hb : ∀ j : Fin p, σ.nMem B_box j.val = (b j).val)
    (ht : ∀ j : Fin p, σ.nReg (boxRegs j) = (t j).val)
    (hhas : σ.nReg hasBoxReg = 1)
    (hle : ∀ j : Fin p, (t j).val ≤ (b j).val) :
    ∃ σ' t_steps,
      URAMExec ops (boxAdvanceProg B_box boxRegs hasBoxReg s0) σ σ' t_steps ∧
      t_steps ≤ 9 * p + 2 ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ r, r ≠ hasBoxReg → r ≠ s0 → r ≠ s0 + 1 → (∀ j, r ≠ boxRegs j) → σ'.nReg r = σ.nReg r) ∧
      ((boxSuffixFrom b t = [t] ∧ σ'.nReg hasBoxReg = 0) ∨
       (∃ t' : Fin p → ℕ+,
         (∀ j : Fin p, (t' j).val ≤ (b j).val) ∧
         (∀ j : Fin p, σ'.nReg (boxRegs j) = (t' j).val) ∧
         σ'.nReg hasBoxReg = 1 ∧
         boxSuffixFrom b t = t :: boxSuffixFrom b t')) := by
  by_cases hp0 : p = 0
  · subst hp0
    let σ' := (URAMInstr.nConst hasBoxReg 0).step ops σ
    refine ⟨σ', 1, by simp only [boxAdvanceProg, ↓reduceIte]; exact .instr _ _, by omega,
      rfl, rfl, rfl, ?_, Or.inl ⟨?_, by simp [σ', URAMInstr.step_eq, URAMState.setNReg_eq]⟩⟩
    · intro r hrh _ _ _; simp [σ', URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne hrh]
    · simp only [boxSuffixFrom]; congr 1; funext j; exact j.elim0
  · -- `p > 0`: run `boxAdvanceFrom` starting from `idx = p - 1`
    have haux : ∀ (idx : ℕ) (hidx : idx < p) (τ : URAMState K),
        τ.nMem = σ.nMem → τ.kMem = σ.kMem → τ.kReg = σ.kReg →
        τ.nReg hasBoxReg = 1 →
        (∀ j : Fin p, j.val ≤ idx → τ.nReg (boxRegs j) = (t j).val) →
        (∀ j : Fin p, idx < j.val → τ.nReg (boxRegs j) = 1) →
        (∀ j : Fin p, idx < j.val → (t j).val = (b j).val) →
        ∃ τ' ts,
          URAMExec ops (boxAdvanceFrom B_box boxRegs hasBoxReg s0 idx) τ τ' ts ∧
          ts ≤ 9 * (idx + 1) ∧
          τ'.nMem = σ.nMem ∧ τ'.kMem = σ.kMem ∧ τ'.kReg = σ.kReg ∧
          (∀ r, r ≠ hasBoxReg → r ≠ s0 → r ≠ s0 + 1 → (∀ j, r ≠ boxRegs j) → τ'.nReg r = τ.nReg r) ∧
          (((∀ j : Fin p, (t j).val = (b j).val) ∧ τ'.nReg hasBoxReg = 0) ∨
           (∃ (k : Fin p) (t' : Fin p → ℕ+),
             k.val ≤ idx ∧
             (∀ j : Fin p, k.val < j.val → (t j).val = (b j).val) ∧
             (t k).val < (b k).val ∧
             (∀ j : Fin p, j.val < k.val → t' j = t j) ∧
             (t' k).val = (t k).val + 1 ∧
             (∀ j : Fin p, k.val < j.val → t' j = 1) ∧
             (∀ j : Fin p, τ'.nReg (boxRegs j) = (t' j).val) ∧
             τ'.nReg hasBoxReg = 1)) := by
      intro idx
      induction idx with
      | zero =>
        intro hidx τ hnm hkm hkr hhas' hle_reg hgt_reg hgt_eq
        let j0 : Fin p := ⟨0, hidx⟩
        let τ₁ := (URAMInstr.nConst s0 1).step ops τ
        let τ₂ := (URAMInstr.nBin .add (boxRegs j0) (boxRegs j0) s0).step ops τ₁
        let τ₃ := (URAMInstr.nConst s0 0).step ops τ₂
        let τ₄ := (URAMInstr.nLoad (s0 + 1) B_box s0).step ops τ₃
        let τ₅ := (URAMInstr.nBin .le s0 (boxRegs j0) (s0 + 1)).step ops τ₄
        have hbox0 : τ₅.nReg (boxRegs j0) = (t j0).val + 1 := by
          simp [τ₅, τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
            Function.update_of_ne (hdisj_s0 j0).1, Function.update_of_ne (hdisj_s0 j0).2,
            hle_reg j0 le_rfl]
        have hs0_val : τ₅.nReg s0 = if (t j0).val + 1 ≤ (b j0).val then 1 else 0 := by
          have hb0 : τ₄.nReg (s0 + 1) = (b j0).val := by
            simp [τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hnm, ← hb j0, j0]
          have hbj : τ₄.nReg (boxRegs j0) = (t j0).val + 1 := by
            simp [τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
              Function.update_of_ne (hdisj_s0 j0).1, Function.update_of_ne (hdisj_s0 j0).2,
              hle_reg j0 le_rfl]
          simp [τ₅, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hbj, hb0]
        have hfr5 : ∀ r, r ≠ s0 → r ≠ s0 + 1 → r ≠ boxRegs j0 → τ₅.nReg r = τ.nReg r :=
          fun r h1 h2 h3 => by
            simp [τ₅, τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
        by_cases hlt0 : (t j0).val < (b j0).val
        · have hs0_ne : τ₅.nReg s0 ≠ 0 := by rw [hs0_val, ite_eq_left (by omega)]; omega
          let t' : Fin p → ℕ+ := fun j => if j = j0 then ⟨(t j0).val + 1, Nat.succ_pos _⟩ else 1
          refine ⟨τ₅, 6, ?_, by omega, hnm, hkm, hkr,
            fun r _ h1 h2 h3 => hfr5 r h1 h2 (h3 j0),
            Or.inr ⟨j0, t', le_rfl, fun j hj => hgt_eq j hj, hlt0,
              fun j hj => by simp only [j0] at hj; omega,
              by simp [t'],
              fun j hj => by
                simp [t', show j ≠ j0 by intro h; subst h; simp only [lt_self_iff_false] at hj],
              fun j => ?_, ?_⟩⟩
          · unfold boxAdvanceFrom; simp only [hidx, ↓reduceDIte]
            exact .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
              (.seq (.instr _ _) (.seq (.instr _ _) (.ifnz_true hs0_ne (.skip _))))))
          · by_cases hjeq : j = j0
            · subst hjeq; simp [t', hbox0]
            · simp only [t', hjeq, ↓reduceIte, PNat.val_ofNat]
              rw [hfr5 (boxRegs j) (hdisj_s0 j).1 (hdisj_s0 j).2 (fun h => hjeq (hinj h))]
              exact hgt_reg j (by have : j.val ≠ 0 := fun h => hjeq (Fin.ext h); omega)
          · rw [hfr5 hasBoxReg hhas_s0.1 hhas_s0.2 (hdisj_has j0).symm, hhas']
        · have heq0 : (t j0).val = (b j0).val := by have := hle j0; omega
          have hs0_0 : τ₅.nReg s0 = 0 := by rw [hs0_val, ite_eq_right (by omega)]
          let τ₆ := (URAMInstr.nConst hasBoxReg 0).step ops τ₅
          refine ⟨τ₆, 7, ?_, by omega, hnm, hkm, hkr, ?_, Or.inl ⟨?_, ?_⟩⟩
          · unfold boxAdvanceFrom; simp only [hidx, ↓reduceDIte]
            exact .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
              (.seq (.instr _ _) (.seq (.instr _ _) (.ifnz_false hs0_0 (.instr _ _))))))
          · intro r hrh h1 h2 h3
            simp [τ₆, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hrh,
              hfr5 r h1 h2 (h3 j0)]
          · intro j
            by_cases hj : j.val = 0
            · have : j = j0 := Fin.ext hj; subst this; exact heq0
            · exact hgt_eq j (by omega)
          · simp [τ₆, URAMInstr.step_eq, URAMState.setNReg_eq]
      | succ k ih =>
        intro hidx τ hnm hkm hkr hhas' hle_reg hgt_reg hgt_eq
        let jk : Fin p := ⟨k + 1, hidx⟩
        let τ₁ := (URAMInstr.nConst s0 1).step ops τ
        let τ₂ := (URAMInstr.nBin .add (boxRegs jk) (boxRegs jk) s0).step ops τ₁
        let τ₃ := (URAMInstr.nConst s0 (k + 1)).step ops τ₂
        let τ₄ := (URAMInstr.nLoad (s0 + 1) B_box s0).step ops τ₃
        let τ₅ := (URAMInstr.nBin .le s0 (boxRegs jk) (s0 + 1)).step ops τ₄
        have hboxk : τ₅.nReg (boxRegs jk) = (t jk).val + 1 := by
          simp [τ₅, τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
            Function.update_of_ne (hdisj_s0 jk).1, Function.update_of_ne (hdisj_s0 jk).2,
            hle_reg jk le_rfl]
        have hs0_val : τ₅.nReg s0 = if (t jk).val + 1 ≤ (b jk).val then 1 else 0 := by
          have hbk : τ₄.nReg (s0 + 1) = (b jk).val := by
            simp [τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hnm, ← hb jk, jk]
          have hbj : τ₄.nReg (boxRegs jk) = (t jk).val + 1 := by
            simp [τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
              Function.update_of_ne (hdisj_s0 jk).1, Function.update_of_ne (hdisj_s0 jk).2,
              hle_reg jk le_rfl]
          simp [τ₅, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, hbj, hbk]
        have hfr5 : ∀ r, r ≠ s0 → r ≠ s0 + 1 → r ≠ boxRegs jk → τ₅.nReg r = τ.nReg r :=
          fun r h1 h2 h3 => by
            simp [τ₅, τ₄, τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
        by_cases hltk : (t jk).val < (b jk).val
        · have hs0_ne : τ₅.nReg s0 ≠ 0 := by rw [hs0_val, ite_eq_left (by omega)]; omega
          let t' : Fin p → ℕ+ := fun j =>
            if j.val < k + 1 then t j
            else if j = jk then ⟨(t jk).val + 1, Nat.succ_pos _⟩
            else 1
          refine ⟨τ₅, 6, ?_, by omega, hnm, hkm, hkr,
            fun r _ h1 h2 h3 => hfr5 r h1 h2 (h3 jk),
            Or.inr ⟨jk, t', le_rfl, fun j hj => hgt_eq j hj, hltk,
              fun j hj => by
                simp only [t', show j.val < k + 1 by dsimp [jk] at hj; omega, ↓reduceIte],
              by
                simp only [t', show ¬ jk.val < k + 1 by dsimp [jk]; omega, ↓reduceIte, PNat.mk_coe],
              fun j hj => by
                simp only [t', show ¬ j.val < k + 1 by dsimp [jk] at hj; omega, ↓reduceIte,
                  show j ≠ jk by intro h; subst h; simp only [lt_self_iff_false] at hj],
              fun j => ?_, ?_⟩⟩
          · unfold boxAdvanceFrom; simp only [hidx, ↓reduceDIte]
            exact .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
              (.seq (.instr _ _) (.seq (.instr _ _) (.ifnz_true hs0_ne (.skip _))))))
          · by_cases hlt : j.val < k + 1
            · simp only [t', hlt, ↓reduceIte]
              have hne : j ≠ jk := fun h => by subst h; dsimp [jk] at hlt; omega
              rw [hfr5 (boxRegs j) (hdisj_s0 j).1 (hdisj_s0 j).2 (fun h => hne (hinj h))]
              exact hle_reg j (by omega)
            · by_cases hjeq : j = jk
              · cases hjeq; simp only [t', hlt, ↓reduceIte]; exact hboxk
              · simp only [t', hlt, hjeq, ↓reduceIte, PNat.val_ofNat]
                rw [hfr5 (boxRegs j) (hdisj_s0 j).1 (hdisj_s0 j).2 (fun h => hjeq (hinj h))]
                exact hgt_reg j (by have : j.val ≠ k + 1 := fun h => hjeq (Fin.ext h); omega)
          · rw [hfr5 hasBoxReg hhas_s0.1 hhas_s0.2 (hdisj_has jk).symm, hhas']
        · have heqk : (t jk).val = (b jk).val := by have := hle jk; omega
          have hs0_0 : τ₅.nReg s0 = 0 := by rw [hs0_val, ite_eq_right (by omega)]
          let τ₆ := (URAMInstr.nConst (boxRegs jk) 1).step ops τ₅
          have hhas6 : τ₆.nReg hasBoxReg = 1 := by
            simp [τ₆, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (hdisj_has jk).symm,
              hfr5 hasBoxReg hhas_s0.1 hhas_s0.2 (hdisj_has jk).symm, hhas']
          have hle6 : ∀ j : Fin p, j.val ≤ k → τ₆.nReg (boxRegs j) = (t j).val := fun j hj => by
            have hne : j ≠ jk := fun h => by subst h; dsimp [jk] at hj; omega
            simp [τ₆, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (fun h => hne (hinj h)),
              hfr5 (boxRegs j) (hdisj_s0 j).1 (hdisj_s0 j).2 (fun h => hne (hinj h)),
              hle_reg j (by omega)]
          have hgt6 : ∀ j : Fin p, k < j.val → τ₆.nReg (boxRegs j) = 1 := fun j hj => by
            by_cases hjeq : j = jk
            · subst hjeq; simp [τ₆, URAMInstr.step_eq, URAMState.setNReg_eq]
            · simp [τ₆, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne (fun h => hjeq (hinj h)),
                hfr5 (boxRegs j) (hdisj_s0 j).1 (hdisj_s0 j).2 (fun h => hjeq (hinj h)),
                hgt_reg j (by have : j.val ≠ k + 1 := fun h => hjeq (Fin.ext h); omega)]
          have hgteq6 : ∀ j : Fin p, k < j.val → (t j).val = (b j).val := fun j hj => by
            by_cases hjeq : j = jk
            · subst hjeq; exact heqk
            · exact hgt_eq j (by have : j.val ≠ k + 1 := fun h => hjeq (Fin.ext h); omega)
          rcases ih (by omega) τ₆ hnm hkm hkr hhas6 hle6 hgt6 hgteq6 with
            ⟨τ', ts', hex', hts', hnm', hkm', hkr', hfr', hres'⟩
          refine ⟨τ', 1 + (1 + (1 + (1 + (1 + ((1 + ts') + 1))))), ?_, by omega,
            hnm', hkm', hkr', ?_, ?_⟩
          · unfold boxAdvanceFrom; simp only [hidx, ↓reduceDIte]
            exact .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
              (.seq (.instr _ _) (.seq (.instr _ _) (.ifnz_false hs0_0 (.seq (.instr _ _) hex'))))))
          · intro r hrh h1 h2 h3
            rw [hfr' r hrh h1 h2 h3]
            simp [τ₆, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne (h3 jk),
              hfr5 r h1 h2 (h3 jk)]
          · rcases hres' with hdone | ⟨k', t', hk', h1, h2, h3, h4, h5, h6, h7⟩
            · exact Or.inl hdone
            · exact Or.inr ⟨k', t', by omega, h1, h2, h3, h4, h5, h6, h7⟩
    rcases haux (p - 1) (by omega) σ rfl rfl rfl hhas (fun j _ => ht j)
        (fun j hj => absurd j.isLt (by omega)) (fun j hj => absurd j.isLt (by omega)) with
      ⟨σ', ts, hex, hts, hnm, hkm, hkr, hfr, hres⟩
    refine ⟨σ', ts, by simp only [boxAdvanceProg, hp0, ↓reduceIte]; exact hex, by omega,
      hnm, hkm, hkr, hfr, ?_⟩
    rcases boxSuffixFrom_tail b t hle with
      ⟨hall, hsing⟩ | ⟨k0, t0, hgt0, hlt0, hlt_eq0, hk_inc0, hgt_one0, hle0, hsuff0⟩
    · rcases hres with ⟨_, h0⟩ | ⟨k, _, _, _, hlt, _, _, _, _, _⟩
      · exact Or.inl ⟨hsing, h0⟩
      · have := hall k; omega
    · rcases hres with ⟨hall, _⟩ | ⟨k, t', _, hgt, hlt, hlt_eq, hk_inc, hgt_one, hreg', hhas'⟩
      · have := hall k0; omega
      · -- Both `k` and `k0` are the rightmost index with `t j < b j`, hence `k = k0` and `t' = t0`!
        have hkeq : k = k0 := by
          apply Fin.ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h2
          · have := hgt k0 h1; omega
          · have := hgt0 k h2; omega
        subst hkeq
        have hteq : t' = t0 := funext fun j => by
          rcases lt_trichotomy j.val k.val with h1 | h2 | h3
          · rw [hlt_eq j h1, hlt_eq0 j h1]
          · have : j = k := Fin.ext h2; subst this; exact PNat.eq (hk_inc.trans hk_inc0.symm)
          · rw [hgt_one j h3, hgt_one0 j h3]
        subst hteq
        exact Or.inr ⟨t', hle0, hreg', hhas', hsuff0⟩

/-! ## 2. Cartesian-Product-with-Box Combinator (`prodBoxInit`, `prodBoxNext`) -/

/-- Register layout for composing an inner enumerator `A₁` (shifted by `shiftR` registers and
`shiftB` banks, with `B_box < shiftB`) with a `p`-dimensional inequality box and scalar weight `w`.
Register allocation `< shiftR`:
- `0 .. outAr - 1`: `outReg j = j`
- `outAr .. outAr + a₁ - 1`: `cur1Reg i = outAr + i`
- `outAr + a₁ .. outAr + a₁ + p - 1`: `boxReg i = outAr + a₁ + i`
- `doneReg = outAr + a₁ + p`
- `hasItemReg = outAr + a₁ + p + 1`
- `hasBoxReg = outAr + a₁ + p + 2`
- `s0 = outAr + a₁ + p + 3` (`s0, s0 + 1` scratch)
- `kReg`: `0 = outKReg`, `1 = cur1KReg`, `2 = boxWReg`
- `shiftR = outAr + a₁ + p + 6` (ensuring `shiftR ≥ 6` for `kReg` too). -/
public structure ProdBoxLayout (a₁ p outAr : ℕ) where
  /-- Maps each output coordinate to either the left stream `Fin a₁` or the box `Fin p`. -/
  mergePos : Fin outAr → Fin a₁ ⊕ Fin p
  /-- Base memory bank of the box iterator state. -/
  B_box : ℕ

namespace ProdBoxLayout

variable {a₁ p outAr : ℕ}

/-- Output coordinate `ℕ`-register for position `j`. -/
@[expose] public def outReg (_ : ProdBoxLayout a₁ p outAr) (j : Fin outAr) : ℕ := j.val
/-- Current left-stream item coordinate `ℕ`-register for position `i`. -/
@[expose] public def cur1Reg (_ : ProdBoxLayout a₁ p outAr) (i : Fin a₁) : ℕ := outAr + i.val
/-- Current box coordinate `ℕ`-register for position `i`. -/
@[expose] public def boxReg (_ : ProdBoxLayout a₁ p outAr) (i : Fin p) : ℕ := outAr + a₁ + i.val
/-- `ℕ`-register flag set to `1` once enumeration finishes. -/
@[expose] public def doneReg (_ : ProdBoxLayout a₁ p outAr) : ℕ := outAr + a₁ + p
/-- `ℕ`-register flag indicating a buffered item from the left stream. -/
@[expose] public def hasItemReg (_ : ProdBoxLayout a₁ p outAr) : ℕ := outAr + a₁ + p + 1
/-- `ℕ`-register flag indicating a remaining point in the box. -/
@[expose] public def hasBoxReg (_ : ProdBoxLayout a₁ p outAr) : ℕ := outAr + a₁ + p + 2
/-- Base scratch `ℕ`-register index. -/
@[expose] public def s0 (_ : ProdBoxLayout a₁ p outAr) : ℕ := outAr + a₁ + p + 3
/-- Register shift offset for embedding the left-stream sub-algorithm. -/
@[expose] public def shiftR (_ : ProdBoxLayout a₁ p outAr) : ℕ := outAr + a₁ + p + 6
/-- Output weight `K`-register index. -/
@[expose] public def outKReg (_ : ProdBoxLayout a₁ p outAr) : ℕ := 0
/-- Current left-stream item weight `K`-register index. -/
@[expose] public def cur1KReg (_ : ProdBoxLayout a₁ p outAr) : ℕ := 1
/-- Current box weight `K`-register index. -/
@[expose] public def boxWReg (_ : ProdBoxLayout a₁ p outAr) : ℕ := 2

/-- Pull the next element from shifted `A₁` into `(cur1Reg, cur1KReg)`; if `A₁` is done set
`hasItemReg := 0`, else set `hasItemReg := 1` and run `boxInitProg`. -/
@[expose] public def pullNextItem (L : ProdBoxLayout a₁ p outAr) (a1Next : URAMStmt)
    (a1DoneReg : ℕ) (a1OutRegs : Fin a₁ → ℕ) (a1OutKReg : ℕ) (shiftB : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    a1Next.shift L.shiftR shiftB,
    .ifnz (a1DoneReg + L.shiftR)
      (.instr (.nConst L.hasItemReg 0))
      (URAMStmt.seqList [
        .instr (.nConst L.hasItemReg 1),
        URAMStmt.seqList ((List.finRange a₁).map fun i =>
          .instr (.nCopy (L.cur1Reg i) (a1OutRegs i + L.shiftR))),
        .instr (.kCopy L.cur1KReg (a1OutKReg + L.shiftR)),
        boxInitProg L.boxReg L.hasBoxReg
      ])
  ]

/-- Initialize the product iterator: load `w := kMem B_box 0`; if `w = 0` set `hasItemReg := 0`,
else call `pullNextItem`. -/
@[expose] public def initProg (L : ProdBoxLayout a₁ p outAr) (a1Next : URAMStmt) (a1DoneReg : ℕ)
    (a1OutRegs : Fin a₁ → ℕ) (a1OutKReg : ℕ) (shiftB : ℕ) : URAMStmt :=
  URAMStmt.seqList [
    .instr (.nConst L.s0 0),
    .instr (.kLoad L.boxWReg L.B_box L.s0),
    .instr (.kIsZero L.s0 L.boxWReg),
    .ifnz L.s0
      (.instr (.nConst L.hasItemReg 0))
      (L.pullNextItem a1Next a1DoneReg a1OutRegs a1OutKReg shiftB)
  ]

/-- Emit merged tuple `(merge cur1Reg boxReg, cur1KReg * boxWReg)` and advance `(box, A₁)`. -/
@[expose] public def nextProg (L : ProdBoxLayout a₁ p outAr) (a1Next : URAMStmt) (a1DoneReg : ℕ)
    (a1OutRegs : Fin a₁ → ℕ) (a1OutKReg : ℕ) (shiftB : ℕ) : URAMStmt :=
  .ifnz L.hasItemReg
    (URAMStmt.seqList [
      .instr (.nConst L.doneReg 0),
      URAMStmt.seqList ((List.finRange outAr).map fun j =>
        match L.mergePos j with
        | .inl i => .instr (.nCopy (L.outReg j) (L.cur1Reg i))
        | .inr i => .instr (.nCopy (L.outReg j) (L.boxReg i))),
      .instr (.kMul L.outKReg L.cur1KReg L.boxWReg),
      boxAdvanceProg L.B_box L.boxReg L.hasBoxReg L.s0,
      .ifnz L.hasBoxReg .skip (L.pullNextItem a1Next a1DoneReg a1OutRegs a1OutKReg shiftB)
    ])
    (.instr (.nConst L.doneReg 1))

public theorem pullNextItem_valid (L : ProdBoxLayout a₁ p outAr) {K : Type*} [CommSemiring K]
    (ops : URAMOps K) {a1Next : URAMStmt} (hv : a1Next.Valid ops) (a1DoneReg : ℕ)
    (a1OutRegs : Fin a₁ → ℕ) (a1OutKReg shiftB : ℕ) :
    (L.pullNextItem a1Next a1DoneReg a1OutRegs a1OutKReg shiftB).Valid ops :=
  URAMStmt.seqList_valid ops fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact URAMStmt.shift_valid _ _ hv
    · refine ⟨trivial, URAMStmt.seqList_valid ops fun t ht => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · trivial
      · exact URAMStmt.seqList_valid ops fun u hu => by
          rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; trivial
      · trivial
      · exact boxInitProg_valid ops _ _

public theorem initProg_valid (L : ProdBoxLayout a₁ p outAr) {K : Type*} [CommSemiring K]
    (ops : URAMOps K) {a1Next : URAMStmt} (hv : a1Next.Valid ops) (a1DoneReg : ℕ)
    (a1OutRegs : Fin a₁ → ℕ) (a1OutKReg shiftB : ℕ) :
    (L.initProg a1Next a1DoneReg a1OutRegs a1OutKReg shiftB).Valid ops :=
  URAMStmt.seqList_valid ops fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · exact ⟨trivial, L.pullNextItem_valid ops hv _ _ _ _⟩

public theorem nextProg_valid (L : ProdBoxLayout a₁ p outAr) {K : Type*} [CommSemiring K]
    (ops : URAMOps K) {a1Next : URAMStmt} (hv : a1Next.Valid ops) (a1DoneReg : ℕ)
    (a1OutRegs : Fin a₁ → ℕ) (a1OutKReg shiftB : ℕ) :
    (L.nextProg a1Next a1DoneReg a1OutRegs a1OutKReg shiftB).Valid ops :=
  ⟨URAMStmt.seqList_valid ops fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact URAMStmt.seqList_valid ops fun t ht => by
        rcases List.mem_map.mp ht with ⟨j, _, rfl⟩; cases L.mergePos j <;> trivial
    · trivial
    · exact boxAdvanceProg_valid ops _ _ _ _
    · exact ⟨trivial, L.pullNextItem_valid ops hv _ _ _ _⟩, trivial⟩

/-- Execute a list of `nCopy` instructions into distinct destination registers. -/
private theorem exec_nCopy_list {K : Type*} [CommSemiring K] (ops : URAMOps K)
    (pairs : List (ℕ × ℕ)) (hnd : (pairs.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2) (σ : URAMState K) :
    ∃ σ', URAMExec ops (URAMStmt.seqList (pairs.map fun p => .instr (.nCopy p.1 p.2)))
        σ σ' pairs.length ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      (∀ p ∈ pairs, σ'.nReg p.1 = σ.nReg p.2) ∧
      (∀ r, (∀ p ∈ pairs, r ≠ p.1) → σ'.nReg r = σ.nReg r) := by
  induction pairs generalizing σ with
  | nil => exact ⟨σ, .skip σ, rfl, rfl, rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
  | cons p rest ih =>
    rcases p with ⟨dst, src⟩
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    let σ₁ := (URAMInstr.nCopy dst src).step ops σ
    cases rest with
    | nil =>
      refine ⟨σ₁, .instr _ _, rfl, rfl, rfl, ?_, ?_⟩
      · intro q hq; simp only [List.mem_singleton] at hq; subst hq
        simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]
      · intro r hr; simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (hr (dst, src) List.mem_cons_self)]
    | cons p₂ rs =>
      rcases ih hnd' (fun a ha b hb =>
          hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) σ₁ with
        ⟨σ₂, hex₂, hnm₂, hkm₂, hkr₂, hcp₂, hfr₂⟩
      have hlen : 1 + (p₂ :: rs).length = ((dst, src) :: p₂ :: rs).length := by simp; omega
      refine ⟨σ₂, ?_, hnm₂, hkm₂, hkr₂, ?_, ?_⟩
      · change URAMExec ops (.seq (.instr (.nCopy dst src))
          (URAMStmt.seqList ((p₂ :: rs).map fun q => .instr (.nCopy q.1 q.2)))) σ σ₂ _
        rw [← hlen]; exact .seq (.instr _ _) hex₂
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqr
        · rw [hfr₂ dst (fun q' hq' heq => hnot (List.mem_map.mpr ⟨q', hq', heq.symm⟩))]
          simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]
        · rw [hcp₂ q hqr]
          have hne : q.2 ≠ dst := (hdisj (dst, src) List.mem_cons_self q
            (List.mem_cons_of_mem _ hqr)).symm
          simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hne]
      · intro r hr
        rw [hfr₂ r (fun q hq => hr q (List.mem_cons_of_mem _ hq))]
        simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (hr (dst, src) List.mem_cons_self)]

/-- Merge a `(t₁, t₂)` pair according to `L.mergePos`. -/
@[expose] public def mergeTuple (L : ProdBoxLayout a₁ p outAr)
    (t₁ : Fin a₁ → ℕ+) (t₂ : Fin p → ℕ+) : Fin outAr → ℕ+ :=
  fun j => match L.mergePos j with | .inl i => t₁ i | .inr i => t₂ i

/-- **Main Specification of `ProdBoxLayout`**: given an inner `EnumTrace` producing `outs₁` with
delay `D₁` on state `τ` (spliced at `(L.shiftR, shiftB)` over a background state `σ_bg` whose bank
`L.B_box < shiftB` stores bounds `b : Fin p → ℕ+` and scalar weight `w : K`), `L.initProg` +
`L.nextProg` enumerates the exact Cartesian product `outs₁ × boxList b` scaled by `w` (or `[]` if
`w = 0`) with delay `D₁ + outAr + a₁ + 10 * p + 12`! -/
public theorem prodBox_spec (L : ProdBoxLayout a₁ p outAr) {K : Type*} [CommSemiring K]
    (ops : URAMOps K)
    {a1Next : URAMStmt} {a1DoneReg : ℕ} {a1OutRegs : Fin a₁ → ℕ} {a1OutKReg shiftB D₁ : ℕ}
    (hB : L.B_box < shiftB)
    {σ_bg τ₀ : URAMState K} {outs₁ : List ((Fin a₁ → ℕ+) × K)}
    (htr : EnumTrace ops a1Next a1DoneReg a1OutRegs a1OutKReg D₁ τ₀ outs₁)
    {b : Fin p → ℕ+} {w : K}
    (hb : ∀ j : Fin p, σ_bg.nMem L.B_box j.val = (b j).val)
    (hw : σ_bg.kMem L.B_box 0 = w) :
    let delay := D₁ + outAr + a₁ + 10 * p + 12
    let prodOuts : List ((Fin outAr → ℕ+) × K) :=
      @ite _ (w = 0) (Classical.propDecidable _) []
        (outs₁.flatMap fun p₁ => (boxList b).map fun t₂ => (L.mergeTuple p₁.1 t₂, p₁.2 * w))
    ∃ σ_init t_init,
      URAMExec ops (L.initProg a1Next a1DoneReg a1OutRegs a1OutKReg shiftB)
        (σ_bg.spliceShift L.shiftR shiftB τ₀) σ_init t_init ∧
      t_init ≤ D₁ + a₁ + p + 10 ∧
      EnumTrace ops (L.nextProg a1Next a1DoneReg a1OutRegs a1OutKReg shiftB)
        L.doneReg L.outReg L.outKReg delay σ_init prodOuts := by
  classical
  intro delay prodOuts
  have hsplice_nMem_lt : ∀ (s τ : URAMState K) (b' : ℕ), b' < shiftB →
      (s.spliceShift L.shiftR shiftB τ).nMem b' = s.nMem b' := fun s τ b' hb' => by
    funext a; simp [URAMState.spliceShift_eq, hb']
  have hsplice_kMem_lt : ∀ (s τ : URAMState K) (b' : ℕ), b' < shiftB →
      (s.spliceShift L.shiftR shiftB τ).kMem b' = s.kMem b' := fun s τ b' hb' => by
    funext a; simp [URAMState.spliceShift_eq, hb']
  have hsplice_nReg_lt : ∀ (s τ : URAMState K) (r : ℕ), r < L.shiftR →
      (s.spliceShift L.shiftR shiftB τ).nReg r = s.nReg r := fun s τ r hr => by
    simp [URAMState.spliceShift_eq, hr]
  have hsplice_kReg_lt : ∀ (s τ : URAMState K) (r : ℕ), r < L.shiftR →
      (s.spliceShift L.shiftR shiftB τ).kReg r = s.kReg r := fun s τ r hr => by
    simp [URAMState.spliceShift_eq, hr]
  have hsplice_nReg_add : ∀ (s τ : URAMState K) (r : ℕ),
      (s.spliceShift L.shiftR shiftB τ).nReg (r + L.shiftR) = τ.nReg r := fun s τ r => by
    simp [URAMState.spliceShift_eq, show ¬ r + L.shiftR < L.shiftR by omega]
  have hsplice_kReg_add : ∀ (s τ : URAMState K) (r : ℕ),
      (s.spliceShift L.shiftR shiftB τ).kReg (r + L.shiftR) = τ.kReg r := fun s τ r => by
    simp [URAMState.spliceShift_eq, show ¬ r + L.shiftR < L.shiftR by omega]
  -- Helper: execute `pullNextItem` on `s.spliceShift L.shiftR shiftB τ`
  have hpull : ∀ (s τ : URAMState K) (l : List ((Fin a₁ → ℕ+) × K)),
      EnumTrace ops a1Next a1DoneReg a1OutRegs a1OutKReg D₁ τ l →
      (∀ j : Fin p, s.nMem L.B_box j.val = (b j).val) →
      s.kReg L.boxWReg = w →
      ∃ (s' τ' : URAMState K) (t : ℕ),
        URAMExec ops (L.pullNextItem a1Next a1DoneReg a1OutRegs a1OutKReg shiftB)
          (s.spliceShift L.shiftR shiftB τ) (s'.spliceShift L.shiftR shiftB τ') t ∧
        t ≤ D₁ + a₁ + p + 5 ∧
        s'.nMem = s.nMem ∧ s'.kMem = s.kMem ∧
        s'.kReg L.boxWReg = w ∧
        s'.kReg L.outKReg = s.kReg L.outKReg ∧
        s'.nReg L.doneReg = s.nReg L.doneReg ∧
        (∀ j : Fin outAr, s'.nReg (L.outReg j) = s.nReg (L.outReg j)) ∧
        (match l with
        | [] => s'.nReg L.hasItemReg = 0
        | (t₁, k₁) :: rest =>
          s'.nReg L.hasItemReg = 1 ∧
          s'.nReg L.hasBoxReg = 1 ∧
          (∀ i : Fin a₁, s'.nReg (L.cur1Reg i) = (t₁ i).val) ∧
          s'.kReg L.cur1KReg = k₁ ∧
          (∀ i : Fin p, s'.nReg (L.boxReg i) = 1) ∧
          EnumTrace ops a1Next a1DoneReg a1OutRegs a1OutKReg D₁ τ' rest) := by
    intro s τ l htr' hb_s hw_s
    cases htr' with
    | @stop _ τ₁ t₁ hex₁ ht₁ hdone₁ =>
      have hex₁' := hex₁.shift L.shiftR shiftB s
      have hdone₁' : (s.spliceShift L.shiftR shiftB τ₁).nReg (a1DoneReg + L.shiftR) ≠ 0 := by
        rw [hsplice_nReg_add]; exact hdone₁
      let s' := s.setNReg L.hasItemReg 0
      have hstep : (URAMInstr.nConst L.hasItemReg 0).step ops (s.spliceShift L.shiftR shiftB τ₁) =
          s'.spliceShift L.shiftR shiftB τ₁ := by
        ext r
        · simp only [URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.spliceShift_eq, s']
          by_cases hr : r = L.hasItemReg
          · subst hr; simp [show L.hasItemReg < L.shiftR by unfold hasItemReg shiftR; omega]
          · by_cases hlt : r < L.shiftR <;> simp [hr, hlt]
        · rfl
        · rfl
        · rfl
      refine ⟨s', τ₁, t₁ + (1 + 1), .seq hex₁' (.ifnz_true hdone₁' (hstep ▸ .instr _ _)),
        by omega, rfl, rfl, hw_s, rfl, ?_, ?_, ?_⟩
      · simp [s', URAMState.setNReg_eq, Function.update_of_ne (show L.doneReg ≠ L.hasItemReg by
          unfold doneReg hasItemReg; omega)]
      · intro j; simp [s', URAMState.setNReg_eq,
        Function.update_of_ne (show L.outReg j ≠ L.hasItemReg
          by unfold outReg hasItemReg; omega)]
      · simp [s', URAMState.setNReg_eq]
    | @emit _ τ₁ t₁ rest hex₁ ht₁ hnot₁ hpos₁ hrest₁ =>
      have hex₁' := hex₁.shift L.shiftR shiftB s
      have hnot₁' : (s.spliceShift L.shiftR shiftB τ₁).nReg (a1DoneReg + L.shiftR) = 0 := by
        rw [hsplice_nReg_add]; exact hnot₁
      let σ₁ := (URAMInstr.nConst L.hasItemReg 1).step ops (s.spliceShift L.shiftR shiftB τ₁)
      let pairs := (List.finRange a₁).map fun i => (L.cur1Reg i, a1OutRegs i + L.shiftR)
      have hnd_p : (pairs.map Prod.fst).Nodup := by
        rw [List.map_map]
        exact List.Nodup.map
          (fun i₁ i₂ h => Fin.ext (by dsimp only [Function.comp_apply, cur1Reg] at h; omega))
          (List.nodup_finRange a₁)
      have hdisj_p : ∀ p' ∈ pairs, ∀ q' ∈ pairs, p'.1 ≠ q'.2 := fun p' hp' q' hq' => by
        rcases List.mem_map.mp hp' with ⟨i₁, _, rfl⟩
        rcases List.mem_map.mp hq' with ⟨i₂, _, rfl⟩
        unfold cur1Reg shiftR; omega
      have hmap_eq : pairs.map (fun q => URAMStmt.instr (.nCopy q.1 q.2)) =
          (List.finRange a₁).map
            (fun i => URAMStmt.instr (.nCopy (L.cur1Reg i) (a1OutRegs i + L.shiftR))) := by
        simp [pairs, List.map_map]
      rcases exec_nCopy_list ops pairs hnd_p hdisj_p σ₁ with
        ⟨σ₂, hex₂, hnm₂, hkm₂, hkr₂, hcp₂, hfr₂⟩
      let σ₃ := (URAMInstr.kCopy L.cur1KReg (a1OutKReg + L.shiftR)).step ops σ₂
      rcases boxInitProg_exec ops L.boxReg L.hasBoxReg
          (fun i₁ i₂ h => Fin.ext (by unfold boxReg at h; omega))
          (fun i => by unfold boxReg hasBoxReg; omega) σ₃ with
        ⟨σ₄, hex₄, hnm₄, hkm₄, hkr₄, hbox₄, hhasB₄, hfr₄⟩
      -- Notice `σ₄` only modified registers `< L.shiftR` and ZERO memory!
      have hσ₄_eq : σ₄ = { s with
          nReg := fun r => if r < L.shiftR then σ₄.nReg r else s.nReg r,
          kReg := fun r => if r < L.shiftR then σ₄.kReg r else s.kReg r }.spliceShift
            L.shiftR shiftB τ₁ := by
        ext r
        · simp only [URAMState.spliceShift_eq]
          split_ifs with hr
          · rfl
          · have h4 : σ₄.nReg r = σ₃.nReg r := hfr₄ r
              (by unfold hasBoxReg; unfold shiftR at hr; omega)
              (fun j => by unfold boxReg; unfold shiftR at hr; omega)
            have h2 : σ₂.nReg r = σ₁.nReg r := hfr₂ r (fun q hq => by
              rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
              unfold cur1Reg; unfold shiftR at hr; omega)
            have h1 : σ₁.nReg r = (s.spliceShift L.shiftR shiftB τ₁).nReg r := by
              simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne (show r ≠ L.hasItemReg by
                  unfold hasItemReg; unfold shiftR at hr; omega)]
            rw [h4, show σ₃.nReg r = σ₂.nReg r from rfl, h2, h1]
            simp [URAMState.spliceShift_eq, hr]
        · simp only [URAMState.spliceShift_eq]
          split_ifs with hr
          · rfl
          · rw [hkr₄]
            simp only [σ₃, URAMInstr.step_eq, URAMState.setKReg_eq,
              Function.update_of_ne (show r ≠ L.cur1KReg by
                unfold cur1KReg; unfold shiftR at hr; omega), hkr₂]
            simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.spliceShift_eq, hr]
        · rw [hnm₄, show σ₃.nMem = σ₂.nMem from rfl, hnm₂]; rfl
        · rw [hkm₄, show σ₃.kMem = σ₂.kMem from rfl, hkm₂]; rfl
      let s' : URAMState K := { s with
        nReg := fun r => if r < L.shiftR then σ₄.nReg r else s.nReg r,
        kReg := fun r => if r < L.shiftR then σ₄.kReg r else s.kReg r }
      have hlen_p : pairs.length = a₁ := by simp [pairs]
      have hexPull : URAMExec ops (L.pullNextItem a1Next a1DoneReg a1OutRegs a1OutKReg shiftB)
          (s.spliceShift L.shiftR shiftB τ) (s'.spliceShift L.shiftR shiftB τ₁)
          (t₁ + ((1 + (pairs.length + (1 + (p + 1)))) + 1)) := by
        rw [← hσ₄_eq]
        exact .seq hex₁' (.ifnz_false hnot₁'
          (.seq (.instr _ _) (.seq (hmap_eq ▸ hex₂) (.seq (.instr _ _) hex₄))))
      refine ⟨s', τ₁, _, hexPull, by omega, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrest₁⟩
      · simp only [s', show L.boxWReg < L.shiftR by unfold boxWReg shiftR; omega, ↓reduceIte, hkr₄]
        simp [σ₃, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show L.boxWReg ≠ L.cur1KReg by unfold boxWReg cur1KReg; omega),
          hkr₂, σ₁, hsplice_kReg_lt _ _ L.boxWReg (by unfold boxWReg shiftR; omega), hw_s]
      · simp only [s', show L.outKReg < L.shiftR by unfold outKReg shiftR; omega, ↓reduceIte, hkr₄]
        simp [σ₃, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show L.outKReg ≠ L.cur1KReg by unfold outKReg cur1KReg; omega),
          hkr₂, σ₁, hsplice_kReg_lt _ _ L.outKReg (by unfold outKReg shiftR; omega)]
      · simp only [s', show L.doneReg < L.shiftR by unfold doneReg shiftR; omega, ↓reduceIte]
        rw [hfr₄ L.doneReg (by unfold doneReg hasBoxReg; omega)
          (fun j => by unfold doneReg boxReg; omega)]
        rw [show σ₃.nReg L.doneReg = σ₂.nReg L.doneReg from rfl, hfr₂ L.doneReg (fun q hq => by
          rcases List.mem_map.mp hq with ⟨i, _, rfl⟩; unfold doneReg cur1Reg; omega)]
        simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show L.doneReg ≠ L.hasItemReg by unfold doneReg hasItemReg; omega),
          hsplice_nReg_lt _ _ L.doneReg (by unfold doneReg shiftR; omega)]
      · intro j
        simp only [s', show L.outReg j < L.shiftR by unfold outReg shiftR; omega, ↓reduceIte]
        rw [hfr₄ (L.outReg j) (by unfold outReg hasBoxReg; omega)
          (fun i => by unfold outReg boxReg; omega)]
        rw [show σ₃.nReg (L.outReg j) = σ₂.nReg (L.outReg j) from rfl,
          hfr₂ (L.outReg j) (fun q hq => by
            rcases List.mem_map.mp hq with ⟨i, _, rfl⟩; unfold outReg cur1Reg; omega)]
        simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show L.outReg j ≠ L.hasItemReg by unfold outReg hasItemReg; omega),
          hsplice_nReg_lt _ _ (L.outReg j) (by unfold outReg shiftR; omega)]
      · simp only [s', show L.hasItemReg < L.shiftR by unfold hasItemReg shiftR; omega, ↓reduceIte]
        rw [hfr₄ L.hasItemReg (by unfold hasItemReg hasBoxReg; omega)
          (fun i => by unfold hasItemReg boxReg; omega)]
        rw [show σ₃.nReg L.hasItemReg = σ₂.nReg L.hasItemReg from rfl,
          hfr₂ L.hasItemReg (fun q hq => by
            rcases List.mem_map.mp hq with ⟨i, _, rfl⟩; unfold hasItemReg cur1Reg; omega)]
        simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]
      · simp only [s', show L.hasBoxReg < L.shiftR by unfold hasBoxReg shiftR; omega,
          ↓reduceIte, hhasB₄]
      · intro i
        simp only [s', show L.cur1Reg i < L.shiftR by unfold cur1Reg shiftR; omega, ↓reduceIte]
        rw [hfr₄ (L.cur1Reg i) (by unfold cur1Reg hasBoxReg; omega)
          (fun j => by unfold cur1Reg boxReg; omega)]
        rw [show σ₃.nReg (L.cur1Reg i) = σ₂.nReg (L.cur1Reg i) from rfl]
        have hm : (L.cur1Reg i, a1OutRegs i + L.shiftR) ∈ pairs :=
          List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
        rw [hcp₂ _ hm]
        simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show a1OutRegs i + L.shiftR ≠ L.hasItemReg by
            unfold hasItemReg shiftR; omega), hsplice_nReg_add]
      · simp only [s', show L.cur1KReg < L.shiftR by unfold cur1KReg shiftR; omega,
          ↓reduceIte, hkr₄]
        simp [σ₃, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setNReg_eq, hkr₂, σ₁,
          hsplice_kReg_add]
      · intro i
        simp only [s', show L.boxReg i < L.shiftR by unfold boxReg shiftR; omega,
          ↓reduceIte, hbox₄ i]
  -- Step 1: Execute `initProg`
  let σ₀ := σ_bg.spliceShift L.shiftR shiftB τ₀
  let σ₁ := (URAMInstr.nConst L.s0 0).step ops σ₀
  let σ₂ := (URAMInstr.kLoad L.boxWReg L.B_box L.s0).step ops σ₁
  let σ₃ := (URAMInstr.kIsZero L.s0 L.boxWReg).step ops σ₂
  have hbw : σ₂.kReg L.boxWReg = w := by
    simp [σ₂, σ₁, σ₀, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setNReg_eq,
      hsplice_kMem_lt _ _ L.B_box hB, hw]
  have hs3_eq : σ₃ = ((σ_bg.setNReg L.s0 (if w = 0 then 1 else 0)).setKReg L.boxWReg w).spliceShift
      L.shiftR shiftB τ₀ := by
    ext r
    · simp only [σ₃, σ₂, σ₁, σ₀, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
        URAMState.spliceShift_eq, hB, ↓reduceIte, Function.update_self, hw]
      by_cases hr : r = L.s0
      · subst hr; simp [show L.s0 < L.shiftR by unfold s0 shiftR; omega]
      · by_cases hlt : r < L.shiftR <;> simp [hr, hlt]
    · simp only [σ₃, σ₂, σ₁, σ₀, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
        URAMState.spliceShift_eq, hB, ↓reduceIte, Function.update_self, hw]
      by_cases hr : r = L.boxWReg
      · subst hr; simp [show L.boxWReg < L.shiftR by unfold boxWReg shiftR; omega]
      · by_cases hlt : r < L.shiftR <;> simp [hr, hlt]
    · rfl
    · rfl
  by_cases hw0 : w = 0
  · have hs0_ne : σ₃.nReg L.s0 ≠ 0 := by
      rw [hs3_eq, hsplice_nReg_lt _ _ L.s0 (by unfold s0 shiftR; omega)]
      simp [URAMState.setKReg_eq, URAMState.setNReg_eq, hw0]
    let σ₄ := (URAMInstr.nConst L.hasItemReg 0).step ops σ₃
    have hhas0 : σ₄.nReg L.hasItemReg = 0 := by simp [σ₄, URAMInstr.step_eq, URAMState.setNReg_eq]
    refine ⟨σ₄, 5, .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
      (.ifnz_true hs0_ne (.instr _ _)))), by omega, ?_⟩
    simp only [prodOuts, hw0, ↓reduceIte]
    exact .stop (.ifnz_false hhas0 (.instr _ _)) (by unfold delay; omega)
      (by simp [URAMInstr.step_eq, URAMState.setNReg_eq])
  · have hs0_0 : σ₃.nReg L.s0 = 0 := by
      rw [hs3_eq, hsplice_nReg_lt _ _ L.s0 (by unfold s0 shiftR; omega)]
      simp [URAMState.setKReg_eq, URAMState.setNReg_eq, hw0]
    let s₃ := (σ_bg.setNReg L.s0 (if w = 0 then 1 else 0)).setKReg L.boxWReg w
    rcases hpull s₃ τ₀ outs₁ htr hb (by simp [s₃, URAMState.setKReg_eq]) with
      ⟨s_init, τ_init, t_pull, hex_pull, ht_pull, hnm_i, hkm_i, hbw_i, _, _, _, hres_i⟩
    refine ⟨s_init.spliceShift L.shiftR shiftB τ_init, _,
      .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
        (.ifnz_false hs0_0 (hs3_eq ▸ hex_pull)))), by omega, ?_⟩
    simp only [prodOuts, hw0, ↓reduceIte]
    -- Step 2: Induct over `outs₁` and then over `boxSuffixFrom b t₂`!
    have houter : ∀ (l : List ((Fin a₁ → ℕ+) × K)) (s τ : URAMState K),
        (∀ j : Fin p, s.nMem L.B_box j.val = (b j).val) →
        s.kReg L.boxWReg = w →
        (match l with
        | [] => s.nReg L.hasItemReg = 0
        | (t₁, k₁) :: rest =>
          s.nReg L.hasItemReg = 1 ∧
          s.nReg L.hasBoxReg = 1 ∧
          (∀ i : Fin a₁, s.nReg (L.cur1Reg i) = (t₁ i).val) ∧
          s.kReg L.cur1KReg = k₁ ∧
          (∀ i : Fin p, s.nReg (L.boxReg i) = 1) ∧
          EnumTrace ops a1Next a1DoneReg a1OutRegs a1OutKReg D₁ τ rest) →
        EnumTrace ops (L.nextProg a1Next a1DoneReg a1OutRegs a1OutKReg shiftB)
          L.doneReg L.outReg L.outKReg delay (s.spliceShift L.shiftR shiftB τ)
          (l.flatMap fun p₁ => (boxList b).map fun t₂ => (L.mergeTuple p₁.1 t₂, p₁.2 * w)) := by
      intro l
      induction l with
      | nil =>
        intro s τ _ _ hhas0
        have h0 : (s.spliceShift L.shiftR shiftB τ).nReg L.hasItemReg = 0 := by
          rw [hsplice_nReg_lt _ _ L.hasItemReg (by unfold hasItemReg shiftR; omega)]; exact hhas0
        exact .stop (.ifnz_false h0 (.instr _ _)) (by unfold delay; omega)
          (by simp [URAMInstr.step_eq, URAMState.setNReg_eq])
      | cons p₁ rest ih_outer =>
        rcases p₁ with ⟨t₁, k₁⟩
        intro s τ hb_s hw_s ⟨hhi, hhb, hcur1, hk1, hbox1, hrest_tr⟩
        rw [List.flatMap_cons]
        -- Inner induction over the length of `boxSuffixFrom b t₂`
        have hinner : ∀ (n : ℕ) (t₂ : Fin p → ℕ+) (s_c : URAMState K),
            (boxSuffixFrom b t₂).length = n →
            (∀ j : Fin p, (t₂ j).val ≤ (b j).val) →
            (∀ j : Fin p, s_c.nMem L.B_box j.val = (b j).val) →
            s_c.kReg L.boxWReg = w →
            s_c.nReg L.hasItemReg = 1 →
            s_c.nReg L.hasBoxReg = 1 →
            (∀ i : Fin a₁, s_c.nReg (L.cur1Reg i) = (t₁ i).val) →
            s_c.kReg L.cur1KReg = k₁ →
            (∀ i : Fin p, s_c.nReg (L.boxReg i) = (t₂ i).val) →
            EnumTrace ops (L.nextProg a1Next a1DoneReg a1OutRegs a1OutKReg shiftB)
              L.doneReg L.outReg L.outKReg delay (s_c.spliceShift L.shiftR shiftB τ)
              ((boxSuffixFrom b t₂).map (fun t => (L.mergeTuple t₁ t, k₁ * w)) ++
               rest.flatMap fun p' =>
                 (boxList b).map fun t => (L.mergeTuple p'.1 t, p'.2 * w)) := by
          intro n
          induction n with
          | zero =>
            intro t₂ _ hlen hle
            rcases boxSuffixFrom_tail b t₂ hle with ⟨_, hsing⟩ | ⟨_, _, _, _, _, _, _, _, hcons⟩
            · rw [hsing] at hlen; simp at hlen
            · rw [hcons] at hlen; simp at hlen
          | succ n ih_inner =>
            intro t₂ s_c hlen hle hb_c hw_c hhi_c hhb_c hcur1_c hk1_c hbox_c
            let σc := s_c.spliceShift L.shiftR shiftB τ
            have hhi_ne : σc.nReg L.hasItemReg ≠ 0 := by
              rw [hsplice_nReg_lt _ _ L.hasItemReg (by unfold hasItemReg shiftR; omega), hhi_c]
              omega
            let σ₁ := (URAMInstr.nConst L.doneReg 0).step ops σc
            let mPairs := (List.finRange outAr).map fun j =>
              (L.outReg j, match L.mergePos j with | .inl i => L.cur1Reg i | .inr i => L.boxReg i)
            have hnd_m : (mPairs.map Prod.fst).Nodup := by
              rw [List.map_map]
              exact List.Nodup.map (fun j₁ j₂ h => Fin.ext h) (List.nodup_finRange outAr)
            have hdisj_m : ∀ a ∈ mPairs, ∀ c ∈ mPairs, a.1 ≠ c.2 := fun a ha c hc => by
              rcases List.mem_map.mp ha with ⟨j₁, _, rfl⟩
              rcases List.mem_map.mp hc with ⟨j₂, _, rfl⟩
              cases L.mergePos j₂ <;> simp [outReg, cur1Reg, boxReg] <;> omega
            have hmap_m : mPairs.map (fun q => URAMStmt.instr (.nCopy q.1 q.2)) =
                (List.finRange outAr).map (fun j =>
                  match L.mergePos j with
                  | .inl i => .instr (.nCopy (L.outReg j) (L.cur1Reg i))
                  | .inr i => .instr (.nCopy (L.outReg j) (L.boxReg i))) := by
              simp only [mPairs, List.map_map]; refine List.map_congr_left fun j _ => ?_
              dsimp only [Function.comp_apply]
              cases L.mergePos j <;> rfl
            rcases exec_nCopy_list ops mPairs hnd_m hdisj_m σ₁ with
              ⟨σ₂, hex₂, hnm₂, hkm₂, hkr₂, hcp₂, hfr₂⟩
            let σ₃ := (URAMInstr.kMul L.outKReg L.cur1KReg L.boxWReg).step ops σ₂
            -- Advance box on `σ₃`
            have hb₃ : ∀ j : Fin p, σ₃.nMem L.B_box j.val = (b j).val := fun j => by
              rw [show σ₃.nMem = σ₂.nMem from rfl, hnm₂, show σ₁.nMem = σc.nMem from rfl,
                hsplice_nMem_lt _ _ L.B_box hB, hb_c j]
            have hbox₃ : ∀ i : Fin p, σ₃.nReg (L.boxReg i) = (t₂ i).val := fun i => by
              rw [show σ₃.nReg = σ₂.nReg from rfl, hfr₂ (L.boxReg i) (fun q hq => by
                rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; unfold boxReg outReg; omega)]
              simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne (show L.boxReg i ≠ L.doneReg by unfold boxReg doneReg; omega),
                σc, hsplice_nReg_lt _ _ (L.boxReg i) (by unfold boxReg shiftR; omega), hbox_c i]
            have hhasB₃ : σ₃.nReg L.hasBoxReg = 1 := by
              rw [show σ₃.nReg = σ₂.nReg from rfl, hfr₂ L.hasBoxReg (fun q hq => by
                rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; unfold hasBoxReg outReg; omega)]
              simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne (show L.hasBoxReg ≠ L.doneReg by
                  unfold hasBoxReg doneReg; omega),
                σc, hsplice_nReg_lt _ _ L.hasBoxReg (by unfold hasBoxReg shiftR; omega), hhb_c]
            rcases boxAdvanceProg_exec ops (B_box := L.B_box) (boxRegs := L.boxReg)
                (hasBoxReg := L.hasBoxReg) (s0 := L.s0)
                (fun i₁ i₂ h => Fin.ext (by unfold boxReg at h; omega))
                (fun i => by unfold boxReg hasBoxReg; omega)
                (fun i => ⟨by unfold boxReg s0; omega, by unfold boxReg s0; omega⟩)
                ⟨by unfold hasBoxReg s0; omega, by unfold hasBoxReg s0; omega⟩
                hb₃ hbox₃ hhasB₃ hle with
              ⟨σ₄, t_adv, hex_adv, ht_adv, hnm₄, hkm₄, hkr₄, hfr₄, hres_adv⟩
            -- Compute output values on `σ₄`
            have hdone₄ : σ₄.nReg L.doneReg = 0 := by
              rw [hfr₄ L.doneReg (by unfold doneReg hasBoxReg; omega) (by unfold doneReg s0; omega)
                (by unfold doneReg s0; omega) (fun i => by unfold doneReg boxReg; omega)]
              rw [show σ₃.nReg = σ₂.nReg from rfl, hfr₂ L.doneReg (fun q hq => by
                rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; unfold doneReg outReg; omega)]
              simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq]
            have hout₄ : ∀ j : Fin outAr, σ₄.nReg (L.outReg j) = (L.mergeTuple t₁ t₂ j).val :=
              fun j => by
                rw [hfr₄ (L.outReg j) (by unfold outReg hasBoxReg; omega)
                  (by unfold outReg s0; omega) (by unfold outReg s0; omega)
                  (fun i => by unfold outReg boxReg; omega)]
                rw [show σ₃.nReg = σ₂.nReg from rfl]
                have hm : (L.outReg j, match L.mergePos j with
                    | .inl i => L.cur1Reg i | .inr i => L.boxReg i) ∈ mPairs :=
                  List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
                rw [hcp₂ _ hm]
                unfold mergeTuple
                cases hmpos : L.mergePos j with
                | inl i =>
                  simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
                    Function.update_of_ne (show L.cur1Reg i ≠ L.doneReg by
                      unfold cur1Reg doneReg; omega),
                    σc, hsplice_nReg_lt _ _ (L.cur1Reg i) (by unfold cur1Reg shiftR; omega),
                    hcur1_c i]
                | inr i =>
                  simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
                    Function.update_of_ne (show L.boxReg i ≠ L.doneReg by
                      unfold boxReg doneReg; omega),
                    σc, hsplice_nReg_lt _ _ (L.boxReg i) (by unfold boxReg shiftR; omega), hbox_c i]
            have houtK₄ : σ₄.kReg L.outKReg = k₁ * w := by
              rw [hkr₄]
              simp [σ₃, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setNReg_eq, hkr₂, σ₁, σc,
                hsplice_kReg_lt _ _ L.cur1KReg (by unfold cur1KReg shiftR; omega),
                hsplice_kReg_lt _ _ L.boxWReg (by unfold boxWReg shiftR; omega), hk1_c, hw_c]
            -- Package `σ₄ = s₄.spliceShift L.shiftR shiftB τ`
            let s₄ : URAMState K := { s_c with
              nReg := fun r => if r < L.shiftR then σ₄.nReg r else s_c.nReg r,
              kReg := fun r => if r < L.shiftR then σ₄.kReg r else s_c.kReg r }
            have hσ₄_splice : σ₄ = s₄.spliceShift L.shiftR shiftB τ := by
              ext r
              · simp only [URAMState.spliceShift_eq, s₄]
                split_ifs with hr
                · rfl
                · rw [hfr₄ r (by unfold hasBoxReg; unfold shiftR at hr; omega)
                    (by unfold s0; unfold shiftR at hr; omega)
                    (by unfold s0; unfold shiftR at hr; omega)
                    (fun i => by unfold boxReg; unfold shiftR at hr; omega)]
                  rw [show σ₃.nReg = σ₂.nReg from rfl, hfr₂ r (fun q hq => by
                    rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
                    unfold outReg; unfold shiftR at hr; omega)]
                  simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
                    Function.update_of_ne (show r ≠ L.doneReg by
                      unfold doneReg; unfold shiftR at hr; omega),
                    σc, URAMState.spliceShift_eq, hr]
              · simp only [URAMState.spliceShift_eq, s₄]
                split_ifs with hr
                · rfl
                · rw [hkr₄]
                  simp [σ₃, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setNReg_eq,
                    Function.update_of_ne (show r ≠ L.outKReg by
                      unfold outKReg; unfold shiftR at hr; omega),
                    hkr₂, σ₁, σc, URAMState.spliceShift_eq, hr]
              · rw [hnm₄, show σ₃.nMem = σ₂.nMem from rfl, hnm₂]; rfl
              · rw [hkm₄, show σ₃.kMem = σ₂.kMem from rfl, hkm₂]; rfl
            have hbw₄ : s₄.kReg L.boxWReg = w := by
              simp only [s₄, show L.boxWReg < L.shiftR by unfold boxWReg shiftR; omega,
                ↓reduceIte, hkr₄]
              simp [σ₃, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setNReg_eq,
                Function.update_of_ne (show L.boxWReg ≠ L.outKReg by unfold boxWReg outKReg; omega),
                hkr₂, σ₁, σc, hsplice_kReg_lt _ _ L.boxWReg (by unfold boxWReg shiftR; omega), hw_c]
            have hlen_m : mPairs.length = outAr := by simp [mPairs]
            rcases hres_adv with ⟨hsing, hhasB0⟩ | ⟨t₂', hle', hbox', hhasB1, hcons⟩
            · -- Box finished: call `pullNextItem` and hand off to `ih_outer`!
              rcases hpull s₄ τ rest hrest_tr hb_c hbw₄ with
                ⟨s₅, τ₅, t_pull', hex_pull', ht_pull', hnm₅, hkm₅, hbw₅,
                  houtK₅, hdone₅, hout₅, hres₅⟩
              have hpos₅ :
                  ∀ j : Fin outAr, 0 < (s₅.spliceShift L.shiftR shiftB τ₅).nReg (L.outReg j) :=
                fun j => by
                  rw [hsplice_nReg_lt _ _ (L.outReg j) (by unfold outReg shiftR; omega), hout₅ j]
                  simp only [s₄, show L.outReg j < L.shiftR by unfold outReg shiftR; omega,
                    ↓reduceIte, hout₄ j]
                  exact (L.mergeTuple t₁ t₂ j).pos
              have hexStep : URAMExec ops (L.nextProg a1Next a1DoneReg a1OutRegs a1OutKReg shiftB)
                  σc (s₅.spliceShift L.shiftR shiftB τ₅)
                  ((1 + (mPairs.length + (1 + (t_adv + (t_pull' + 1))))) + 1) :=
                .ifnz_true hhi_ne (.seq (.instr _ _) (.seq (hmap_m ▸ hex₂)
                  (.seq (.instr _ _) (.seq hex_adv (.ifnz_false hhasB0 (hσ₄_splice ▸ hex_pull'))))))
              have hdone_final : (s₅.spliceShift L.shiftR shiftB τ₅).nReg L.doneReg = 0 := by
                rw [hsplice_nReg_lt _ _ L.doneReg (by unfold doneReg shiftR; omega), hdone₅]
                simp [s₄, show L.doneReg < L.shiftR by unfold doneReg shiftR; omega, hdone₄]
              have hrest_em := ih_outer s₅ τ₅ (by rw [hnm₅]; exact hb_c) hbw₅ hres₅
              have hemit :=
                EnumTrace.emit hexStep (by unfold delay; omega) hdone_final hpos₅ hrest_em
              have hfn₅ : (fun j =>
                  (⟨(s₅.spliceShift L.shiftR shiftB τ₅).nReg (L.outReg j), hpos₅ j⟩ : ℕ+)) =
                  L.mergeTuple t₁ t₂ := funext fun j => by
                apply PNat.eq; simp only [PNat.mk_coe]
                rw [hsplice_nReg_lt _ _ (L.outReg j) (by unfold outReg shiftR; omega), hout₅ j]
                simp [s₄, show L.outReg j < L.shiftR by unfold outReg shiftR; omega, hout₄ j]
              have hkw₅ : (s₅.spliceShift L.shiftR shiftB τ₅).kReg L.outKReg = k₁ * w := by
                rw [hsplice_kReg_lt _ _ L.outKReg (by unfold outKReg shiftR; omega), houtK₅]
                simp [s₄, show L.outKReg < L.shiftR by unfold outKReg shiftR; omega, houtK₄]
              rw [hsing, List.map_singleton, List.singleton_append]
              rw [hfn₅, hkw₅] at hemit
              exact hemit
            · -- Box advanced to `t₂'`: skip `pullNextItem` and hand off to `ih_inner`!
              have hhasB_ne : σ₄.nReg L.hasBoxReg ≠ 0 := by rw [hhasB1]; omega
              have hpos₄ : ∀ j : Fin outAr, 0 < σ₄.nReg (L.outReg j) := fun j => by
                rw [hout₄ j]; exact (L.mergeTuple t₁ t₂ j).pos
              have hexStep : URAMExec ops (L.nextProg a1Next a1DoneReg a1OutRegs a1OutKReg shiftB)
                  σc (s₄.spliceShift L.shiftR shiftB τ)
                  ((1 + (mPairs.length + (1 + (t_adv + (0 + 1))))) + 1) := by
                rw [← hσ₄_splice]
                exact .ifnz_true hhi_ne (.seq (.instr _ _) (.seq (hmap_m ▸ hex₂)
                  (.seq (.instr _ _) (.seq hex_adv (.ifnz_true hhasB_ne (.skip _))))))
              have hlen' : (boxSuffixFrom b t₂').length = n := by
                rw [hcons] at hlen; simp only [List.length_cons] at hlen; omega
              have hhi₄ : s₄.nReg L.hasItemReg = 1 := by
                simp only [s₄, show L.hasItemReg < L.shiftR by unfold hasItemReg shiftR; omega,
                  ↓reduceIte]
                rw [hfr₄ L.hasItemReg (by unfold hasItemReg hasBoxReg; omega)
                  (by unfold hasItemReg s0; omega) (by unfold hasItemReg s0; omega)
                  (fun i => by unfold hasItemReg boxReg; omega)]
                rw [show σ₃.nReg = σ₂.nReg from rfl, hfr₂ L.hasItemReg (fun q hq => by
                  rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; unfold hasItemReg outReg; omega)]
                simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
                  Function.update_of_ne (show L.hasItemReg ≠ L.doneReg by
                    unfold hasItemReg doneReg; omega),
                  σc, hsplice_nReg_lt _ _ L.hasItemReg (by unfold hasItemReg shiftR; omega), hhi_c]
              have hcur1_4 : ∀ i : Fin a₁, s₄.nReg (L.cur1Reg i) = (t₁ i).val := fun i => by
                simp only [s₄, show L.cur1Reg i < L.shiftR by unfold cur1Reg shiftR; omega,
                  ↓reduceIte]
                rw [hfr₄ (L.cur1Reg i) (by unfold cur1Reg hasBoxReg; omega)
                  (by unfold cur1Reg s0; omega) (by unfold cur1Reg s0; omega)
                  (fun j => by unfold cur1Reg boxReg; omega)]
                rw [show σ₃.nReg = σ₂.nReg from rfl, hfr₂ (L.cur1Reg i) (fun q hq => by
                  rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; unfold cur1Reg outReg; omega)]
                simp [σ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
                  Function.update_of_ne (show L.cur1Reg i ≠ L.doneReg by
                    unfold cur1Reg doneReg; omega),
                  σc, hsplice_nReg_lt _ _ (L.cur1Reg i) (by unfold cur1Reg shiftR; omega),
                  hcur1_c i]
              have hk1_4 : s₄.kReg L.cur1KReg = k₁ := by
                simp only [s₄, show L.cur1KReg < L.shiftR by unfold cur1KReg shiftR; omega,
                  ↓reduceIte, hkr₄]
                simp [σ₃, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setNReg_eq,
                  Function.update_of_ne (show L.cur1KReg ≠ L.outKReg by
                    unfold cur1KReg outKReg; omega),
                  hkr₂, σ₁, σc,
                  hsplice_kReg_lt _ _ L.cur1KReg (by unfold cur1KReg shiftR; omega), hk1_c]
              have hrest_em := ih_inner t₂' s₄ hlen' hle' hb_c hbw₄ hhi₄
                (by simp [s₄, show L.hasBoxReg < L.shiftR by unfold hasBoxReg shiftR; omega,
                  hhasB1])
                hcur1_4 hk1_4
                (fun i => by simp [s₄, show L.boxReg i < L.shiftR by unfold boxReg shiftR; omega,
                  hbox' i])
              have hpos₄' :
                  ∀ j : Fin outAr, 0 < (s₄.spliceShift L.shiftR shiftB τ).nReg (L.outReg j) :=
                fun j => hσ₄_splice ▸ hpos₄ j
              have hemit := EnumTrace.emit hexStep (by unfold delay; omega) (hσ₄_splice ▸ hdone₄)
                hpos₄' hrest_em
              have hfn₄ : (fun j =>
                  (⟨(s₄.spliceShift L.shiftR shiftB τ).nReg (L.outReg j), hpos₄' j⟩ : ℕ+)) =
                  L.mergeTuple t₁ t₂ := funext fun j => by
                apply PNat.eq; simp only [PNat.mk_coe]; rw [← hσ₄_splice]; exact hout₄ j
              have hkw₄ : (s₄.spliceShift L.shiftR shiftB τ).kReg L.outKReg = k₁ * w := by
                rw [← hσ₄_splice]; exact houtK₄
              rw [hcons, List.map_cons, List.cons_append]
              rw [hfn₄, hkw₄] at hemit
              exact hemit
        have hres := hinner (boxSuffixFrom b (fun _ => 1)).length (fun _ => 1) s rfl
          (fun j => (b j).pos) hb_s hw_s hhi hhb hcur1 hk1 hbox1
        rw [boxSuffixFrom_ones] at hres
        exact hres
    exact houter outs₁ s_init τ_init (by rw [hnm_i]; exact hb) hbw_i hres_i

public theorem outReg_eq (L : ProdBoxLayout a₁ p outAr) (j : Fin outAr) : L.outReg j = j.val := rfl
public theorem cur1Reg_eq (L : ProdBoxLayout a₁ p outAr) (i : Fin a₁) :
    L.cur1Reg i = outAr + i.val := rfl
public theorem boxReg_eq (L : ProdBoxLayout a₁ p outAr) (i : Fin p) :
    L.boxReg i = outAr + a₁ + i.val := rfl
public theorem doneReg_eq (L : ProdBoxLayout a₁ p outAr) : L.doneReg = outAr + a₁ + p := rfl
public theorem hasItemReg_eq (L : ProdBoxLayout a₁ p outAr) :
    L.hasItemReg = outAr + a₁ + p + 1 := rfl
public theorem hasBoxReg_eq (L : ProdBoxLayout a₁ p outAr) :
    L.hasBoxReg = outAr + a₁ + p + 2 := rfl
public theorem s0_eq (L : ProdBoxLayout a₁ p outAr) : L.s0 = outAr + a₁ + p + 3 := rfl
public theorem shiftR_eq (L : ProdBoxLayout a₁ p outAr) : L.shiftR = outAr + a₁ + p + 6 := rfl
public theorem outKReg_eq (L : ProdBoxLayout a₁ p outAr) : L.outKReg = 0 := rfl
public theorem cur1KReg_eq (L : ProdBoxLayout a₁ p outAr) : L.cur1KReg = 1 := rfl
public theorem boxWReg_eq (L : ProdBoxLayout a₁ p outAr) : L.boxWReg = 2 := rfl
public theorem mergeTuple_apply (L : ProdBoxLayout a₁ p outAr) (t₁ : Fin a₁ → ℕ+)
    (t₂ : Fin p → ℕ+) (j : Fin outAr) :
    L.mergeTuple t₁ t₂ j = match L.mergePos j with | .inl i => t₁ i | .inr i => t₂ i := rfl

end ProdBoxLayout

/-! ## 3. Output Coordinate Remapping / Weight Projection Combinator -/

/-- Wrap an inner `next` program (at shift `(outAr + 2, 0)`) to remap output coordinates via
`srcOf : Fin outAr → Fin a₁` and optionally replace every output weight with `1 : K`
(`projOne = true`). -/
@[expose] public def postMapNext {a₁ outAr : ℕ} (a1Next : URAMStmt) (a1DoneReg : ℕ)
    (a1OutRegs : Fin a₁ → ℕ) (a1OutKReg : ℕ)
    (srcOf : Fin outAr → Fin a₁) (projOne : Bool) : URAMStmt :=
  let shiftR := outAr + 2
  URAMStmt.seqList [
    a1Next.shift shiftR 0,
    .instr (.nCopy outAr (a1DoneReg + shiftR)),
    .ifnz outAr .skip
      (URAMStmt.seqList [
        URAMStmt.seqList ((List.finRange outAr).map fun j =>
          .instr (.nCopy j.val (a1OutRegs (srcOf j) + shiftR))),
        if projOne then .instr (.kOne 0) else .instr (.kCopy 0 (a1OutKReg + shiftR))
      ])
  ]

public theorem postMapNext_valid {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {a₁ outAr : ℕ} {a1Next : URAMStmt} (hv : a1Next.Valid ops) (a1DoneReg : ℕ)
    (a1OutRegs : Fin a₁ → ℕ) (a1OutKReg : ℕ) (srcOf : Fin outAr → Fin a₁) (projOne : Bool) :
    (postMapNext a1Next a1DoneReg a1OutRegs a1OutKReg srcOf projOne).Valid ops :=
  URAMStmt.seqList_valid ops fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact URAMStmt.shift_valid _ _ hv
    · trivial
    · refine ⟨trivial, URAMStmt.seqList_valid ops fun t ht => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact URAMStmt.seqList_valid ops fun u hu => by
          rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; trivial
      · cases projOne <;> trivial

/-- Specification of `postMapNext`: maps every output `(t, k)` of `a1Next` to
`(fun j => t (srcOf j), if projOne then 1 else k)` with `O(outAr)` additional delay. -/
public theorem postMapNext_spec {K : Type*} [CommSemiring K] (ops : URAMOps K)
    {a₁ outAr D₁ : ℕ} {a1Next : URAMStmt} {a1DoneReg : ℕ}
    {a1OutRegs : Fin a₁ → ℕ} {a1OutKReg : ℕ}
    (srcOf : Fin outAr → Fin a₁) (projOne : Bool)
    {σ_bg τ : URAMState K} {outs : List ((Fin a₁ → ℕ+) × K)}
    (htr : EnumTrace ops a1Next a1DoneReg a1OutRegs a1OutKReg D₁ τ outs) :
    EnumTrace ops (postMapNext a1Next a1DoneReg a1OutRegs a1OutKReg srcOf projOne)
      outAr (fun j : Fin outAr => j.val) 0 (D₁ + outAr + 5)
      (σ_bg.spliceShift (outAr + 2) 0 τ)
      (outs.map fun p => (fun j => p.1 (srcOf j), if projOne then 1 else p.2)) := by
  let shiftR := outAr + 2
  have hsplice_nReg_add : ∀ (s τ' : URAMState K) (r : ℕ),
      (s.spliceShift shiftR 0 τ').nReg (r + shiftR) = τ'.nReg r := fun s τ' r => by
    simp [URAMState.spliceShift_eq, show ¬ r + shiftR < shiftR by omega]
  have hsplice_kReg_add : ∀ (s τ' : URAMState K) (r : ℕ),
      (s.spliceShift shiftR 0 τ').kReg (r + shiftR) = τ'.kReg r := fun s τ' r => by
    simp [URAMState.spliceShift_eq, show ¬ r + shiftR < shiftR by omega]
  induction htr generalizing σ_bg with
  | @stop _ τ₁ t₁ hex₁ ht₁ hdone₁ =>
    have hex₁' := hex₁.shift shiftR 0 σ_bg
    let σ₂ := (URAMInstr.nCopy outAr (a1DoneReg + shiftR)).step ops
      (σ_bg.spliceShift shiftR 0 τ₁)
    have hdone₂ : σ₂.nReg outAr ≠ 0 := by
      simp [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, hsplice_nReg_add, hdone₁]
    exact .stop (.seq hex₁' (.seq (.instr _ _) (.ifnz_true hdone₂ (.skip _)))) (by omega) hdone₂
  | @emit σ_cur τ₁ t₁ rest hex₁ ht₁ hnot₁ hpos₁ _ ih =>
    have hex₁' := hex₁.shift shiftR 0 σ_bg
    let σ₂ := (URAMInstr.nCopy outAr (a1DoneReg + shiftR)).step ops
      (σ_bg.spliceShift shiftR 0 τ₁)
    have hnot₂ : σ₂.nReg outAr = 0 := by
      simp [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, hsplice_nReg_add, hnot₁]
    let pairs := (List.finRange outAr).map fun j => (j.val, a1OutRegs (srcOf j) + shiftR)
    have hnd : (pairs.map Prod.fst).Nodup := by
      rw [List.map_map]; exact List.Nodup.map (fun _ _ h => Fin.ext h) (List.nodup_finRange outAr)
    have hdisj : ∀ a ∈ pairs, ∀ b ∈ pairs, a.1 ≠ b.2 := fun a ha b hb => by
      rcases List.mem_map.mp ha with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨j₂, _, rfl⟩
      omega
    have hmap_eq : pairs.map (fun q => URAMStmt.instr (.nCopy q.1 q.2)) =
        (List.finRange outAr).map
          (fun j => URAMStmt.instr (.nCopy j.val (a1OutRegs (srcOf j) + shiftR))) := by
      simp [pairs, List.map_map]
    rcases ProdBoxLayout.exec_nCopy_list ops pairs hnd hdisj σ₂ with
      ⟨σ₃, hex₃, hnm₃, hkm₃, hkr₃, hcp₃, hfr₃⟩
    let kInst : URAMInstr := if projOne then .kOne 0 else .kCopy 0 (a1OutKReg + shiftR)
    let σ₄ := kInst.step ops σ₃
    have hexK : URAMExec ops
        (if projOne then .instr (.kOne 0) else .instr (.kCopy 0 (a1OutKReg + shiftR)))
        σ₃ σ₄ 1 := by
      cases projOne <;> exact .instr _ _
    let s₄ : URAMState K := { σ_bg with
      nReg := fun r => if r < shiftR then σ₄.nReg r else σ_bg.nReg r,
      kReg := fun r => if r < shiftR then σ₄.kReg r else σ_bg.kReg r }
    have hσ₄_eq : σ₄ = s₄.spliceShift shiftR 0 τ₁ := by
      ext r
      · simp only [URAMState.spliceShift_eq, s₄]
        split_ifs with hr
        · rfl
        · have h4 : σ₄.nReg r = σ₃.nReg r := by cases projOne <;> rfl
          rw [h4, hfr₃ r (fun q hq => by rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; omega)]
          simp [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (show r ≠ outAr by omega), URAMState.spliceShift_eq, hr]
      · simp only [URAMState.spliceShift_eq, s₄]
        split_ifs with hr
        · rfl
        · have h4 : σ₄.kReg r = σ₃.kReg r := by
            cases projOne <;>
              simp [σ₄, kInst, URAMInstr.step_eq, URAMState.setKReg_eq,
                Function.update_of_ne (show r ≠ 0 by omega)]
          rw [h4, hkr₃]; simp [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
            URAMState.spliceShift_eq, hr]
      · have h4 : σ₄.nMem = σ₃.nMem := by cases projOne <;> rfl
        rw [h4, hnm₃]; rfl
      · have h4 : σ₄.kMem = σ₃.kMem := by cases projOne <;> rfl
        rw [h4, hkm₃]; rfl
    have hdone₄ : σ₄.nReg outAr = 0 := by
      have h4 : σ₄.nReg outAr = σ₃.nReg outAr := by cases projOne <;> rfl
      rw [h4, hfr₃ outAr (fun q hq => by rcases List.mem_map.mp hq with ⟨j, _, rfl⟩; omega), hnot₂]
    have hout₄ : ∀ j : Fin outAr, σ₄.nReg j.val = τ₁.nReg (a1OutRegs (srcOf j)) := fun j => by
      have h4 : σ₄.nReg j.val = σ₃.nReg j.val := by cases projOne <;> rfl
      rw [h4, hcp₃ _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)]
      simp [σ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (show a1OutRegs (srcOf j) + shiftR ≠ outAr by omega),
        hsplice_nReg_add]
    have houtK₄ : σ₄.kReg 0 = if projOne then 1 else τ₁.kReg a1OutKReg := by
      cases projOne <;>
        simp [σ₄, kInst, URAMInstr.step_eq, URAMState.setKReg_eq, URAMState.setNReg_eq, hkr₃, σ₂,
          hsplice_kReg_add]
    have hpos₄ : ∀ j : Fin outAr, 0 < σ₄.nReg j.val := fun j => by
      rw [hout₄ j]; exact hpos₁ (srcOf j)
    have hlen_p : pairs.length = outAr := by simp [pairs]
    have hexStep : URAMExec ops (postMapNext a1Next a1DoneReg a1OutRegs a1OutKReg srcOf projOne)
        (σ_bg.spliceShift shiftR 0 σ_cur) σ₄ (t₁ + (1 + ((pairs.length + 1) + 1))) :=
      .seq hex₁' (.seq (.instr _ _) (.ifnz_false hnot₂ (.seq (hmap_eq ▸ hex₃) hexK)))
    have hemit := EnumTrace.emit hexStep (by omega) hdone₄ hpos₄ (hσ₄_eq ▸ ih (σ_bg := s₄))
    have hfn : (fun j : Fin outAr => (⟨σ₄.nReg j.val, hpos₄ j⟩ : ℕ+)) =
        (fun j => ⟨τ₁.nReg (a1OutRegs (srcOf j)), hpos₁ (srcOf j)⟩) :=
      funext fun j => PNat.eq (hout₄ j)
    rw [List.map_cons, ← hfn, ← houtK₄]
    exact hemit

end

end Papers.arxiv_2310_04118
