module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhou, Xueming Tang, Songfeng Lu, Hao
   Yang, "Quantum-inspired Hash Function Based on Parity-dependent Quantum Walks with Memory",
   arXiv:2308.05357, https://arxiv.org/abs/2308.05357. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2308_05357.Dynamics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time and Space Complexity of QHFM-P (`arXiv:2308.05357`, Section 6)

This module formalizes the classical time and space complexity analysis of QHFM-P from Section 6
(`main.tex:354–356`) using `Cslib.Algorithms.Lean.TimeM` for exact instrumented operation counting
and `Mathlib.Analysis.Asymptotics.Defs` (`Asymptotics.IsBigO`) for asymptotic bounds.

## Main definitions

- `ArithCost`: additive cost monoid tracking assignments, multiplications, additions, and modulo
  operations (`totalOps`).
- `qw2mNodeStepM`, `qw1mNodeStepM`, `classicalStepM`, `classicalRunM`, `extractHashM`,
  `qhfmHashM`: instrumented `TimeM ArithCost` implementation of the classical recurrence algorithm.
- `qhfmWorkingSpace`, `qhfmTotalOps`, `qhfmSpace`: exact operation count and working buffer space.

## Main results

- `qw2mNodeStepM_time`, `qw1mNodeStepM_time`: each node update uses exactly 16 multiplications and
  8 additions (`main.tex:354`).
- `classicalStepM_time`: each walk step across `n` nodes uses `16n` multiplications and `8n`
  additions (`24n = O(n)` basic operations, `main.tex:354`).
- `qhfmHashM_ret`: the instrumented classical algorithm computes the exact unitary QHFM-P hash
  `qhfmHash P msg`.
- `qhfmHashM_time`: exact operation counts for initialization (`8n`), `M`-step walk (`16nM` mults,
  `8nM` adds), and hash extraction (`17n` mults, `15n` adds, `n` mods).
- `qhfm_time_isBigO` and `qhfm_space_isBigO`: for constant `m ≥ 1`, an `L`-bit hash of an `M`-bit
  message takes `O(M · L)` time and `O(L)` space (`main.tex:356`).
-/

public section

namespace Papers.arxiv_2308_05357

open Cslib.Algorithms.Lean Asymptotics Filter Finset

/-! ### Exact Arithmetic Cost Monoid -/

/-- Exact operation-count cost model tracking amplitude assignments, multiplications, additions,
and floor/modulo operations (`main.tex:354–356`). -/
@[ext]
public structure ArithCost where
  /-- Number of amplitude/buffer assignments. -/
  assigns : ℕ
  /-- Number of arithmetic multiplications. -/
  muls : ℕ
  /-- Number of arithmetic additions. -/
  adds : ℕ
  /-- Number of floor-and-modulo `2^m` operations. -/
  mods : ℕ
  deriving DecidableEq

/-- Total number of basic operations in an `ArithCost` record. -/
public def ArithCost.totalOps (c : ArithCost) : ℕ :=
  c.assigns + c.muls + c.adds + c.mods

/-- `totalOps` formula. -/
public theorem ArithCost.totalOps_eq (c : ArithCost) :
    c.totalOps = c.assigns + c.muls + c.adds + c.mods := by rfl

/-- Zero cost (no operations performed). -/
public instance instZeroArithCost : Zero ArithCost := ⟨⟨0, 0, 0, 0⟩⟩

/-- Componentwise addition of operation counts. -/
public instance instAddArithCost : Add ArithCost :=
  ⟨fun a b ↦ ⟨a.assigns + b.assigns, a.muls + b.muls, a.adds + b.adds, a.mods + b.mods⟩⟩

/-- Componentwise `AddCommMonoid` structure on `ArithCost`. -/
public instance instAddCommMonoidArithCost : AddCommMonoid ArithCost where
  add_assoc a b c := by ext <;> exact Nat.add_assoc _ _ _
  zero_add a := by ext <;> exact Nat.zero_add _
  add_zero a := by ext <;> exact Nat.add_zero _
  add_comm a b := by ext <;> exact Nat.add_comm _ _
  nsmul := nsmulRec

@[simp] public theorem ArithCost.zero_assigns : (0 : ArithCost).assigns = 0 := by rfl
@[simp] public theorem ArithCost.zero_muls : (0 : ArithCost).muls = 0 := by rfl
@[simp] public theorem ArithCost.zero_adds : (0 : ArithCost).adds = 0 := by rfl
@[simp] public theorem ArithCost.zero_mods : (0 : ArithCost).mods = 0 := by rfl

@[simp] public theorem ArithCost.add_assigns (a b : ArithCost) :
    (a + b).assigns = a.assigns + b.assigns := by rfl
@[simp] public theorem ArithCost.add_muls (a b : ArithCost) :
    (a + b).muls = a.muls + b.muls := by rfl
@[simp] public theorem ArithCost.add_adds (a b : ArithCost) :
    (a + b).adds = a.adds + b.adds := by rfl
@[simp] public theorem ArithCost.add_mods (a b : ArithCost) :
    (a + b).mods = a.mods + b.mods := by rfl

/-- `totalOps` is additive. -/
public theorem ArithCost.totalOps_add (a b : ArithCost) :
    (a + b).totalOps = a.totalOps + b.totalOps := by
  simp only [totalOps_eq, add_assigns, add_muls, add_adds, add_mods]
  omega

/-- Cost of one complex-linear combination `u * x + v * y`: 2 multiplications and 1 addition. -/
public def comb2M (u v x y : ℂ) : TimeM ArithCost ℂ :=
  do
    TimeM.tick ⟨0, 2, 1, 0⟩
    pure (u * x + v * y)

/-- `comb2M` returns `u * x + v * y`. -/
@[simp] public theorem comb2M_ret (u v x y : ℂ) : (comb2M u v x y).ret = u * x + v * y := by
  simp [comb2M]

/-- `comb2M` charges exactly 2 multiplications and 1 addition. -/
@[simp] public theorem comb2M_time (u v x y : ℂ) : (comb2M u v x y).time = ⟨0, 2, 1, 0⟩ := by
  simp [comb2M]

/-! ### Monadic Tabulation over `Fin k` and `ZMod n` -/

/-- Execute `k` independent `TimeM ArithCost` computations indexed by `Fin k`, accumulating their
exact total cost. -/
public def mapFinM {α : Type*} : ∀ {k : ℕ}, (Fin k → TimeM ArithCost α) →
    TimeM ArithCost (Fin k → α)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
    let head ← f 0
    let tail ← mapFinM (fun i ↦ f i.succ)
    pure (Fin.cons head tail)

/-- Correctness of `mapFinM`: the `i`-th output equals `(f i).ret`. -/
public theorem mapFinM_ret {α : Type*} : ∀ {k : ℕ} (f : Fin k → TimeM ArithCost α) (i : Fin k),
    (mapFinM f).ret i = (f i).ret
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · simp [mapFinM]
    · intro j
      simp [mapFinM, mapFinM_ret]

/-- Exact time of `mapFinM`: sum of `(f i).time` over `i : Fin k`. -/
public theorem mapFinM_time {α : Type*} : ∀ {k : ℕ} (f : Fin k → TimeM ArithCost α),
    (mapFinM f).time = ∑ i : Fin k, (f i).time
  | 0, _ => by simp [mapFinM]
  | _ + 1, f => by
    simp only [mapFinM, TimeM.time_bind, TimeM.time_pure, add_zero, Fin.sum_univ_succ]
    congr 1
    exact mapFinM_time (fun i ↦ f i.succ)

/-- Canonical equivalence `ZMod n ≃ Fin n` for `[NeZero n]`. -/
public def zmodEquivFin (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := (i.val : ZMod n)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- Execute a `TimeM ArithCost` computation at every node `x ∈ ZMod n`. -/
public def mapZModM {n : ℕ} [NeZero n] {α : Type*} (f : ZMod n → TimeM ArithCost α) :
    TimeM ArithCost (ZMod n → α) := do
  let arr ← mapFinM (fun i : Fin n ↦ f ((zmodEquivFin n).symm i))
  pure (fun x ↦ arr (zmodEquivFin n x))

/-- Correctness of `mapZModM`. -/
public theorem mapZModM_ret {n : ℕ} [NeZero n] {α : Type*} (f : ZMod n → TimeM ArithCost α)
    (x : ZMod n) :
    (mapZModM f).ret x = (f x).ret := by
  simp only [mapZModM, TimeM.ret_bind, TimeM.ret_pure, mapFinM_ret, Equiv.symm_apply_apply]

/-- Exact time of `mapZModM`: sum of `(f x).time` over all `n` nodes `x ∈ ZMod n`. -/
public theorem mapZModM_time {n : ℕ} [NeZero n] {α : Type*} (f : ZMod n → TimeM ArithCost α) :
    (mapZModM f).time = ∑ x : ZMod n, (f x).time := by
  simp only [mapZModM, TimeM.time_bind, TimeM.time_pure, add_zero, mapFinM_time]
  exact Equiv.sum_comp (zmodEquivFin n).symm (fun x : ZMod n ↦ (f x).time)

/-! ### Instrumented Classical QHFM-P Algorithm (`main.tex:354–356`) -/

private theorem nsmul_arithCost (k a b c d : ℕ) :
    k • (⟨a, b, c, d⟩ : ArithCost) = ⟨a * k, b * k, c * k, d * k⟩ := by
  induction k with
  | zero =>
    ext <;> simp
  | succ k ih =>
    rw [succ_nsmul, ih]
    ext <;> simp <;> ring

/-- Instrumented initialization of the `8n` initial amplitudes `{A_0^{x, j}}` (`main.tex:356`). -/
public noncomputable def initAmpM (n : ℕ) [NeZero n] (α : ℝ) :
    TimeM ArithCost (ZMod n → Fin 8 → ℂ) :=
  mapZModM fun x ↦ do
    TimeM.tick ⟨8, 0, 0, 0⟩
    pure (initialAmp n α x)

/-- `initAmpM` returns `initialAmp n α`. -/
public theorem initAmpM_ret (n : ℕ) [NeZero n] (α : ℝ) :
    (initAmpM n α).ret = initialAmp n α := by
  funext x j
  simp [initAmpM, mapZModM_ret]

/-- `initAmpM` performs exactly `8n` assignments (`O(n)` time). -/
public theorem initAmpM_time (n : ℕ) [NeZero n] (α : ℝ) :
    (initAmpM n α).time = ⟨8 * n, 0, 0, 0⟩ := by
  rw [initAmpM, mapZModM_time]
  have hconst (x : ZMod n) :
      ((TimeM.tick (⟨8, 0, 0, 0⟩ : ArithCost) >>= fun _ ↦ pure (initialAmp n α x))).time =
        (⟨8, 0, 0, 0⟩ : ArithCost) := by
    simp
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_arithCost]
  simp only [zero_mul]

/-- Instrumented update of the 8 amplitudes at node `x` for one QW2M-P step following Eq. (12)
(`main.tex:341–354`). -/
public def qw2mNodeStepM {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ) (x : ZMod n) :
    TimeM ArithCost (Fin 8 → ℂ) := do
  let r0 ← comb2M a₁ b₁ (A (x + 1) 0) (A (x + 1) 1)
  let r1 ← comb2M c₁ d₁ (A (x + 1) 4) (A (x + 1) 5)
  let r2 ← comb2M a₁ b₁ (A (x - 1) 4) (A (x - 1) 5)
  let r3 ← comb2M c₁ d₁ (A (x - 1) 0) (A (x - 1) 1)
  let r4 ← comb2M a₁ b₁ (A (x + 1) 6) (A (x + 1) 7)
  let r5 ← comb2M c₁ d₁ (A (x + 1) 2) (A (x + 1) 3)
  let r6 ← comb2M a₁ b₁ (A (x - 1) 2) (A (x - 1) 3)
  let r7 ← comb2M c₁ d₁ (A (x - 1) 6) (A (x - 1) 7)
  pure fun j : Fin 8 ↦
    match j with
    | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3
    | 4 => r4 | 5 => r5 | 6 => r6 | 7 => r7

/-- `qw2mNodeStepM` computes the exact Eq. (12) amplitudes at node `x`. -/
public theorem qw2mNodeStepM_ret {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) (j : Fin 8) :
    (qw2mNodeStepM a₁ b₁ c₁ d₁ A x).ret j = qw2mAmpStep a₁ b₁ c₁ d₁ A x j := by
  fin_cases j <;> simp [qw2mNodeStepM]

/-- **Section 6 (`main.tex:354`)**: updating the 8 amplitudes at node `x` under Eq. (12) uses
exactly **16 multiplications and 8 additions**. -/
public theorem qw2mNodeStepM_time {n : ℕ} (a₁ b₁ c₁ d₁ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) :
    (qw2mNodeStepM a₁ b₁ c₁ d₁ A x).time = ⟨0, 16, 8, 0⟩ := by
  simp only [qw2mNodeStepM, TimeM.time_bind, TimeM.time_pure, comb2M_time]
  ext <;> decide

/-- Instrumented update of the 8 amplitudes at node `x` for one QW1M-P step (`main.tex:354`). -/
public def qw1mNodeStepM {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ) (x : ZMod n) :
    TimeM ArithCost (Fin 8 → ℂ) := do
  let r0 ← comb2M a₀ b₀ (A (x + 1) 2) (A (x + 1) 3)
  let r1 ← comb2M c₀ d₀ (A (x + 1) 0) (A (x + 1) 1)
  let r2 ← comb2M a₀ b₀ (A (x - 1) 0) (A (x - 1) 1)
  let r3 ← comb2M c₀ d₀ (A (x - 1) 2) (A (x - 1) 3)
  let r4 ← comb2M a₀ b₀ (A (x + 1) 6) (A (x + 1) 7)
  let r5 ← comb2M c₀ d₀ (A (x + 1) 4) (A (x + 1) 5)
  let r6 ← comb2M a₀ b₀ (A (x - 1) 4) (A (x - 1) 5)
  let r7 ← comb2M c₀ d₀ (A (x - 1) 6) (A (x - 1) 7)
  pure fun j : Fin 8 ↦
    match j with
    | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3
    | 4 => r4 | 5 => r5 | 6 => r6 | 7 => r7

/-- `qw1mNodeStepM` computes the exact QW1M-P amplitudes at node `x`. -/
public theorem qw1mNodeStepM_ret {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) (j : Fin 8) :
    (qw1mNodeStepM a₀ b₀ c₀ d₀ A x).ret j = qw1mAmpStep a₀ b₀ c₀ d₀ A x j := by
  fin_cases j <;> simp [qw1mNodeStepM]

/-- Updating the 8 amplitudes at node `x` under QW1M-P also uses exactly **16 multiplications and
8 additions** (`main.tex:354`). -/
public theorem qw1mNodeStepM_time {n : ℕ} (a₀ b₀ c₀ d₀ : ℂ) (A : ZMod n → Fin 8 → ℂ)
    (x : ZMod n) :
    (qw1mNodeStepM a₀ b₀ c₀ d₀ A x).time = ⟨0, 16, 8, 0⟩ := by
  simp only [qw1mNodeStepM, TimeM.time_bind, TimeM.time_pure, comb2M_time]
  ext <;> decide

/-- One instrumented step across all `n` nodes of the cycle controlled by `bit`. -/
public noncomputable def classicalStepM (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (bit : Bool)
    (A : ZMod n → Fin 8 → ℂ) : TimeM ArithCost (ZMod n → Fin 8 → ℂ) :=
  mapZModM fun x ↦
    if bit then
      qw2mNodeStepM (Real.cos θ₁) (Real.sin θ₁) (Real.sin θ₁) (-(Real.cos θ₁ : ℂ)) A x
    else
      qw1mNodeStepM (Real.cos θ₀) (Real.sin θ₀) (Real.sin θ₀) (-(Real.cos θ₀ : ℂ)) A x

/-- `classicalStepM` computes `classicalAmpStep` exactly. -/
public theorem classicalStepM_ret (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (bit : Bool)
    (A : ZMod n → Fin 8 → ℂ) :
    (classicalStepM n θ₀ θ₁ bit A).ret = classicalAmpStep θ₀ θ₁ bit A := by
  funext x j
  rw [classicalStepM, mapZModM_ret]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, classicalAmpStep_false]
    exact qw1mNodeStepM_ret _ _ _ _ A x j
  · simp only [↓reduceIte, classicalAmpStep_true]
    exact qw2mNodeStepM_ret _ _ _ _ A x j

/-- One step across `n` nodes uses exactly `16n` multiplications and `8n` additions (`24n` basic
operations, `main.tex:354`). -/
public theorem classicalStepM_time (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (bit : Bool)
    (A : ZMod n → Fin 8 → ℂ) :
    (classicalStepM n θ₀ θ₁ bit A).time = ⟨0, 16 * n, 8 * n, 0⟩ := by
  rw [classicalStepM, mapZModM_time]
  have hnode (x : ZMod n) :
      (if bit then
        qw2mNodeStepM (Real.cos θ₁) (Real.sin θ₁) (Real.sin θ₁) (-(Real.cos θ₁ : ℂ)) A x
      else
        qw1mNodeStepM (Real.cos θ₀) (Real.sin θ₀) (Real.sin θ₀) (-(Real.cos θ₀ : ℂ)) A x).time =
      ⟨0, 16, 8, 0⟩ := by
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact qw1mNodeStepM_time _ _ _ _ A x
    · simp only [↓reduceIte]
      exact qw2mNodeStepM_time _ _ _ _ A x
  simp_rw [hnode]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_arithCost]
  simp only [zero_mul]

/-- Monadic fold running a list of message bits from an initial amplitude table `A`. -/
public noncomputable def classicalStepsM (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) :
    List Bool → (ZMod n → Fin 8 → ℂ) → TimeM ArithCost (ZMod n → Fin 8 → ℂ)
  | [], A => pure A
  | b :: bs, A => do
    let A' ← classicalStepM n θ₀ θ₁ b A
    classicalStepsM n θ₀ θ₁ bs A'

/-- `classicalStepsM` agrees with `List.foldl classicalAmpStep`. -/
public theorem classicalStepsM_ret (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (msg : List Bool)
    (A : ZMod n → Fin 8 → ℂ) :
    (classicalStepsM n θ₀ θ₁ msg A).ret =
      msg.foldl (fun acc b ↦ classicalAmpStep θ₀ θ₁ b acc) A := by
  induction msg generalizing A with
  | nil => simp [classicalStepsM]
  | cons b bs ih =>
    simp only [classicalStepsM, TimeM.ret_bind, classicalStepM_ret, List.foldl_cons]
    exact ih _

/-- Exact cost of `M` walk steps on an `n`-node cycle: `16nM` multiplications and `8nM` additions
(`main.tex:356`). -/
public theorem classicalStepsM_time (n : ℕ) [NeZero n] (θ₀ θ₁ : ℝ) (msg : List Bool)
    (A : ZMod n → Fin 8 → ℂ) :
    (classicalStepsM n θ₀ θ₁ msg A).time = ⟨0, 16 * n * msg.length, 8 * n * msg.length, 0⟩ := by
  induction msg generalizing A with
  | nil =>
    simp only [classicalStepsM, TimeM.time_pure, List.length_nil, mul_zero]
    rfl
  | cons b bs ih =>
    simp only [classicalStepsM, TimeM.time_bind, classicalStepM_time, ih, List.length_cons]
    ext <;> simp <;> ring

/-- Full instrumented classical walk simulation from `|ψ₀⟩` through `msg`. -/
public noncomputable def classicalRunM (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    TimeM ArithCost (ZMod n → Fin 8 → ℂ) := do
  let A₀ ← initAmpM n α
  classicalStepsM n θ₀ θ₁ msg A₀

/-- `classicalRunM` computes the exact amplitudes of `finalState`. -/
public theorem classicalRunM_ret (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool)
    (x : ZMod n) (j : Fin 8) :
    (classicalRunM n θ₀ θ₁ α msg).ret x j = amp (finalState n θ₀ θ₁ α msg) x j := by
  simp only [classicalRunM, TimeM.ret_bind, initAmpM_ret, classicalStepsM_ret,
    ← classicalAmpRun_eq_foldl]
  exact classicalAmpRun_eq_amp_finalState n θ₀ θ₁ α msg x j

/-- Instrumented hash extraction from final amplitudes `{A_M^{x, j}}`: per node, sums 8 squared
moduli (`16` real multiplications and `15` real additions), scales by `10^l` (`1` multiplication),
and applies `⌊·⌋ mod 2^m` (`1` modulo operation) (`main.tex:356`). -/
public noncomputable def extractHashM (P : QHFMParams) (A : ZMod P.n → Fin 8 → ℂ) :
    TimeM ArithCost (Fin (P.n * P.m) → Bool) := do
  let blocks ← mapZModM fun x : ZMod P.n ↦ do
    TimeM.tick ⟨0, 17, 15, 1⟩
    let p : ℝ := ∑ j : Fin 8, ‖A x j‖ ^ 2
    pure (blockBits P.m (blockVal P.m P.l p))
  pure fun idx ↦
    let pair := finProdFinEquiv.symm idx
    blocks (pair.1.val : ZMod P.n) pair.2

/-- Exact cost of hash extraction across `n` nodes: `17n` multiplications, `15n` additions, and `n`
modulo operations (`O(n)` multiplications and `O(n)` modulo operations, `main.tex:356`). -/
public theorem extractHashM_time (P : QHFMParams) (A : ZMod P.n → Fin 8 → ℂ) :
    (extractHashM P A).time = ⟨0, 17 * P.n, 15 * P.n, P.n⟩ := by
  simp only [extractHashM, TimeM.time_bind, TimeM.time_pure, add_zero, mapZModM_time,
    TimeM.time_tick]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_arithCost]
  simp only [zero_mul, one_mul]

/-- Full instrumented classical QHFM-P hashing algorithm (`main.tex:354–356`). -/
public noncomputable def qhfmHashM (P : QHFMParams) (msg : List Bool) :
    TimeM ArithCost (Fin (P.n * P.m) → Bool) := do
  let A ← classicalRunM P.n P.θ₀ P.θ₁ P.α msg
  extractHashM P A

/-- **Correctness of the classical algorithm**: `qhfmHashM` returns the exact hash value
`qhfmHash P msg` defined by the unitary quantum walk `U_{msg}` (Sections 3 and 6). -/
public theorem qhfmHashM_ret (P : QHFMParams) (msg : List Bool) :
    (qhfmHashM P msg).ret = qhfmHash P msg := by
  funext idx
  simp only [qhfmHashM, extractHashM, TimeM.ret_bind, TimeM.ret_pure, mapZModM_ret, qhfmHash_apply]
  congr 2
  rw [posProb_eq_sum_fin8]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [classicalRunM_ret]

/-- **Exact total arithmetic cost of `qhfmHashM`**: `8n` assignments, `(16M + 17)n` multiplications,
`(8M + 15)n` additions, and `n` modulo operations (`main.tex:354–356`). -/
public theorem qhfmHashM_time (P : QHFMParams) (msg : List Bool) :
    (qhfmHashM P msg).time =
      ⟨8 * P.n, 16 * P.n * msg.length + 17 * P.n, 8 * P.n * msg.length + 15 * P.n, P.n⟩ := by
  simp only [qhfmHashM, classicalRunM, TimeM.time_bind, initAmpM_time, classicalStepsM_time,
    extractHashM_time]
  ext <;> simp

/-- Exact total basic operation count of `qhfmHashM`: `24 * n * M + 41 * n`. -/
public theorem qhfmHashM_totalOps (P : QHFMParams) (msg : List Bool) :
    (qhfmHashM P msg).time.totalOps = 24 * P.n * msg.length + 41 * P.n := by
  rw [qhfmHashM_time, ArithCost.totalOps_eq]
  dsimp only
  ring

/-! ### Working Space and Asymptotic `O(ML)` Time / `O(L)` Space Bounds (`main.tex:356`) -/

/-- Working memory footprint (in scalar/bit cells) of the double-buffered classical QHFM-P
simulation: two `8n`-entry amplitude buffers (`16n`), `n` node probabilities, and `nm` hash bits
(`main.tex:356`). -/
public def qhfmWorkingSpace (n m : ℕ) : ℕ :=
  16 * n + n + n * m

/-- Closed total basic operation count as a function of constant `m`, message bit-length `M`, and
output bit-length `L` (with `n = L / m` cycle nodes, `main.tex:356`). -/
public def qhfmTotalOps (m M L : ℕ) : ℕ :=
  24 * (L / m) * M + 41 * (L / m)

/-- Working space as a function of constant `m` and output bit-length `L` (`n = L / m` nodes). -/
public def qhfmSpace (m L : ℕ) : ℕ :=
  qhfmWorkingSpace (L / m) m

/-- For any `P : QHFMParams` with `L = P.n * P.m`, `qhfmHashM_totalOps` equals
`qhfmTotalOps P.m msg.length (P.n * P.m)`. -/
public theorem qhfmHashM_totalOps_eq_qhfmTotalOps (P : QHFMParams) (msg : List Bool) :
    (qhfmHashM P msg).time.totalOps = qhfmTotalOps P.m msg.length (P.n * P.m) := by
  rw [qhfmHashM_totalOps, qhfmTotalOps, Nat.mul_div_cancel P.n P.hm_pos]

/-- One-step arithmetic cost across `n` nodes is `O(n)` (`main.tex:354`). -/
public theorem oneStep_totalOps_isBigO :
    (fun n : ℕ ↦ ((24 * n : ℕ) : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine IsBigO.of_bound 24 ?_
  filter_upwards with n
  rw [Real.norm_natCast, Real.norm_natCast]
  push_cast
  linarith

/-- Cycle node count `L / m` is `O(L)` for any constant `m` (`main.tex:356`). -/
public theorem nodes_isBigO (m : ℕ) :
    (fun L : ℕ ↦ ((L / m : ℕ) : ℝ)) =O[atTop] (fun L : ℕ ↦ (L : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards with L
  rw [Real.norm_natCast, Real.norm_natCast, one_mul]
  exact_mod_cast Nat.div_le_self L m

/-- Initialization time `8 * (L / m)` is `O(L)` (`main.tex:356`). -/
public theorem init_ops_isBigO (m : ℕ) :
    (fun L : ℕ ↦ ((8 * (L / m) : ℕ) : ℝ)) =O[atTop] (fun L : ℕ ↦ (L : ℝ)) := by
  refine IsBigO.of_bound 8 ?_
  filter_upwards with L
  rw [Real.norm_natCast, Real.norm_natCast]
  push_cast
  have hle : ((L / m : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L m
  linarith

/-- Hash extraction uses `O(L)` multiplications and `O(L)` modulo operations (`main.tex:356`). -/
public theorem extract_ops_isBigO (m : ℕ) :
    ((fun L : ℕ ↦ ((17 * (L / m) : ℕ) : ℝ)) =O[atTop] (fun L : ℕ ↦ (L : ℝ))) ∧
    ((fun L : ℕ ↦ ((L / m : ℕ) : ℝ)) =O[atTop] (fun L : ℕ ↦ (L : ℝ))) := by
  constructor
  · refine IsBigO.of_bound 17 ?_
    filter_upwards with L
    rw [Real.norm_natCast, Real.norm_natCast]
    push_cast
    have hle : ((L / m : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L m
    linarith
  · exact nodes_isBigO m

/-- Explicit bilinear upper bound: for every `m`, every `M ≥ 1`, and every `L`,
`qhfmTotalOps m M L ≤ 65 * (M * L)`. -/
public theorem qhfmTotalOps_le (m M L : ℕ) (hM : 1 ≤ M) :
    qhfmTotalOps m M L ≤ 65 * (M * L) := by
  unfold qhfmTotalOps
  have hdiv : L / m ≤ L := Nat.div_le_self L m
  have h1 : 24 * (L / m) * M ≤ 24 * (M * L) := by
    calc 24 * (L / m) * M ≤ 24 * L * M := by gcongr
    _ = 24 * (M * L) := by ring
  have h2 : 41 * (L / m) ≤ 41 * (M * L) := by
    calc 41 * (L / m) ≤ 41 * L := by gcongr
    _ = 41 * (1 * L) := by ring
    _ ≤ 41 * (M * L) := by gcongr
  omega

/-- **Section 6 Time Complexity (`main.tex:356`)**: for any fixed constant `m`, the total classical
time complexity of `QHFM-P-L` on an `M`-bit message is `O(M · L)`. -/
public theorem qhfm_time_isBigO (m : ℕ) :
    (fun p : ℕ × ℕ ↦ (qhfmTotalOps m p.1 p.2 : ℝ)) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 65 ?_
  have hmem : Set.Ici (1 : ℕ) ×ˢ Set.univ ∈ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) :=
    Filter.prod_mem_prod (Filter.Ici_mem_atTop 1) Filter.univ_mem
  filter_upwards [hmem] with ⟨M, L⟩ hML
  simp only [Set.mem_prod, Set.mem_Ici, Set.mem_univ, and_true] at hML
  simp only [Real.norm_natCast]
  exact_mod_cast qhfmTotalOps_le m M L hML

/-- Explicit linear space bound independent of message length `M`:
`qhfmSpace m L ≤ (17 + m) * L`. -/
public theorem qhfmSpace_le (m L : ℕ) :
    qhfmSpace m L ≤ (17 + m) * L := by
  unfold qhfmSpace qhfmWorkingSpace
  have hdiv : L / m ≤ L := Nat.div_le_self L m
  calc 16 * (L / m) + L / m + L / m * m
      ≤ 16 * L + L + L * m := by gcongr
    _ = (17 + m) * L := by ring

/-- **Section 6 Space Complexity (`main.tex:356`)**: for any fixed constant `m`, the classical
working memory space of `QHFM-P-L` is `O(L)` (and independent of the message length `M`). -/
public theorem qhfm_space_isBigO (m : ℕ) :
    (fun L : ℕ ↦ (qhfmSpace m L : ℝ)) =O[atTop] (fun L : ℕ ↦ (L : ℝ)) := by
  refine IsBigO.of_bound ((17 + m : ℕ) : ℝ) ?_
  filter_upwards with L
  simp only [Real.norm_natCast]
  exact_mod_cast qhfmSpace_le m L

/-- Bivariate space complexity: `qhfmSpace m L = O(L)` as `(M, L) → (∞, ∞)` (`main.tex:356`). -/
public theorem qhfm_space_isBigO_prod (m : ℕ) :
    (fun p : ℕ × ℕ ↦ (qhfmSpace m p.2 : ℝ)) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) := by
  refine IsBigO.of_bound ((17 + m : ℕ) : ℝ) ?_
  filter_upwards with ⟨_, L⟩
  simp only [Real.norm_natCast]
  exact_mod_cast qhfmSpace_le m L

end Papers.arxiv_2308_05357
