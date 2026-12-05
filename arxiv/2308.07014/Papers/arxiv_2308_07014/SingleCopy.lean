module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.Defs
public import Cslib.Probability.PMF

/-!
# Adaptive Single-Copy Clifford Measurement Algorithms (`arXiv:2308.07014`)

This module defines the adaptive single-copy Clifford-measurement quantum algorithm model
`SingleCopyAlgo` used to state and verify Theorem 8 (`thm:learn-cs`), Lemma 9 (`lem:tomography`),
and Theorem 10 (`thm:final-learn`) of `arXiv:2308.07014`, together with exact Born-rule
output-distribution semantics (`run`), sample complexity (`sampleCount`), and gate/classical time
complexity (`timeCost`).

## Main definitions

* `Papers.arxiv_2308_07014.cliffordMeasure`: single-copy computational-basis measurement
  distribution after applying a Clifford circuit `C`.
* `Papers.arxiv_2308_07014.SingleCopyAlgo`: adaptive single-copy Clifford-measurement decision
  trees with exact Born-rule `PMF` semantics (`run`), `sampleCount`, `timeCost`, `bind`, and
  `replicate`.
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding

public section

/-- Outcome distribution of measuring a single copy of `ψ` in the computational basis after
applying Clifford circuit `C`. -/
noncomputable def cliffordMeasure {n : ℕ} (C : CliffordCircuit n) (ψ : QubitHilbert (Fin n))
    (hψ : ‖ψ‖ = 1) : PMF (Fin n → ZMod 2) :=
  Cslib.Quantum.measure (CliffordCircuit.eval C ψ) (by rw [CliffordCircuit.norm_eval, hψ])

theorem cliffordMeasure_apply {n : ℕ} (C : CliffordCircuit n) (ψ : QubitHilbert (Fin n))
    (hψ : ‖ψ‖ = 1) (y : Fin n → ZMod 2) :
    cliffordMeasure C ψ hψ y = ENNReal.ofReal (‖(CliffordCircuit.eval C ψ).ofLp y‖ ^ 2) := by rfl

/-- An adaptive **single-copy Clifford-measurement quantum algorithm** on `n`-qubit states returning
a classical output in `α`. Every quantum interaction consumes one fresh copy of `|ψ⟩`, applies a
Clifford circuit `C`, and measures in the computational basis (`main.tex:255, 497, 639, 651`). -/
inductive SingleCopyAlgo (n : ℕ) (α : Type) : Type
  /-- Terminate and output `a` after `ops` classical post-processing operations. -/
  | done (a : α) (ops : ℕ) : SingleCopyAlgo n α
  /-- Draw a uniform random index in `Fin m` (`m > 0`) and continue. -/
  | sampleUniform (m : ℕ) (hm : 0 < m) (cont : Fin m → SingleCopyAlgo n α) : SingleCopyAlgo n α
  /-- Perform a single-copy Clifford measurement with circuit `C` (plus `preOps` classical
  preparation operations) and branch on the `n`-bit computational-basis outcome. -/
  | measureClifford (C : CliffordCircuit n) (preOps : ℕ)
      (cont : (Fin n → ZMod 2) → SingleCopyAlgo n α) : SingleCopyAlgo n α

namespace SingleCopyAlgo

variable {n : ℕ}

/-- Exact Born-rule output distribution `PMF α` of running `algo` on fresh independent copies of
unit state `ψ`. -/
noncomputable def run {α : Type} :
    SingleCopyAlgo n α → (ψ : QubitHilbert (Fin n)) → ‖ψ‖ = 1 → PMF α
  | .done a _, _, _ => PMF.pure a
  | .sampleUniform m hm cont, ψ, hψ =>
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      (Cslib.Probability.PMF.uniformOfFintype (Fin m)).bind fun i ↦ (cont i).run ψ hψ
  | .measureClifford C _ cont, ψ, hψ =>
      (cliffordMeasure C ψ hψ).bind fun y ↦ (cont y).run ψ hψ

@[simp] theorem run_done {α : Type} (a : α) (ops : ℕ) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    (SingleCopyAlgo.done (n := n) a ops).run ψ hψ = PMF.pure a := by rfl

@[simp] theorem run_sampleUniform {α : Type} (m : ℕ) (hm : 0 < m)
    (cont : Fin m → SingleCopyAlgo n α) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    (SingleCopyAlgo.sampleUniform m hm cont).run ψ hψ =
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      (Cslib.Probability.PMF.uniformOfFintype (Fin m)).bind fun i ↦ (cont i).run ψ hψ := by rfl

@[simp] theorem run_measureClifford {α : Type} (C : CliffordCircuit n) (preOps : ℕ)
    (cont : (Fin n → ZMod 2) → SingleCopyAlgo n α) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    (SingleCopyAlgo.measureClifford C preOps cont).run ψ hψ =
      (cliffordMeasure C ψ hψ).bind fun y ↦ (cont y).run ψ hψ := by rfl

/-- Worst-case number of single-copy measurements (copies of `|ψ⟩`) consumed by `algo`. -/
def sampleCount {α : Type} : SingleCopyAlgo n α → ℕ
  | .done _ _ => 0
  | .sampleUniform _ _ cont => Finset.univ.sup fun i ↦ (cont i).sampleCount
  | .measureClifford _ _ cont => 1 + Finset.univ.sup fun y ↦ (cont y).sampleCount

@[simp] theorem sampleCount_done {α : Type} (a : α) (ops : ℕ) :
    (SingleCopyAlgo.done (n := n) a ops).sampleCount = 0 := by rfl

@[simp] theorem sampleCount_sampleUniform {α : Type} (m : ℕ) (hm : 0 < m)
    (cont : Fin m → SingleCopyAlgo n α) :
    (SingleCopyAlgo.sampleUniform m hm cont).sampleCount =
      Finset.univ.sup fun i ↦ (cont i).sampleCount := by rfl

@[simp] theorem sampleCount_measureClifford {α : Type} (C : CliffordCircuit n) (preOps : ℕ)
    (cont : (Fin n → ZMod 2) → SingleCopyAlgo n α) :
    (SingleCopyAlgo.measureClifford C preOps cont).sampleCount =
      1 + Finset.univ.sup fun y ↦ (cont y).sampleCount := by rfl

/-- Worst-case total quantum gate + measurement + classical operation time of `algo`. -/
def timeCost {α : Type} : SingleCopyAlgo n α → ℕ
  | .done _ ops => ops
  | .sampleUniform m _ cont =>
      (Nat.log 2 m + 1) + Finset.univ.sup fun i ↦ (cont i).timeCost
  | .measureClifford C preOps cont =>
      preOps + C.length + n + Finset.univ.sup fun y ↦ (cont y).timeCost

@[simp] theorem timeCost_done {α : Type} (a : α) (ops : ℕ) :
    (SingleCopyAlgo.done (n := n) a ops).timeCost = ops := by rfl

@[simp] theorem timeCost_sampleUniform {α : Type} (m : ℕ) (hm : 0 < m)
    (cont : Fin m → SingleCopyAlgo n α) :
    (SingleCopyAlgo.sampleUniform m hm cont).timeCost =
      (Nat.log 2 m + 1) + Finset.univ.sup fun i ↦ (cont i).timeCost := by rfl

@[simp] theorem timeCost_measureClifford {α : Type} (C : CliffordCircuit n) (preOps : ℕ)
    (cont : (Fin n → ZMod 2) → SingleCopyAlgo n α) :
    (SingleCopyAlgo.measureClifford C preOps cont).timeCost =
      preOps + C.length + n + Finset.univ.sup fun y ↦ (cont y).timeCost := by rfl

/-- Account for `k` additional classical operations without adding any quantum measurements. -/
def addTime {α : Type} (k : ℕ) : SingleCopyAlgo n α → SingleCopyAlgo n α
  | .done a ops => .done a (k + ops)
  | .sampleUniform m hm cont => .sampleUniform m hm fun i ↦ addTime k (cont i)
  | .measureClifford C preOps cont => .measureClifford C (k + preOps) cont

@[simp] theorem run_addTime {α : Type} (k : ℕ) (A : SingleCopyAlgo n α)
    (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    (addTime k A).run ψ hψ = A.run ψ hψ := by
  induction A with
  | done a ops => rfl
  | sampleUniform m hm cont ih =>
      simp only [addTime, run]
      congr 1; funext i; exact ih i
  | measureClifford C preOps cont _ => rfl

@[simp] theorem sampleCount_addTime {α : Type} (k : ℕ) (A : SingleCopyAlgo n α) :
    (addTime k A).sampleCount = A.sampleCount := by
  induction A with
  | done a ops => rfl
  | sampleUniform m hm cont ih =>
      simp only [addTime, sampleCount]
      congr 1; funext i; exact ih i
  | measureClifford C preOps cont _ => rfl

private lemma finset_sup_const_add {ι : Type*} [Fintype ι] [Nonempty ι] (k : ℕ) (f : ι → ℕ) :
    Finset.univ.sup (fun i ↦ k + f i) = k + Finset.univ.sup f := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ i)) k
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hle : ∀ i ∈ (Finset.univ : Finset ι), f i ≤ Finset.univ.sup (fun j ↦ k + f j) - k := by
      intro i _
      have hi : k + f i ≤ Finset.univ.sup (fun j ↦ k + f j) :=
        Finset.le_sup (f := fun j ↦ k + f j) (Finset.mem_univ i)
      omega
    have hsup : Finset.univ.sup f ≤ Finset.univ.sup (fun j ↦ k + f j) - k := Finset.sup_le hle
    have hge : k ≤ Finset.univ.sup (fun j ↦ k + f j) :=
      le_trans (Nat.le_add_right k (f i₀))
        (Finset.le_sup (f := fun j ↦ k + f j) (Finset.mem_univ i₀))
    omega

@[simp] theorem timeCost_addTime {α : Type} (k : ℕ) (A : SingleCopyAlgo n α) :
    (addTime k A).timeCost = k + A.timeCost := by
  induction A with
  | done a ops => rfl
  | sampleUniform m hm cont ih =>
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      simp only [addTime, timeCost]
      have hfn : (fun i : Fin m ↦ (addTime k (cont i)).timeCost) =
          fun i ↦ k + (cont i).timeCost := funext ih
      rw [hfn, finset_sup_const_add]
      omega
  | measureClifford C preOps cont _ =>
      simp only [addTime, timeCost]; omega

/-- Sequential composition of adaptive single-copy Clifford algorithms. -/
def bind {α β : Type} : SingleCopyAlgo n α → (α → SingleCopyAlgo n β) → SingleCopyAlgo n β
  | .done a ops, f => addTime ops (f a)
  | .sampleUniform m hm cont, f => .sampleUniform m hm fun i ↦ (cont i).bind f
  | .measureClifford C preOps cont, f => .measureClifford C preOps fun y ↦ (cont y).bind f

@[simp] theorem run_bind {α β : Type} (A : SingleCopyAlgo n α) (f : α → SingleCopyAlgo n β)
    (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1) :
    (A.bind f).run ψ hψ = (A.run ψ hψ).bind fun a ↦ (f a).run ψ hψ := by
  induction A with
  | done a ops => simp [bind]
  | sampleUniform m hm cont ih =>
      simp only [bind, run, PMF.bind_bind]
      congr 1; funext i; exact ih i
  | measureClifford C preOps cont ih =>
      simp only [bind, run, PMF.bind_bind]
      congr 1; funext y; exact ih y

theorem sampleCount_bind_le {α β : Type} (A : SingleCopyAlgo n α) (f : α → SingleCopyAlgo n β)
    {S : ℕ} (hS : ∀ a, (f a).sampleCount ≤ S) :
    (A.bind f).sampleCount ≤ A.sampleCount + S := by
  induction A with
  | done a ops => simp [bind, hS a]
  | sampleUniform m hm cont ih =>
      simp only [bind, sampleCount]
      refine Finset.sup_le fun i _ ↦ (ih i).trans ?_
      exact Nat.add_le_add_right
        (Finset.le_sup (f := fun j ↦ (cont j).sampleCount) (Finset.mem_univ i)) S
  | measureClifford C preOps cont ih =>
      simp only [bind, sampleCount]
      have hsup : Finset.univ.sup (fun y ↦ ((cont y).bind f).sampleCount) ≤
          Finset.univ.sup (fun y ↦ (cont y).sampleCount) + S :=
        Finset.sup_le fun y _ ↦
          (ih y).trans (Nat.add_le_add_right
            (Finset.le_sup (f := fun z ↦ (cont z).sampleCount) (Finset.mem_univ y)) S)
      omega

theorem timeCost_bind_le {α β : Type} (A : SingleCopyAlgo n α) (f : α → SingleCopyAlgo n β)
    {T : ℕ} (hT : ∀ a, (f a).timeCost ≤ T) :
    (A.bind f).timeCost ≤ A.timeCost + T := by
  induction A with
  | done a ops =>
      simp only [bind, timeCost, timeCost_addTime]
      exact Nat.add_le_add_left (hT a) ops
  | sampleUniform m hm cont ih =>
      simp only [bind, timeCost]
      have hsup : Finset.univ.sup (fun i ↦ ((cont i).bind f).timeCost) ≤
          Finset.univ.sup (fun i ↦ (cont i).timeCost) + T :=
        Finset.sup_le fun i _ ↦
          (ih i).trans (Nat.add_le_add_right
            (Finset.le_sup (f := fun j ↦ (cont j).timeCost) (Finset.mem_univ i)) T)
      omega
  | measureClifford C preOps cont ih =>
      simp only [bind, timeCost]
      have hsup : Finset.univ.sup (fun y ↦ ((cont y).bind f).timeCost) ≤
          Finset.univ.sup (fun y ↦ (cont y).timeCost) + T :=
        Finset.sup_le fun y _ ↦
          (ih y).trans (Nat.add_le_add_right
            (Finset.le_sup (f := fun z ↦ (cont z).timeCost) (Finset.mem_univ y)) T)
      omega

/-- Run `k` independent copies of `A` and collect their outputs as a `Fin k → α` vector. -/
def replicate {α : Type} : (k : ℕ) → SingleCopyAlgo n α → SingleCopyAlgo n (Fin k → α)
  | 0, _ => .done Fin.elim0 0
  | k + 1, A =>
      A.bind fun a ↦ (replicate k A).bind fun rest ↦ .done (Fin.cons a rest) 0

@[simp] theorem replicate_zero {α : Type} (A : SingleCopyAlgo n α) :
    replicate 0 A = .done Fin.elim0 0 := by rfl

@[simp] theorem replicate_succ {α : Type} (k : ℕ) (A : SingleCopyAlgo n α) :
    replicate (k + 1) A =
      A.bind fun a ↦ (replicate k A).bind fun rest ↦ .done (Fin.cons a rest) 0 := by rfl

theorem sampleCount_replicate_le {α : Type} (k : ℕ) (A : SingleCopyAlgo n α) :
    (replicate k A).sampleCount ≤ k * A.sampleCount := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [replicate_succ]
      refine (sampleCount_bind_le A _ (S := k * A.sampleCount) fun a ↦ ?_).trans ?_
      · exact (sampleCount_bind_le (replicate k A) _ (S := 0) fun _ ↦ by simp).trans
          (by simpa using ih)
      · rw [Nat.succ_mul, add_comm]

theorem timeCost_replicate_le {α : Type} (k : ℕ) (A : SingleCopyAlgo n α) :
    (replicate k A).timeCost ≤ k * A.timeCost := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [replicate_succ]
      refine (timeCost_bind_le A _ (T := k * A.timeCost) fun a ↦ ?_).trans ?_
      · exact (timeCost_bind_le (replicate k A) _ (T := 0) fun _ ↦ by simp).trans
          (by simpa using ih)
      · rw [Nat.succ_mul, add_comm]

end SingleCopyAlgo

end

end Papers.arxiv_2308_07014
