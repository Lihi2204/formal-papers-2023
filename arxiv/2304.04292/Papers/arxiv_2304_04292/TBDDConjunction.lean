module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Randal E. Bryant, "Proof
   Generation for CDCL Solvers Using Gauss-Jordan Elimination", arXiv:2304.04292,
   https://arxiv.org/abs/2304.04292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04292.TrustedBDD
import Mathlib.Order.RelClasses

/-!
# Ordered BDD Conjunction and Proof-Generating `TBDD` Conjunction

This module formalizes the proof-generating conjunction operation (`andBDD` and `tbddConjunction`)
on Trusted BDDs from Section 2.1 of Mate Soos and Randal E. Bryant, *Proof Generation for CDCL
Solvers Using Gauss-Jordan Elimination* (`arXiv:2304.04292`, `main.tex`, lines 462–465).

Given two ordered `TBDD`s `U` and `V` under any decidable strict total variable order `lt`,
`andBDD lt B₁ B₂` builds the ordered Cartesian-product conjunction BDD, and `tbddConjunction`
encodes it into `ProofState φ`, recursively derives `¬u ∨ ¬v ∨ w` via verified RUP steps, and
emits the root unit clause `[w]`.

## Main definitions

- `Papers.arxiv_2304_04292.andBDD`: ordered Cartesian-product conjunction of two BDDs.
- `Papers.arxiv_2304_04292.tbddConjunction`: proof-generating `TBDD` conjunction operation.

## Main results

- `Papers.arxiv_2304_04292.eval_andBDD`: `(andBDD lt B₁ B₂).eval σ = (B₁.eval σ && B₂.eval σ)`.
- `Papers.arxiv_2304_04292.varsLt_andBDD`: variable-bound preservation for `andBDD`.
- `Papers.arxiv_2304_04292.isOrderedBy_andBDD`: variable-ordering preservation for `andBDD`.
-/

public section

namespace Papers.arxiv_2304_04292

open Cslib.Logic.PL (Literal Clause CNF)
open Cslib.BranchingPrograms (BranchingProgram)

section Conjunction

/-- Pair index `(u, v) ↦ u * n + v` in `Fin (m * n)`, strictly monotone in the product order. -/
private def pairIdx {m n : ℕ} (u : Fin m) (v : Fin n) : Fin (m * n) :=
  ⟨u.1 * n + v.1, by
    have hu : u.1 + 1 ≤ m := u.isLt
    have h1 : u.1 * n + v.1 < u.1 * n + n := Nat.add_lt_add_left v.isLt _
    have h2 : u.1 * n + n = (u.1 + 1) * n := by rw [Nat.succ_mul]
    have h3 : (u.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n hu
    omega⟩

private theorem pairIdx_lt_left {m n : ℕ} {u' u : Fin m} {v' v : Fin n} (hu : u' < u) :
    (pairIdx u' v').1 < (pairIdx u v).1 := by
  simp only [pairIdx]
  have h1 : u'.1 + 1 ≤ u.1 := hu
  have h2 : (u'.1 + 1) * n ≤ u.1 * n := Nat.mul_le_mul_right n h1
  have h3 : u'.1 * n + n = (u'.1 + 1) * n := by rw [Nat.succ_mul]
  have hv' : v'.1 < n := v'.isLt
  omega

private theorem pairIdx_lt_right {m n : ℕ} {u : Fin m} {v' v : Fin n} (hv : v' < v) :
    (pairIdx u v').1 < (pairIdx u v).1 := by
  simp only [pairIdx]
  exact Nat.add_lt_add_left hv _

private theorem pairIdx_div {m n : ℕ} (u : Fin m) (v : Fin n) :
    (pairIdx u v).1 / n = u.1 := by
  have hn : 0 < n := Fin.pos v
  simp only [pairIdx]
  rw [Nat.mul_comm u.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]

private theorem pairIdx_mod {m n : ℕ} (u : Fin m) (v : Fin n) :
    (pairIdx u v).1 % n = v.1 := by
  simp only [pairIdx]
  rw [Nat.mul_comm u.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

private theorem div_lt_left_of_lt_mul {m n k : ℕ} (hk : k < m * n) : k / n < m :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ hk)

private def andStepPair (lt : ℕ → ℕ → Prop) [DecidableRel lt]
    (B₁ B₂ : BranchingProgram ℕ Bool) (u : Fin B₁.size) (v : Fin B₂.size) :
    BranchingProgram.Step ℕ Bool (Fin (pairIdx u v).1) :=
  match hu : bddGetStep B₁.nodes u, hv : bddGetStep B₂.nodes v with
  | .sink false, _ => .sink false
  | _, .sink false => .sink false
  | .sink true, .sink true => .sink true
  | .branch x nu, .sink true =>
    .branch x fun b =>
      ⟨(pairIdx (nu b) v).1, pairIdx_lt_left (bddGetStep_lt B₁.nodes u hu b)⟩
  | .sink true, .branch y nv =>
    .branch y fun b =>
      ⟨(pairIdx u (nv b)).1, pairIdx_lt_right (bddGetStep_lt B₂.nodes v hv b)⟩
  | .branch x nu, .branch y nv =>
    if lt x y then
      .branch x fun b =>
        ⟨(pairIdx (nu b) v).1, pairIdx_lt_left (bddGetStep_lt B₁.nodes u hu b)⟩
    else if lt y x then
      .branch y fun b =>
        ⟨(pairIdx u (nv b)).1, pairIdx_lt_right (bddGetStep_lt B₂.nodes v hv b)⟩
    else
      .branch x fun b =>
        ⟨(pairIdx (nu b) (nv b)).1, pairIdx_lt_left (bddGetStep_lt B₁.nodes u hu b)⟩

private def andStep (lt : ℕ → ℕ → Prop) [DecidableRel lt]
    (B₁ B₂ : BranchingProgram ℕ Bool) (i : Fin (B₁.size * B₂.size)) :
    BranchingProgram.Step ℕ Bool (Fin i.1) :=
  have hn : 0 < B₂.size := Fin.pos B₂.start
  let u : Fin B₁.size := ⟨i.1 / B₂.size, div_lt_left_of_lt_mul i.isLt⟩
  let v : Fin B₂.size := ⟨i.1 % B₂.size, Nat.mod_lt i.1 hn⟩
  have hi_eq : (pairIdx u v).1 = i.1 := by
    simp only [pairIdx, u, v]
    rw [Nat.mul_comm (i.1 / B₂.size) B₂.size, Nat.div_add_mod]
  stepMapNode (Fin.cast hi_eq) (andStepPair lt B₁ B₂ u v)

/-- **Ordered conjunction BDD `andBDD lt B₁ B₂`** (`main.tex:462-465`): Cartesian-product
construction computing `B₁.eval σ && B₂.eval σ` while preserving variable ordering `lt`. -/
def andBDD (lt : ℕ → ℕ → Prop) [DecidableRel lt] (B₁ B₂ : BranchingProgram ℕ Bool) :
    BranchingProgram ℕ Bool where
  size := B₁.size * B₂.size
  nodes := nodesOfSteps (andStep lt B₁ B₂) (B₁.size * B₂.size) le_rfl
  start := pairIdx B₁.start B₂.start

private theorem stepMapNode_andStepPair_congr (lt : ℕ → ℕ → Prop) [DecidableRel lt]
    (B₁ B₂ : BranchingProgram ℕ Bool)
    {u u' : Fin B₁.size} {v v' : Fin B₂.size} (hu : u' = u) (hv : v' = v)
    (hp : (pairIdx u' v').1 = (pairIdx u v).1) (hle : (pairIdx u v).1 ≤ B₁.size * B₂.size) :
    stepMapNode (Fin.castLE hle ∘ Fin.cast hp) (andStepPair lt B₁ B₂ u' v') =
      stepMapNode (Fin.castLE hle) (andStepPair lt B₁ B₂ u v) := by
  subst hu; subst hv; rfl

private theorem bddGetStep_andBDD_pair (lt : ℕ → ℕ → Prop) [DecidableRel lt]
    (B₁ B₂ : BranchingProgram ℕ Bool) (u : Fin B₁.size) (v : Fin B₂.size) :
    bddGetStep (andBDD lt B₁ B₂).nodes (pairIdx u v) =
      match bddGetStep B₁.nodes u, bddGetStep B₂.nodes v with
      | .sink false, _ => .sink false
      | _, .sink false => .sink false
      | .sink true, .sink true => .sink true
      | .branch x nu, .sink true => .branch x fun b => pairIdx (nu b) v
      | .sink true, .branch y nv => .branch y fun b => pairIdx u (nv b)
      | .branch x nu, .branch y nv =>
        if lt x y then .branch x fun b => pairIdx (nu b) v
        else if lt y x then .branch y fun b => pairIdx u (nv b)
        else .branch x fun b => pairIdx (nu b) (nv b) := by
  dsimp only [andBDD]
  rw [bddGetStep_nodesOfSteps]
  dsimp only [andStep]
  rw [stepMapNode_comp]
  have hu_eq : (⟨(pairIdx u v).1 / B₂.size,
      div_lt_left_of_lt_mul (pairIdx u v).isLt⟩ : Fin B₁.size) = u :=
    Fin.ext (pairIdx_div u v)
  have hv_eq : (⟨(pairIdx u v).1 % B₂.size,
      Nat.mod_lt (pairIdx u v).1 (Fin.pos B₂.start)⟩ : Fin B₂.size) = v :=
    Fin.ext (pairIdx_mod u v)
  rw [stepMapNode_andStepPair_congr lt B₁ B₂ hu_eq hv_eq]
  dsimp only [andStepPair]
  split
  · simp [stepMapNode_sink, *]
  · simp [stepMapNode_sink, *]
  · simp [stepMapNode_sink, *]
  · simp only [stepMapNode_branch, *]; congr 1
  · simp only [stepMapNode_branch, *]; congr 1
  · simp only [*]
    split_ifs <;> (simp only [stepMapNode_branch]; congr 1)

private theorem pairIdx_surj {m n : ℕ} (hn : 0 < n) (w : Fin (m * n)) :
    ∃ (u : Fin m) (v : Fin n), w = pairIdx u v := by
  refine ⟨⟨w.1 / n, div_lt_left_of_lt_mul w.isLt⟩, ⟨w.1 % n, Nat.mod_lt w.1 hn⟩, Fin.ext ?_⟩
  simp only [pairIdx]
  rw [Nat.mul_comm (w.1 / n) n, Nat.div_add_mod]

private theorem eval_andBDD_pair (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    (B₁ B₂ : BranchingProgram ℕ Bool) (σ : ℕ → Bool) :
    ∀ (u : Fin B₁.size) (v : Fin B₂.size),
      (andBDD lt B₁ B₂).nodes.eval σ (pairIdx u v) =
        (B₁.nodes.eval σ u && B₂.nodes.eval σ v) := by
  have haux : ∀ (k : ℕ) (u : Fin B₁.size) (v : Fin B₂.size), (pairIdx u v).1 = k →
      (andBDD lt B₁ B₂).nodes.eval σ (pairIdx u v) =
        (B₁.nodes.eval σ u && B₂.nodes.eval σ v) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u v hkv
      have hstep := bddGetStep_andBDD_pair lt B₁ B₂ u v
      rcases hu : bddGetStep B₁.nodes u with b₁ | ⟨x, nu⟩ <;>
        rcases hv : bddGetStep B₂.nodes v with b₂ | ⟨y, nv⟩
      · rw [eval_of_bddGetStep_sink _ _ _ hu, eval_of_bddGetStep_sink _ _ _ hv]
        cases b₁ <;> cases b₂ <;> simp only [hu, hv] at hstep <;>
          simp [eval_of_bddGetStep_sink _ _ _ hstep]
      · rw [eval_of_bddGetStep_sink _ _ _ hu]
        cases b₁
        · simp only [hu, hv] at hstep
          simp [eval_of_bddGetStep_sink _ _ _ hstep]
        · simp only [hu, hv] at hstep
          rw [eval_of_bddGetStep_branch _ _ _ hstep, eval_of_bddGetStep_branch _ _ _ hv]
          have hlt : (pairIdx u (nv (σ y))).1 < k :=
            hkv ▸ pairIdx_lt_right (bddGetStep_lt B₂.nodes v hv (σ y))
          rw [ih _ hlt u (nv (σ y)) rfl, eval_of_bddGetStep_sink _ _ _ hu]
      · rw [eval_of_bddGetStep_sink _ _ _ hv]
        cases b₂
        · simp only [hu, hv] at hstep
          simp [eval_of_bddGetStep_sink _ _ _ hstep]
        · simp only [hu, hv] at hstep
          rw [eval_of_bddGetStep_branch _ _ _ hstep, eval_of_bddGetStep_branch _ _ _ hu]
          have hlt : (pairIdx (nu (σ x)) v).1 < k :=
            hkv ▸ pairIdx_lt_left (bddGetStep_lt B₁.nodes u hu (σ x))
          rw [ih _ hlt (nu (σ x)) v rfl, eval_of_bddGetStep_sink _ _ _ hv]
      · simp only [hu, hv] at hstep
        split_ifs at hstep with hxy hyx
        · rw [eval_of_bddGetStep_branch _ _ _ hstep, eval_of_bddGetStep_branch _ _ _ hu]
          have hlt : (pairIdx (nu (σ x)) v).1 < k :=
            hkv ▸ pairIdx_lt_left (bddGetStep_lt B₁.nodes u hu (σ x))
          exact ih _ hlt (nu (σ x)) v rfl
        · rw [eval_of_bddGetStep_branch _ _ _ hstep, eval_of_bddGetStep_branch _ _ _ hv]
          have hlt : (pairIdx u (nv (σ y))).1 < k :=
            hkv ▸ pairIdx_lt_right (bddGetStep_lt B₂.nodes v hv (σ y))
          exact ih _ hlt u (nv (σ y)) rfl
        · have heq : x = y := by
            rcases trichotomous_of lt x y with h1 | h2 | h3
            · exact (hxy h1).elim
            · exact h2
            · exact (hyx h3).elim
          subst heq
          rw [eval_of_bddGetStep_branch _ _ _ hstep, eval_of_bddGetStep_branch _ _ _ hu,
            eval_of_bddGetStep_branch _ _ _ hv]
          have hlt : (pairIdx (nu (σ x)) (nv (σ x))).1 < k :=
            hkv ▸ pairIdx_lt_left (bddGetStep_lt B₁.nodes u hu (σ x))
          exact ih _ hlt (nu (σ x)) (nv (σ x)) rfl
  exact fun u v => haux (pairIdx u v).1 u v rfl

/-- Semantic correctness of `andBDD`: `(andBDD lt B₁ B₂).eval σ = (B₁.eval σ && B₂.eval σ)`. -/
theorem eval_andBDD (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    (B₁ B₂ : BranchingProgram ℕ Bool) (σ : ℕ → Bool) :
    (andBDD lt B₁ B₂).eval σ = (B₁.eval σ && B₂.eval σ) :=
  eval_andBDD_pair lt B₁ B₂ σ B₁.start B₂.start

/-- Variable-bound preservation of `andBDD`. -/
theorem varsLt_andBDD (lt : ℕ → ℕ → Prop) [DecidableRel lt]
    {B₁ B₂ : BranchingProgram ℕ Bool} {N : ℕ}
    (h₁ : BDDVarsLt B₁ N) (h₂ : BDDVarsLt B₂ N) :
    BDDVarsLt (andBDD lt B₁ B₂) N := by
  rw [bddVarsLt_iff]
  intro w x next hw
  obtain ⟨u, v, rfl⟩ := pairIdx_surj (Fin.pos B₂.start) w
  have hstep := bddGetStep_andBDD_pair lt B₁ B₂ u v
  rw [hw] at hstep
  rcases hu : bddGetStep B₁.nodes u with b₁ | ⟨x₁, nu⟩ <;>
    rcases hv : bddGetStep B₂.nodes v with b₂ | ⟨y₁, nv⟩
  · cases b₁ <;> cases b₂ <;> simp [hu, hv] at hstep
  · cases b₁
    · simp [hu, hv] at hstep
    · simp only [hu, hv] at hstep; cases hstep; exact h₂.lt hv
  · cases b₂
    · simp [hu, hv] at hstep
    · simp only [hu, hv] at hstep; cases hstep; exact h₁.lt hu
  · simp only [hu, hv] at hstep
    split_ifs at hstep
    · cases hstep; exact h₁.lt hu
    · cases hstep; exact h₂.lt hv
    · cases hstep; exact h₁.lt hu

private theorem andBDD_branch_var (lt : ℕ → ℕ → Prop) [DecidableRel lt]
    (B₁ B₂ : BranchingProgram ℕ Bool) {u : Fin B₁.size} {v : Fin B₂.size}
    {z : ℕ} {next : Bool → Fin (B₁.size * B₂.size)}
    (hw : bddGetStep (andBDD lt B₁ B₂).nodes (pairIdx u v) = .branch z next) :
    (∃ nu, bddGetStep B₁.nodes u = .branch z nu) ∨
    (∃ nv, bddGetStep B₂.nodes v = .branch z nv) := by
  have hstep := bddGetStep_andBDD_pair lt B₁ B₂ u v
  rw [hw] at hstep
  rcases hu : bddGetStep B₁.nodes u with b₁ | ⟨x₁, nu⟩ <;>
    rcases hv : bddGetStep B₂.nodes v with b₂ | ⟨y₁, nv⟩
  · cases b₁ <;> cases b₂ <;> simp [hu, hv] at hstep
  · cases b₁
    · simp [hu, hv] at hstep
    · simp only [hu, hv] at hstep; cases hstep; exact Or.inr ⟨nv, rfl⟩
  · cases b₂
    · simp [hu, hv] at hstep
    · simp only [hu, hv] at hstep; cases hstep; exact Or.inl ⟨nu, rfl⟩
  · simp only [hu, hv] at hstep
    split_ifs at hstep
    · cases hstep; exact Or.inl ⟨nu, rfl⟩
    · cases hstep; exact Or.inr ⟨nv, rfl⟩
    · cases hstep; exact Or.inl ⟨nu, rfl⟩

/-- Ordering preservation of `andBDD`: if `B₁` and `B₂` are ordered by `lt`, so is
`andBDD lt B₁ B₂`. -/
theorem isOrderedBy_andBDD (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    {B₁ B₂ : BranchingProgram ℕ Bool}
    (hord₁ : BDDNodesOrdered lt B₁.nodes) (hord₂ : BDDNodesOrdered lt B₂.nodes) :
    BDDNodesOrdered lt (andBDD lt B₁ B₂).nodes := by
  rw [bddNodesOrdered_iff]
  intro w x next hw b z next' hc
  obtain ⟨u, v, rfl⟩ := pairIdx_surj (Fin.pos B₂.start) w
  have hstep := bddGetStep_andBDD_pair lt B₁ B₂ u v
  rw [hw] at hstep
  rcases hu : bddGetStep B₁.nodes u with b₁ | ⟨x₁, nu⟩ <;>
    rcases hv : bddGetStep B₂.nodes v with b₂ | ⟨y₁, nv⟩
  · cases b₁ <;> cases b₂ <;> simp [hu, hv] at hstep
  · cases b₁
    · simp [hu, hv] at hstep
    · simp only [hu, hv] at hstep; cases hstep
      rcases andBDD_branch_var lt B₁ B₂ hc with ⟨_, h1⟩ | ⟨_, h2⟩
      · rw [hu] at h1; cases h1
      · exact hord₂.lt_child hv b h2
  · cases b₂
    · simp [hu, hv] at hstep
    · simp only [hu, hv] at hstep; cases hstep
      rcases andBDD_branch_var lt B₁ B₂ hc with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hord₁.lt_child hu b h1
      · rw [hv] at h2; cases h2
  · simp only [hu, hv] at hstep
    split_ifs at hstep with hxy hyx
    · cases hstep
      rcases andBDD_branch_var lt B₁ B₂ hc with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hord₁.lt_child hu b h1
      · rw [hv] at h2; cases h2; exact hxy
    · cases hstep
      rcases andBDD_branch_var lt B₁ B₂ hc with ⟨_, h1⟩ | ⟨_, h2⟩
      · rw [hu] at h1; cases h1; exact hyx
      · exact hord₂.lt_child hv b h2
    · cases hstep
      have heq : x = y₁ := by
        rcases trichotomous_of lt x y₁ with h1 | h2 | h3
        · exact (hxy h1).elim
        · exact h2
        · exact (hyx h3).elim
      rcases andBDD_branch_var lt B₁ B₂ hc with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hord₁.lt_child hu b h1
      · exact heq ▸ hord₂.lt_child hv b h2

private def resolveConjLeft {φ : CNF ℕ} {st : ProofState φ}
    {m n p : ℕ} {P : BranchingProgram.Nodes ℕ Bool m}
    {Q : BranchingProgram.Nodes ℕ Bool n} {R : BranchingProgram.Nodes ℕ Bool p}
    (U : EncodedNodes st.db P) (V : EncodedNodes st.db Q) (W : EncodedNodes st.db R)
    (u : Fin m) (v : Fin n) (w : Fin p) {x : ℕ} {nu : Bool → Fin m} {nw : Bool → Fin p}
    (hu : bddGetStep P u = .branch x nu) (hw : bddGetStep R w = .branch x nw)
    (hx : x < st.nextVar) (hzu : U.extVar u < st.nextVar)
    (hzv : V.extVar v < st.nextVar) (hzw : W.extVar w < st.nextVar)
    {idH idL : ℕ}
    (hidH : st.db.lookup idH =
      some [(U.extVar (nu true), false), (V.extVar v, false), (W.extVar (nw true), true)])
    (hidL : st.db.lookup idL =
      some [(U.extVar (nu false), false), (V.extVar v, false), (W.extVar (nw false), true)]) :
    ClauseDeriv st [(U.extVar u, false), (V.extVar v, false), (W.extVar w, true)] :=
  let cH : Clause ℕ := [(x, false), (U.extVar u, false), (V.extVar v, false), (W.extVar w, true)]
  have hiteU := U.ite_lookup u x nu hu
  have hiteW := W.ite_lookup w x nw hw
  have hpropH : CNF.propagateHints st.db (cH.map Std.Sat.Literal.negate)
      [U.iteIdHL u, idH, W.iteIdHH w] = true :=
    propagateHints_iteHL hiteU.2.2.1 (by simp [cH, Std.Sat.Literal.negate])
      (by simp [cH, Std.Sat.Literal.negate]) <|
    propagateHints_tern hidH (by simp) (by simp [cH, Std.Sat.Literal.negate]) <|
    propagateHints_iteHH_done hiteW.1 (by simp [cH, Std.Sat.Literal.negate]) (by simp)
      (by simp [cH, Std.Sat.Literal.negate])
  have hvarsH : ∀ l ∈ cH, l.1 < st.nextVar := by
    intro l hl; simp only [cH, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> assumption
  let st₁ := st.addRup cH [U.iteIdHL u, idH, W.iteIdHH w] hpropH hvarsH
  let hext₁ := st.extends_addRup cH [U.iteIdHL u, idH, W.iteIdHH w] hpropH hvarsH
  let cRes : Clause ℕ := [(U.extVar u, false), (V.extVar v, false), (W.extVar w, true)]
  have hpropR : CNF.propagateHints st₁.db (cRes.map Std.Sat.Literal.negate)
      [st.nextId, U.iteIdLL u, idL, W.iteIdLH w] = true :=
    propagateHints_x4_false (st.lookup_addRup cH _ hpropH hvarsH)
      (by simp [cRes, Std.Sat.Literal.negate]) (by simp [cRes, Std.Sat.Literal.negate])
      (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_iteLL (hext₁.lookup_mono _ _ hiteU.2.2.2) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_tern (hext₁.lookup_mono _ _ hidL) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_iteLH_done (hext₁.lookup_mono _ _ hiteW.2.1) (by simp) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate])
  have hvarsR : ∀ l ∈ cRes, l.1 < st₁.nextVar := by
    intro l hl; simp only [cRes, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simpa [st₁]
  { state := st₁.addRup cRes [st.nextId, U.iteIdLL u, idL, W.iteIdLH w] hpropR hvarsR
    clauseId := st₁.nextId
    extends_st := hext₁.trans (st₁.extends_addRup cRes _ hpropR hvarsR)
    lookup_eq := st₁.lookup_addRup cRes _ hpropR hvarsR }

private def resolveConjRight {φ : CNF ℕ} {st : ProofState φ}
    {m n p : ℕ} {P : BranchingProgram.Nodes ℕ Bool m}
    {Q : BranchingProgram.Nodes ℕ Bool n} {R : BranchingProgram.Nodes ℕ Bool p}
    (U : EncodedNodes st.db P) (V : EncodedNodes st.db Q) (W : EncodedNodes st.db R)
    (u : Fin m) (v : Fin n) (w : Fin p) {y : ℕ} {nv : Bool → Fin n} {nw : Bool → Fin p}
    (hv : bddGetStep Q v = .branch y nv) (hw : bddGetStep R w = .branch y nw)
    (hy : y < st.nextVar) (hzu : U.extVar u < st.nextVar)
    (hzv : V.extVar v < st.nextVar) (hzw : W.extVar w < st.nextVar)
    {idH idL : ℕ}
    (hidH : st.db.lookup idH =
      some [(U.extVar u, false), (V.extVar (nv true), false), (W.extVar (nw true), true)])
    (hidL : st.db.lookup idL =
      some [(U.extVar u, false), (V.extVar (nv false), false), (W.extVar (nw false), true)]) :
    ClauseDeriv st [(U.extVar u, false), (V.extVar v, false), (W.extVar w, true)] :=
  let cH : Clause ℕ := [(y, false), (U.extVar u, false), (V.extVar v, false), (W.extVar w, true)]
  have hiteV := V.ite_lookup v y nv hv
  have hiteW := W.ite_lookup w y nw hw
  have hpropH : CNF.propagateHints st.db (cH.map Std.Sat.Literal.negate)
      [V.iteIdHL v, idH, W.iteIdHH w] = true :=
    propagateHints_iteHL hiteV.2.2.1 (by simp [cH, Std.Sat.Literal.negate])
      (by simp [cH, Std.Sat.Literal.negate]) <|
    propagateHints_tern hidH (by simp [cH, Std.Sat.Literal.negate]) (by simp) <|
    propagateHints_iteHH_done hiteW.1 (by simp [cH, Std.Sat.Literal.negate]) (by simp)
      (by simp [cH, Std.Sat.Literal.negate])
  have hvarsH : ∀ l ∈ cH, l.1 < st.nextVar := by
    intro l hl; simp only [cH, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> assumption
  let st₁ := st.addRup cH [V.iteIdHL v, idH, W.iteIdHH w] hpropH hvarsH
  let hext₁ := st.extends_addRup cH [V.iteIdHL v, idH, W.iteIdHH w] hpropH hvarsH
  let cRes : Clause ℕ := [(U.extVar u, false), (V.extVar v, false), (W.extVar w, true)]
  have hpropR : CNF.propagateHints st₁.db (cRes.map Std.Sat.Literal.negate)
      [st.nextId, V.iteIdLL v, idL, W.iteIdLH w] = true :=
    propagateHints_x4_false (st.lookup_addRup cH _ hpropH hvarsH)
      (by simp [cRes, Std.Sat.Literal.negate]) (by simp [cRes, Std.Sat.Literal.negate])
      (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_iteLL (hext₁.lookup_mono _ _ hiteV.2.2.2) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_tern (hext₁.lookup_mono _ _ hidL)
      (by simp [cRes, Std.Sat.Literal.negate]) (by simp) <|
    propagateHints_iteLH_done (hext₁.lookup_mono _ _ hiteW.2.1) (by simp) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate])
  have hvarsR : ∀ l ∈ cRes, l.1 < st₁.nextVar := by
    intro l hl; simp only [cRes, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simpa [st₁]
  { state := st₁.addRup cRes [st.nextId, V.iteIdLL v, idL, W.iteIdLH w] hpropR hvarsR
    clauseId := st₁.nextId
    extends_st := hext₁.trans (st₁.extends_addRup cRes _ hpropR hvarsR)
    lookup_eq := st₁.lookup_addRup cRes _ hpropR hvarsR }

private def resolveConjBoth {φ : CNF ℕ} {st : ProofState φ}
    {m n p : ℕ} {P : BranchingProgram.Nodes ℕ Bool m}
    {Q : BranchingProgram.Nodes ℕ Bool n} {R : BranchingProgram.Nodes ℕ Bool p}
    (U : EncodedNodes st.db P) (V : EncodedNodes st.db Q) (W : EncodedNodes st.db R)
    (u : Fin m) (v : Fin n) (w : Fin p) {x : ℕ}
    {nu : Bool → Fin m} {nv : Bool → Fin n} {nw : Bool → Fin p}
    (hu : bddGetStep P u = .branch x nu) (hv : bddGetStep Q v = .branch x nv)
    (hw : bddGetStep R w = .branch x nw)
    (hx : x < st.nextVar) (hzu : U.extVar u < st.nextVar)
    (hzv : V.extVar v < st.nextVar) (hzw : W.extVar w < st.nextVar)
    {idH idL : ℕ}
    (hidH : st.db.lookup idH =
      some [(U.extVar (nu true), false), (V.extVar (nv true), false), (W.extVar (nw true), true)])
    (hidL : st.db.lookup idL =
      some [(U.extVar (nu false), false), (V.extVar (nv false), false),
        (W.extVar (nw false), true)]) :
    ClauseDeriv st [(U.extVar u, false), (V.extVar v, false), (W.extVar w, true)] :=
  let cH : Clause ℕ := [(x, false), (U.extVar u, false), (V.extVar v, false), (W.extVar w, true)]
  have hiteU := U.ite_lookup u x nu hu
  have hiteV := V.ite_lookup v x nv hv
  have hiteW := W.ite_lookup w x nw hw
  have hpropH : CNF.propagateHints st.db (cH.map Std.Sat.Literal.negate)
      [U.iteIdHL u, V.iteIdHL v, idH, W.iteIdHH w] = true :=
    propagateHints_iteHL hiteU.2.2.1 (by simp [cH, Std.Sat.Literal.negate])
      (by simp [cH, Std.Sat.Literal.negate]) <|
    propagateHints_iteHL hiteV.2.2.1 (by simp [cH, Std.Sat.Literal.negate])
      (by simp [cH, Std.Sat.Literal.negate]) <|
    propagateHints_tern hidH (by simp) (by simp) <|
    propagateHints_iteHH_done hiteW.1 (by simp [cH, Std.Sat.Literal.negate]) (by simp)
      (by simp [cH, Std.Sat.Literal.negate])
  have hvarsH : ∀ l ∈ cH, l.1 < st.nextVar := by
    intro l hl; simp only [cH, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> assumption
  let st₁ := st.addRup cH [U.iteIdHL u, V.iteIdHL v, idH, W.iteIdHH w] hpropH hvarsH
  let hext₁ := st.extends_addRup cH [U.iteIdHL u, V.iteIdHL v, idH, W.iteIdHH w] hpropH hvarsH
  let cRes : Clause ℕ := [(U.extVar u, false), (V.extVar v, false), (W.extVar w, true)]
  have hpropR : CNF.propagateHints st₁.db (cRes.map Std.Sat.Literal.negate)
      [st.nextId, U.iteIdLL u, V.iteIdLL v, idL, W.iteIdLH w] = true :=
    propagateHints_x4_false (st.lookup_addRup cH _ hpropH hvarsH)
      (by simp [cRes, Std.Sat.Literal.negate]) (by simp [cRes, Std.Sat.Literal.negate])
      (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_iteLL (hext₁.lookup_mono _ _ hiteU.2.2.2) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_iteLL (hext₁.lookup_mono _ _ hiteV.2.2.2) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate]) <|
    propagateHints_tern (hext₁.lookup_mono _ _ hidL) (by simp) (by simp) <|
    propagateHints_iteLH_done (hext₁.lookup_mono _ _ hiteW.2.1) (by simp) (by simp)
      (by simp [cRes, Std.Sat.Literal.negate])
  have hvarsR : ∀ l ∈ cRes, l.1 < st₁.nextVar := by
    intro l hl; simp only [cRes, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simpa [st₁]
  { state := st₁.addRup cRes [st.nextId, U.iteIdLL u, V.iteIdLL v, idL, W.iteIdLH w] hpropR hvarsR
    clauseId := st₁.nextId
    extends_st := hext₁.trans (st₁.extends_addRup cRes _ hpropR hvarsR)
    lookup_eq := st₁.lookup_addRup cRes _ hpropR hvarsR }

private def proveConjunction {φ : CNF ℕ} (lt : ℕ → ℕ → Prop)
    [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    (B₁ B₂ : BranchingProgram ℕ Bool) (st : ProofState φ)
    (hvars₁ : BDDVarsLt B₁ st.nextVar) (hvars₂ : BDDVarsLt B₂ st.nextVar)
    (U : EncodedNodes st.db B₁.nodes) (V : EncodedNodes st.db B₂.nodes)
    (W : EncodedNodes st.db (andBDD lt B₁ B₂).nodes)
    (hU : ∀ u', U.extVar u' < st.nextVar) (hV : ∀ v', V.extVar v' < st.nextVar)
    (hW : ∀ w', W.extVar w' < st.nextVar)
    (u : Fin B₁.size) (v : Fin B₂.size) :
    ClauseDeriv st [(U.extVar u, false), (V.extVar v, false), (W.extVar (pairIdx u v), true)] :=
  let w := pairIdx u v
  let c : Clause ℕ := [(U.extVar u, false), (V.extVar v, false), (W.extVar w, true)]
  have hvarsC : ∀ l ∈ c, l.1 < st.nextVar := by
    intro l hl; simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hU u
    · exact hV v
    · exact hW w
  have hstepW := bddGetStep_andBDD_pair lt B₁ B₂ u v
  match hu : bddGetStep B₁.nodes u, hv : bddGetStep B₂.nodes v with
  | .sink false, _ =>
    have hprop : CNF.propagateHints st.db (c.map Std.Sat.Literal.negate) [U.sinkDefId u] = true :=
      propagateHints_unit_done (U.sink_lookup u false hu) (by simp [c, Std.Sat.Literal.negate])
    { state := st.addRup c [U.sinkDefId u] hprop hvarsC
      clauseId := st.nextId
      extends_st := st.extends_addRup c [U.sinkDefId u] hprop hvarsC
      lookup_eq := st.lookup_addRup c [U.sinkDefId u] hprop hvarsC }
  | _, .sink false =>
    have hprop : CNF.propagateHints st.db (c.map Std.Sat.Literal.negate) [V.sinkDefId v] = true :=
      propagateHints_unit_done (V.sink_lookup v false hv) (by simp [c, Std.Sat.Literal.negate])
    { state := st.addRup c [V.sinkDefId v] hprop hvarsC
      clauseId := st.nextId
      extends_st := st.extends_addRup c [V.sinkDefId v] hprop hvarsC
      lookup_eq := st.lookup_addRup c [V.sinkDefId v] hprop hvarsC }
  | .sink true, .sink true =>
    have hw : bddGetStep (andBDD lt B₁ B₂).nodes w = .sink true := by
      simpa [w, hu, hv] using hstepW
    have hprop : CNF.propagateHints st.db (c.map Std.Sat.Literal.negate) [W.sinkDefId w] = true :=
      propagateHints_unit_done (W.sink_lookup w true hw) (by simp [c, Std.Sat.Literal.negate])
    { state := st.addRup c [W.sinkDefId w] hprop hvarsC
      clauseId := st.nextId
      extends_st := st.extends_addRup c [W.sinkDefId w] hprop hvarsC
      lookup_eq := st.lookup_addRup c [W.sinkDefId w] hprop hvarsC }
  | .branch x nu, .sink true =>
    have hw : bddGetStep (andBDD lt B₁ B₂).nodes w = .branch x (fun b => pairIdx (nu b) v) := by
      simpa [w, hu, hv] using hstepW
    have _hdecH : (nu true).1 + v.1 < u.1 + v.1 :=
      Nat.add_lt_add_right (bddGetStep_lt B₁.nodes u hu true) _
    have _hdecL : (nu false).1 + v.1 < u.1 + v.1 :=
      Nat.add_lt_add_right (bddGetStep_lt B₁.nodes u hu false) _
    let dH := proveConjunction lt B₁ B₂ st hvars₁ hvars₂ U V W hU hV hW (nu true) v
    let e₁ := dH.extends_st
    let dL := proveConjunction lt B₁ B₂ dH.state
      (hvars₁.mono e₁.nextVar_le) (hvars₂.mono e₁.nextVar_le)
      (U.weaken e₁.lookup_mono) (V.weaken e₁.lookup_mono) (W.weaken e₁.lookup_mono)
      (fun u' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hU u') e₁.nextVar_le)
      (fun v' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hV v') e₁.nextVar_le)
      (fun w' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hW w') e₁.nextVar_le)
      (nu false) v
    let e₀₂ := e₁.trans dL.extends_st
    let dRes := resolveConjLeft (U.weaken e₀₂.lookup_mono) (V.weaken e₀₂.lookup_mono)
      (W.weaken e₀₂.lookup_mono) u v w hu hw
      (lt_of_lt_of_le (hvars₁.lt hu) e₀₂.nextVar_le)
      (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hU u) e₀₂.nextVar_le)
      (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hV v) e₀₂.nextVar_le)
      (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hW w) e₀₂.nextVar_le)
      (idH := dH.clauseId) (idL := dL.clauseId)
      (by simpa [EncodedNodes.extVar_weaken] using dL.extends_st.lookup_mono _ _ dH.lookup_eq)
      (by simpa [EncodedNodes.extVar_weaken] using dL.lookup_eq)
    { state := dRes.state
      clauseId := dRes.clauseId
      extends_st := e₀₂.trans dRes.extends_st
      lookup_eq := by simpa [EncodedNodes.extVar_weaken, w] using dRes.lookup_eq }
  | .sink true, .branch y nv =>
    have hw : bddGetStep (andBDD lt B₁ B₂).nodes w = .branch y (fun b => pairIdx u (nv b)) := by
      simpa [w, hu, hv] using hstepW
    have _hdecH : u.1 + (nv true).1 < u.1 + v.1 :=
      Nat.add_lt_add_left (bddGetStep_lt B₂.nodes v hv true) _
    have _hdecL : u.1 + (nv false).1 < u.1 + v.1 :=
      Nat.add_lt_add_left (bddGetStep_lt B₂.nodes v hv false) _
    let dH := proveConjunction lt B₁ B₂ st hvars₁ hvars₂ U V W hU hV hW u (nv true)
    let e₁ := dH.extends_st
    let dL := proveConjunction lt B₁ B₂ dH.state
      (hvars₁.mono e₁.nextVar_le) (hvars₂.mono e₁.nextVar_le)
      (U.weaken e₁.lookup_mono) (V.weaken e₁.lookup_mono) (W.weaken e₁.lookup_mono)
      (fun u' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hU u') e₁.nextVar_le)
      (fun v' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hV v') e₁.nextVar_le)
      (fun w' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hW w') e₁.nextVar_le)
      u (nv false)
    let e₀₂ := e₁.trans dL.extends_st
    let dRes := resolveConjRight (U.weaken e₀₂.lookup_mono) (V.weaken e₀₂.lookup_mono)
      (W.weaken e₀₂.lookup_mono) u v w hv hw
      (lt_of_lt_of_le (hvars₂.lt hv) e₀₂.nextVar_le)
      (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hU u) e₀₂.nextVar_le)
      (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hV v) e₀₂.nextVar_le)
      (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hW w) e₀₂.nextVar_le)
      (idH := dH.clauseId) (idL := dL.clauseId)
      (by simpa [EncodedNodes.extVar_weaken] using dL.extends_st.lookup_mono _ _ dH.lookup_eq)
      (by simpa [EncodedNodes.extVar_weaken] using dL.lookup_eq)
    { state := dRes.state
      clauseId := dRes.clauseId
      extends_st := e₀₂.trans dRes.extends_st
      lookup_eq := by simpa [EncodedNodes.extVar_weaken, w] using dRes.lookup_eq }
  | .branch x nu, .branch y nv =>
    if hxy : lt x y then
      have hw : bddGetStep (andBDD lt B₁ B₂).nodes w =
          .branch x (fun b => pairIdx (nu b) v) := by
        simpa [w, hu, hv, hxy] using hstepW
      have _hdecH : (nu true).1 + v.1 < u.1 + v.1 :=
        Nat.add_lt_add_right (bddGetStep_lt B₁.nodes u hu true) _
      have _hdecL : (nu false).1 + v.1 < u.1 + v.1 :=
        Nat.add_lt_add_right (bddGetStep_lt B₁.nodes u hu false) _
      let dH := proveConjunction lt B₁ B₂ st hvars₁ hvars₂ U V W hU hV hW (nu true) v
      let e₁ := dH.extends_st
      let dL := proveConjunction lt B₁ B₂ dH.state
        (hvars₁.mono e₁.nextVar_le) (hvars₂.mono e₁.nextVar_le)
        (U.weaken e₁.lookup_mono) (V.weaken e₁.lookup_mono) (W.weaken e₁.lookup_mono)
        (fun u' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hU u') e₁.nextVar_le)
        (fun v' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hV v') e₁.nextVar_le)
        (fun w' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hW w') e₁.nextVar_le)
        (nu false) v
      let e₀₂ := e₁.trans dL.extends_st
      let dRes := resolveConjLeft (U.weaken e₀₂.lookup_mono) (V.weaken e₀₂.lookup_mono)
        (W.weaken e₀₂.lookup_mono) u v w hu hw
        (lt_of_lt_of_le (hvars₁.lt hu) e₀₂.nextVar_le)
        (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hU u) e₀₂.nextVar_le)
        (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hV v) e₀₂.nextVar_le)
        (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hW w) e₀₂.nextVar_le)
        (idH := dH.clauseId) (idL := dL.clauseId)
        (by simpa [EncodedNodes.extVar_weaken] using dL.extends_st.lookup_mono _ _ dH.lookup_eq)
        (by simpa [EncodedNodes.extVar_weaken] using dL.lookup_eq)
      { state := dRes.state
        clauseId := dRes.clauseId
        extends_st := e₀₂.trans dRes.extends_st
        lookup_eq := by simpa [EncodedNodes.extVar_weaken, w] using dRes.lookup_eq }
    else if hyx : lt y x then
      have hw : bddGetStep (andBDD lt B₁ B₂).nodes w =
          .branch y (fun b => pairIdx u (nv b)) := by
        simpa [w, hu, hv, hxy, hyx] using hstepW
      have _hdecH : u.1 + (nv true).1 < u.1 + v.1 :=
        Nat.add_lt_add_left (bddGetStep_lt B₂.nodes v hv true) _
      have _hdecL : u.1 + (nv false).1 < u.1 + v.1 :=
        Nat.add_lt_add_left (bddGetStep_lt B₂.nodes v hv false) _
      let dH := proveConjunction lt B₁ B₂ st hvars₁ hvars₂ U V W hU hV hW u (nv true)
      let e₁ := dH.extends_st
      let dL := proveConjunction lt B₁ B₂ dH.state
        (hvars₁.mono e₁.nextVar_le) (hvars₂.mono e₁.nextVar_le)
        (U.weaken e₁.lookup_mono) (V.weaken e₁.lookup_mono) (W.weaken e₁.lookup_mono)
        (fun u' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hU u') e₁.nextVar_le)
        (fun v' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hV v') e₁.nextVar_le)
        (fun w' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hW w') e₁.nextVar_le)
        u (nv false)
      let e₀₂ := e₁.trans dL.extends_st
      let dRes := resolveConjRight (U.weaken e₀₂.lookup_mono) (V.weaken e₀₂.lookup_mono)
        (W.weaken e₀₂.lookup_mono) u v w hv hw
        (lt_of_lt_of_le (hvars₂.lt hv) e₀₂.nextVar_le)
        (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hU u) e₀₂.nextVar_le)
        (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hV v) e₀₂.nextVar_le)
        (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hW w) e₀₂.nextVar_le)
        (idH := dH.clauseId) (idL := dL.clauseId)
        (by simpa [EncodedNodes.extVar_weaken] using dL.extends_st.lookup_mono _ _ dH.lookup_eq)
        (by simpa [EncodedNodes.extVar_weaken] using dL.lookup_eq)
      { state := dRes.state
        clauseId := dRes.clauseId
        extends_st := e₀₂.trans dRes.extends_st
        lookup_eq := by simpa [EncodedNodes.extVar_weaken, w] using dRes.lookup_eq }
    else
      have heq : x = y := by
        rcases trichotomous_of lt x y with h1 | h2 | h3
        · exact (hxy h1).elim
        · exact h2
        · exact (hyx h3).elim
      have hv' : bddGetStep B₂.nodes v = .branch x nv := heq ▸ hv
      have hw : bddGetStep (andBDD lt B₁ B₂).nodes w =
          .branch x (fun b => pairIdx (nu b) (nv b)) := by
        simpa [w, hu, hv, hxy, hyx] using hstepW
      have _hdecH : (nu true).1 + (nv true).1 < u.1 + v.1 :=
        Nat.add_lt_add (bddGetStep_lt B₁.nodes u hu true) (bddGetStep_lt B₂.nodes v hv' true)
      have _hdecL : (nu false).1 + (nv false).1 < u.1 + v.1 :=
        Nat.add_lt_add (bddGetStep_lt B₁.nodes u hu false) (bddGetStep_lt B₂.nodes v hv' false)
      let dH := proveConjunction lt B₁ B₂ st hvars₁ hvars₂ U V W hU hV hW (nu true) (nv true)
      let e₁ := dH.extends_st
      let dL := proveConjunction lt B₁ B₂ dH.state
        (hvars₁.mono e₁.nextVar_le) (hvars₂.mono e₁.nextVar_le)
        (U.weaken e₁.lookup_mono) (V.weaken e₁.lookup_mono) (W.weaken e₁.lookup_mono)
        (fun u' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hU u') e₁.nextVar_le)
        (fun v' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hV v') e₁.nextVar_le)
        (fun w' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hW w') e₁.nextVar_le)
        (nu false) (nv false)
      let e₀₂ := e₁.trans dL.extends_st
      let dRes := resolveConjBoth (U.weaken e₀₂.lookup_mono) (V.weaken e₀₂.lookup_mono)
        (W.weaken e₀₂.lookup_mono) u v w hu hv' hw
        (lt_of_lt_of_le (hvars₁.lt hu) e₀₂.nextVar_le)
        (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hU u) e₀₂.nextVar_le)
        (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hV v) e₀₂.nextVar_le)
        (by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hW w) e₀₂.nextVar_le)
        (idH := dH.clauseId) (idL := dL.clauseId)
        (by simpa [EncodedNodes.extVar_weaken] using dL.extends_st.lookup_mono _ _ dH.lookup_eq)
        (by simpa [EncodedNodes.extVar_weaken] using dL.lookup_eq)
      { state := dRes.state
        clauseId := dRes.clauseId
        extends_st := e₀₂.trans dRes.extends_st
        lookup_eq := by simpa [EncodedNodes.extVar_weaken, w] using dRes.lookup_eq }
termination_by u.1 + v.1

/-- **TBDD `conjunction` operation** (`main.tex:462-465`): given trusted BDDs `U` and `V` for
`B₁` and `B₂`, encodes `andBDD lt B₁ B₂`, proves `¬u ∨ ¬v ∨ w`, and derives `[w]` in one final
3-hint RUP step. -/
def tbddConjunction {φ : CNF ℕ} (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] [DecidableRel lt]
    {st : ProofState φ} {B₁ B₂ : BranchingProgram ℕ Bool}
    (U : TBDD st.db B₁) (V : TBDD st.db B₂)
    (hvars₁ : BDDVarsLt B₁ st.nextVar) (hvars₂ : BDDVarsLt B₂ st.nextVar)
    (hU : ∀ u', U.enc.extVar u' < st.nextVar) (hV : ∀ v', V.enc.extVar v' < st.nextVar) :
    TBDDResult st (andBDD lt B₁ B₂) :=
  let W := andBDD lt B₁ B₂
  let encRes := encodeBDD st W (varsLt_andBDD lt hvars₁ hvars₂)
  let e₁ := encRes.extends_st
  let conjRes := proveConjunction lt B₁ B₂ encRes.state
    (hvars₁.mono e₁.nextVar_le) (hvars₂.mono e₁.nextVar_le)
    (U.enc.weaken e₁.lookup_mono) (V.enc.weaken e₁.lookup_mono) encRes.enc
    (fun u' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hU u') e₁.nextVar_le)
    (fun v' => by simpa [EncodedNodes.extVar_weaken] using lt_of_lt_of_le (hV v') e₁.nextVar_le)
    encRes.extVar_lt B₁.start B₂.start
  let st₂ := conjRes.state
  let e₂ := conjRes.extends_st
  let e₀₂ := e₁.trans e₂
  let unitClause : Clause ℕ := [(encRes.enc.extVar W.start, true)]
  have hconj : st₂.db.lookup conjRes.clauseId =
      some [(U.enc.extVar B₁.start, false), (V.enc.extVar B₂.start, false),
        (encRes.enc.extVar W.start, true)] := by
    have h := conjRes.lookup_eq
    simp only [EncodedNodes.extVar_weaken] at h
    exact h
  have hprop : CNF.propagateHints st₂.db (unitClause.map Std.Sat.Literal.negate)
      [U.unitId, V.unitId, conjRes.clauseId] = true :=
    propagateHints_unit (e₀₂.lookup_mono _ _ U.unit_lookup) <|
    propagateHints_unit (e₀₂.lookup_mono _ _ V.unit_lookup) <|
    propagateHints_tern_done hconj (by simp) (by simp)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hvarsUnit : ∀ l ∈ unitClause, l.1 < st₂.nextVar := by
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact lt_of_lt_of_le (encRes.extVar_lt W.start) e₂.nextVar_le
  let st₃ := st₂.addRup unitClause [U.unitId, V.unitId, conjRes.clauseId] hprop hvarsUnit
  let e₃ := st₂.extends_addRup unitClause [U.unitId, V.unitId, conjRes.clauseId] hprop hvarsUnit
  { state := st₃
    tbdd :=
      { enc := encRes.enc.weaken (e₂.trans e₃).lookup_mono
        unitId := st₂.nextId
        unit_lookup := by
          simpa [st₃, unitClause, W, EncodedNodes.extVar_weaken] using
            st₂.lookup_addRup unitClause _ hprop hvarsUnit }
    extends_st := e₀₂.trans e₃
    extVar_lt := fun v =>
      lt_of_lt_of_le (by simpa [EncodedNodes.extVar_weaken] using encRes.extVar_lt v)
        (e₂.trans e₃).nextVar_le }

end Conjunction

end Papers.arxiv_2304_04292
