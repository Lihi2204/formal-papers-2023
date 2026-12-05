module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.LowerBounds.Common

import CslibFrontier.Computability.Circuit.Quantum.Approximation
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.3 Continuous Gate-Set Lower Bounds (Lemma 2.2 & Corollary 2.3)
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ### Part 3: Lemma 2.2 (`le:NT_gate_LB`) and Corollary 2.3 (`le:N_spacetime`) -/

/-- A discrete circuit skeleton on `Q` qubits: each entry is either a single-qubit `U(2)` slot on
wire `w : Fin Q`, or a `CNOT` on distinct wires `(a, b)`. -/
inductive GateSlot (Q : ℕ) where
  | u2 (w : Fin Q)
  | cnot (a b : Fin Q) (hab : a ≠ b)
  deriving DecidableEq

/-- Number of `U(2)` slots in a skeleton. -/
def skeletonU2Count {Q : ℕ} : List (GateSlot Q) → ℕ
  | [] => 0
  | .u2 _ :: s => 1 + skeletonU2Count s
  | .cnot _ _ _ :: s => skeletonU2Count s

/-- Instantiate a skeleton with `4 * skeletonU2Count σ` real parameters (using `paramU2`). -/
noncomputable def instantiateSkeleton {Q : ℕ} :
    (σ : List (GateSlot Q)) → (Fin (4 * skeletonU2Count σ) → ℝ) → Circuit Q
  | [], _ => []
  | .cnot a b hab :: s, θ =>
      place2 Gate.cnot a b hab :: instantiateSkeleton s θ
  | .u2 w :: s, θ =>
      let α := θ ⟨0, by dsimp [skeletonU2Count]; omega⟩
      let β := θ ⟨1, by dsimp [skeletonU2Count]; omega⟩
      let γ := θ ⟨2, by dsimp [skeletonU2Count]; omega⟩
      let δ := θ ⟨3, by dsimp [skeletonU2Count]; omega⟩
      let rest : Fin (4 * skeletonU2Count s) → ℝ := fun i =>
        θ ⟨i.val + 4, by dsimp [skeletonU2Count]; omega⟩
      place1 (paramU2 α β γ δ) w :: instantiateSkeleton s rest

/-- Every circuit over `gateSetU2CNOT` is realized by some skeleton with parameters in `[0, 4π]`. -/
theorem exists_skeleton_of_isOver_U2CNOT {Q : ℕ} (C : Circuit Q)
    (hC : C.IsOver gateSetU2CNOT) :
    ∃ (σ : List (GateSlot Q)) (θ : Fin (4 * skeletonU2Count σ) → ℝ),
      skeletonU2Count σ = u2GateCount C ∧
      (∀ i, θ i ∈ Set.Icc (0 : ℝ) (4 * Real.pi)) ∧
      Circuit.matrix (instantiateSkeleton σ θ) = Circuit.matrix C := by
  induction C with
  | nil =>
    exact ⟨[], Fin.elim0, rfl, fun i => Fin.elim0 i, rfl⟩
  | cons g C ih =>
    have hg : ⟨g.arity, g.gate⟩ ∈ gateSetU2CNOT := hC g (List.mem_cons_self ..)
    have hC' : Circuit.IsOver gateSetU2CNOT C := fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')
    rcases ih hC' with ⟨σ, θ, hcnt, hθ, hmat⟩
    rcases hg with h1 | h2
    · -- g.arity = 1
      rcases g with ⟨arity, gate, wires⟩
      dsimp at h1
      subst h1
      rcases exists_paramU2_eq gate with ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hU⟩
      let w : Fin Q := wires ⟨0, Nat.zero_lt_one⟩
      have hw : wires = wire1 w := by
        ext i; fin_cases i; rfl
      let θ' : Fin (4 * skeletonU2Count (.u2 w :: σ)) → ℝ := fun i =>
        if h0 : i.val = 0 then α
        else if h1 : i.val = 1 then β
        else if h2 : i.val = 2 then γ
        else if h3 : i.val = 3 then δ
        else θ ⟨i.val - 4, by dsimp [skeletonU2Count] at i ⊢; omega⟩
      refine ⟨.u2 w :: σ, θ', ?_, ?_, ?_⟩
      · simp [skeletonU2Count, u2GateCount_cons, hcnt]
      · intro i
        dsimp [θ']
        split_ifs <;> first | exact hα | exact hβ | exact hγ | exact hδ | exact hθ _
      · have hrest : (fun i : Fin (4 * skeletonU2Count σ) =>
            θ' ⟨i.val + 4, by dsimp [skeletonU2Count]; omega⟩) = θ := by
          ext i; dsimp [θ']
          have : ¬ (i.val + 4 = 0) := by omega
          have : ¬ (i.val + 4 = 1) := by omega
          have : ¬ (i.val + 4 = 2) := by omega
          have : ¬ (i.val + 4 = 3) := by omega
          simp [*]
        simp only [instantiateSkeleton, Circuit.matrix_cons]
        rw [hrest, hmat]
        congr 1
        have hα' : θ' ⟨0, by dsimp [skeletonU2Count]; omega⟩ = α := by simp [θ']
        have hβ' : θ' ⟨1, by dsimp [skeletonU2Count]; omega⟩ = β := by simp [θ']
        have hγ' : θ' ⟨2, by dsimp [skeletonU2Count]; omega⟩ = γ := by simp [θ']
        have hδ' : θ' ⟨3, by dsimp [skeletonU2Count]; omega⟩ = δ := by simp [θ']
        rw [hα', hβ', hγ', hδ', hU]
        simp only [PlacedGate.matrix, hw]
        rfl
    · -- g = CNOT
      rcases g with ⟨arity, gate, wires⟩
      dsimp at h2
      cases h2
      let a : Fin Q := wires ⟨0, by omega⟩
      let b : Fin Q := wires ⟨1, by omega⟩
      have hab : a ≠ b := fun h => by
        have := wires.injective h
        simp at this
      have hw : wires = wire2 a b hab := by
        ext i; fin_cases i <;> rfl
      refine ⟨.cnot a b hab :: σ, θ, ?_, hθ, ?_⟩
      · simp [skeletonU2Count, u2GateCount_cons, hcnt]
      · simp only [instantiateSkeleton, Circuit.matrix_cons, hmat]
        congr 1
        simp only [PlacedGate.matrix, hw]
        rfl

/-- Global operator-norm Lipschitz bound for `instantiateSkeleton σ`. -/
theorem norm_instantiateSkeleton_sub_le {Q : ℕ} (σ : List (GateSlot Q))
    (θ θ' : Fin (4 * skeletonU2Count σ) → ℝ) :
    ‖((Circuit.matrix (instantiateSkeleton σ θ)).1 : Matrix _ _ ℂ) -
      (Circuit.matrix (instantiateSkeleton σ θ')).1‖ ≤
      2 * ∑ i : Fin (4 * skeletonU2Count σ), |θ i - θ' i| := by
  induction σ with
  | nil =>
      simp only [instantiateSkeleton, Circuit.matrix_nil, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  | cons slot s ih =>
    cases slot with
    | cnot a b hab =>
      simp only [instantiateSkeleton, Circuit.matrix_cons, Submonoid.coe_mul]
      have h := norm_mul_sub_mul_le_of_mem_unitary
        (a := (Circuit.matrix (instantiateSkeleton s θ)).1)
        (b := (Circuit.matrix (instantiateSkeleton s θ')).1)
        (u := (place2 Gate.cnot a b hab).matrix.1)
        (v := (place2 Gate.cnot a b hab).matrix.1)
        (Circuit.matrix (instantiateSkeleton s θ)).2 (place2 Gate.cnot a b hab).matrix.2
      simp only [sub_self, norm_zero, zero_add] at h
      exact h.trans (ih θ θ')
    | u2 w =>
      let rest : Fin (4 * skeletonU2Count s) → ℝ := fun i =>
        θ ⟨i.val + 4, by dsimp [skeletonU2Count]; omega⟩
      let rest' : Fin (4 * skeletonU2Count s) → ℝ := fun i =>
        θ' ⟨i.val + 4, by dsimp [skeletonU2Count]; omega⟩
      simp only [instantiateSkeleton, Circuit.matrix_cons, Submonoid.coe_mul]
      have h := norm_mul_sub_mul_le_of_mem_unitary
        (a := (Circuit.matrix (instantiateSkeleton s rest)).1)
        (b := (Circuit.matrix (instantiateSkeleton s rest')).1)
        (u := (place1 (paramU2 (θ ⟨0, by dsimp [skeletonU2Count]; omega⟩)
            (θ ⟨1, by dsimp [skeletonU2Count]; omega⟩)
            (θ ⟨2, by dsimp [skeletonU2Count]; omega⟩)
            (θ ⟨3, by dsimp [skeletonU2Count]; omega⟩)) w).matrix.1)
        (v := (place1 (paramU2 (θ' ⟨0, by dsimp [skeletonU2Count]; omega⟩)
            (θ' ⟨1, by dsimp [skeletonU2Count]; omega⟩)
            (θ' ⟨2, by dsimp [skeletonU2Count]; omega⟩)
            (θ' ⟨3, by dsimp [skeletonU2Count]; omega⟩)) w).matrix.1)
        (Circuit.matrix (instantiateSkeleton s rest)).2
        (place1 _ w).matrix.2
      have hgate : ‖(place1 (paramU2 (θ ⟨0, by dsimp [skeletonU2Count]; omega⟩)
            (θ ⟨1, by dsimp [skeletonU2Count]; omega⟩)
            (θ ⟨2, by dsimp [skeletonU2Count]; omega⟩)
            (θ ⟨3, by dsimp [skeletonU2Count]; omega⟩)) w).matrix.1 -
          (place1 (paramU2 (θ' ⟨0, by dsimp [skeletonU2Count]; omega⟩)
            (θ' ⟨1, by dsimp [skeletonU2Count]; omega⟩)
            (θ' ⟨2, by dsimp [skeletonU2Count]; omega⟩)
            (θ' ⟨3, by dsimp [skeletonU2Count]; omega⟩)) w).matrix.1‖ ≤
          2 * (|θ ⟨0, by dsimp [skeletonU2Count]; omega⟩ -
            θ' ⟨0, by dsimp [skeletonU2Count]; omega⟩| +
               |θ ⟨1, by dsimp [skeletonU2Count]; omega⟩ -
                 θ' ⟨1, by dsimp [skeletonU2Count]; omega⟩| +
               |θ ⟨2, by dsimp [skeletonU2Count]; omega⟩ -
                 θ' ⟨2, by dsimp [skeletonU2Count]; omega⟩| +
               |θ ⟨3, by dsimp [skeletonU2Count]; omega⟩ -
                 θ' ⟨3, by dsimp [skeletonU2Count]; omega⟩|) :=
        (norm_place_sub_place_le (wire1 w) _ _).trans (norm_paramU2_sub_le _ _ _ _ _ _ _ _)
      have hih := ih rest rest'
      -- Split ∑_{i : Fin (4 * (1 + k))} into first 4 + rest
      have hsum : ∑ i : Fin (4 * skeletonU2Count (.u2 w :: s)), |θ i - θ' i| =
          (|θ ⟨0, by dsimp [skeletonU2Count]; omega⟩ - θ' ⟨0, by dsimp [skeletonU2Count]; omega⟩| +
           |θ ⟨1, by dsimp [skeletonU2Count]; omega⟩ - θ' ⟨1, by dsimp [skeletonU2Count]; omega⟩| +
           |θ ⟨2, by dsimp [skeletonU2Count]; omega⟩ - θ' ⟨2, by dsimp [skeletonU2Count]; omega⟩| +
           |θ ⟨3, by dsimp [skeletonU2Count]; omega⟩ - θ' ⟨3, by dsimp [skeletonU2Count]; omega⟩|) +
          ∑ i : Fin (4 * skeletonU2Count s), |rest i - rest' i| := by
        let e : Fin (4 + 4 * skeletonU2Count s) ≃ Fin (4 * skeletonU2Count (.u2 w :: s)) :=
          finCongr (by dsimp [skeletonU2Count]; omega)
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fin.sum_univ_add, Fin.sum_univ_four]
        have h1 : |θ (e (Fin.castAdd (4 * skeletonU2Count s) 0)) -
              θ' (e (Fin.castAdd (4 * skeletonU2Count s) 0))| +
            |θ (e (Fin.castAdd (4 * skeletonU2Count s) 1)) -
              θ' (e (Fin.castAdd (4 * skeletonU2Count s) 1))| +
            |θ (e (Fin.castAdd (4 * skeletonU2Count s) 2)) -
              θ' (e (Fin.castAdd (4 * skeletonU2Count s) 2))| +
            |θ (e (Fin.castAdd (4 * skeletonU2Count s) 3)) -
              θ' (e (Fin.castAdd (4 * skeletonU2Count s) 3))| =
            |θ ⟨0, by dsimp [skeletonU2Count]; omega⟩ - θ' ⟨0, by dsimp [skeletonU2Count]; omega⟩| +
            |θ ⟨1, by dsimp [skeletonU2Count]; omega⟩ - θ' ⟨1, by dsimp [skeletonU2Count]; omega⟩| +
            |θ ⟨2, by dsimp [skeletonU2Count]; omega⟩ - θ' ⟨2, by dsimp [skeletonU2Count]; omega⟩| +
            |θ ⟨3, by dsimp [skeletonU2Count]; omega⟩ -
              θ' ⟨3, by dsimp [skeletonU2Count]; omega⟩| :=
          rfl
        have h2 : ∑ i : Fin (4 * skeletonU2Count s),
              |θ (e (Fin.natAdd 4 i)) - θ' (e (Fin.natAdd 4 i))| =
            ∑ i : Fin (4 * skeletonU2Count s), |rest i - rest' i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : e (Fin.natAdd 4 i) = ⟨i.val + 4, by dsimp [skeletonU2Count]; omega⟩ :=
            Fin.ext (by simp [e, add_comm])
          rw [hi]
        rw [h1, h2]
      linarith

/-- Marginal probability Lipschitz bound: `|marginalProb v x - marginalProb w x| ≤ 2 ‖v - w‖`
for unit vectors `v, w`. -/
theorem abs_marginalProb_sub_le {n q : ℕ} {v w : Qubits (n + q)}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (x : Fin n → Bool) :
    |marginalProb v x - marginalProb w x| ≤ 2 * ‖v - w‖ := by
  let f₁ : EuclideanSpace ℂ (Fin q → Bool) := WithLp.toLp 2 fun y => v.ofLp (Fin.append x y)
  let f₂ : EuclideanSpace ℂ (Fin q → Bool) := WithLp.toLp 2 fun y => w.ofLp (Fin.append x y)
  have hf₁ : ‖f₁‖ ^ 2 = marginalProb v x := by rw [EuclideanSpace.norm_sq_eq]; rfl
  have hf₂ : ‖f₂‖ ^ 2 = marginalProb w x := by rw [EuclideanSpace.norm_sq_eq]; rfl
  have hf₁_le : ‖f₁‖ ≤ 1 := by
    have : ‖f₁‖ ^ 2 ≤ 1 := by
      rw [hf₁, show (1 : ℝ) = ‖v‖ ^ 2 by rw [hv, one_pow], ← sum_marginalProb_eq_norm_sq v]
      exact Finset.single_le_sum (fun x' _ => marginalProb_nonneg v x') (Finset.mem_univ x)
    nlinarith [norm_nonneg f₁]
  have hf₂_le : ‖f₂‖ ≤ 1 := by
    have : ‖f₂‖ ^ 2 ≤ 1 := by
      rw [hf₂, show (1 : ℝ) = ‖w‖ ^ 2 by rw [hw, one_pow], ← sum_marginalProb_eq_norm_sq w]
      exact Finset.single_le_sum (fun x' _ => marginalProb_nonneg w x') (Finset.mem_univ x)
    nlinarith [norm_nonneg f₂]
  have hdiff : ‖f₁ - f₂‖ ≤ ‖v - w‖ := by
    have hsq : ‖f₁ - f₂‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Fintype.sum_equiv (appendBoolEquiv n q) _ _ (fun _ => rfl), Fintype.sum_prod_type]
      change ∑ y : Fin q → Bool, ‖(v - w).ofLp (Fin.append x y)‖ ^ 2 ≤
        ∑ x' : Fin n → Bool, ∑ y : Fin q → Bool, ‖(v - w).ofLp (Fin.append x' y)‖ ^ 2
      exact Finset.single_le_sum
        (f := fun x' => ∑ y : Fin q → Bool, ‖(v - w).ofLp (Fin.append x' y)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    nlinarith [norm_nonneg (f₁ - f₂), norm_nonneg (v - w)]
  rw [← hf₁, ← hf₂, show ‖f₁‖ ^ 2 - ‖f₂‖ ^ 2 = (‖f₁‖ + ‖f₂‖) * (‖f₁‖ - ‖f₂‖) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
  calc (‖f₁‖ + ‖f₂‖) * |‖f₁‖ - ‖f₂‖|
      ≤ 2 * ‖f₁ - f₂‖ := mul_le_mul (by linarith) (abs_norm_sub_norm_le f₁ f₂)
        (abs_nonneg _) (by norm_num)
    _ ≤ 2 * ‖v - w‖ := by linarith

/-- Equivalence indexing the `2^n - 1` nonzero bitstrings of length `n`. -/
noncomputable def nonzeroBitstringEquiv (n : ℕ) (_hn : 1 ≤ n) :
    Fin (2 ^ n - 1) ≃ {x : Fin n → Bool // x ≠ fun _ => false} := by
  apply Fintype.equivOfCardEq
  have h1 : Fintype.card {x : Fin n → Bool // x = fun _ => false} = 1 := Fintype.card_unique
  rw [Fintype.card_fin, Fintype.card_subtype_compl, h1,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- **Lemma 2.2 (Part 1, `le:NT_gate_LB`)**:
If every `n`-qubit unit state (`n ≥ 1`) can be prepared (with arbitrary ancilla count `q`
possibly depending on the state) by a circuit over `{U(2), CNOT}` using at most `U` single-qubit
`U(2)` gates, then `2^n - 1 ≤ 4 * U` (i.e., `U ≥ Ω(2^n)`). -/
theorem u2_gate_count_lb {n U : ℕ} (hn : 1 ≤ n)
    (hprep : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ (q : ℕ) (C : Circuit (n + q)),
        C.IsOver gateSetU2CNOT ∧ u2GateCount C ≤ U ∧
        ∀ x : Fin n → Bool, marginalProb (Circuit.eval C (ketZero (n + q))) x = ‖ψ.ofLp x‖ ^ 2) :
    2 ^ n - 1 ≤ 4 * U := by
  by_contra hlt
  push Not at hlt
  let M : ℕ := 2 ^ n - 1
  have hM_pos : 1 ≤ M := by
    have : 2 ≤ 2 ^ n := by calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  let eNz := nonzeroBitstringEquiv n hn
  -- Open box B = (0, 1/(M+1))^M inside ℝ^M has strictly positive Lebesgue volume
  let box : Set (Fin M → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) (1 / ((M : ℝ) + 1)))
  have hvol_pos : 0 < volume box := by
    rw [MeasureTheory.volume_pi_pi]
    have h1 : volume (Set.Ioo (0 : ℝ) (1 / ((M : ℝ) + 1))) =
        ENNReal.ofReal (1 / ((M : ℝ) + 1)) := by rw [Real.volume_Ioo, sub_zero]
    simp only [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  -- For each (q, σ) with skeletonU2Count σ ≤ U, the image of [0, 4π]^{4 * count} has volume 0
  let Idx := Σ q : ℕ, {σ : List (GateSlot (n + q)) // skeletonU2Count σ ≤ U}
  have hslotCount : ∀ Q : ℕ, Countable (GateSlot Q) := fun Q => by
    let emb : GateSlot Q → Fin Q ⊕ (Fin Q × Fin Q)
      | .u2 w => Sum.inl w
      | .cnot a b _ => Sum.inr (a, b)
    have hinj : Function.Injective emb := by
      intro x y h
      cases x <;> cases y <;>
        simp only [emb, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
      · subst h; rfl
      · rcases h with ⟨rfl, rfl⟩; rfl
    exact hinj.countable
  have : ∀ q : ℕ, Countable (GateSlot (n + q)) := fun q => hslotCount (n + q)
  have : Countable Idx := inferInstance
  let imgSet : Idx → Set (Fin M → ℝ) := fun ⟨q, σ, _⟩ =>
    (fun θ : Fin (4 * skeletonU2Count σ) → ℝ =>
      fun j : Fin M => marginalProb (Circuit.eval (instantiateSkeleton σ θ) (ketZero (n + q)))
        (eNz j).1) ''
      Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (4 * Real.pi))
  have hnull : ∀ idx : Idx, volume (imgSet idx) = 0 := by
    rintro ⟨q, σ, hσ⟩
    have hdM : 4 * skeletonU2Count σ < M := by omega
    refine measure_image_cube_eq_zero_of_lt hdM (by positivity) (by norm_num : (0 : ℝ) ≤ 4) _ ?_
    intro θ θ' j
    have hv1 : ‖Circuit.eval (instantiateSkeleton σ θ) (ketZero (n + q))‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact norm_ket _
    have hv2 : ‖Circuit.eval (instantiateSkeleton σ θ') (ketZero (n + q))‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact norm_ket _
    calc |marginalProb (Circuit.eval (instantiateSkeleton σ θ) (ketZero (n + q))) (eNz j).1 -
            marginalProb (Circuit.eval (instantiateSkeleton σ θ') (ketZero (n + q))) (eNz j).1|
        ≤ 2 * ‖Circuit.eval (instantiateSkeleton σ θ) (ketZero (n + q)) -
            Circuit.eval (instantiateSkeleton σ θ') (ketZero (n + q))‖ :=
          abs_marginalProb_sub_le hv1 hv2 _
      _ ≤ 2 * (‖((Circuit.matrix (instantiateSkeleton σ θ)).1 : Matrix _ _ ℂ) -
            (Circuit.matrix (instantiateSkeleton σ θ')).1‖ * ‖ketZero (n + q)‖) := by
          gcongr
          exact Circuit.norm_eval_sub_eval_le _ _ _
      _ = 2 * ‖((Circuit.matrix (instantiateSkeleton σ θ)).1 : Matrix _ _ ℂ) -
            (Circuit.matrix (instantiateSkeleton σ θ')).1‖ := by
          rw [ketZero_eq, norm_ket, mul_one]
      _ ≤ 2 * (2 * ∑ i, |θ i - θ' i|) := by
          gcongr; exact norm_instantiateSkeleton_sub_le σ θ θ'
      _ = 4 * ∑ i, |θ i - θ' i| := by ring
  have hunion_null : volume (⋃ idx : Idx, imgSet idx) = 0 :=
    measure_iUnion_null hnull
  -- Yet every p ∈ box is realized by a real nonnegative unit state ψ_p, hence lies in ⋃ imgSet
  have hsub : box ⊆ ⋃ idx : Idx, imgSet idx := by
    intro p hp
    have hp_pos : ∀ j : Fin M, 0 < p j := fun j => (hp j (Set.mem_univ j)).1
    have hp_lt : ∀ j : Fin M, p j < 1 / ((M : ℝ) + 1) := fun j => (hp j (Set.mem_univ j)).2
    have hsum_lt : ∑ j : Fin M, p j < 1 := by
      calc ∑ j : Fin M, p j
          < ∑ _j : Fin M, (1 / ((M : ℝ) + 1)) := by
            refine Finset.sum_lt_sum_of_nonempty ?_ fun j _ => hp_lt j
            exact ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
        _ = (M : ℝ) / ((M : ℝ) + 1) := by simp [div_eq_mul_inv]
        _ < 1 := by rw [div_lt_one (by positivity)]; linarith
    let r : (Fin n → Bool) → ℝ := fun x =>
      if hx : x = fun _ => false then
        Real.sqrt (1 - ∑ j : Fin M, p j)
      else
        Real.sqrt (p (eNz.symm ⟨x, hx⟩))
    have hr_sq : ∑ x : Fin n → Bool, (r x) ^ 2 = 1 := by
      have hsplit : ∑ x : Fin n → Bool, (r x) ^ 2 =
          (r (fun _ => false)) ^ 2 +
            ∑ x ∈ (Finset.univ.erase (fun _ => false)), (r x) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ _)]
      rw [hsplit]
      have h0 : (r (fun _ => false)) ^ 2 = 1 - ∑ j : Fin M, p j := by
        simp [r, Real.sq_sqrt (by linarith : 0 ≤ 1 - ∑ j : Fin M, p j)]
      have hrest : ∑ x ∈ (Finset.univ.erase (fun _ => false)), (r x) ^ 2 = ∑ j : Fin M, p j := by
        refine Finset.sum_nbij'
          (fun x => if hx : x = fun _ => false then ⟨0, hM_pos⟩ else eNz.symm ⟨x, hx⟩)
          (fun j => (eNz j).1) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j _; exact Finset.mem_erase.mpr ⟨(eNz j).2, Finset.mem_univ _⟩
        · intro x hx
          have hne : x ≠ fun _ => false := (Finset.mem_erase.mp hx).1
          simp [hne]
        · intro j _
          have hne : (eNz j).1 ≠ fun _ => false := (eNz j).2
          simp [hne]
        · intro x hx
          have hne : x ≠ fun _ => false := (Finset.mem_erase.mp hx).1
          simp [r, hne, Real.sq_sqrt (hp_pos _).le]
      rw [h0, hrest]; ring
    let ψ := ofNonnegReal r
    have hψ : ‖ψ‖ = 1 := norm_ofNonnegReal r hr_sq
    rcases hprep ψ hψ with ⟨q, C, hC, hU, hmarg⟩
    rcases exists_skeleton_of_isOver_U2CNOT C hC with ⟨σ, θ, hcnt, hθ, hmat⟩
    refine Set.mem_iUnion.mpr ⟨⟨q, σ, hcnt ▸ hU⟩, θ, fun i _ => hθ i, ?_⟩
    ext j
    have heval : Circuit.eval (instantiateSkeleton σ θ) (ketZero (n + q)) =
        Circuit.eval C (ketZero (n + q)) := by
      simp [Circuit.eval, hmat]
    dsimp only
    rw [heval, hmarg]
    have hne : (eNz j).1 ≠ fun _ => false := (eNz j).2
    have hr0 : ∀ x, 0 ≤ r x := fun x => by dsimp [r]; split_ifs <;> exact Real.sqrt_nonneg _
    rw [norm_ofNonnegReal_apply hr0]
    simp [r, hne, Real.sq_sqrt (hp_pos j).le]
  have hbox_zero : volume box = 0 :=
    le_antisymm ((measure_mono hsub).trans hunion_null.le) bot_le
  exact hvol_pos.ne' hbox_zero

/-- Single-qubit gate compression: consecutive `U(2)` gates on the same wire merge into one `U(2)`,
producing an equivalent circuit with at most `Q + 2 * cnotGateCount C` single-qubit gates. -/
theorem compress_u2_segments {Q : ℕ} (C : Circuit Q) (hC : C.IsOver gateSetU2CNOT) :
    ∃ C' : Circuit Q,
      C'.IsOver gateSetU2CNOT ∧
      u2GateCount C' ≤ Q + 2 * cnotGateCount C ∧
      Circuit.matrix C' = Circuit.matrix C := by
  -- Accumulator state: pending 1-qubit gate on each wire w, plus emitted prefix circuit
  let prodAcc (acc : Fin Q → Gate 1) : Circuit Q :=
    (List.finRange Q).map fun w => place1 (acc w) w
  have hprod_isOver : ∀ acc : Fin Q → Gate 1, (prodAcc acc).IsOver gateSetU2CNOT := by
    intro acc g hg
    rcases List.mem_map.mp hg with ⟨w, _, rfl⟩
    exact Or.inl rfl
  have hprod_u2 : ∀ acc : Fin Q → Gate 1, u2GateCount (prodAcc acc) = Q := by
    intro acc
    simp [prodAcc, u2GateCount_eq, List.filter_map, Function.comp_def, place1_arity]
  have hplace1_mul (w : Fin Q) (U V : Gate 1) :
      (place1 U w).matrix * (place1 V w).matrix = (place1 (U * V) w).matrix :=
    ((place (wire1 w)).map_mul U V).symm
  have hplace1_one (w : Fin Q) :
      (place1 (1 : Gate 1) w).matrix = 1 :=
    (place (wire1 w)).map_one
  -- Helper: matrix of a product of single-qubit gates on distinct wires commutes with any gate off
  -- them
  have hcomm_list : ∀ (ws : List (Fin Q)) (acc : Fin Q → Gate 1) (g : PlacedGate Q),
      (∀ w ∈ ws, ∀ i : Fin g.arity, g.wires i ≠ w) →
      g.matrix * Circuit.matrix (ws.map fun w => place1 (acc w) w) =
      Circuit.matrix (ws.map fun w => place1 (acc w) w) * g.matrix := by
    intro ws acc g hdisj
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, Circuit.matrix_cons]
      have h1 : g.matrix * (place1 (acc w) w).matrix = (place1 (acc w) w).matrix * g.matrix :=
        PlacedGate.matrix_comm_of_disjoint g (place1 (acc w) w) fun i j =>
          hdisj w (List.mem_cons_self ..) i
      have h2 := ih (fun w' hw' => hdisj w' (List.mem_cons_of_mem _ hw'))
      let M := Circuit.matrix (ws.map fun w => place1 (acc w) w)
      let P := (place1 (acc w) w).matrix
      calc g.matrix * (M * P)
          = (g.matrix * M) * P := by rw [mul_assoc]
        _ = (M * g.matrix) * P := by rw [h2]
        _ = M * (g.matrix * P) := by rw [mul_assoc]
        _ = M * (P * g.matrix) := by rw [h1]
        _ = (M * P) * g.matrix := by rw [mul_assoc]
  -- Helper: updating one wire w in `prodAcc acc` multiplies on the left by `place1 U w`
  have hupdate_list : ∀ (ws : List (Fin Q)) (_ : ws.Nodup) (acc : Fin Q → Gate 1)
      (w : Fin Q) (U : Gate 1), w ∈ ws →
      (place1 U w).matrix * Circuit.matrix (ws.map fun v => place1 (acc v) v) =
      Circuit.matrix (ws.map fun v => place1 (Function.update acc w (U * acc w) v) v) := by
    intro ws hnd acc w U hw
    induction ws with
    | nil => cases hw
    | cons v ws ih =>
      rcases List.nodup_cons.mp hnd with ⟨hv_not, hnd'⟩
      simp only [List.map_cons, Circuit.matrix_cons]
      rcases List.mem_cons.mp hw with rfl | hw'
      · have hrest : ws.map (fun x => place1 (Function.update acc w (U * acc w) x) x) =
            ws.map (fun x => place1 (acc x) x) := by
          refine List.map_congr_left fun x hx => ?_
          have hne : x ≠ w := fun h => hv_not (h ▸ hx)
          simp [Function.update_of_ne hne]
        rw [hrest]
        have hcomm := hcomm_list ws acc (place1 U w) fun x hx i => by
          intro hEq
          change w = x at hEq
          exact hv_not (hEq ▸ hx)
        calc (place1 U w).matrix *
              (Circuit.matrix (ws.map fun x => place1 (acc x) x) * (place1 (acc w) w).matrix)
            = ((place1 U w).matrix * Circuit.matrix (ws.map fun x => place1 (acc x) x)) *
                (place1 (acc w) w).matrix := by rw [mul_assoc]
          _ = (Circuit.matrix (ws.map fun x => place1 (acc x) x) * (place1 U w).matrix) *
                (place1 (acc w) w).matrix := by rw [hcomm]
          _ = Circuit.matrix (ws.map fun x => place1 (acc x) x) *
                ((place1 U w).matrix * (place1 (acc w) w).matrix) := by rw [mul_assoc]
          _ = Circuit.matrix (ws.map fun x => place1 (acc x) x) *
                (place1 (Function.update acc w (U * acc w) w) w).matrix := by
              rw [Function.update_self, hplace1_mul]
      · have hne : v ≠ w := fun h => hv_not (h ▸ hw')
        rw [Function.update_of_ne hne, ← mul_assoc, ih hnd' hw']
  -- Helper: flushing one wire w replaces acc w by 1 and puts place1 (acc w) w on the right
  have hflush : ∀ (acc : Fin Q → Gate 1) (w : Fin Q),
      Circuit.matrix (prodAcc acc) =
      Circuit.matrix (prodAcc (Function.update acc w 1)) * (place1 (acc w) w).matrix := by
    intro acc w
    have h1 := hupdate_list (List.finRange Q) (List.nodup_finRange Q)
      (Function.update acc w 1) w (acc w) (List.mem_finRange w)
    have hupd : Function.update (Function.update acc w 1) w (acc w * Function.update acc w 1 w) =
        acc := by
      ext v; by_cases hv : v = w
      · subst hv; simp
      · simp [Function.update_of_ne hv]
    rw [hupd] at h1
    rw [← h1]
    -- place1 (acc w) w commutes with prodAcc (Function.update acc w 1) since w has gate 1
    have hcomm : (place1 (acc w) w).matrix * Circuit.matrix (prodAcc (Function.update acc w 1)) =
        Circuit.matrix (prodAcc (Function.update acc w 1)) * (place1 (acc w) w).matrix := by
      have hcomm' : ∀ (ws : List (Fin Q)),
          (place1 (acc w) w).matrix *
            Circuit.matrix (ws.map fun v => place1 (Function.update acc w 1 v) v) =
          Circuit.matrix (ws.map fun v => place1 (Function.update acc w 1 v) v) *
            (place1 (acc w) w).matrix := by
        intro ws
        induction ws with
        | nil => simp
        | cons v ws ih =>
          simp only [List.map_cons, Circuit.matrix_cons]
          have hpair : (place1 (acc w) w).matrix *
              (place1 (Function.update acc w 1 v) v).matrix =
              (place1 (Function.update acc w 1 v) v).matrix * (place1 (acc w) w).matrix := by
            by_cases hv : v = w
            · subst hv
              rw [Function.update_self, hplace1_one, mul_one, one_mul]
            · exact PlacedGate.matrix_comm_of_disjoint _ _ fun _ _ => Ne.symm hv
          calc _ = ((place1 (acc w) w).matrix * _) * _ := by rw [mul_assoc]
            _ = (_ * (place1 (acc w) w).matrix) * _ := by rw [ih]
            _ = _ * ((place1 (acc w) w).matrix * _) := by rw [mul_assoc]
            _ = _ * (_ * (place1 (acc w) w).matrix) := by rw [hpair]
            _ = _ := by rw [← mul_assoc]
      exact hcomm' (List.finRange Q)
    exact hcomm
  -- Main induction scanning C from left to right (via reverse induction / generalizing acc, out)
  have hscan : ∀ (C : Circuit Q) (_ : C.IsOver gateSetU2CNOT)
      (out : Circuit Q) (acc : Fin Q → Gate 1),
      out.IsOver gateSetU2CNOT →
      ∃ (out' : Circuit Q) (acc' : Fin Q → Gate 1),
        out'.IsOver gateSetU2CNOT ∧
        u2GateCount out' ≤ u2GateCount out + 2 * cnotGateCount C ∧
        Circuit.matrix (prodAcc acc') * Circuit.matrix out' =
          Circuit.matrix C * (Circuit.matrix (prodAcc acc) * Circuit.matrix out) := by
    intro C
    induction C with
    | nil =>
      intro _ out acc hout
      exact ⟨out, acc, hout, by simp [cnotGateCount_nil], by simp⟩
    | cons g rest ih =>
      intro hCr out acc hout
      have hg : ⟨g.arity, g.gate⟩ ∈ gateSetU2CNOT := hCr g (List.mem_cons_self ..)
      have hrest : Circuit.IsOver gateSetU2CNOT rest :=
        fun g' hg' => hCr g' (List.mem_cons_of_mem _ hg')
      rcases hg with h1 | h2
      · -- Single-qubit gate
        rcases g with ⟨arity, gate, wires⟩
        dsimp at h1; subst h1
        let w : Fin Q := wires ⟨0, Nat.zero_lt_one⟩
        have hw : wires = wire1 w := by ext i; fin_cases i; rfl
        have hgm : (⟨1, gate, wires⟩ : PlacedGate Q).matrix = (place1 gate w).matrix := by
          simp only [PlacedGate.matrix, hw]; rfl
        let acc₁ := Function.update acc w (gate * acc w)
        have hstep : (place1 gate w).matrix * Circuit.matrix (prodAcc acc) =
            Circuit.matrix (prodAcc acc₁) :=
          hupdate_list (List.finRange Q) (List.nodup_finRange Q) acc w gate (List.mem_finRange w)
        rcases ih hrest out acc₁ hout with ⟨out', acc', hout', hcnt, hmat⟩
        refine ⟨out', acc', hout', ?_, ?_⟩
        · simpa [cnotGateCount_cons] using hcnt
        · rw [hmat, Circuit.matrix_cons, mul_assoc, ← mul_assoc (⟨1, gate,
          wires⟩ : PlacedGate Q).matrix,
            hgm, hstep]
      · -- CNOT gate on (a, b)
        rcases g with ⟨arity, gate, wires⟩
        dsimp at h2; cases h2
        let a : Fin Q := wires ⟨0, by omega⟩
        let b : Fin Q := wires ⟨1, by omega⟩
        have hab : a ≠ b := fun h => by have := wires.injective h; simp at this
        have hw : wires = wire2 a b hab := by ext i; fin_cases i <;> rfl
        let acc₁ := Function.update acc a 1
        let acc₂ := Function.update acc₁ b 1
        let g₁ := place1 (acc a) a
        let g₂ := place1 (acc₁ b) b
        let gCNOT := place2 Gate.cnot a b hab
        let out₁ := out ++ [g₁, g₂, gCNOT]
        have hout₁ : out₁.IsOver gateSetU2CNOT := by
          intro x hx
          simp only [out₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | rfl | rfl | rfl
          · exact hout x hx
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hfl1 := hflush acc a
        have hfl2 := hflush acc₁ b
        have hcomm_cnot : gCNOT.matrix * Circuit.matrix (prodAcc acc₂) =
            Circuit.matrix (prodAcc acc₂) * gCNOT.matrix := by
          have hcomm' : ∀ (ws : List (Fin Q)),
              gCNOT.matrix * Circuit.matrix (ws.map fun v => place1 (acc₂ v) v) =
              Circuit.matrix (ws.map fun v => place1 (acc₂ v) v) * gCNOT.matrix := by
            intro ws
            induction ws with
            | nil => simp
            | cons v ws ihw =>
              simp only [List.map_cons, Circuit.matrix_cons]
              have hpair : gCNOT.matrix * (place1 (acc₂ v) v).matrix =
                  (place1 (acc₂ v) v).matrix * gCNOT.matrix := by
                by_cases hva : v = a
                · subst hva
                  have h1 : acc₂ a = 1 := by simp [acc₂, acc₁, Function.update_of_ne hab]
                  rw [h1, hplace1_one, mul_one, one_mul]
                · by_cases hvb : v = b
                  · subst hvb
                    have h1 : acc₂ b = 1 := by simp [acc₂]
                    rw [h1, hplace1_one, mul_one, one_mul]
                  · exact PlacedGate.matrix_comm_of_disjoint gCNOT (place1 (acc₂ v) v) fun i _ => by
                      fin_cases i
                      · exact Ne.symm hva
                      · exact Ne.symm hvb
              calc _ = (gCNOT.matrix * _) * _ := by rw [mul_assoc]
                _ = (_ * gCNOT.matrix) * _ := by rw [ihw]
                _ = _ * (gCNOT.matrix * _) := by rw [mul_assoc]
                _ = _ * (_ * gCNOT.matrix) := by rw [hpair]
                _ = _ := by rw [← mul_assoc]
          exact hcomm' (List.finRange Q)
        have hstep : (⟨2, Gate.cnot, wires⟩ : PlacedGate Q).matrix *
            (Circuit.matrix (prodAcc acc) * Circuit.matrix out) =
            Circuit.matrix (prodAcc acc₂) * Circuit.matrix out₁ := by
          have hgm : (⟨2, Gate.cnot, wires⟩ : PlacedGate Q).matrix = gCNOT.matrix := by
            simp only [gCNOT, PlacedGate.matrix, hw]; rfl
          rw [hgm, hfl1, hfl2]
          simp only [out₁, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
          calc gCNOT.matrix *
                ((Circuit.matrix (prodAcc acc₂) * g₂.matrix) * g₁.matrix * Circuit.matrix out)
              = (gCNOT.matrix * Circuit.matrix (prodAcc acc₂)) *
                  (g₂.matrix * g₁.matrix * Circuit.matrix out) := by simp [mul_assoc]
            _ = (Circuit.matrix (prodAcc acc₂) * gCNOT.matrix) *
                  (g₂.matrix * g₁.matrix * Circuit.matrix out) := by rw [hcomm_cnot]
            _ = Circuit.matrix (prodAcc acc₂) *
                  (gCNOT.matrix * g₂.matrix * g₁.matrix * Circuit.matrix out) := by
                    simp [mul_assoc]
        rcases ih hrest out₁ acc₂ hout₁ with ⟨out', acc', hout', hcnt, hmat⟩
        refine ⟨out', acc', hout', ?_, ?_⟩
        · have hu2_out₁ : u2GateCount out₁ = u2GateCount out + 2 := by
            simp [out₁, u2GateCount_append, u2GateCount_cons, u2GateCount_nil, g₁, g₂, gCNOT,
              place1_arity, place2_arity]
          have hcnot_cons : cnotGateCount (⟨2, Gate.cnot, wires⟩ :: rest) =
              1 + cnotGateCount rest := by
            simp [cnotGateCount_cons]
          omega
        · rw [hmat, Circuit.matrix_cons, mul_assoc, hstep]
  -- Start with out = [], acc = fun _ => 1
  have hinit : Circuit.matrix (prodAcc (fun _ : Fin Q => (1 : Gate 1))) = 1 := by
    have haux : ∀ (ws : List (Fin Q)),
        Circuit.matrix (ws.map fun w => place1 (1 : Gate 1) w) = 1 := by
      intro ws; induction ws with
      | nil => rfl
      | cons w ws ih =>
        rw [List.map_cons, Circuit.matrix_cons, ih, hplace1_one, one_mul]
    exact haux (List.finRange Q)
  rcases hscan C hC [] (fun _ => 1) (fun _ h => by cases h) with ⟨out', acc', hout', hcnt, hmat⟩
  refine ⟨out' ++ prodAcc acc', ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hout' g h
    · exact hprod_isOver acc' g h
  · have hu2_app : u2GateCount (out' ++ prodAcc acc') = u2GateCount out' + Q := by
      rw [u2GateCount_append]
      exact congrArg (_ + ·) (hprod_u2 acc')
    have hu2_nil : u2GateCount ([] : Circuit Q) = 0 := rfl
    omega
  · rw [Circuit.matrix_append, hmat, hinit, Circuit.matrix_nil, mul_one, mul_one]

/-- **Lemma 2.2 (Part 2, `le:NT_gate_LB`)**:
If every `n`-qubit unit state (`n ≥ 1`) can be prepared (with arbitrary ancilla count `q`
possibly depending on the state) by a circuit over `{U(2), CNOT}` using at most `K` `CNOT` gates,
then `2^n - 1 ≤ 4 * n + 16 * K` (i.e., `K ≥ Ω(2^n)`). -/
theorem cnot_gate_count_lb {n K : ℕ} (hn : 1 ≤ n)
    (hprep : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ (q : ℕ) (C : Circuit (n + q)),
        C.IsOver gateSetU2CNOT ∧ cnotGateCount C ≤ K ∧
        ∀ x : Fin n → Bool, marginalProb (Circuit.eval C (ketZero (n + q))) x = ‖ψ.ofLp x‖ ^ 2) :
    2 ^ n - 1 ≤ 4 * n + 16 * K := by
  -- Reduce to u2_gate_count_lb with U := n + 4 * K via active-wire restriction + segment
  -- compression
  suffices h : 2 ^ n - 1 ≤ 4 * (n + 4 * K) by omega
  refine u2_gate_count_lb (U := n + 4 * K) hn fun ψ hψ => ?_
  rcases hprep ψ hψ with ⟨q, C, hC, hK, hmarg⟩
  -- Collect all ancilla wires touched by any 2-qubit gate in C
  let touchedAnc : Finset (Fin q) :=
    C.foldr (fun g acc =>
      if g.arity = 2 then
        (Finset.univ.filter fun j : Fin q => ∃ i : Fin g.arity, g.wires i = Fin.natAdd n j) ∪ acc
      else acc) ∅
  have hcard_anc : touchedAnc.card ≤ 2 * cnotGateCount C := by
    have haux : ∀ (L : Circuit (n + q)),
        (L.foldr (fun g acc =>
          if g.arity = 2 then
            (Finset.univ.filter fun j : Fin q => ∃ i : Fin g.arity, g.wires i =
              Fin.natAdd n j) ∪ acc
          else acc) ∅).card ≤ 2 * cnotGateCount L := by
      intro L
      induction L with
      | nil => simp [cnotGateCount_nil]
      | cons g L ih =>
        simp only [List.foldr_cons]
        by_cases h2 : g.arity = 2
        · rw [ite_eq_left h2]
          have hfilt : (Finset.univ.filter fun j : Fin q =>
              ∃ i : Fin g.arity, g.wires i = Fin.natAdd n j).card ≤ 2 := by
            calc (Finset.univ.filter fun j : Fin q =>
                    ∃ i : Fin g.arity, g.wires i = Fin.natAdd n j).card
                ≤ (Finset.univ.image fun i : Fin g.arity => g.wires i).card :=
                  Finset.card_le_card_of_injOn (Fin.natAdd n)
                    (fun j hj => by
                      rcases (Finset.mem_filter.mp hj).2 with ⟨i, hi⟩
                      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
                    (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
              _ ≤ (Finset.univ : Finset (Fin g.arity)).card := Finset.card_image_le
              _ = 2 := by rw [Finset.card_univ, Fintype.card_fin, h2]
          have hcn : cnotGateCount (g :: L) = 1 + cnotGateCount L := by
            simp [cnotGateCount_cons, h2]
          calc _ ≤ _ + _ := Finset.card_union_le _ _
            _ ≤ 2 + 2 * cnotGateCount L := Nat.add_le_add hfilt ih
            _ = 2 * cnotGateCount (g :: L) := by omega
        · rw [ite_eq_right h2]
          have hcn : cnotGateCount (g :: L) = cnotGateCount L := by
            simp [cnotGateCount_cons, h2]
          omega
    exact haux C
  -- Partition C into gates inside S := data ∪ touchedAnc vs 1-qubit gates outside S
  let isActiveWire (w : Fin (n + q)) : Bool :=
    if h : w.val < n then true
    else decide (⟨w.val - n, by omega⟩ ∈ touchedAnc)
  have hmem_cnot : ∀ g ∈ C, g.arity = 2 → ∀ i : Fin g.arity, isActiveWire (g.wires i) = true := by
    intro g hg h2 i
    dsimp [isActiveWire]
    split_ifs with hlt
    · rfl
    · simp only [decide_eq_true_eq]
      let j : Fin q := ⟨(g.wires i).val - n, by omega⟩
      have hj : g.wires i = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
      -- Show j ∈ touchedAnc by induction on C
      have haux : ∀ (L : Circuit (n + q)), g ∈ L →
          j ∈ L.foldr (fun g' acc =>
            if g'.arity = 2 then
              (Finset.univ.filter fun j' : Fin q => ∃ i' : Fin g'.arity, g'.wires i' =
                Fin.natAdd n j') ∪ acc
            else acc) ∅ := by
        intro L hgL
        induction L with
        | nil => cases hgL
        | cons g' L ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hgL with rfl | hgL'
          · rw [ite_eq_left h2]
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hj⟩)
          · split_ifs
            · exact Finset.mem_union_right _ (ih hgL')
            · exact ih hgL'
      exact haux C hg
  let Cin : Circuit (n + q) := C.filter fun g => ∀ i : Fin g.arity, isActiveWire (g.wires i) = true
  let Cout : Circuit (n + q) :=
    C.filter fun g => ¬(∀ i : Fin g.arity, isActiveWire (g.wires i) = true)
  have hout_disj : ∀ g₁ ∈ Cin, ∀ g₂ ∈ Cout,
      ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j := by
    intro g₁ hg₁ g₂ hg₂ i j hEq
    have h1 := (List.mem_filter.mp hg₁).2
    have h2 := (List.mem_filter.mp hg₂).2
    have h2mem := (List.mem_filter.mp hg₂).1
    have h2over := hC g₂ h2mem
    rcases h2over with h2a1 | h2a2
    · -- g₂ is a 1-qubit gate, so its unique wire has isActiveWire = false
      simp only [decide_eq_true_eq] at h1 h2
      push Not at h2
      rcases h2 with ⟨j', hj'⟩
      have hjj : j = j' := by
        have hlen : g₂.arity = 1 := h2a1
        apply Fin.ext; omega
      rw [← hjj, ← hEq] at hj'
      exact hj' (h1 i)
    · -- g₂ is a CNOT, contradiction since all CNOT wires are active!
      have h2a : g₂.arity = 2 := by
        have := congrArg Sigma.fst h2a2; exact this
      have hall := hmem_cnot g₂ h2mem h2a
      simp [hall] at h2
  have hfact : Circuit.matrix C = Circuit.matrix Cout * Circuit.matrix Cin := by
    -- Any partition into pairwise commuting subsets satisfies matrix C = matrix Cout * matrix Cin
    have haux : ∀ (L : Circuit (n + q)),
        (∀ g₁ ∈ L.filter (fun g => ∀ i : Fin g.arity, isActiveWire (g.wires i) = true),
         ∀ g₂ ∈ L.filter (fun g => ¬(∀ i : Fin g.arity, isActiveWire (g.wires i) = true)),
          ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j) →
        Circuit.matrix L =
          Circuit.matrix (L.filter fun g => ¬(∀ i : Fin g.arity, isActiveWire (g.wires i) = true)) *
          Circuit.matrix (L.filter fun g => ∀ i : Fin g.arity, isActiveWire (g.wires i) =
            true) := by
      intro L hdisj
      induction L with
      | nil => simp
      | cons g L ih =>
        have hih := ih fun g₁ h1 g₂ h2 => hdisj g₁
          (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp h1).1,
            (List.mem_filter.mp h1).2⟩)
          g₂ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp h2).1,
            (List.mem_filter.mp h2).2⟩)
        by_cases hact : ∀ i : Fin g.arity, isActiveWire (g.wires i) = true
        · simp only [List.filter_cons, decide_eq_true hact, decide_eq_false (not_not.mpr hact),
            Bool.false_eq_true, ↓reduceIte, Circuit.matrix_cons, hih, mul_assoc]
        · simp only [List.filter_cons, decide_eq_false hact, decide_eq_true hact,
            Bool.false_eq_true, ↓reduceIte, Circuit.matrix_cons, hih]
          -- g commutes with all gates in L.filter active
          have hcomm : Circuit.matrix (L.filter fun g' => ∀ i : Fin g'.arity,
            isActiveWire (g'.wires i) = true) *
              g.matrix =
              g.matrix * Circuit.matrix (L.filter fun g' => ∀ i : Fin g'.arity,
                isActiveWire (g'.wires i) = true) := by
            have hc : ∀ (M : Circuit (n + q)),
                (∀ g₁ ∈ M, ∀ (i : Fin g₁.arity) (j : Fin g.arity), g₁.wires i ≠ g.wires j) →
                Circuit.matrix M * g.matrix = g.matrix * Circuit.matrix M := by
              intro M hM
              induction M with
              | nil => simp
              | cons g₁ M ihM =>
                simp only [Circuit.matrix_cons]
                rw [mul_assoc,
                  PlacedGate.matrix_comm_of_disjoint g₁ g (hM g₁ (List.mem_cons_self ..)),
                  ← mul_assoc, ihM (fun g' hg' => hM g' (List.mem_cons_of_mem _ hg')), mul_assoc]
            exact hc _ fun g₁ hg₁ => hdisj g₁
              (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hg₁).1,
                (List.mem_filter.mp hg₁).2⟩)
              g (List.mem_filter.mpr ⟨List.mem_cons_self .., decide_eq_true hact⟩)
          rw [mul_assoc, hcomm, ← mul_assoc]
    exact haux C hout_disj
  have hout_anc : ∀ g ∈ Cout, ∀ i : Fin g.arity, n ≤ (g.wires i).val := by
    intro g hg i
    have hmem := (List.mem_filter.mp hg).1
    have hnot := (List.mem_filter.mp hg).2
    rcases hC g hmem with h1 | h2
    · simp only [decide_eq_true_eq] at hnot
      push Not at hnot
      rcases hnot with ⟨i', hi'⟩
      have hlen : g.arity = 1 := h1
      have hii : i = i' := Fin.ext (by omega)
      rw [hii]
      by_contra hlt; push Not at hlt
      exact hi' (by simp [isActiveWire, hlt])
    · have h2a : g.arity = 2 := congrArg Sigma.fst h2
      simp [hmem_cnot g hmem h2a] at hnot
  have hmarg_in : ∀ x : Fin n → Bool,
      marginalProb (Circuit.eval Cin (ketZero (n + q))) x = ‖ψ.ofLp x‖ ^ 2 := by
    intro x
    have h1 : Circuit.eval C (ketZero (n + q)) =
        Circuit.eval Cout (Circuit.eval Cin (ketZero (n + q))) := by
      simp [Circuit.eval, hfact, unitaryEquiv_mul]
    rw [← hmarg x, h1]
    exact (marginalProb_eval_of_ancilla_only Cout hout_anc _ x).symm
  -- Embed Fin (n + touchedAnc.card) into Fin (n + q) preserving 0..n-1
  let q' : ℕ := touchedAnc.card
  let eAnc : Fin q' ≃ touchedAnc := (Fintype.equivFinOfCardEq (Fintype.card_coe touchedAnc)).symm
  let embFn : Fin (n + q') → Fin (n + q) := fun k =>
    if h : k.val < n then ⟨k.val, by omega⟩
    else Fin.natAdd n (eAnc ⟨k.val - n, by omega⟩).1
  have hemb_inj : Function.Injective embFn := by
    intro k₁ k₂ hEq
    by_cases h1 : k₁.val < n <;> by_cases h2 : k₂.val < n
    · simp only [embFn, h1, h2, ↓reduceDIte] at hEq
      have hv := congrArg Fin.val hEq
      exact Fin.ext (by simpa using hv)
    · simp only [embFn, h1, h2, ↓reduceDIte] at hEq
      have := congrArg Fin.val hEq; simp at this; omega
    · simp only [embFn, h1, h2, ↓reduceDIte] at hEq
      have := congrArg Fin.val hEq; simp at this; omega
    · simp only [embFn, h1, h2, ↓reduceDIte] at hEq
      have hv := congrArg Fin.val hEq
      simp only [Fin.val_natAdd] at hv
      have hsub : eAnc ⟨k₁.val - n, by omega⟩ = eAnc ⟨k₂.val - n, by omega⟩ :=
        Subtype.ext (Fin.ext (by omega))
      have h2 := congrArg Fin.val (eAnc.injective hsub)
      dsimp only at h2
      exact Fin.ext (by omega)
  let emb : Fin (n + q') ↪ Fin (n + q) := ⟨embFn, hemb_inj⟩
  have hemb_data : ∀ i : Fin n, emb (Fin.castAdd q' i) = Fin.castAdd q i := by
    intro i; apply Fin.ext
    change (embFn (Fin.castAdd q' i)).val = i.val; simp [embFn]
  have hemb_surj : ∀ w : Fin (n + q), isActiveWire w = true → ∃ k : Fin (n + q'), emb k = w := by
    intro w hw
    by_cases hlt : w.val < n
    · refine ⟨⟨w.val, by omega⟩, Fin.ext ?_⟩
      change (embFn ⟨w.val, by omega⟩).val = w.val; simp [embFn, hlt]
    · have hmem : ⟨w.val - n, by omega⟩ ∈ touchedAnc := by
        simpa [isActiveWire, hlt] using hw
      let idx := eAnc.symm ⟨⟨w.val - n, by omega⟩, hmem⟩
      refine ⟨Fin.natAdd n idx, Fin.ext ?_⟩
      change (embFn (Fin.natAdd n idx)).val = w.val
      dsimp only [embFn]
      rw [dite_eq_right (by simp only [Fin.val_natAdd]; omega)]
      have hsub : (⟨(Fin.natAdd n idx).val - n, by simp only [Fin.val_natAdd]; omega⟩ : Fin q') =
          idx := Fin.ext (by simp)
      rw [hsub]
      simp only [Fin.val_natAdd, idx, Equiv.apply_symm_apply]
      omega
  -- Pull back Cin along emb to a circuit Csmall on n + q' qubits
  let pullGate (g : PlacedGate (n + q)) (hg : ∀ i : Fin g.arity, isActiveWire (g.wires i) = true) :
      PlacedGate (n + q') :=
    ⟨g.arity, g.gate,
     ⟨fun i => (hemb_surj (g.wires i) (hg i)).choose, fun i₁ i₂ hEq =>
       g.wires.injective ((hemb_surj (g.wires i₁) (hg i₁)).choose_spec.symm.trans
         ((congrArg emb hEq).trans (hemb_surj (g.wires i₂) (hg i₂)).choose_spec))⟩⟩
  have hpull_map : ∀ g (hg : ∀ i : Fin g.arity, isActiveWire (g.wires i) = true),
      (pullGate g hg).mapWires emb = g := by
    intro g hg
    rcases g with ⟨arity, gate, wires⟩
    simp only [pullGate, PlacedGate.mapWires]
    congr 1; ext i
    exact congrArg Fin.val (hemb_surj (wires i) (hg i)).choose_spec
  let Csmall : Circuit (n + q') :=
    Cin.attach.map fun ⟨g, hg⟩ => pullGate g (by simpa using (List.mem_filter.mp hg).2)
  have hCsmall_map : Csmall.mapWires emb = Cin := by
    simp only [Csmall, Circuit.mapWires, List.map_map]
    conv_rhs => rw [← List.map_id Cin, ← List.attach_map_val]
    refine List.map_congr_left fun ⟨g, hg⟩ _ => ?_
    exact hpull_map g (by simpa using (List.mem_filter.mp hg).2)
  have hCsmall_over : Csmall.IsOver gateSetU2CNOT := by
    intro g' hg'
    rcases List.mem_map.mp hg' with ⟨⟨g, hg⟩, _, rfl⟩
    exact hC g (List.mem_filter.mp hg).1
  have hCsmall_cnot : cnotGateCount Csmall ≤ K := by
    have h1 : cnotGateCount Csmall = cnotGateCount Cin := by
      rw [cnotGateCount_eq, cnotGateCount_eq]; dsimp only [Csmall]
      rw [List.filter_map, List.length_map]
      have hpred : ((fun g : PlacedGate (n + q') => g.arity == 2) ∘
          fun x : {g // g ∈ Cin} => pullGate x.1 (by simpa using (List.mem_filter.mp x.2).2)) =
          ((fun g : PlacedGate (n + q) => g.arity == 2) ∘ Subtype.val) := by
        funext ⟨g, hg⟩; rfl
      rw [hpred, ← List.length_map Subtype.val, ← List.filter_map]
      have hval : List.map Subtype.val Cin.attach = Cin := by simp
      rw [hval]
    have h2 : cnotGateCount Cin ≤ cnotGateCount C := by
      rw [cnotGateCount_eq, cnotGateCount_eq]; dsimp only [Cin]
      have hsub : ∀ (L : Circuit (n + q)) (p q : PlacedGate (n + q) → Bool),
          ((L.filter p).filter q).length ≤ (L.filter q).length := by
        intro L p q; induction L with
        | nil => simp
        | cons x L ih =>
          simp only [List.filter_cons]
          cases hp : p x <;> cases hq : q x <;>
            simp only [hq, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
              List.length_cons] <;> omega
      exact hsub C _ _
    omega
  -- Compress single-qubit segments of Csmall
  rcases compress_u2_segments Csmall hCsmall_over with ⟨Ccomp, hcomp_over, hcomp_u2, hcomp_mat⟩
  refine ⟨q', Ccomp, hcomp_over, ?_, ?_⟩
  · have : q' ≤ 2 * K := hcard_anc.trans (by omega)
    omega
  · intro x
    have h1 : Circuit.eval Ccomp (ketZero (n + q')) = Circuit.eval Csmall (ketZero (n + q')) := by
      simp [Circuit.eval, hcomp_mat]
    rw [h1, ← marginalProb_mapWires_ketZero emb hemb_data Csmall x, hCsmall_map, hmarg_in x]

/-- **Corollary 2.3 (`le:N_spacetime`, `02quantum_computing_background.tex:163`)**:
A layered quantum circuit over `{U(2), CNOT}` preparing an arbitrary `n`-qubit state (`n ≥ 1`)
must have spacetime allocation at least `(2^n - 1) / 4 = Ω(2^n)`. -/
theorem spacetimeAlloc_lb_U2CNOT {n S : ℕ} (hn : 1 ≤ n)
    (hprep : ∀ ψ : Qubits n, ‖ψ‖ = 1 →
      ∃ (q : ℕ) (C : SpacetimeCircuit (n + q)),
        C.IsOver gateSetU2CNOT ∧ C.spacetimeAlloc ≤ S ∧
        ∀ x : Fin n → Bool, marginalProb (C.eval (ketZero (n + q))) x = ‖ψ.ofLp x‖ ^ 2) :
    2 ^ n - 1 ≤ 4 * S := by
  refine u2_gate_count_lb (U := S) hn fun ψ hψ => ?_
  rcases hprep ψ hψ with ⟨q, C, hC, hS, hmarg⟩
  refine ⟨q, C.toCircuit, hC, ?_, hmarg⟩
  have h1 : u2GateCount C.toCircuit ≤ C.size := List.length_filter_le _ _
  exact h1.trans (C.size_le_spacetimeAlloc.trans hS)


end Papers.arxiv_2303_02131
