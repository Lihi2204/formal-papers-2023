module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Adrian Dumitrescu, Andrzej Lingas,
   "Finding Small Complete Subgraphs Efficiently", arXiv:2308.11146,
   https://arxiv.org/abs/2308.11146. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11146.RectMatMul

import Cslib.Computability.Circuit.Simulation
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Theory of Rectangular Matrix Multiplication Exponents

This module develops rectangular Strassen `(1, 1)` bi-homogeneous rank extraction and the full
algebraic API of `rectOmega`, `beta`, and `gamma` (`main.tex:635–667, 845–920`) on top of
`Papers.arxiv_2308_11146.RectMatMul`.

## Main results

* `Papers.arxiv_2308_11146.rank_mm_two_mul_size_rect`: rectangular Strassen `(1, 1)`
  bi-homogeneous rank extraction from `ComputesRectMatMul`.
* `Papers.arxiv_2308_11146.max_le_rectOmega`, `Papers.arxiv_2308_11146.rectOmega_le_add`:
  `max(p + q, q + r, p + r) ≤ ω(p, q, r) ≤ p + q + r`.
* `Papers.arxiv_2308_11146.rectOmega_mono`, `Papers.arxiv_2308_11146.rectOmega_swap12`,
  `Papers.arxiv_2308_11146.rectOmega_swap13`, `Papers.arxiv_2308_11146.rectOmega_swap23`:
  monotonicity and full `S_3` symmetry.
* `Papers.arxiv_2308_11146.rectOmega_smul`, `Papers.arxiv_2308_11146.rectOmega_add_le`,
  `Papers.arxiv_2308_11146.rectOmega_convex`,
  `Papers.arxiv_2308_11146.rectOmega_le_square_block`: scaling, subadditivity, convexity, and
  square-block partitioning.
* `Papers.arxiv_2308_11146.beta_le_gamma`, `Papers.arxiv_2308_11146.beta_three_mul`, and
  exact scaling identities `beta_four`, `beta_five`, `beta_seven`, `beta_ten`, `beta_eleven`,
  `beta_thirteen`, `beta_fourteen`, `beta_sixteen`.
-/

namespace Papers.arxiv_2308_11146

open Cslib Cslib.Circuits Cslib.Tensor Cslib.Circuits.Arithmetic.MatrixMultiplication Matrix

public section

/-! ### 1. Rectangular Strassen `(1, 1)` Bi-Homogeneous Rank Extraction -/

section RectStrassenRank

private abbrev RBiv (K : Type*) [CommSemiring K] := Polynomial (Polynomial K)

private def rbivCoeff {K : Type*} [CommSemiring K] (i j : ℕ) (P : RBiv K) : K :=
  (P.coeff i).coeff j

private lemma rbivCoeff_add {K : Type*} [CommSemiring K] (i j : ℕ) (P Q : RBiv K) :
    rbivCoeff i j (P + Q) = rbivCoeff i j P + rbivCoeff i j Q := by
  simp [rbivCoeff]

private lemma rbivCoeff_const {K : Type*} [CommSemiring K] (c : K) :
    rbivCoeff 0 0 (Polynomial.C (Polynomial.C c) : RBiv K) = c ∧
      rbivCoeff 1 0 (Polynomial.C (Polynomial.C c) : RBiv K) = 0 ∧
      rbivCoeff 0 1 (Polynomial.C (Polynomial.C c) : RBiv K) = 0 ∧
      rbivCoeff 1 1 (Polynomial.C (Polynomial.C c) : RBiv K) = 0 := by
  simp [rbivCoeff]

private lemma rbivCoeff_mul_00 {K : Type*} [CommSemiring K] (P Q : RBiv K) :
    rbivCoeff 0 0 (P * Q) = rbivCoeff 0 0 P * rbivCoeff 0 0 Q := by
  simp [rbivCoeff]

private lemma rbivCoeff_mul_10 {K : Type*} [CommSemiring K] (P Q : RBiv K) :
    rbivCoeff 1 0 (P * Q) =
      rbivCoeff 0 0 P * rbivCoeff 1 0 Q + rbivCoeff 1 0 P * rbivCoeff 0 0 Q := by
  simp [rbivCoeff, Polynomial.mul_coeff_one]

private lemma rbivCoeff_mul_01 {K : Type*} [CommSemiring K] (P Q : RBiv K) :
    rbivCoeff 0 1 (P * Q) =
      rbivCoeff 0 0 P * rbivCoeff 0 1 Q + rbivCoeff 0 1 P * rbivCoeff 0 0 Q := by
  simp [rbivCoeff, Polynomial.mul_coeff_one]

private lemma rbivCoeff_mul_11 {K : Type*} [CommSemiring K] (P Q : RBiv K) :
    rbivCoeff 1 1 (P * Q) =
      rbivCoeff 0 0 P * rbivCoeff 1 1 Q + rbivCoeff 1 1 P * rbivCoeff 0 0 Q +
        rbivCoeff 1 0 P * rbivCoeff 0 1 Q + rbivCoeff 0 1 P * rbivCoeff 1 0 Q := by
  simp only [rbivCoeff, Polynomial.mul_coeff_one, Polynomial.coeff_add]
  ring

private noncomputable def rbivMatInputs {K : Type*} [CommSemiring K] {P Q R : ℕ}
    (A : Fin P × Fin Q → K) (B : Fin Q × Fin R → K) : Fin (P * Q + Q * R) → RBiv K :=
  Fin.append
    (fun i ↦ Polynomial.C (Polynomial.C (A (finProdFinEquiv.symm i))) * Polynomial.X)
    (fun j ↦ Polynomial.C (Polynomial.C (B (finProdFinEquiv.symm j)) * Polynomial.X))

private noncomputable def revalBiv {K : Type*} [CommSemiring K] (s₀ t₀ : K) : RBiv K →+* K :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom t₀) s₀

private lemma revalBiv_rbivMatInputs {K : Type*} [CommSemiring K] {P Q R : ℕ}
    (A : Fin P × Fin Q → K) (B : Fin Q × Fin R → K) (s₀ t₀ : K) :
    revalBiv s₀ t₀ ∘ rbivMatInputs A B =
      rectMatrixInputs K (Matrix.of fun i j ↦ s₀ * A (i, j))
        (Matrix.of fun j k ↦ t₀ * B (j, k)) := by
  funext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp only [Function.comp_apply, rbivMatInputs, Fin.append_left, rectMatrixInputs_castAdd,
      revalBiv, Matrix.of_apply, Prod.mk.eta, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      mul_comm]
  · simp only [Function.comp_apply, rbivMatInputs, Fin.append_right, rectMatrixInputs_natAdd,
      revalBiv, Matrix.of_apply, Prod.mk.eta, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_comm]

private lemma revalBiv_circuit_eval {K : Type*} [CommSemiring K] {m p : ℕ}
    (C : Circuit (arithSignature K) m p) (inp : Fin m → RBiv K) (s₀ t₀ : K) (o : Fin p) :
    revalBiv s₀ t₀
        (C.eval (arithInterpretationWith K (Polynomial.C ∘ Polynomial.C)) inp o) =
      C.eval (arithInterpretation K) (revalBiv s₀ t₀ ∘ inp) o := by
  let h : Homomorphism (arithInterpretationWith K (Polynomial.C ∘ Polynomial.C))
      (arithInterpretation K) :=
    ⟨revalBiv s₀ t₀, fun op args ↦ by
      cases op <;> simp [arithInterpretation, arithInterpretationWith, revalBiv]⟩
  simpa [h, Function.comp_def] using congrFun (C.map_eval h inp) o

private lemma rtrace_gate_add {K : Type*} [CommSemiring K] {m p : ℕ}
    (C : Circuit (arithSignature K) m p) (I : Interpretation (arithSignature K) (RBiv K))
    (hadd : ∀ args, I .add args = args 0 + args 1) (inp : Fin m → RBiv K) (k : Fin C.size)
    (hop : (C.program.lines k).op = .add) :
    C.program.trace I inp (.gate k) =
      C.program.trace I inp
          ((C.program.lines k).wires (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 0)) +
        C.program.trace I inp
          ((C.program.lines k).wires (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 1)) := by
  rw [C.program.trace_gate]
  revert hop
  generalize C.program.lines k = ln
  rcases ln with ⟨op, wires⟩
  intro hop; dsimp only at hop ⊢; subst hop; exact hadd _

private lemma rtrace_gate_mul {K : Type*} [CommSemiring K] {m p : ℕ}
    (C : Circuit (arithSignature K) m p) (I : Interpretation (arithSignature K) (RBiv K))
    (hmul : ∀ args, I .mul args = args 0 * args 1) (inp : Fin m → RBiv K) (k : Fin C.size)
    (hop : (C.program.lines k).op = .mul) :
    C.program.trace I inp (.gate k) =
      C.program.trace I inp
          ((C.program.lines k).wires (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 0)) *
        C.program.trace I inp
          ((C.program.lines k).wires (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 1)) := by
  rw [C.program.trace_gate]
  revert hop
  generalize C.program.lines k = ln
  rcases ln with ⟨op, wires⟩
  intro hop; dsimp only at hop ⊢; subst hop; exact hmul _

private lemma rtrace_gate_const {K : Type*} [CommSemiring K] {m p : ℕ}
    (C : Circuit (arithSignature K) m p) (I : Interpretation (arithSignature K) (RBiv K))
    (c : K) (hconst : ∀ args, I (.const c) args = Polynomial.C (Polynomial.C c))
    (inp : Fin m → RBiv K) (k : Fin C.size) (hop : (C.program.lines k).op = .const c) :
    C.program.trace I inp (.gate k) = Polynomial.C (Polynomial.C c) := by
  rw [C.program.trace_gate]
  revert hop
  generalize C.program.lines k = ln
  rcases ln with ⟨op, wires⟩
  intro hop; dsimp only at hop ⊢; subst hop; exact hconst _

private lemma exists_rbiv_wire_decomp {K : Type*} [CommRing K] {P Q R : ℕ}
    (C : Circuit (arithSignature K) (P * Q + Q * R) (P * R)) :
    ∃ (α : Fin (2 * C.program.cost ArithOp.mulCost) → Fin P × Fin Q → K)
      (β : Fin (2 * C.program.cost ArithOp.mulCost) → Fin Q × Fin R → K),
      ∀ w : Wire (P * Q + Q * R) C.size,
        (∃ c₀ : K, ∀ A B,
          rbivCoeff 0 0 (C.program.trace
            (arithInterpretationWith K (Polynomial.C ∘ Polynomial.C))
            (rbivMatInputs A B) w) = c₀) ∧
        (∃ fA : Fin P × Fin Q → K, ∀ A B,
          rbivCoeff 1 0 (C.program.trace
            (arithInterpretationWith K (Polynomial.C ∘ Polynomial.C))
            (rbivMatInputs A B) w) = ∑ x, fA x * A x) ∧
        (∃ fB : Fin Q × Fin R → K, ∀ A B,
          rbivCoeff 0 1 (C.program.trace
            (arithInterpretationWith K (Polynomial.C ∘ Polynomial.C))
            (rbivMatInputs A B) w) = ∑ y, fB y * B y) ∧
        (∃ γ : Fin (2 * C.program.cost ArithOp.mulCost) → K, ∀ A B,
          rbivCoeff 1 1 (C.program.trace
            (arithInterpretationWith K (Polynomial.C ∘ Polynomial.C))
            (rbivMatInputs A B) w) =
              ∑ ν, γ ν * ((∑ x, α ν x * A x) * (∑ y, β ν y * B y))) := by
  classical
  set I := arithInterpretationWith K (Polynomial.C ∘ Polynomial.C : K → RBiv K)
  have hlin : ∀ w : Wire (P * Q + Q * R) C.size,
      (∃ c₀ : K, ∀ A B, rbivCoeff 0 0 (C.program.trace I (rbivMatInputs A B) w) = c₀) ∧
      (∃ fA : Fin P × Fin Q → K, ∀ A B,
        rbivCoeff 1 0 (C.program.trace I (rbivMatInputs A B) w) = ∑ x, fA x * A x) ∧
      (∃ fB : Fin Q × Fin R → K, ∀ A B,
        rbivCoeff 0 1 (C.program.trace I (rbivMatInputs A B) w) = ∑ y, fB y * B y) := by
    refine C.program.wire_induction ?_ ?_
    · intro idx
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · refine ⟨⟨0, fun A B ↦ ?_⟩, ⟨Pi.single (finProdFinEquiv.symm i) 1, fun A B ↦ ?_⟩,
          ⟨0, fun A B ↦ ?_⟩⟩ <;> simp [Program.trace, rbivMatInputs, rbivCoeff, Pi.single_apply]
      · refine ⟨⟨0, fun A B ↦ ?_⟩, ⟨0, fun A B ↦ ?_⟩,
          ⟨Pi.single (finProdFinEquiv.symm j) 1, fun A B ↦ ?_⟩⟩ <;>
          simp [Program.trace, rbivMatInputs, rbivCoeff, Pi.single_apply, -Fin.natAdd_eq_addNat]
    · intro k ih
      rcases hop : (C.program.lines k).op with _ | _ | c
      · let s0 := Fin.cast (congrArg (ArithOp.arity K) hop.symm) 0
        let s1 := Fin.cast (congrArg (ArithOp.arity K) hop.symm) 1
        obtain ⟨⟨c0, hc0⟩, ⟨fA0, hfA0⟩, ⟨fB0, hfB0⟩⟩ := ih s0
        obtain ⟨⟨c1, hc1⟩, ⟨fA1, hfA1⟩, ⟨fB1, hfB1⟩⟩ := ih s1
        have htr (A B) : C.program.trace I (rbivMatInputs A B) (.gate k) =
            C.program.trace I (rbivMatInputs A B) ((C.program.lines k).wires s0) +
              C.program.trace I (rbivMatInputs A B) ((C.program.lines k).wires s1) :=
          rtrace_gate_add C I (fun _ ↦ rfl) (rbivMatInputs A B) k hop
        refine ⟨⟨c0 + c1, fun A B ↦ by rw [htr, rbivCoeff_add, hc0, hc1]⟩,
          ⟨fA0 + fA1, fun A B ↦ by
            rw [htr, rbivCoeff_add, hfA0, hfA1, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by simp [Pi.add_apply, add_mul]⟩,
          ⟨fB0 + fB1, fun A B ↦ by
            rw [htr, rbivCoeff_add, hfB0, hfB1, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ ↦ by simp [Pi.add_apply, add_mul]⟩⟩
      · let s0 := Fin.cast (congrArg (ArithOp.arity K) hop.symm) 0
        let s1 := Fin.cast (congrArg (ArithOp.arity K) hop.symm) 1
        obtain ⟨⟨c0, hc0⟩, ⟨fA0, hfA0⟩, ⟨fB0, hfB0⟩⟩ := ih s0
        obtain ⟨⟨c1, hc1⟩, ⟨fA1, hfA1⟩, ⟨fB1, hfB1⟩⟩ := ih s1
        have htr (A B) : C.program.trace I (rbivMatInputs A B) (.gate k) =
            C.program.trace I (rbivMatInputs A B) ((C.program.lines k).wires s0) *
              C.program.trace I (rbivMatInputs A B) ((C.program.lines k).wires s1) :=
          rtrace_gate_mul C I (fun _ ↦ rfl) (rbivMatInputs A B) k hop
        refine ⟨⟨c0 * c1, fun A B ↦ by rw [htr, rbivCoeff_mul_00, hc0, hc1]⟩,
          ⟨c0 • fA1 + c1 • fA0, fun A B ↦ by
            rw [htr, rbivCoeff_mul_10, hc0, hc1, hfA0, hfA1, Finset.mul_sum, Finset.sum_mul,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by simp [Pi.add_apply, Pi.smul_apply]; ring⟩,
          ⟨c0 • fB1 + c1 • fB0, fun A B ↦ by
            rw [htr, rbivCoeff_mul_01, hc0, hc1, hfB0, hfB1, Finset.mul_sum, Finset.sum_mul,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ ↦ by simp [Pi.add_apply, Pi.smul_apply]; ring⟩⟩
      · have htr (A B) : C.program.trace I (rbivMatInputs A B) (.gate k) =
            Polynomial.C (Polynomial.C c) :=
          rtrace_gate_const C I c (fun _ ↦ rfl) (rbivMatInputs A B) k hop
        obtain ⟨h00, h10, h01, -⟩ := rbivCoeff_const c
        exact ⟨⟨c, fun A B ↦ by rw [htr, h00]⟩,
          ⟨0, fun A B ↦ by rw [htr, h10]; simp⟩,
          ⟨0, fun A B ↦ by rw [htr, h01]; simp⟩⟩
  choose c₀ hc₀ using fun w ↦ (hlin w).1
  choose fA hfA using fun w ↦ (hlin w).2.1
  choose fB hfB using fun w ↦ (hlin w).2.2
  let MulGate := {k : Fin C.size // (C.program.lines k).op = .mul}
  set m := C.program.cost ArithOp.mulCost
  have hcard_mul : Fintype.card MulGate = m := by
    rw [Fintype.card_subtype]
    dsimp only [m]
    rw [Program.cost_eq_sum]
    have hop_cost (k : Fin C.size) :
        ArithOp.mulCost (C.program.lines k).op =
          if (C.program.lines k).op = .mul then 1 else 0 := by
      cases (C.program.lines k).op <;> simp [ArithOp.mulCost]
    simp_rw [hop_cost]
    rw [Finset.sum_boole, Nat.cast_id]
  have hcard : Fintype.card (Fin 2 × MulGate) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard_mul]
  let e : (Fin 2 × MulGate) ≃ Fin (2 * m) := Fintype.equivFinOfCardEq hcard
  let mulArg (g : MulGate) (i : Fin 2) : Fin (ArithOp.arity K (C.program.lines g.1).op) :=
    Fin.cast (congrArg (ArithOp.arity K) g.2.symm) i
  let α : Fin (2 * m) → Fin P × Fin Q → K := fun ν ↦
    let p := e.symm ν
    if p.1 = 0 then fA ((C.program.lines p.2.1).wires (mulArg p.2 0))
    else fA ((C.program.lines p.2.1).wires (mulArg p.2 1))
  let β : Fin (2 * m) → Fin Q × Fin R → K := fun ν ↦
    let p := e.symm ν
    if p.1 = 0 then fB ((C.program.lines p.2.1).wires (mulArg p.2 1))
    else fB ((C.program.lines p.2.1).wires (mulArg p.2 0))
  refine ⟨α, β, fun w ↦ ⟨⟨c₀ w, hc₀ w⟩, ⟨fA w, hfA w⟩, ⟨fB w, hfB w⟩, ?_⟩⟩
  refine C.program.wire_induction
    (P := fun w ↦ ∃ γ : Fin (2 * m) → K, ∀ A B,
      rbivCoeff 1 1 (C.program.trace I (rbivMatInputs A B) w) =
        ∑ ν, γ ν * ((∑ x, α ν x * A x) * (∑ y, β ν y * B y))) ?_ ?_ w
  · intro idx
    refine ⟨0, fun A B ↦ ?_⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;>
      simp [Program.trace, rbivMatInputs, rbivCoeff, -Fin.natAdd_eq_addNat]
  · intro k ih
    rcases hop : (C.program.lines k).op with _ | _ | c
    · let s0 := Fin.cast (congrArg (ArithOp.arity K) hop.symm) 0
      let s1 := Fin.cast (congrArg (ArithOp.arity K) hop.symm) 1
      obtain ⟨γ0, hγ0⟩ := ih s0
      obtain ⟨γ1, hγ1⟩ := ih s1
      have htr (A B) : C.program.trace I (rbivMatInputs A B) (.gate k) =
          C.program.trace I (rbivMatInputs A B) ((C.program.lines k).wires s0) +
            C.program.trace I (rbivMatInputs A B) ((C.program.lines k).wires s1) :=
        rtrace_gate_add C I (fun _ ↦ rfl) (rbivMatInputs A B) k hop
      refine ⟨γ0 + γ1, fun A B ↦ ?_⟩
      rw [htr, rbivCoeff_add, hγ0, hγ1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ by simp [Pi.add_apply, add_mul]
    · let s0 := mulArg ⟨k, hop⟩ 0
      let s1 := mulArg ⟨k, hop⟩ 1
      let w0 := (C.program.lines k).wires s0
      let w1 := (C.program.lines k).wires s1
      have htr (A B) : C.program.trace I (rbivMatInputs A B) (.gate k) =
          C.program.trace I (rbivMatInputs A B) w0 *
            C.program.trace I (rbivMatInputs A B) w1 :=
        rtrace_gate_mul C I (fun _ ↦ rfl) (rbivMatInputs A B) k hop
      obtain ⟨γ0, hγ0⟩ := ih s0
      obtain ⟨γ1, hγ1⟩ := ih s1
      let slot0 : Fin (2 * m) := e (0, ⟨k, hop⟩)
      let slot1 : Fin (2 * m) := e (1, ⟨k, hop⟩)
      have hαβ : α slot0 = fA w0 ∧ β slot0 = fB w1 ∧ α slot1 = fA w1 ∧ β slot1 = fB w0 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [α, β, slot0, slot1, w0, w1, s0, s1] <;>
          rw [e.symm_apply_apply] <;> simp
      refine ⟨c₀ w0 • γ1 + c₀ w1 • γ0 + Pi.single slot0 1 + Pi.single slot1 1, fun A B ↦ ?_⟩
      rw [htr, rbivCoeff_mul_11, hc₀ w0, hc₀ w1, hfA w0, hfB w1, hfA w1, hfB w0, hγ0, hγ1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hαβ]
      ring
    · have htr (A B) : C.program.trace I (rbivMatInputs A B) (.gate k) =
          Polynomial.C (Polynomial.C c) :=
        rtrace_gate_const C I c (fun _ ↦ rfl) (rbivMatInputs A B) k hop
      refine ⟨0, fun A B ↦ ?_⟩
      rw [htr, (rbivCoeff_const c).2.2.2]
      simp

/-- **Rectangular Strassen `(1, 1)` rank extraction**: over any infinite integral domain `K`, an
arithmetic circuit of size `s` computing `(P × Q) × (Q × R)` matrix multiplication yields a
bilinear algorithm of rank at most `2 * s` for `Tensor.mm P Q R`. -/
theorem rank_mm_two_mul_size_rect {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    {P Q R : ℕ} {C : Circuit (arithSignature K) (P * Q + Q * R) (P * R)}
    (hC : ComputesRectMatMul K C) :
    Rank (2 * C.size) (mm P Q R : Tensor K _ _ _) := by
  have hcost : C.program.cost ArithOp.mulCost ≤ C.size := by
    simpa using C.program.cost_le_mul (b := 1) fun op ↦ by cases op <;> simp [ArithOp.mulCost]
  refine Rank.mono ?_ (Nat.mul_le_mul_left 2 hcost)
  set m := C.program.cost ArithOp.mulCost
  obtain ⟨α, β, hwire⟩ := exists_rbiv_wire_decomp C
  choose γ hγ using fun c : Fin P × Fin R ↦ (hwire (C.outputs (finProdFinEquiv c))).2.2.2
  let Mα : Matrix (Fin (2 * m)) (Fin P × Fin Q) K := Matrix.of α
  let Mβ : Matrix (Fin (2 * m)) (Fin Q × Fin R) K := Matrix.of β
  let Mγ : Matrix (Fin P × Fin R) (Fin (2 * m)) K := Matrix.of γ
  refine ⟨Mα, Mβ, Mγ, Tensor.ext_of_bil fun A B ↦ ?_⟩
  funext c
  rw [bil_restrict, bil_mm]
  have hunit (u w : Fin (2 * m) → K) :
      (unit (2 * m) : Tensor K _ _ _).bil u w = fun ν ↦ u ν * w ν := by
    funext ν
    simp [Tensor.bil, unit_apply, ite_and, ite_mul]
  rw [hunit]
  simp only [Matrix.mulVec, dotProduct, Mα, Mβ, Mγ, Matrix.of_apply]
  rw [← hγ c A B]
  set poly : RBiv K := C.eval (arithInterpretationWith K (Polynomial.C ∘ Polynomial.C))
    (rbivMatInputs A B) (finProdFinEquiv c)
  change rbivCoeff 1 1 poly = ∑ j, A (c.1, j) * B (j, c.2)
  set val : K := ∑ j, A (c.1, j) * B (j, c.2)
  have heval (s₀ t₀ : K) : revalBiv s₀ t₀ poly = s₀ * (t₀ * val) := by
    dsimp only [poly]
    rw [revalBiv_circuit_eval, revalBiv_rbivMatInputs, hC, ← Prod.mk.eta (p := c),
      rectEntry_finProdFinEquiv]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    dsimp only [val]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcoeff1_eval (t₀ : K) : (poly.coeff 1).eval t₀ = t₀ * val := by
    have hpoly : poly.map (Polynomial.evalRingHom t₀) = Polynomial.C (t₀ * val) * Polynomial.X := by
      refine Polynomial.funext fun s₀ ↦ ?_
      rw [Polynomial.eval_map]
      change revalBiv s₀ t₀ poly = _
      rw [heval s₀ t₀, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
    have hc1 := congrArg (fun q : Polynomial K ↦ q.coeff 1) hpoly
    simpa [Polynomial.coeff_map] using hc1
  have hp1 : poly.coeff 1 = Polynomial.C val * Polynomial.X := by
    refine Polynomial.funext fun t₀ ↦ ?_
    rw [hcoeff1_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  dsimp only [rbivCoeff]
  rw [hp1]
  simp

end RectStrassenRank

/-! ### 2. Algebraic Properties of `rectOmega`, `beta`, and `gamma` -/

section RectOmegaAPI

variable {K : Type*} [Field K] [CharZero K]

private lemma rectAdmissibleExponent_lower_bound {p q r τ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (h : RectAdmissibleExponent K p q r τ) :
    max (p + q) (max (q + r) (p + r)) ≤ τ := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hbound : ∀ s : ℝ, (∀ n : ℕ, 1 ≤ n → ∀ C : Circuit (arithSignature K)
      (Nat.ceil ((n : ℝ) ^ p) * Nat.ceil ((n : ℝ) ^ q) +
       Nat.ceil ((n : ℝ) ^ q) * Nat.ceil ((n : ℝ) ^ r))
      (Nat.ceil ((n : ℝ) ^ p) * Nat.ceil ((n : ℝ) ^ r)),
      ComputesRectMatMul K C → (n : ℝ) ^ s ≤ 2 * (C.size : ℝ)) → s ≤ τ := by
    intro s hs
    by_contra hlt
    push Not at hlt
    set ε : ℝ := (s - τ) / 2
    have hε0 : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨c, hc, hC⟩ := h ε hε0
    have hle : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ ε ≤ 2 * c := by
      intro n hn
      obtain ⟨C, hcomp, hsize⟩ := hC n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hmul : (n : ℝ) ^ ε * (n : ℝ) ^ (τ + ε) ≤ 2 * c * (n : ℝ) ^ (τ + ε) := by
        rw [← Real.rpow_add hn0, show ε + (τ + ε) = s by dsimp only [ε]; ring]
        calc (n : ℝ) ^ s ≤ 2 * (C.size : ℝ) := hs n hn C hcomp
          _ ≤ 2 * (c * (n : ℝ) ^ (τ + ε)) := by linarith
          _ = 2 * c * (n : ℝ) ^ (τ + ε) := by ring
      exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hn0 _)
    set n : ℕ := Nat.ceil ((2 * c) ^ (1 / ε)) + 1
    have hcn : (2 * c) ^ (1 / ε) < (n : ℝ) := by
      dsimp only [n]; rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.le_ceil _).trans_lt (lt_add_one _)
    have hlt' : 2 * c < (n : ℝ) ^ ε := by
      calc 2 * c = ((2 * c) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε0.ne', Real.rpow_one]
        _ < (n : ℝ) ^ ε := Real.rpow_lt_rpow (by positivity) hcn hε0
    exact absurd (hle n (by omega)) (not_le.mpr hlt')
  have hceil1 : ∀ (n : ℕ) (a : ℝ), 1 ≤ n → 0 ≤ a → 1 ≤ Nat.ceil ((n : ℝ) ^ a) := fun n a hn ha ↦ by
    have : (0 : ℝ) < (n : ℝ) ^ a := Real.rpow_pos_of_pos (by exact_mod_cast hn) a
    exact Nat.ceil_pos.mpr this
  refine max_le (hbound (p + q) fun n hn C hcomp ↦ ?_)
    (max_le (hbound (q + r) fun n hn C hcomp ↦ ?_) (hbound (p + r) fun n hn C hcomp ↦ ?_))
  · have hrank := rank_mm_two_mul_size_rect hcomp
    have hUV := (pairwise_mul_le_of_rank_mm (hceil1 n p hn hp) (hceil1 n q hn hq)
      (hceil1 n r hn hr) hrank).1
    have h1 : (n : ℝ) ^ p ≤ Nat.ceil ((n : ℝ) ^ p) := Nat.le_ceil _
    have h2 : (n : ℝ) ^ q ≤ Nat.ceil ((n : ℝ) ^ q) := Nat.le_ceil _
    have hcast : ((Nat.ceil ((n : ℝ) ^ p) * Nat.ceil ((n : ℝ) ^ q) : ℕ) : ℝ) ≤
        ((2 * C.size : ℕ) : ℝ) := by exact_mod_cast hUV
    push_cast at hcast
    rw [Real.rpow_add (by exact_mod_cast hn)]
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans hcast
  · have hrank := rank_mm_two_mul_size_rect hcomp
    have hVW := (pairwise_mul_le_of_rank_mm (hceil1 n p hn hp) (hceil1 n q hn hq)
      (hceil1 n r hn hr) hrank).2.1
    have h1 : (n : ℝ) ^ q ≤ Nat.ceil ((n : ℝ) ^ q) := Nat.le_ceil _
    have h2 : (n : ℝ) ^ r ≤ Nat.ceil ((n : ℝ) ^ r) := Nat.le_ceil _
    have hcast : ((Nat.ceil ((n : ℝ) ^ q) * Nat.ceil ((n : ℝ) ^ r) : ℕ) : ℝ) ≤
        ((2 * C.size : ℕ) : ℝ) := by exact_mod_cast hVW
    push_cast at hcast
    rw [Real.rpow_add (by exact_mod_cast hn)]
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans hcast
  · have hrank := rank_mm_two_mul_size_rect hcomp
    have hUW := (pairwise_mul_le_of_rank_mm (hceil1 n p hn hp) (hceil1 n q hn hq)
      (hceil1 n r hn hr) hrank).2.2
    have h1 : (n : ℝ) ^ p ≤ Nat.ceil ((n : ℝ) ^ p) := Nat.le_ceil _
    have h2 : (n : ℝ) ^ r ≤ Nat.ceil ((n : ℝ) ^ r) := Nat.le_ceil _
    have hcast : ((Nat.ceil ((n : ℝ) ^ p) * Nat.ceil ((n : ℝ) ^ r) : ℕ) : ℝ) ≤
        ((2 * C.size : ℕ) : ℝ) := by exact_mod_cast hUW
    push_cast at hcast
    rw [Real.rpow_add (by exact_mod_cast hn)]
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans hcast

/-- Every admissible exponent bounds `rectOmega` from above. -/
theorem rectOmega_le_of_admissible {p q r τ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : RectAdmissibleExponent K p q r τ) :
    rectOmega K p q r ≤ τ :=
  csInf_le ⟨max (p + q) (max (q + r) (p + r)),
    fun _ h' ↦ rectAdmissibleExponent_lower_bound hp hq hr h'⟩ h

end RectOmegaAPI

section RectOmegaGlobal

/-- Lower bound: `max (p + q) (max (q + r) (p + r)) ≤ ω(p, q, r)`. -/
theorem max_le_rectOmega (K : Type*) [Field K] [CharZero K] {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    max (p + q) (max (q + r) (p + r)) ≤ rectOmega K p q r :=
  le_csInf ⟨p + q + r, rectAdmissibleExponent_sum hp hq hr⟩
    fun _ h ↦ rectAdmissibleExponent_lower_bound hp hq hr h

/-- Trivial upper bound: `ω(p, q, r) ≤ p + q + r`. -/
theorem rectOmega_le_add (K : Type*) [Field K] [CharZero K] {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    rectOmega K p q r ≤ p + q + r :=
  rectOmega_le_of_admissible hp hq hr (rectAdmissibleExponent_sum hp hq hr)

/-- Every `τ > rectOmega K p q r` is admissible, giving circuits of size `O(n^τ)` for
`(⌈n^p⌉ × ⌈n^q⌉) × (⌈n^q⌉ × ⌈n^r⌉)`. -/
theorem exists_rectCircuit_of_rectOmega_lt (K : Type*) [Field K]
    {p q r τ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hτ : rectOmega K p q r < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      let P := Nat.ceil ((n : ℝ) ^ p)
      let Q := Nat.ceil ((n : ℝ) ^ q)
      let R := Nat.ceil ((n : ℝ) ^ r)
      ∃ C : Circuit (arithSignature K) (P * Q + Q * R) (P * R),
        ComputesRectMatMul K C ∧ (C.size : ℝ) ≤ c * (n : ℝ) ^ τ := by
  set ε : ℝ := (τ - rectOmega K p q r) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hne : {τ' : ℝ | RectAdmissibleExponent K p q r τ'}.Nonempty :=
    ⟨p + q + r, rectAdmissibleExponent_sum hp hq hr⟩
  have hlt : rectOmega K p q r < rectOmega K p q r + ε := by dsimp only [ε]; linarith
  obtain ⟨τ₀, hτ₀_adm, hτ₀_lt⟩ := exists_lt_of_csInf_lt hne hlt
  have hadm := hτ₀_adm.mono hτ₀_lt.le
  obtain ⟨c, hc, hC⟩ := hadm ε hε
  have hτ_eq : rectOmega K p q r + ε + ε = τ := by dsimp only [ε]; ring
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  simpa only [hτ_eq] using hC n hn

/-- Bilinear rank upper bound from `rectOmega`: for every `τ > ω(p, q, r)`, there exists `c > 0`
such that `Tensor.mm ⌈n^p⌉ ⌈n^q⌉ ⌈n^r⌉` has rank at most `c * n^τ` for all `n ≥ 1`. -/
theorem exists_rank_mm_rect_le_rpow (K : Type*) [Field K] [CharZero K]
    {p q r τ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hτ : rectOmega K p q r < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ r₀ : ℕ, (r₀ : ℝ) ≤ c * (n : ℝ) ^ τ ∧
        Rank r₀ (mm (Nat.ceil ((n : ℝ) ^ p)) (Nat.ceil ((n : ℝ) ^ q))
          (Nat.ceil ((n : ℝ) ^ r)) : Tensor K _ _ _) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨c, hc, hC⟩ := exists_rectCircuit_of_rectOmega_lt K hp hq hr hτ
  refine ⟨2 * c, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨C, hcomp, hsize⟩ := hC n hn
  refine ⟨2 * C.size, ?_, rank_mm_two_mul_size_rect hcomp⟩
  push_cast; linarith

/-- Rectangular padding of `Tensor.mm`: `mm P Q R` is a restriction of `mm P' Q' R'` whenever
`P ≤ P'`, `Q ≤ Q'`, `R ≤ R'`. -/
theorem isRestriction_mm_of_le_rect {K : Type*} [Field K] {P Q R P' Q' R' : ℕ}
    (hP : P ≤ P') (hQ : Q ≤ Q') (hR : R ≤ R') :
    IsRestriction (mm P Q R : Tensor K _ _ _) (mm P' Q' R') := by
  refine ⟨incl (Prod.map (Fin.castLE hP) (Fin.castLE hQ)),
    incl (Prod.map (Fin.castLE hQ) (Fin.castLE hR)),
    (incl (Prod.map (Fin.castLE hP) (Fin.castLE hR)))ᵀ, ?_⟩
  ext ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩
  simp [restrict_incl, Fin.castLE_inj]

/-- Helper: pick an integer `n ≥ 2` with `c ≤ (n : ℝ) ^ ε` for any `c > 0` and `ε > 0`. -/
private lemma exists_nat_ge_two_le_rpow {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ n : ℕ, 2 ≤ n ∧ c ≤ (n : ℝ) ^ ε := by
  refine ⟨max 2 (Nat.ceil (c ^ (1 / ε))), le_max_left _ _, ?_⟩
  have hle : c ^ (1 / ε) ≤ (max 2 (Nat.ceil (c ^ (1 / ε))) : ℕ) := by
    calc c ^ (1 / ε) ≤ (Nat.ceil (c ^ (1 / ε)) : ℝ) := Nat.le_ceil _
      _ ≤ (max 2 (Nat.ceil (c ^ (1 / ε))) : ℕ) := by exact_mod_cast le_max_right 2 _
  calc c = (c ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul hc.le, one_div_mul_cancel hε.ne', Real.rpow_one]
    _ ≤ ((max 2 (Nat.ceil (c ^ (1 / ε))) : ℕ) : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) hle hε.le

/-- **Monotonicity of `rectOmega`**: if `p ≤ p'`, `q ≤ q'`, `r ≤ r'`, then
`ω(p, q, r) ≤ ω(p', q', r')`. -/
theorem rectOmega_mono (K : Type*) [Field K] [CharZero K]
    {p q r p' q' r' : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpp' : p ≤ p') (hqq' : q ≤ q') (hrr' : r ≤ r') :
    rectOmega K p q r ≤ rectOmega K p' q' r' := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hp' : 0 ≤ p' := hp.trans hpp'
  have hq' : 0 ≤ q' := hq.trans hqq'
  have hr' : 0 ≤ r' := hr.trans hrr'
  obtain ⟨c, hc, hrk⟩ := exists_rank_mm_rect_le_rpow K hp' hq' hr'
    (τ := rectOmega K p' q' r' + ε / 3) (by linarith)
  obtain ⟨n, hn2, hcn⟩ := exists_nat_ge_two_le_rpow hc (show 0 < ε / 3 by linarith)
  obtain ⟨r₀, hr₀_le, hrank⟩ := hrk n (by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : ∀ a : ℝ, 0 ≤ a → 1 ≤ Nat.ceil ((n : ℝ) ^ a) := fun a ha ↦
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn0 a)
  have hle_p : (n : ℝ) ^ p ≤ Nat.ceil ((n : ℝ) ^ p') :=
    (Real.rpow_le_rpow_of_exponent_le hn1.le hpp').trans (Nat.le_ceil _)
  have hle_q : (n : ℝ) ^ q ≤ Nat.ceil ((n : ℝ) ^ q') :=
    (Real.rpow_le_rpow_of_exponent_le hn1.le hqq').trans (Nat.le_ceil _)
  have hle_r : (n : ℝ) ^ r ≤ Nat.ceil ((n : ℝ) ^ r') :=
    (Real.rpow_le_rpow_of_exponent_le hn1.le hrr').trans (Nat.le_ceil _)
  have hr₀_pow : (r₀ : ℝ) ≤ (n : ℝ) ^ (rectOmega K p' q' r' + 2 * ε / 3) := by
    calc (r₀ : ℝ) ≤ c * (n : ℝ) ^ (rectOmega K p' q' r' + ε / 3) := hr₀_le
      _ ≤ (n : ℝ) ^ (ε / 3) * (n : ℝ) ^ (rectOmega K p' q' r' + ε / 3) :=
          mul_le_mul_of_nonneg_right hcn (by positivity)
      _ = (n : ℝ) ^ (rectOmega K p' q' r' + 2 * ε / 3) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
  have hadm := rectAdmissibleExponent_of_rank hp hq hr hn1 (h1 p' hp') (h1 q' hq') (h1 r' hr')
    hle_p hle_q hle_r hrank hr₀_pow
  exact (rectOmega_le_of_admissible hp hq hr hadm).trans_lt (by linarith)

/-- **$S_3$ symmetry (swap 1 and 3)**: `ω(p, q, r) = ω(r, q, p)`. -/
theorem rectOmega_swap13 (K : Type*) [Field K] [CharZero K]
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    rectOmega K p q r = rectOmega K r q p := by
  have hle : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → rectOmega K c b a ≤ rectOmega K a b c := by
    intro a b c ha hb hc
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨c₀, hc₀, hrk⟩ := exists_rank_mm_rect_le_rpow K ha hb hc
      (τ := rectOmega K a b c + ε / 3) (by linarith)
    obtain ⟨n, hn2, hcn⟩ := exists_nat_ge_two_le_rpow hc₀ (show 0 < ε / 3 by linarith)
    obtain ⟨r₀, hr₀_le, hrank⟩ := hrk n (by omega)
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    have h1 : ∀ x : ℝ, 0 ≤ x → 1 ≤ Nat.ceil ((n : ℝ) ^ x) := fun x hx ↦
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn0 x)
    have hrank' : Rank r₀ (mm (Nat.ceil ((n : ℝ) ^ c)) (Nat.ceil ((n : ℝ) ^ b))
        (Nat.ceil ((n : ℝ) ^ a)) : Tensor K _ _ _) := by
      have h := hrank.swap12
      rw [swap12_mm] at h
      exact h.of_isRestriction (isRestriction_of_reindex _ _ _ _)
    have hr₀_pow : (r₀ : ℝ) ≤ (n : ℝ) ^ (rectOmega K a b c + 2 * ε / 3) := by
      calc (r₀ : ℝ) ≤ c₀ * (n : ℝ) ^ (rectOmega K a b c + ε / 3) := hr₀_le
        _ ≤ (n : ℝ) ^ (ε / 3) * (n : ℝ) ^ (rectOmega K a b c + ε / 3) :=
            mul_le_mul_of_nonneg_right hcn (by positivity)
        _ = (n : ℝ) ^ (rectOmega K a b c + 2 * ε / 3) := by
            rw [← Real.rpow_add hn0]; congr 1; ring
    have hadm := rectAdmissibleExponent_of_rank hc hb ha hn1 (h1 c hc) (h1 b hb) (h1 a ha)
      (Nat.le_ceil _) (Nat.le_ceil _) (Nat.le_ceil _) hrank' hr₀_pow
    exact (rectOmega_le_of_admissible hc hb ha hadm).trans_lt (by linarith)
  exact le_antisymm (hle r q p hr hq hp) (hle p q r hp hq hr)

/-- **$S_3$ symmetry (swap 2 and 3)**: `ω(p, q, r) = ω(p, r, q)`. -/
theorem rectOmega_swap23 (K : Type*) [Field K] [CharZero K]
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    rectOmega K p q r = rectOmega K p r q := by
  have hle : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → rectOmega K a c b ≤ rectOmega K a b c := by
    intro a b c ha hb hc
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨c₀, hc₀, hrk⟩ := exists_rank_mm_rect_le_rpow K ha hb hc
      (τ := rectOmega K a b c + ε / 3) (by linarith)
    obtain ⟨n, hn2, hcn⟩ := exists_nat_ge_two_le_rpow hc₀ (show 0 < ε / 3 by linarith)
    obtain ⟨r₀, hr₀_le, hrank⟩ := hrk n (by omega)
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    have h1 : ∀ x : ℝ, 0 ≤ x → 1 ≤ Nat.ceil ((n : ℝ) ^ x) := fun x hx ↦
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn0 x)
    have hrank' : Rank r₀ (mm (Nat.ceil ((n : ℝ) ^ a)) (Nat.ceil ((n : ℝ) ^ c))
        (Nat.ceil ((n : ℝ) ^ b)) : Tensor K _ _ _) := by
      have h := hrank.swap13
      rw [swap13_mm] at h
      exact h.of_isRestriction (isRestriction_of_reindex _ _ _ _)
    have hr₀_pow : (r₀ : ℝ) ≤ (n : ℝ) ^ (rectOmega K a b c + 2 * ε / 3) := by
      calc (r₀ : ℝ) ≤ c₀ * (n : ℝ) ^ (rectOmega K a b c + ε / 3) := hr₀_le
        _ ≤ (n : ℝ) ^ (ε / 3) * (n : ℝ) ^ (rectOmega K a b c + ε / 3) :=
            mul_le_mul_of_nonneg_right hcn (by positivity)
        _ = (n : ℝ) ^ (rectOmega K a b c + 2 * ε / 3) := by
            rw [← Real.rpow_add hn0]; congr 1; ring
    have hadm := rectAdmissibleExponent_of_rank ha hc hb hn1 (h1 a ha) (h1 c hc) (h1 b hb)
      (Nat.le_ceil _) (Nat.le_ceil _) (Nat.le_ceil _) hrank' hr₀_pow
    exact (rectOmega_le_of_admissible ha hc hb hadm).trans_lt (by linarith)
  exact le_antisymm (hle p r q hp hr hq) (hle p q r hp hq hr)

/-- **$S_3$ symmetry (swap 1 and 2)**: `ω(p, q, r) = ω(q, p, r)`. -/
theorem rectOmega_swap12 (K : Type*) [Field K] [CharZero K]
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    rectOmega K p q r = rectOmega K q p r := by
  calc rectOmega K p q r = rectOmega K r q p := rectOmega_swap13 K hp hq hr
    _ = rectOmega K r p q := rectOmega_swap23 K hr hq hp
    _ = rectOmega K q p r := rectOmega_swap13 K hr hp hq

/-- **Positive homogeneity (scaling)** (`main.tex:664, 861, 885, 892, 903, 909, 917`):
for `c > 0` and `p, q, r ≥ 0`, `ω(c p, c q, c r) = c * ω(p, q, r)`. -/
theorem rectOmega_smul (K : Type*) [Field K] [CharZero K]
    {c p q r : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    rectOmega K (c * p) (c * q) (c * r) = c * rectOmega K p q r := by
  have hle : ∀ (s a b d : ℝ), 0 < s → 0 ≤ a → 0 ≤ b → 0 ≤ d →
      rectOmega K (s * a) (s * b) (s * d) ≤ s * rectOmega K a b d := by
    intro s a b d hs ha hb hd
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set δ : ℝ := ε / (3 * s)
    have hδ : 0 < δ := by positivity
    obtain ⟨c₀, hc₀, hrk⟩ := exists_rank_mm_rect_le_rpow K ha hb hd
      (τ := rectOmega K a b d + δ) (by linarith)
    obtain ⟨n, hn2, hcn⟩ := exists_nat_ge_two_le_rpow hc₀ hδ
    obtain ⟨r₀, hr₀_le, hrank⟩ := hrk n (by omega)
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    set B : ℝ := (n : ℝ) ^ (1 / s) with hB_def
    have hB1 : 1 < B := Real.one_lt_rpow hn1 (by positivity)
    have hBp : ∀ x : ℝ, B ^ (s * x) = (n : ℝ) ^ x := fun x ↦ by
      rw [hB_def, ← Real.rpow_mul hn0.le, ← mul_assoc, one_div_mul_cancel hs.ne', one_mul]
    have h1 : ∀ x : ℝ, 0 ≤ x → 1 ≤ Nat.ceil ((n : ℝ) ^ x) := fun x hx ↦
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn0 x)
    have hr₀_pow : (r₀ : ℝ) ≤ B ^ (s * (rectOmega K a b d + 2 * δ)) := by
      rw [hBp]
      calc (r₀ : ℝ) ≤ c₀ * (n : ℝ) ^ (rectOmega K a b d + δ) := hr₀_le
        _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (rectOmega K a b d + δ) :=
            mul_le_mul_of_nonneg_right hcn (by positivity)
        _ = (n : ℝ) ^ (rectOmega K a b d + 2 * δ) := by
            rw [← Real.rpow_add hn0]; congr 1; ring
    have hadm := rectAdmissibleExponent_of_rank (mul_nonneg hs.le ha) (mul_nonneg hs.le hb)
      (mul_nonneg hs.le hd) hB1 (h1 a ha) (h1 b hb) (h1 d hd)
      (by rw [hBp]; exact Nat.le_ceil _) (by rw [hBp]; exact Nat.le_ceil _)
      (by rw [hBp]; exact Nat.le_ceil _) hrank hr₀_pow
    have hbound := rectOmega_le_of_admissible (mul_nonneg hs.le ha) (mul_nonneg hs.le hb)
      (mul_nonneg hs.le hd) hadm
    have hsδ : s * (2 * δ) = 2 * ε / 3 := by
      dsimp only [δ]; field_simp [hs.ne']
    linarith
  apply le_antisymm (hle c p q r hc hp hq hr)
  have hrev := hle c⁻¹ (c * p) (c * q) (c * r) (inv_pos.mpr hc) (mul_nonneg hc.le hp)
    (mul_nonneg hc.le hq) (mul_nonneg hc.le hr)
  simp only [inv_mul_cancel_left₀ hc.ne'] at hrev
  have := mul_le_mul_of_nonneg_left hrev hc.le
  rwa [mul_inv_cancel_left₀ hc.ne'] at this

/-- At zero dimensions `ω(0, 0, 0) = 0`. -/
theorem rectOmega_zero (K : Type*) [Field K] [CharZero K] :
    rectOmega K 0 0 0 = 0 := by
  apply le_antisymm
  · simpa using rectOmega_le_add K le_rfl le_rfl le_rfl
  · simpa using max_le_rectOmega K le_rfl le_rfl le_rfl

/-- **Nonnegative scaling**: for `c ≥ 0` and `p, q, r ≥ 0`, `ω(c p, c q, c r) = c * ω(p, q, r)`. -/
theorem rectOmega_smul_nonneg (K : Type*) [Field K] [CharZero K]
    {c p q r : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    rectOmega K (c * p) (c * q) (c * r) = c * rectOmega K p q r := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp [rectOmega_zero]
  · exact rectOmega_smul K hpos hp hq hr

/-- **Subadditivity of `rectOmega`**: `ω(p₁ + p₂, q₁ + q₂, r₁ + r₂) ≤ ω(p₁, q₁, r₁) + ω(p₂, q₂, r₂)`
via Kronecker product of bilinear algorithms (`Tensor.Rank.tprod` and `Tensor.tprod_mm_mm`). -/
theorem rectOmega_add_le (K : Type*) [Field K] [CharZero K]
    {p₁ q₁ r₁ p₂ q₂ r₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁) (hr₁ : 0 ≤ r₁)
    (hp₂ : 0 ≤ p₂) (hq₂ : 0 ≤ q₂) (hr₂ : 0 ≤ r₂) :
    rectOmega K (p₁ + p₂) (q₁ + q₂) (r₁ + r₂) ≤
      rectOmega K p₁ q₁ r₁ + rectOmega K p₂ q₂ r₂ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨c₁, hc₁, hrk₁⟩ := exists_rank_mm_rect_le_rpow K hp₁ hq₁ hr₁
    (τ := rectOmega K p₁ q₁ r₁ + ε / 4) (by linarith)
  obtain ⟨c₂, hc₂, hrk₂⟩ := exists_rank_mm_rect_le_rpow K hp₂ hq₂ hr₂
    (τ := rectOmega K p₂ q₂ r₂ + ε / 4) (by linarith)
  obtain ⟨n, hn2, hcn⟩ := exists_nat_ge_two_le_rpow (mul_pos hc₁ hc₂) (show 0 < ε / 4 by linarith)
  obtain ⟨r₁', hr₁_le, hrank₁⟩ := hrk₁ n (by omega)
  obtain ⟨r₂', hr₂_le, hrank₂⟩ := hrk₂ n (by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : ∀ x : ℝ, 0 ≤ x → 1 ≤ Nat.ceil ((n : ℝ) ^ x) := fun x hx ↦
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn0 x)
  have hprod_rank : Rank (r₁' * r₂')
      (mm (Nat.ceil ((n : ℝ) ^ p₁) * Nat.ceil ((n : ℝ) ^ p₂))
          (Nat.ceil ((n : ℝ) ^ q₁) * Nat.ceil ((n : ℝ) ^ q₂))
          (Nat.ceil ((n : ℝ) ^ r₁) * Nat.ceil ((n : ℝ) ^ r₂)) : Tensor K _ _ _) := by
    have htp := hrank₁.tprod hrank₂
    rw [tprod_mm_mm] at htp
    exact htp.of_isRestriction (isRestriction_of_reindex _ _ _ _)
  have hmul_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (n : ℝ) ^ (a + b) ≤ ((Nat.ceil ((n : ℝ) ^ a) * Nat.ceil ((n : ℝ) ^ b) : ℕ) : ℝ) := by
    intro a b ha hb
    rw [Real.rpow_add hn0, Nat.cast_mul]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
  have hr_pow : ((r₁' * r₂' : ℕ) : ℝ) ≤
      (n : ℝ) ^ (rectOmega K p₁ q₁ r₁ + rectOmega K p₂ q₂ r₂ + 3 * ε / 4) := by
    rw [Nat.cast_mul]
    calc (r₁' : ℝ) * r₂'
        ≤ (c₁ * (n : ℝ) ^ (rectOmega K p₁ q₁ r₁ + ε / 4)) *
            (c₂ * (n : ℝ) ^ (rectOmega K p₂ q₂ r₂ + ε / 4)) :=
          mul_le_mul hr₁_le hr₂_le (Nat.cast_nonneg _) (by positivity)
      _ = (c₁ * c₂) * ((n : ℝ) ^ (rectOmega K p₁ q₁ r₁ + ε / 4) *
            (n : ℝ) ^ (rectOmega K p₂ q₂ r₂ + ε / 4)) := by ring
      _ ≤ (n : ℝ) ^ (ε / 4) * ((n : ℝ) ^ (rectOmega K p₁ q₁ r₁ + ε / 4) *
            (n : ℝ) ^ (rectOmega K p₂ q₂ r₂ + ε / 4)) :=
          mul_le_mul_of_nonneg_right hcn (by positivity)
      _ = (n : ℝ) ^ (rectOmega K p₁ q₁ r₁ + rectOmega K p₂ q₂ r₂ + 3 * ε / 4) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
  have hadm := rectAdmissibleExponent_of_rank (add_nonneg hp₁ hp₂) (add_nonneg hq₁ hq₂)
    (add_nonneg hr₁ hr₂) hn1
    (Nat.mul_le_mul (h1 p₁ hp₁) (h1 p₂ hp₂))
    (Nat.mul_le_mul (h1 q₁ hq₁) (h1 q₂ hq₂))
    (Nat.mul_le_mul (h1 r₁ hr₁) (h1 r₂ hr₂))
    (hmul_le p₁ p₂ hp₁ hp₂) (hmul_le q₁ q₂ hq₁ hq₂) (hmul_le r₁ r₂ hr₁ hr₂)
    hprod_rank hr_pow
  exact (rectOmega_le_of_admissible (add_nonneg hp₁ hp₂) (add_nonneg hq₁ hq₂)
    (add_nonneg hr₁ hr₂) hadm).trans_lt (by linarith)

/-- **Convexity of `rectOmega`**: for `θ ∈ [0, 1]` and nonnegative exponent triples,
`ω((1 - θ)p₁ + θ p₂, (1 - θ)q₁ + θ q₂, (1 - θ)r₁ + θ r₂) ≤ (1 - θ)ω(p₁,q₁,r₁) + θ ω(p₂,q₂,r₂)`. -/
theorem rectOmega_convex (K : Type*) [Field K] [CharZero K]
    {p₁ q₁ r₁ p₂ q₂ r₂ θ : ℝ}
    (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁) (hr₁ : 0 ≤ r₁)
    (hp₂ : 0 ≤ p₂) (hq₂ : 0 ≤ q₂) (hr₂ : 0 ≤ r₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    rectOmega K ((1 - θ) * p₁ + θ * p₂) ((1 - θ) * q₁ + θ * q₂) ((1 - θ) * r₁ + θ * r₂) ≤
      (1 - θ) * rectOmega K p₁ q₁ r₁ + θ * rectOmega K p₂ q₂ r₂ := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  calc rectOmega K ((1 - θ) * p₁ + θ * p₂) ((1 - θ) * q₁ + θ * q₂) ((1 - θ) * r₁ + θ * r₂)
      ≤ rectOmega K ((1 - θ) * p₁) ((1 - θ) * q₁) ((1 - θ) * r₁) +
          rectOmega K (θ * p₂) (θ * q₂) (θ * r₂) :=
        rectOmega_add_le K (mul_nonneg h1θ hp₁) (mul_nonneg h1θ hq₁) (mul_nonneg h1θ hr₁)
          (mul_nonneg hθ0 hp₂) (mul_nonneg hθ0 hq₂) (mul_nonneg hθ0 hr₂)
    _ = (1 - θ) * rectOmega K p₁ q₁ r₁ + θ * rectOmega K p₂ q₂ r₂ := by
        rw [rectOmega_smul_nonneg K h1θ hp₁ hq₁ hr₁, rectOmega_smul_nonneg K hθ0 hp₂ hq₂ hr₂]

/-- **Square-block partitioning bound** (`main.tex:647–650`, CLRS Ex. 4.2-6):
`ω(p, q, r) ≤ p + q + r - min(p, q, r) * (3 - ω)`. -/
theorem rectOmega_le_square_block (K : Type*) [Field K] [CharZero K]
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    rectOmega K p q r ≤ p + q + r - min p (min q r) * (3 - omega K) := by
  set s : ℝ := min p (min q r)
  have hs0 : 0 ≤ s := le_min hp (le_min hq hr)
  have hsp : s ≤ p := min_le_left _ _
  have hsq : s ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hsr : s ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hdecomp : rectOmega K p q r = rectOmega K (s + (p - s)) (s + (q - s)) (s + (r - s)) := by
    congr 1 <;> ring
  rw [hdecomp]
  calc rectOmega K (s + (p - s)) (s + (q - s)) (s + (r - s))
      ≤ rectOmega K s s s + rectOmega K (p - s) (q - s) (r - s) :=
        rectOmega_add_le K hs0 hs0 hs0 (by linarith) (by linarith) (by linarith)
    _ ≤ s * omega K + ((p - s) + (q - s) + (r - s)) := by
        have h1 : rectOmega K s s s = s * omega K := by
          have := rectOmega_smul_nonneg K hs0 (p := 1) (q := 1) (r := 1)
            (by norm_num) (by norm_num) (by norm_num)
          simpa [rectOmega_one_one_one] using this
        have h2 := rectOmega_le_add K (p := p - s) (q := q - s) (r := r - s)
          (by linarith) (by linarith) (by linarith)
        linarith
    _ = p + q + r - s * (3 - omega K) := by ring

/-- **Refined triangle vs. triangle method (`main.tex:650`)**: for every `ℓ : ℕ`,
`β(ℓ) ≤ γ(ℓ)`. -/
theorem beta_le_gamma (K : Type*) [Field K] [CharZero K] (ℓ : ℕ) :
    beta K ℓ ≤ gamma K ℓ := by
  rw [beta_eq_rectOmega, gamma_eq_mul_omega_add_mod]
  set j : ℕ := ℓ / 3
  set r : ℕ := ℓ % 3
  have hdiv : ℓ = 3 * j + r := (Nat.div_add_mod ℓ 3).symm
  have hr : r < 3 := Nat.mod_lt ℓ (by decide)
  have hsq := rectOmega_le_square_block K (p := (j : ℝ))
    (q := ((((ℓ - 1) + 2) / 3 : ℕ) : ℝ)) (r := (((ℓ + 2) / 3 : ℕ) : ℝ))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmin : min (j : ℝ) (min ((((ℓ - 1) + 2) / 3 : ℕ) : ℝ) (((ℓ + 2) / 3 : ℕ) : ℝ)) = j := by
    have hq_ge : j ≤ ((ℓ - 1) + 2) / 3 := by omega
    have hr_ge : j ≤ (ℓ + 2) / 3 := by omega
    have hqR : (j : ℝ) ≤ ((((ℓ - 1) + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast hq_ge
    have hrR : (j : ℝ) ≤ (((ℓ + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast hr_ge
    rw [min_eq_left (le_min hqR hrR)]
  have hsum : (j : ℝ) + ((((ℓ - 1) + 2) / 3 : ℕ) : ℝ) + (((ℓ + 2) / 3 : ℕ) : ℝ) =
      3 * (j : ℝ) + (r : ℝ) := by
    have hnat : j + ((ℓ - 1) + 2) / 3 + (ℓ + 2) / 3 = 3 * j + r := by omega
    exact_mod_cast hnat
  rw [hmin] at hsq
  linarith

/-- **Multiples of 3 (`main.tex:663–664`)**: `β(3 * j) = j * ω` for every `j : ℕ`. -/
theorem beta_three_mul (K : Type*) [Field K] [CharZero K] (j : ℕ) :
    beta K (3 * j) = (j : ℝ) * omega K := by
  rw [beta_eq_rectOmega]
  have h1 : 3 * j / 3 = j := by omega
  have h2 : (3 * j - 1 + 2) / 3 = j := by omega
  have h3 : (3 * j + 2) / 3 = j := by omega
  rw [h1, h2, h3]
  have := rectOmega_smul_nonneg K (c := (j : ℝ)) (p := 1) (q := 1) (r := 1)
    (Nat.cast_nonneg j) (by norm_num) (by norm_num) (by norm_num)
  simpa [rectOmega_one_one_one] using this

/-- **Scaling identities for small `ℓ`** (`main.tex:852, 861, 885, 892, 903, 909, 917`). -/
theorem beta_four (K : Type*) [Field K] :
    beta K 4 = rectOmega K 1 1 2 := by
  rw [beta_eq_rectOmega]; norm_num

theorem beta_five (K : Type*) [Field K] [CharZero K] :
    beta K 5 = 2 * rectOmega K 1 (1 / 2) 1 := by
  rw [beta_eq_rectOmega]
  have h : rectOmega K (1 : ℝ) 2 2 = rectOmega K 2 1 2 :=
    rectOmega_swap12 K (by norm_num) (by norm_num) (by norm_num)
  have hsc := rectOmega_smul K (c := (2 : ℝ)) (p := 1) (q := 1 / 2) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h hsc ⊢
  rw [h, ← hsc]

theorem beta_seven (K : Type*) [Field K] [CharZero K] :
    beta K 7 = 2 * rectOmega K 1 (3 / 2) 1 := by
  rw [beta_eq_rectOmega]
  have h : rectOmega K (2 : ℝ) 2 3 = rectOmega K 2 3 2 :=
    rectOmega_swap23 K (by norm_num) (by norm_num) (by norm_num)
  have hsc := rectOmega_smul K (c := (2 : ℝ)) (p := 1) (q := 3 / 2) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h hsc ⊢
  rw [h, ← hsc]

theorem beta_eight (K : Type*) [Field K] [CharZero K] :
    beta K 8 = 3 * rectOmega K 1 (2 / 3) 1 := by
  rw [beta_eq_rectOmega]
  have h : rectOmega K (2 : ℝ) 3 3 = rectOmega K 3 2 3 :=
    rectOmega_swap12 K (by norm_num) (by norm_num) (by norm_num)
  have hsc := rectOmega_smul K (c := (3 : ℝ)) (p := 1) (q := 2 / 3) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h hsc ⊢
  rw [h, ← hsc]

theorem beta_ten (K : Type*) [Field K] [CharZero K] :
    beta K 10 = 3 * rectOmega K 1 (4 / 3) 1 := by
  rw [beta_eq_rectOmega]
  have h : rectOmega K (3 : ℝ) 3 4 = rectOmega K 3 4 3 :=
    rectOmega_swap23 K (by norm_num) (by norm_num) (by norm_num)
  have hsc := rectOmega_smul K (c := (3 : ℝ)) (p := 1) (q := 4 / 3) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h hsc ⊢
  rw [h, ← hsc]

theorem beta_eleven (K : Type*) [Field K] [CharZero K] :
    beta K 11 = 4 * rectOmega K 1 (3 / 4) 1 := by
  rw [beta_eq_rectOmega]
  have h : rectOmega K (3 : ℝ) 4 4 = rectOmega K 4 3 4 :=
    rectOmega_swap12 K (by norm_num) (by norm_num) (by norm_num)
  have hsc := rectOmega_smul K (c := (4 : ℝ)) (p := 1) (q := 3 / 4) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h hsc ⊢
  rw [h, ← hsc]

theorem beta_thirteen (K : Type*) [Field K] [CharZero K] :
    beta K 13 = 4 * rectOmega K 1 (5 / 4) 1 := by
  rw [beta_eq_rectOmega]
  have h : rectOmega K (4 : ℝ) 4 5 = rectOmega K 4 5 4 :=
    rectOmega_swap23 K (by norm_num) (by norm_num) (by norm_num)
  have hsc := rectOmega_smul K (c := (4 : ℝ)) (p := 1) (q := 5 / 4) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h hsc ⊢
  rw [h, ← hsc]

theorem beta_fourteen (K : Type*) [Field K] [CharZero K] :
    beta K 14 = 5 * rectOmega K 1 (4 / 5) 1 := by
  rw [beta_eq_rectOmega]
  have h : rectOmega K (4 : ℝ) 5 5 = rectOmega K 5 4 5 :=
    rectOmega_swap12 K (by norm_num) (by norm_num) (by norm_num)
  have hsc := rectOmega_smul K (c := (5 : ℝ)) (p := 1) (q := 4 / 5) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h hsc ⊢
  rw [h, ← hsc]

theorem beta_sixteen (K : Type*) [Field K] [CharZero K] :
    beta K 16 = 5 * rectOmega K 1 (6 / 5) 1 := by
  rw [beta_eq_rectOmega]
  have h : rectOmega K (5 : ℝ) 5 6 = rectOmega K 5 6 5 :=
    rectOmega_swap23 K (by norm_num) (by norm_num) (by norm_num)
  have hsc := rectOmega_smul K (c := (5 : ℝ)) (p := 1) (q := 6 / 5) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h hsc ⊢
  rw [h, ← hsc]

end RectOmegaGlobal

end

end Papers.arxiv_2308_11146
