module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Drucker, Itamar Zimerman, "Efficient
   Skip Connections Realization for Secure Inference on Encrypted Data", arXiv:2306.06736,
   https://arxiv.org/abs/2306.06736, DOI: https://doi.org/10.1007/978-3-031-34671-2_5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2306_06736.ChainIndex
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# HE-Friendly Layers: Non-Polynomiality of ReLU / MaxPool, AVGPooling, and Polynomial Depth

Formalizes the HE-friendly network transformations from Section 3.1 (`main.tex:402`) and the
polynomial activation degree hierarchy (`2, 4, 8`) from Section 4 (`main.tex:408`, Table 2
`main.tex:437-464`) of Drucker and Zimerman (`arXiv:2306.06736`):

- `relu_not_polynomial` and `maxPool_not_mvPolynomial`: proves that `ReLU(x) = max x 0` and
  `MaxPool` (window size `n ≥ 2`) cannot be represented by any polynomial over `ℝ`, mathematically
  justifying replacing them in HE-friendly networks (`main.tex:402`).
- `avgPool_is_mvPolynomial` and `avgPool_is_affine`: proves that `AVGPooling` is a degree-`≤ 1`
  multivariate polynomial directly realizable in `Cslib.Circuits.affineInterpretation`.
- `mvPolynomial_totalDegree_le_two_pow_mulDepth` and `univariate_poly_mulDepth_lower_bound`:
  proves that every arithmetic circuit `c : Circuit (arithSignature F) n m` computes polynomials
  of total degree `≤ 2 ^ circuitMulDepth c`, yielding the tight multiplicative-depth lower bound
  `Nat.clog 2 p.natDegree ≤ circuitMulDepth c` (depths `≥ 1, 2, 3` for activation degrees
  `2, 4, 8` in Table 2).
- `powTwoPowCircuit` and `polyRangeCircuit`: explicit arithmetic circuits computing `x ^ (2 ^ k)`
  in exact multiplicative depth `k` and any polynomial of degree `< 2 ^ k` in multiplicative
  depth `≤ k`.
-/

public section

namespace Papers.arxiv_2306_06736

open Cslib.Circuits

universe u

/-! ### Non-Polynomiality of ReLU and MaxPool vs. Polynomiality of AVGPooling -/

/-- The rectified linear unit `ReLU(x) = max x 0` (`main.tex:229`, `402`). -/
@[expose] def relu (x : ℝ) : ℝ :=
  max x 0

/-- **Non-polynomiality of ReLU (`main.tex:402`)**: no univariate real polynomial agrees with
`ReLU(x) = max x 0` on all of `ℝ`. -/
theorem relu_not_polynomial : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval x = relu x := by
  rintro ⟨p, hp⟩
  have hinf : Set.Infinite {x : ℝ | p.IsRoot x} := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ -(n : ℝ)) ?_ ?_
    · intro a b hab
      exact Nat.cast_injective (neg_inj.mp hab)
    · intro n
      change p.eval (-(n : ℝ)) = 0
      rw [hp (-(n : ℝ)), relu, max_eq_right]
      exact neg_nonpos.mpr (Nat.cast_nonneg n)
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  have h1 := hp 1
  rw [hp0, Polynomial.eval_zero, relu, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at h1
  norm_num at h1

/-- Window maximum pooling `MaxPool` over a non-empty window of size `n > 0` (`main.tex:402`). -/
noncomputable def maxPool {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x

/-- **Non-polynomiality of MaxPool (`main.tex:402`)**: for any window size `n ≥ 2`, no
multivariate polynomial over `ℝ` agrees with `maxPool` on all inputs `Fin n → ℝ`. -/
theorem maxPool_not_mvPolynomial {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ p : MvPolynomial (Fin n) ℝ,
      ∀ x : Fin n → ℝ, MvPolynomial.eval x p = maxPool (by omega) x := by
  rintro ⟨p, hp⟩
  apply relu_not_polynomial
  let slice : Fin n → Polynomial ℝ := fun i ↦ if i.1 = 0 then Polynomial.X else 0
  refine ⟨MvPolynomial.aeval slice p, fun t ↦ ?_⟩
  have heval : (MvPolynomial.aeval slice p).eval t =
      MvPolynomial.eval (fun i : Fin n ↦ if i.1 = 0 then t else 0) p := by
    rw [← Polynomial.coe_evalRingHom, ← AlgHom.coe_toRingHom]
    have hcomp :
        (Polynomial.evalRingHom t).comp (MvPolynomial.aeval slice).toRingHom =
          MvPolynomial.eval (fun i : Fin n ↦ if i.1 = 0 then t else 0) := by
      ext i
      · simp
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, Polynomial.coe_evalRingHom, MvPolynomial.eval_X, slice]
        split_ifs <;> simp
    exact RingHom.congr_fun hcomp p
  rw [heval, hp]
  unfold maxPool relu
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    split_ifs
    · exact le_max_left t 0
    · exact le_max_right t 0
  · refine max_le ?_ ?_
    · have h0 : (fun i : Fin n ↦ if i.1 = 0 then t else 0) ⟨0, by omega⟩ = t := by simp
      rw [← h0]
      exact Finset.le_sup' (fun i : Fin n ↦ if i.1 = 0 then t else 0)
        (Finset.mem_univ ⟨0, by omega⟩)
    · have h1 : (fun i : Fin n ↦ if i.1 = 0 then t else 0) ⟨1, by omega⟩ = 0 := by simp
      rw [← h1]
      exact Finset.le_sup' (fun i : Fin n ↦ if i.1 = 0 then t else 0)
        (Finset.mem_univ ⟨1, by omega⟩)

/-- Window average pooling `AVGPooling` over `n` elements in a field `𝕜` (`main.tex:402`). -/
def avgPool {𝕜 : Type u} [Field 𝕜] {n : ℕ} (x : Fin n → 𝕜) : 𝕜 :=
  (n : 𝕜)⁻¹ * ∑ i : Fin n, x i

/-- Explicit degree-`≤ 1` multivariate polynomial representing `avgPool` (`main.tex:402`). -/
noncomputable def avgPoolPoly (𝕜 : Type u) [Field 𝕜] (n : ℕ) : MvPolynomial (Fin n) 𝕜 :=
  ∑ i : Fin n, MvPolynomial.C (n : 𝕜)⁻¹ * MvPolynomial.X i

private theorem totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  by_cases h : Nontrivial R
  · rw [MvPolynomial.totalDegree_X]
  · have hsub : Subsingleton R := not_nontrivial_iff_subsingleton.mp h
    rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial σ R) 0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le 1

/-- **Polynomiality of AVGPooling (`main.tex:402`)**: `avgPool` is exactly evaluated by the
degree-`≤ 1` multivariate polynomial `avgPoolPoly 𝕜 n`. -/
theorem avgPool_is_mvPolynomial {𝕜 : Type u} [Field 𝕜] (n : ℕ) :
    (avgPoolPoly 𝕜 n).totalDegree ≤ 1 ∧
      ∀ x : Fin n → 𝕜, MvPolynomial.eval x (avgPoolPoly 𝕜 n) = avgPool x := by
  constructor
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    calc (MvPolynomial.C (n : 𝕜)⁻¹ * MvPolynomial.X i).totalDegree
        ≤ (MvPolynomial.C (n : 𝕜)⁻¹ : MvPolynomial (Fin n) 𝕜).totalDegree +
            (MvPolynomial.X i : MvPolynomial (Fin n) 𝕜).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := Nat.add_le_add (by simp) (totalDegree_X_le_one i)
      _ = 1 := by omega
  · intro x
    simp only [avgPoolPoly, avgPool, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Finset.mul_sum]

/-- `avgPool` is directly realized as a single gate in `Cslib.Circuits.affineInterpretation 𝕜`. -/
theorem avgPool_is_affine {𝕜 : Type u} [Field 𝕜] (n : ℕ) (x : Fin n → 𝕜) :
    affineInterpretation 𝕜 ⟨n, fun _ ↦ (n : 𝕜)⁻¹, 0⟩ x = avgPool x := by
  simp only [affineInterpretation_apply, add_zero, avgPool, Finset.mul_sum]

/-! ### Multiplicative-Depth Lower Bound for Arithmetic Circuits -/

private theorem trace_mvPolynomial_totalDegree_le {F : Type u} [CommSemiring F] {n g : ℕ}
    (p : Program (arithSignature F) n g) (w : Wire n g) :
    (p.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X w).totalDegree ≤
      2 ^ p.trace (cidxInterpretation F) (fun _ ↦ 0) w := by
  induction w using p.wire_induction with
  | input i =>
    simp only [Program.trace_input, pow_zero]
    exact totalDegree_X_le_one i
  | gate k ih =>
    rw [Program.trace_gate, Program.trace_gate]
    rcases hl : p.lines k with ⟨op, wires⟩
    rw [hl] at ih
    dsimp only at ih ⊢
    cases op with
    | add =>
      simp only [arithInterpretationWith_add, cidxInterpretation_add]
      have h0 := ih 0
      have h1 := ih 1
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans h0 (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      · exact le_trans h1 (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    | mul =>
      simp only [arithInterpretationWith_mul, cidxInterpretation_mul]
      have h0 := ih 0
      have h1 := ih 1
      set p0 := p.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X (wires 0)
      set p1 := p.trace (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X (wires 1)
      set d0 := p.trace (cidxInterpretation F) (fun _ ↦ 0) (wires 0)
      set d1 := p.trace (cidxInterpretation F) (fun _ ↦ 0) (wires 1)
      calc (p0 * p1).totalDegree
          ≤ p0.totalDegree + p1.totalDegree := MvPolynomial.totalDegree_mul p0 p1
        _ ≤ 2 ^ d0 + 2 ^ d1 := Nat.add_le_add h0 h1
        _ ≤ 2 ^ max d0 d1 + 2 ^ max d0 d1 :=
          Nat.add_le_add (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
            (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
        _ = 2 ^ (max d0 d1 + 1) := by rw [pow_succ, mul_two]
    | const c =>
      simp only [arithInterpretationWith_const, cidxInterpretation_const,
        MvPolynomial.totalDegree_C, Nat.zero_le]

/-- **Circuit degree-depth theorem**: every output polynomial of an arithmetic circuit
`c : Circuit (arithSignature F) n m` has total degree at most `2 ^ circuitOutputMulDepths c j`
(and hence at most `2 ^ circuitMulDepth c`). -/
theorem mvPolynomial_totalDegree_le_two_pow_mulDepth {F : Type u} [CommSemiring F] {n m : ℕ}
    (c : Circuit (arithSignature F) n m) (j : Fin m) :
    (c.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X j).totalDegree ≤
      2 ^ circuitOutputMulDepths c j := by
  rw [circuitOutputMulDepths_apply]
  exact trace_mvPolynomial_totalDegree_le c.program (c.outputs j)

/-- Univariate degree-depth lower bound over any infinite integral domain `F` (in particular `ℝ`):
if an arithmetic circuit `c : Circuit (arithSignature F) 1 1` computes `p.eval`, then
`p.natDegree ≤ 2 ^ circuitMulDepth c` and therefore `Nat.clog 2 p.natDegree ≤ circuitMulDepth c`.
-/
theorem univariate_poly_mulDepth_lower_bound {F : Type u} [CommRing F] [IsDomain F] [Infinite F]
    (p : Polynomial F) (c : Circuit (arithSignature F) 1 1)
    (hcomp : c.Computes (arithInterpretation F) (fun x _ ↦ p.eval (x 0))) :
    p.natDegree ≤ 2 ^ circuitMulDepth c ∧ Nat.clog 2 p.natDegree ≤ circuitMulDepth c := by
  let q_mv : MvPolynomial (Fin 1) F :=
    c.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X 0
  let q : Polynomial F := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) q_mv
  have hagree : ∀ t : F, q.eval t = p.eval t := by
    intro t
    have h1 : q.eval t = MvPolynomial.eval (fun _ : Fin 1 ↦ t) q_mv := by
      dsimp only [q]
      rw [← Polynomial.coe_evalRingHom, ← AlgHom.coe_toRingHom]
      have hcompHom :
          (Polynomial.evalRingHom t).comp
              (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial F))).toRingHom =
            MvPolynomial.eval (fun _ : Fin 1 ↦ t) := by
        ext i <;> simp
      exact RingHom.congr_fun hcompHom q_mv
    have h2 : MvPolynomial.eval (fun _ : Fin 1 ↦ t) q_mv =
        c.eval (arithInterpretation F) (fun _ ↦ t) 0 := by
      simpa [q_mv, arithInterpretation] using
        c.eval_arithInterpretationWith_mvPolynomial id (fun _ ↦ t) 0
    have h3 : c.eval (arithInterpretation F) (fun _ ↦ t) 0 = p.eval t :=
      congrFun (hcomp (fun _ ↦ t)) 0
    rw [h1, h2, h3]
  have hpq : p = q := by
    have hdiff : p - q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have huniv : {x : F | (p - q).IsRoot x} = Set.univ := by
        ext x
        simp [Polynomial.IsRoot, hagree x]
      rw [huniv]
      exact Set.infinite_univ
    exact sub_eq_zero.mp hdiff
  have hdeg_q : q.natDegree ≤ q_mv.totalDegree := by
    unfold q
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le fun d hd ↦ ?_
    have hmon : (Polynomial.C (q_mv.coeff d) *
        ∏ i : Fin 1, (Polynomial.X : Polynomial F) ^ d i).natDegree ≤ d 0 := by
      rw [Fin.prod_univ_one]
      calc (Polynomial.C (q_mv.coeff d) * Polynomial.X ^ d 0).natDegree
          ≤ (Polynomial.C (q_mv.coeff d)).natDegree +
              (Polynomial.X ^ d 0 : Polynomial F).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + d 0 := Nat.add_le_add (by simp) (by simp)
        _ = d 0 := zero_add _
    have hd_le : d 0 ≤ q_mv.totalDegree := by
      have hsum : d.sum (fun _ e ↦ e) = d 0 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one]
      rw [← hsum]
      exact Finset.le_sup (f := fun s : Fin 1 →₀ ℕ ↦ s.sum fun _ e ↦ e) hd
    exact le_trans hmon hd_le
  have hbound : p.natDegree ≤ 2 ^ circuitMulDepth c := by
    calc p.natDegree = q.natDegree := by rw [hpq]
      _ ≤ q_mv.totalDegree := hdeg_q
      _ ≤ 2 ^ circuitOutputMulDepths c 0 :=
        mvPolynomial_totalDegree_le_two_pow_mulDepth c 0
      _ ≤ 2 ^ circuitMulDepth c :=
        Nat.pow_le_pow_right (by omega) (circuitOutputMulDepths_le_mulDepth c 0)
  exact ⟨hbound, (Nat.clog_le_iff_le_pow (by omega)).mpr hbound⟩

/-- Tight multiplicative-depth lower bounds for Table 2's activation degrees (`2`, `4`, `8`,
`main.tex:437-462`): computing a real polynomial activation of degree `2`, `4`, or `8` requires
multiplicative depth at least `1`, `2`, or `3`, respectively. -/
theorem table2_activation_degree_depth_bounds (p : Polynomial ℝ)
    (c : Circuit (arithSignature ℝ) 1 1)
    (hcomp : c.Computes (arithInterpretation ℝ) (fun x _ ↦ p.eval (x 0))) :
    (p.natDegree = 2 → 1 ≤ circuitMulDepth c) ∧
      (p.natDegree = 4 → 2 ≤ circuitMulDepth c) ∧
      (p.natDegree = 8 → 3 ≤ circuitMulDepth c) := by
  have hinfR : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  have h := (univariate_poly_mulDepth_lower_bound p c hcomp).2
  refine ⟨fun h2 ↦ ?_, fun h4 ↦ ?_, fun h8 ↦ ?_⟩
  · rw [h2] at h; exact le_trans (by decide : 1 ≤ Nat.clog 2 2) h
  · rw [h4] at h; exact le_trans (by decide : 2 ≤ Nat.clog 2 4) h
  · rw [h8] at h; exact le_trans (by decide : 3 ≤ Nat.clog 2 8) h

/-! ### Constructive Logarithmic-Depth Polynomial Activation Circuits -/

/-- Constant `1`-input, `1`-output arithmetic circuit outputting `a`. -/
def constCircuit {F : Type u} (a : F) : Circuit (arithSignature F) 1 1 where
  size := 1
  program := Program.empty.gate ⟨ArithOp.const a, Fin.elim0⟩
  outputs := fun _ ↦ Wire.gate 0

/-- Identity `1`-input, `1`-output arithmetic circuit outputting `x 0`. -/
def idCircuit (F : Type u) : Circuit (arithSignature F) 1 1 :=
  Circuit.wiring (arithSignature F) (fun _ ↦ 0)

/-- Two-input, one-output addition gate circuit. -/
def addTwoCircuit (F : Type u) : Circuit (arithSignature F) 2 1 where
  size := 1
  program := Program.empty.gate ⟨ArithOp.add, Wire.input⟩
  outputs := fun _ ↦ Wire.gate 0

/-- Two-input, one-output multiplication gate circuit. -/
def mulTwoCircuit (F : Type u) : Circuit (arithSignature F) 2 1 where
  size := 1
  program := Program.empty.gate ⟨ArithOp.mul, Wire.input⟩
  outputs := fun _ ↦ Wire.gate 0

/-- Single-gate squaring circuit `x ↦ x * x`. -/
def squareCircuit (F : Type u) : Circuit (arithSignature F) 1 1 where
  size := 1
  program := Program.empty.gate ⟨ArithOp.mul, fun _ ↦ Wire.input 0⟩
  outputs := fun _ ↦ Wire.gate 0

/-- Sum of two `1`-input, `1`-output arithmetic circuits. -/
def addCircuit {F : Type u} (c₁ c₂ : Circuit (arithSignature F) 1 1) :
    Circuit (arithSignature F) 1 1 :=
  (addTwoCircuit F).comp (c₁.append c₂)

/-- Product of two `1`-input, `1`-output arithmetic circuits. -/
def mulCircuit {F : Type u} (c₁ c₂ : Circuit (arithSignature F) 1 1) :
    Circuit (arithSignature F) 1 1 :=
  (mulTwoCircuit F).comp (c₁.append c₂)

private theorem eval_constCircuit {F : Type u} {U : Type*} (I : Interpretation (arithSignature F) U)
    (a : F) (x : Fin 1 → U) :
    (constCircuit a).eval I x 0 = I (.const a) Fin.elim0 := by
  change (Program.empty.gate ⟨ArithOp.const a, Fin.elim0⟩).eval I x (Fin.last 0) = _
  rw [Program.eval_gate_last]
  unfold Line.eval
  congr 1
  funext i
  exact Fin.elim0 i

private theorem eval_addCircuit {F : Type u} {U : Type*} (I : Interpretation (arithSignature F) U)
    (c₁ c₂ : Circuit (arithSignature F) 1 1) (x : Fin 1 → U) :
    (addCircuit c₁ c₂).eval I x 0 =
      I .add ![c₁.eval I x 0, c₂.eval I x 0] := by
  unfold addCircuit
  rw [Circuit.eval_comp, Circuit.eval_append]
  change (Program.empty.gate ⟨ArithOp.add, Wire.input⟩).eval I _ (Fin.last 0) = _
  rw [Program.eval_gate_last]
  unfold Line.eval
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private theorem eval_mulCircuit {F : Type u} {U : Type*} (I : Interpretation (arithSignature F) U)
    (c₁ c₂ : Circuit (arithSignature F) 1 1) (x : Fin 1 → U) :
    (mulCircuit c₁ c₂).eval I x 0 =
      I .mul ![c₁.eval I x 0, c₂.eval I x 0] := by
  unfold mulCircuit
  rw [Circuit.eval_comp, Circuit.eval_append]
  change (Program.empty.gate ⟨ArithOp.mul, Wire.input⟩).eval I _ (Fin.last 0) = _
  rw [Program.eval_gate_last]
  unfold Line.eval
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private theorem eval_squareCircuit {F : Type u} {U : Type*}
    (I : Interpretation (arithSignature F) U) (x : Fin 1 → U) :
    (squareCircuit F).eval I x 0 = I .mul ![x 0, x 0] := by
  change (Program.empty.gate ⟨ArithOp.mul, fun _ ↦ Wire.input 0⟩).eval I x (Fin.last 0) = _
  rw [Program.eval_gate_last]
  unfold Line.eval
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Repeated-squaring arithmetic circuit computing `x ↦ x ^ (2 ^ k)` in exact multiplicative depth
`k` (achieving depths `1, 2, 3` for Table 2's degrees `2, 4, 8`). -/
def powTwoPowCircuit (F : Type u) : ℕ → Circuit (arithSignature F) 1 1
  | 0 => idCircuit F
  | k + 1 => (squareCircuit F).comp (powTwoPowCircuit F k)

/-- `powTwoPowCircuit F k` computes `x ↦ (x 0) ^ (2 ^ k)` over any commutative semiring `F` with
exact multiplicative depth `k`. -/
theorem powTwoPowCircuit_spec {F : Type u} [CommSemiring F] (k : ℕ) :
    (powTwoPowCircuit F k).Computes (arithInterpretation F) (fun x _ ↦ (x 0) ^ (2 ^ k)) ∧
      circuitMulDepth (powTwoPowCircuit F k) = k := by
  induction k with
  | zero =>
    constructor
    · intro x
      funext j
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp [powTwoPowCircuit, idCircuit, Circuit.eval_wiring]
    · simp [powTwoPowCircuit, idCircuit, circuitMulDepth_wiring]
  | succ k ih =>
    constructor
    · intro x
      funext j
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [powTwoPowCircuit, Circuit.eval_comp]
      rw [eval_squareCircuit]
      have hk : (powTwoPowCircuit F k).eval (arithInterpretation F) x 0 = x 0 ^ 2 ^ k :=
        congrFun (ih.1 x) 0
      rw [hk]
      simp only [arithInterpretation, arithInterpretationWith_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [pow_succ, pow_mul, sq]
    · rw [circuitMulDepth_fin1, circuitOutputMulDepths_apply]
      simp only [powTwoPowCircuit, Circuit.eval_comp]
      rw [eval_squareCircuit, cidxInterpretation_mul]
      have hk : (powTwoPowCircuit F k).eval (cidxInterpretation F) (fun _ ↦ 0) 0 = k := by
        simpa [circuitMulDepth_fin1, circuitOutputMulDepths_apply] using ih.2
      simp [hk]

/-- Binary-splitting arithmetic circuit computing `∑ i ∈ Finset.range (2 ^ k), a i * (x 0) ^ i` in
multiplicative depth at most `k`. -/
def polyRangeCircuit {F : Type u} : ℕ → (ℕ → F) → Circuit (arithSignature F) 1 1
  | 0, a => constCircuit (a 0)
  | k + 1, a =>
    addCircuit
      (polyRangeCircuit k a)
      (mulCircuit (powTwoPowCircuit F k) (polyRangeCircuit k (fun i ↦ a (i + 2 ^ k))))

/-- Correctness and logarithmic multiplicative-depth upper bound for `polyRangeCircuit`:
for every `k` and coefficient sequence `a : ℕ → F`, `polyRangeCircuit k a` computes
`∑ i ∈ Finset.range (2 ^ k), a i * (x 0) ^ i` with `circuitMulDepth ≤ k`. -/
theorem polyRangeCircuit_spec {F : Type u} [CommSemiring F] (k : ℕ) (a : ℕ → F) :
    (polyRangeCircuit k a).Computes (arithInterpretation F)
        (fun x _ ↦ ∑ i ∈ Finset.range (2 ^ k), a i * (x 0) ^ i) ∧
      circuitMulDepth (polyRangeCircuit k a) ≤ k := by
  induction k generalizing a with
  | zero =>
    constructor
    · intro x
      funext j
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [polyRangeCircuit, eval_constCircuit]
      simp [arithInterpretation]
    · rw [circuitMulDepth_fin1, circuitOutputMulDepths_apply, polyRangeCircuit, eval_constCircuit,
        cidxInterpretation_const]
  | succ k ih =>
    have ihLo := ih a
    have ihHi := ih (fun i ↦ a (i + 2 ^ k))
    have hpow := powTwoPowCircuit_spec (F := F) k
    constructor
    · intro x
      funext j
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [polyRangeCircuit, eval_addCircuit]
      have hlo := congrFun (ihLo.1 x) 0
      have hhi := congrFun (ihHi.1 x) 0
      have hp := congrFun (hpow.1 x) 0
      rw [eval_mulCircuit, hlo, hhi, hp]
      simp only [arithInterpretation, arithInterpretationWith_add, arithInterpretationWith_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_comm (2 ^ k) i, pow_add]
      ring
    · rw [circuitMulDepth_fin1, circuitOutputMulDepths_apply, polyRangeCircuit, eval_addCircuit,
        cidxInterpretation_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        eval_mulCircuit, cidxInterpretation_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hlo : (polyRangeCircuit k a).eval (cidxInterpretation F) (fun _ ↦ 0) 0 ≤ k := by
        simpa [circuitMulDepth_fin1, circuitOutputMulDepths_apply] using ihLo.2
      have hhi : (polyRangeCircuit k (fun i ↦ a (i + 2 ^ k))).eval
          (cidxInterpretation F) (fun _ ↦ 0) 0 ≤ k := by
        simpa [circuitMulDepth_fin1, circuitOutputMulDepths_apply] using ihHi.2
      have hp : (powTwoPowCircuit F k).eval (cidxInterpretation F) (fun _ ↦ 0) 0 = k := by
        simpa [circuitMulDepth_fin1, circuitOutputMulDepths_apply] using hpow.2
      omega

/-- **Constructive logarithmic-depth circuit for arbitrary polynomial activations (`main.tex:402`,
Table 2)**: any polynomial `p : Polynomial F` with `p.natDegree < 2 ^ k` is computed by
`polyRangeCircuit k p.coeff` with `circuitMulDepth ≤ k`. -/
theorem polyRangeCircuit_computes_poly {F : Type u} [CommSemiring F] (k : ℕ) (p : Polynomial F)
    (hdeg : p.natDegree < 2 ^ k) :
    (polyRangeCircuit k p.coeff).Computes (arithInterpretation F) (fun x _ ↦ p.eval (x 0)) ∧
      circuitMulDepth (polyRangeCircuit k p.coeff) ≤ k := by
  have hspec := polyRangeCircuit_spec k p.coeff
  refine ⟨fun x ↦ ?_, hspec.2⟩
  funext j
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have hx := congrFun (hspec.1 x) 0
  dsimp only at hx ⊢
  rw [hx, Polynomial.eval_eq_sum_range' hdeg]

/-- Non-vacuity witness for Table 2's degree-`8` polynomial activation (`main.tex:408`, Table 2):
`powTwoPowCircuit ℝ 3` computes `x ↦ x ^ 8` with exact multiplicative depth `3` (matching the
lower bound `Nat.clog 2 8 = 3`). -/
theorem degree8_activation_witness :
    (powTwoPowCircuit ℝ 3).Computes (arithInterpretation ℝ)
        (fun x _ ↦ (Polynomial.X ^ 8 : Polynomial ℝ).eval (x 0)) ∧
      circuitMulDepth (powTwoPowCircuit ℝ 3) = 3 := by
  have h := powTwoPowCircuit_spec (F := ℝ) 3
  refine ⟨fun x ↦ ?_, h.2⟩
  funext j
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simpa using congrFun (h.1 x) 0

end Papers.arxiv_2306_06736
