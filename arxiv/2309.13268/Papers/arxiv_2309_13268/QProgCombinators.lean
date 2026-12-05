module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.Defs
public import Papers.arxiv_2309_13268.ExactSearch
public import Papers.arxiv_2309_13268.Layer1Update
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compositional `QProg` Combinators for Nested Exact Quantum Search

This module provides reusable, query-exact quantum query-program combinators built on `QProg`
(`Defs.lean`) and Lemma 2 (`ExactSearch.lean`) to wire all four nested layers of Guanzhong Li
and Lvzhou Li, *Derandomization of quantum algorithm for triangle finding* (`arXiv:2309.13268`):

* `QProg.noopEven`: even-query identity program using `O² = I` (`weightOracleStep_involutive`).
* `QProg.ctrlBool` and `QProg.phaseToBitFlip`: classically controlling an even-query program on a
  `Bool` ancilla and converting an exact `±1` phase oracle into an exact bit-flip with zero extra
  queries.
* `QProg.conjExact`: exact uncomputation `A† ∘ O ∘ A` turning an exact search routine `A` into a
  clean phase oracle (`2 * A.queries + O.queries` queries).
* `QProg.longBoost`: exact amplitude amplification (`main.tex:365-374`, Lemma 2) on any invariant
  subspace `V_inv`, handling both marked fibers (exact norm-1 landing in `MSub`) and unmarked
  fibers (preservation of `V_inv`).
* `measureOut_eq_pure_of_support`: deterministic measurement readout whenever every computational
  basis state in the support of a unit state decodes to the same classical output `b₀`.
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum
open scoped InnerProductSpace BigOperators

/-! ### 1. Even-Query No-op, Boolean Control, and Phase-to-Bit-Flip -/

/-- Even-query identity program `(O ∘ O)^k` making `2 * k` oracle queries and acting identically
whenever the oracle step is involutive (`O² = I`). -/
noncomputable def QProg.noopEven (n M : ℕ) {W : Type*} [Fintype W] (k : ℕ) :
    QProg (Fin n × Fin n) (WeightBits M) W :=
  (QProg.singleQuery.comp QProg.singleQuery).pow k

@[simp] theorem QProg.queries_noopEven (n M : ℕ) {W : Type*} [Fintype W] (k : ℕ) :
    (QProg.noopEven n M (W := W) k).queries = k * 2 := by
  simp [QProg.noopEven]

/-- Evaluating `QProg.noopEven` under the involutive XOR oracle yields the identity unitary. -/
theorem QProg.eval_noopEven {n M : ℕ} {W : Type*} [Fintype W] (k : ℕ)
    (A : Fin n × Fin n → Fin M) :
    (QProg.noopEven n M (W := W) k).eval (weightOracleStep M) A =
      LinearIsometryEquiv.refl ℂ _ := by
  have hsq :
      ((QProg.singleQuery (ι := Fin n × Fin n) (V := WeightBits M) (W := W)).comp
        QProg.singleQuery).eval (weightOracleStep M) A = LinearIsometryEquiv.refl ℂ _ := by
    apply LinearIsometryEquiv.ext; intro ψ
    rw [QProg.eval_comp, QProg.eval_singleQuery, LinearIsometryEquiv.trans_apply]
    ext ⟨i, v, w⟩
    simp only [valueOracle_apply, LinearIsometryEquiv.coe_refl, id_eq]
    have hinner :
        (WithLp.toLp 2 fun v' ↦
          (weightOracleStep M (A i) (WithLp.toLp 2 fun v'' ↦ ψ.ofLp (i, v'', w))).ofLp v') =
        weightOracleStep M (A i) (WithLp.toLp 2 fun v'' ↦ ψ.ofLp (i, v'', w)) := by
      ext v'; rfl
    rw [hinner, weightOracleStep_involutive]
  apply LinearIsometryEquiv.ext; intro ψ
  rw [QProg.noopEven, QProg.eval_pow_apply, hsq]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Tensor a state `φ : ValueState ι V W` with a computational basis bit `|b⟩` on `Bool`. -/
noncomputable def tensorBool {ι V W : Type*}
    (φ : ValueState ι V W) (b : Bool) : ValueState ι V (W × Bool) :=
  WithLp.toLp 2 fun p ↦ if p.2.2.2 = b then φ.ofLp (p.1, p.2.1, p.2.2.1) else 0

@[simp] theorem tensorBool_apply {ι V W : Type*}
    (φ : ValueState ι V W) (b : Bool) (i : ι) (v : V) (w : W) (b' : Bool) :
    (tensorBool φ b).ofLp (i, v, (w, b')) = if b' = b then φ.ofLp (i, v, w) else 0 := by
  unfold tensorBool; rfl

/-- `tensorBool` sends `|i, v, w⟩` to `|i, v, (w, b)⟩`. -/
theorem tensorBool_ket {ι V W : Type*}
    [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (i : ι) (v : V) (w : W) (b : Bool) :
    tensorBool (ket (i, v, w)) b = ket (i, v, (w, b)) := by
  ext ⟨i', v', w', b'⟩
  simp only [tensorBool_apply, ket_apply, Prod.mk.injEq]
  by_cases hb : b' = b <;> simp [hb]

/-- `tensorBool` is linear in its first argument (addition). -/
theorem tensorBool_add {ι V W : Type*}
    (φ₁ φ₂ : ValueState ι V W) (b : Bool) :
    tensorBool (φ₁ + φ₂) b = tensorBool φ₁ b + tensorBool φ₂ b := by
  ext ⟨i, v, w, b'⟩
  simp only [tensorBool_apply, PiLp.add_apply]
  split_ifs <;> simp

/-- `tensorBool` is linear in its first argument (scalar multiplication). -/
theorem tensorBool_smul {ι V W : Type*}
    (c : ℂ) (φ : ValueState ι V W) (b : Bool) :
    tensorBool (c • φ) b = c • tensorBool φ b := by
  ext ⟨i, v, w, b'⟩
  simp only [tensorBool_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `tensorBool` preserves negation. -/
theorem tensorBool_neg {ι V W : Type*}
    (φ : ValueState ι V W) (b : Bool) :
    tensorBool (-φ) b = -tensorBool φ b := by
  ext ⟨i, v, w, b'⟩
  simp only [tensorBool_apply, PiLp.neg_apply]
  split_ifs <;> simp

/-- `fiberUnitary F` acts on `tensorBool φ b` as `tensorBool (F b φ) b`. -/
theorem fiberUnitary_tensorBool {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (F : Bool → ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W) (φ : ValueState ι V W) (b : Bool) :
    fiberUnitary F (tensorBool φ b) = tensorBool (F b φ) b := by
  ext ⟨i, v, w, b'⟩
  rw [fiberUnitary_apply, tensorBool_apply]
  by_cases hb : b' = b
  · subst hb
    have hslice : (WithLp.toLp 2 fun p : ι × V × W ↦
        (tensorBool φ b').ofLp (p.1, p.2.1, p.2.2, b')) = φ := by
      ext ⟨i', v', w'⟩; simp [tensorBool_apply]
    rw [hslice]; simp
  · have hzero : (WithLp.toLp 2 fun p : ι × V × W ↦
        (tensorBool φ b).ofLp (p.1, p.2.1, p.2.2, b')) = 0 := by
      ext ⟨i', v', w'⟩; simp [tensorBool_apply, hb]
    rw [hzero, map_zero]; simp [hb]

/-- Classically control an even-query program `P` on a `Bool` register without increasing the
query count (padding the `false` branch with `QProg.noopEven`). -/
noncomputable def QProg.ctrlBool {n M : ℕ} {W : Type*} [Fintype W]
    (P : QProg (Fin n × Fin n) (WeightBits M) W) (heven : Even P.queries) :
    QProg (Fin n × Fin n) (WeightBits M) (W × Bool) :=
  QProg.controlled P.queries
    (fun b : Bool ↦ if b then P else QProg.noopEven n M (P.queries / 2))
    (fun b ↦ by
      cases b with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, QProg.queries_noopEven]
        rcases heven with ⟨k, hk⟩
        omega)

@[simp] theorem QProg.queries_ctrlBool {n M : ℕ} {W : Type*} [Fintype W]
    (P : QProg (Fin n × Fin n) (WeightBits M) W) (heven : Even P.queries) :
    (QProg.ctrlBool P heven).queries = P.queries := by
  rw [QProg.ctrlBool, QProg.queries_controlled]

/-- `QProg.ctrlBool P` acts identically on the `false` control fiber. -/
theorem QProg.eval_ctrlBool_false {n M : ℕ} {W : Type*} [Fintype W]
    (P : QProg (Fin n × Fin n) (WeightBits M) W) (heven : Even P.queries)
    (A : Fin n × Fin n → Fin M) (φ : ValueState (Fin n × Fin n) (WeightBits M) W) :
    (QProg.ctrlBool P heven).eval (weightOracleStep M) A (tensorBool φ false) =
      tensorBool φ false := by
  rw [QProg.ctrlBool, QProg.eval_controlled, fiberUnitary_tensorBool]
  simp only [Bool.false_eq_true, ↓reduceIte, QProg.eval_noopEven, LinearIsometryEquiv.coe_refl,
    id_eq]

/-- `QProg.ctrlBool P` applies `P.eval` on the `true` control fiber. -/
theorem QProg.eval_ctrlBool_true {n M : ℕ} {W : Type*} [Fintype W]
    (P : QProg (Fin n × Fin n) (WeightBits M) W) (heven : Even P.queries)
    (A : Fin n × Fin n → Fin M) (φ : ValueState (Fin n × Fin n) (WeightBits M) W) :
    (QProg.ctrlBool P heven).eval (weightOracleStep M) A (tensorBool φ true) =
      tensorBool (P.eval (weightOracleStep M) A φ) true := by
  rw [QProg.ctrlBool, QProg.eval_controlled, fiberUnitary_tensorBool]
  simp only [↓reduceIte]

private noncomputable def boolHadamardFun {ι V W : Type*}
    (ψ : ValueState ι V (W × Bool)) : ValueState ι V (W × Bool) :=
  WithLp.toLp 2 fun p ↦
    let a := ψ.ofLp (p.1, p.2.1, (p.2.2.1, false))
    let b := ψ.ofLp (p.1, p.2.1, (p.2.2.1, true))
    ((Real.sqrt 2 : ℂ)⁻¹) * (if p.2.2.2 then a - b else a + b)

private theorem boolHadamardFun_invol {ι V W : Type*}
    (ψ : ValueState ι V (W × Bool)) : boolHadamardFun (boolHadamardFun ψ) = ψ := by
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  ext ⟨i, v, w, b⟩
  simp only [boolHadamardFun, Bool.false_eq_true, ↓reduceIte]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h : (Real.sqrt 2 : ℂ)⁻¹ *
        ((Real.sqrt 2 : ℂ)⁻¹ * (ψ.ofLp (i, v, w, false) + ψ.ofLp (i, v, w, true)) +
         (Real.sqrt 2 : ℂ)⁻¹ * (ψ.ofLp (i, v, w, false) - ψ.ofLp (i, v, w, true))) =
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (2 * ψ.ofLp (i, v, w, false)) := by ring
    rw [h, hs2]; ring
  | true =>
    simp only [↓reduceIte]
    have h : (Real.sqrt 2 : ℂ)⁻¹ *
        ((Real.sqrt 2 : ℂ)⁻¹ * (ψ.ofLp (i, v, w, false) + ψ.ofLp (i, v, w, true)) -
         (Real.sqrt 2 : ℂ)⁻¹ * (ψ.ofLp (i, v, w, false) - ψ.ofLp (i, v, w, true))) =
        ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * (2 * ψ.ofLp (i, v, w, true)) := by ring
    rw [h, hs2]; ring

/-- Hadamard gate `H` acting on the trailing `Bool` ancilla qubit of `ValueState ι V (W × Bool)`. -/
noncomputable def boolHadamard {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W] :
    ValueState ι V (W × Bool) ≃ₗᵢ[ℂ] ValueState ι V (W × Bool) where
  toFun := boolHadamardFun
  invFun := boolHadamardFun
  left_inv := boolHadamardFun_invol
  right_inv := boolHadamardFun_invol
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, w, b⟩; simp only [boolHadamardFun, PiLp.add_apply]
    cases b <;> simp <;> ring
  map_smul' c ψ := by
    ext ⟨i, v, w, b⟩; simp only [boolHadamardFun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases b <;> simp <;> ring
  norm_map' ψ := by
    have hsq : ‖boolHadamardFun ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let e : (ι × V × (W × Bool)) ≃ ((ι × V × W) × Bool) :=
        { toFun := fun (i, v, w, b) ↦ ((i, v, w), b)
          invFun := fun ((i, v, w), b) ↦ (i, v, w, b)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      conv_lhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      conv_rhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases p with ⟨i, v, w⟩
      rw [Fintype.sum_bool, Fintype.sum_bool]
      simp only [e, Equiv.coe_fn_symm_mk, boolHadamardFun, Bool.false_eq_true, ↓reduceIte,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      set a := ψ.ofLp (i, v, w, false)
      set b := ψ.ofLp (i, v, w, true)
      have hpar : ‖a - b‖ ^ 2 + ‖a + b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
        have h := parallelogram_law_with_norm ℂ a b
        linarith only [h, show ‖a + b‖ * ‖a + b‖ = ‖a + b‖ ^ 2 by ring,
          show ‖a - b‖ * ‖a - b‖ = ‖a - b‖ ^ 2 by ring,
          show ‖a‖ * ‖a‖ = ‖a‖ ^ 2 by ring, show ‖b‖ * ‖b‖ = ‖b‖ ^ 2 by ring]
      linarith only [hpar]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `boolHadamard` maps `|φ, false⟩` to `(|φ, false⟩ + |φ, true⟩) / √2`. -/
theorem boolHadamard_tensorBool_false {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (φ : ValueState ι V W) :
    boolHadamard (tensorBool φ false) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (tensorBool φ false + tensorBool φ true) := by
  ext ⟨i, v, w, b⟩
  change (boolHadamardFun (tensorBool φ false)).ofLp (i, v, w, b) = _
  cases b <;> simp [boolHadamardFun, tensorBool_apply]

/-- `boolHadamard` maps `|φ, true⟩` to `(|φ, false⟩ - |φ, true⟩) / √2`. -/
theorem boolHadamard_tensorBool_true {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (φ : ValueState ι V W) :
    boolHadamard (tensorBool φ true) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (tensorBool φ false - tensorBool φ true) := by
  ext ⟨i, v, w, b⟩
  change (boolHadamardFun (tensorBool φ true)).ofLp (i, v, w, b) = _
  cases b <;> simp [boolHadamardFun, tensorBool_apply]

/-- Convert an even-query `±1` phase oracle `P` into a bit-flip on a trailing `Bool` ancilla via
`H ∘ ctrlBool(P) ∘ H`, using the exact same number of queries `P.queries`. -/
noncomputable def QProg.phaseToBitFlip {n M : ℕ} {W : Type*} [Fintype W]
    (P : QProg (Fin n × Fin n) (WeightBits M) W) (heven : Even P.queries) :
    QProg (Fin n × Fin n) (WeightBits M) (W × Bool) :=
  (QProg.ofUnitary boolHadamard).comp
    ((QProg.ctrlBool P heven).comp (QProg.ofUnitary boolHadamard))

@[simp] theorem QProg.queries_phaseToBitFlip {n M : ℕ} {W : Type*} [Fintype W]
    (P : QProg (Fin n × Fin n) (WeightBits M) W) (heven : Even P.queries) :
    (QProg.phaseToBitFlip P heven).queries = P.queries := by
  simp [QProg.phaseToBitFlip]

/-- On an eigenvector `φ` with `P φ = φ`, `phaseToBitFlip P` leaves the `Bool` ancilla unchanged. -/
theorem QProg.eval_phaseToBitFlip_pos {n M : ℕ} {W : Type*} [Fintype W]
    (P : QProg (Fin n × Fin n) (WeightBits M) W) (heven : Even P.queries)
    (A : Fin n × Fin n → Fin M) (φ : ValueState (Fin n × Fin n) (WeightBits M) W)
    (hφ : P.eval (weightOracleStep M) A φ = φ) (b : Bool) :
    (QProg.phaseToBitFlip P heven).eval (weightOracleStep M) A (tensorBool φ b) =
      tensorBool φ b := by
  rw [QProg.phaseToBitFlip, QProg.eval_comp, QProg.eval_comp, QProg.eval_ofUnitary,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  have h1 : (QProg.ctrlBool P heven).eval (weightOracleStep M) A
      (boolHadamard (tensorBool φ b)) = boolHadamard (tensorBool φ b) := by
    cases b with
    | false =>
      rw [boolHadamard_tensorBool_false, map_smul, map_add, QProg.eval_ctrlBool_false,
        QProg.eval_ctrlBool_true, hφ]
    | true =>
      rw [boolHadamard_tensorBool_true, map_smul, map_sub, QProg.eval_ctrlBool_false,
        QProg.eval_ctrlBool_true, hφ]
  rw [h1]
  exact boolHadamardFun_invol (tensorBool φ b)

/-- On an eigenvector `φ` with `P φ = -φ`, `phaseToBitFlip P` flips the `Bool` ancilla
`b ↦ !b`. -/
theorem QProg.eval_phaseToBitFlip_neg {n M : ℕ} {W : Type*} [Fintype W]
    (P : QProg (Fin n × Fin n) (WeightBits M) W) (heven : Even P.queries)
    (A : Fin n × Fin n → Fin M) (φ : ValueState (Fin n × Fin n) (WeightBits M) W)
    (hφ : P.eval (weightOracleStep M) A φ = -φ) (b : Bool) :
    (QProg.phaseToBitFlip P heven).eval (weightOracleStep M) A (tensorBool φ b) =
      tensorBool φ (!b) := by
  rw [QProg.phaseToBitFlip, QProg.eval_comp, QProg.eval_comp, QProg.eval_ofUnitary,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  cases b with
  | false =>
    rw [boolHadamard_tensorBool_false, map_smul, map_add, QProg.eval_ctrlBool_false,
      QProg.eval_ctrlBool_true, hφ, tensorBool_neg, ← sub_eq_add_neg,
      ← boolHadamard_tensorBool_true]
    exact boolHadamardFun_invol (tensorBool φ true)
  | true =>
    rw [boolHadamard_tensorBool_true, map_smul, map_sub, QProg.eval_ctrlBool_false,
      QProg.eval_ctrlBool_true, hφ, tensorBool_neg, sub_neg_eq_add,
      ← boolHadamard_tensorBool_false]
    exact boolHadamardFun_invol (tensorBool φ false)

/-! ### 2. Exact Uncomputation (`conjExact`) and Long Exact Amplification (`longBoost`) -/

/-- Exact uncomputation `A† ∘ O ∘ A`, making `2 * A.queries + O.queries` queries. -/
noncomputable def QProg.conjExact {n M : ℕ} {W : Type*} [Fintype W]
    (A O : QProg (Fin n × Fin n) (WeightBits M) W) :
    QProg (Fin n × Fin n) (WeightBits M) W :=
  A.symm.comp (O.comp A)

@[simp] theorem QProg.queries_conjExact {n M : ℕ} {W : Type*} [Fintype W]
    (A O : QProg (Fin n × Fin n) (WeightBits M) W) :
    (QProg.conjExact A O).queries = 2 * A.queries + O.queries := by
  simp only [QProg.conjExact, QProg.queries_comp, QProg.queries_symm]; ring

/-- If `O` multiplies `A φ` by scalar `c`, then `A† ∘ O ∘ A` multiplies `φ` by `c`. -/
theorem QProg.eval_conjExact_eigen {n M : ℕ} {W : Type*} [Fintype W]
    (A O : QProg (Fin n × Fin n) (WeightBits M) W) (A_w : Fin n × Fin n → Fin M)
    (φ : ValueState (Fin n × Fin n) (WeightBits M) W) (c : ℂ)
    (hO : O.eval (weightOracleStep M) A_w (A.eval (weightOracleStep M) A_w φ) =
      c • A.eval (weightOracleStep M) A_w φ) :
    (QProg.conjExact A O).eval (weightOracleStep M) A_w φ = c • φ := by
  rw [QProg.conjExact, QProg.eval_comp, QProg.eval_comp,
    QProg.eval_symm A (weightOracleStep M) (weightOracleStep_symm M) A_w,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hO, map_smul,
    LinearIsometryEquiv.symm_apply_apply]

/-- One Long exact-search amplification step `U ∘ S₀ ∘ U† ∘ O_M`. -/
noncomputable def QProg.longStep {n M : ℕ} {W : Type*} [Fintype W]
    (U O_M : QProg (Fin n × Fin n) (WeightBits M) W)
    (S₀ : ValueState (Fin n × Fin n) (WeightBits M) W ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) W) :
    QProg (Fin n × Fin n) (WeightBits M) W :=
  U.comp ((QProg.ofUnitary S₀).comp (U.symm.comp O_M))

/-- `k`-iteration Long exact amplitude amplification `(U ∘ S₀ ∘ U† ∘ O_M)^k ∘ U` (Lemma 2). -/
noncomputable def QProg.longBoost {n M : ℕ} {W : Type*} [Fintype W]
    (U O_M : QProg (Fin n × Fin n) (WeightBits M) W)
    (S₀ : ValueState (Fin n × Fin n) (WeightBits M) W ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) W) (k : ℕ) :
    QProg (Fin n × Fin n) (WeightBits M) W :=
  ((QProg.longStep U O_M S₀).pow k).comp U

@[simp] theorem QProg.queries_longBoost {n M : ℕ} {W : Type*} [Fintype W]
    (U O_M : QProg (Fin n × Fin n) (WeightBits M) W)
    (S₀ : ValueState (Fin n × Fin n) (WeightBits M) W ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) W) (k : ℕ) :
    (QProg.longBoost U O_M S₀ k).queries =
      (2 * k + 1) * U.queries + k * O_M.queries := by
  simp only [QProg.longBoost, QProg.longStep, QProg.queries_comp, QProg.queries_pow,
    QProg.queries_ofUnitary, QProg.queries_symm]
  ring

private theorem conj_initPhaseShift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (V : E ≃ₗᵢ[ℂ] E) {φ₀ : E} (hφ₀ : ‖φ₀‖ = 1) (β : ℝ) (x : E) :
    V (initPhaseShift φ₀ β (V.symm x)) = initPhaseShift (V φ₀) β x := by
  have hVφ : ‖V φ₀‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hφ₀]
  rw [initPhaseShift_span_singleton hφ₀ β, initPhaseShift_span_singleton hVφ β,
    map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]
  have h1 := V.inner_map_map φ₀ (V.symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  rw [h1]

private theorem mem_of_norm_inner_ketTarget_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {MSub : Submodule ℂ E} {ψ₀ w : E}
    (hpos : 0 < ‖MSub.starProjection ψ₀‖) (hw : ‖w‖ = 1)
    (hinner : ‖⟪ketTarget MSub ψ₀, w⟫_ℂ‖ = 1) :
    w ∈ MSub := by
  set u := ketTarget MSub ψ₀
  have hu : ‖u‖ = 1 := norm_ketTarget hpos
  have hu_mem : u ∈ MSub := ketTarget_mem MSub ψ₀
  have hdiff_sq : ‖w - ⟪u, w⟫_ℂ • u‖ ^ 2 = 0 := by
    have horth : ⟪⟪u, w⟫_ℂ • u, w - ⟪u, w⟫_ℂ • u⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_self_eq_norm_sq_to_K, hu]
      simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one]; ring
    have hsum : ⟪u, w⟫_ℂ • u + (w - ⟪u, w⟫_ℂ • u) = w := by abel
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hsum, hw, norm_smul, hu, hinner] at hpyth
    nlinarith only [hpyth, show ‖w - ⟪u, w⟫_ℂ • u‖ * ‖w - ⟪u, w⟫_ℂ • u‖ =
      ‖w - ⟪u, w⟫_ℂ • u‖ ^ 2 by ring]
  have hw_eq : w = ⟪u, w⟫_ℂ • u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  rw [hw_eq]
  exact Submodule.smul_mem MSub _ hu_mem

/-- **Exact amplification on a marked fiber (via Lemma 2, `long_exact_search`)**:
If `U φ₀ ∈ V_post`, `MSub ≤ V_post`, `O_M` acts on `V_post` as `markedPhaseShift MSub α`,
`S₀ = initPhaseShift φ₀ (-α)`, and `sin(π / (4k + 2)) = p sin(α / 2)` where
`p = ‖MSub.starProjection (U φ₀)‖ > 0`, then `longBoost` maps `φ₀` into `MSub` with exact
norm `1`. -/
theorem QProg.eval_longBoost_exact {n M : ℕ} {W : Type*} [Fintype W]
    (U O_M : QProg (Fin n × Fin n) (WeightBits M) W) (A_w : Fin n × Fin n → Fin M)
    (V_post MSub : Submodule ℂ (ValueState (Fin n × Fin n) (WeightBits M) W))
    (φ₀ : ValueState (Fin n × Fin n) (WeightBits M) W) (hφ₀ : ‖φ₀‖ = 1)
    (hψ₀_mem : U.eval (weightOracleStep M) A_w φ₀ ∈ V_post) (hM_le : MSub ≤ V_post)
    {k : ℕ} {α : ℝ}
    (hO_M : ∀ x ∈ V_post, O_M.eval (weightOracleStep M) A_w x = markedPhaseShift MSub α x)
    (hpos : 0 < ‖MSub.starProjection (U.eval (weightOracleStep M) A_w φ₀)‖)
    (hα : Real.sin (Real.pi / (4 * k + 2)) =
      ‖MSub.starProjection (U.eval (weightOracleStep M) A_w φ₀)‖ * Real.sin (α / 2)) :
    (QProg.longBoost U O_M (initPhaseShift φ₀ (-α)) k).eval (weightOracleStep M) A_w φ₀ ∈ MSub ∧
    ‖(QProg.longBoost U O_M (initPhaseShift φ₀ (-α)) k).eval (weightOracleStep M) A_w φ₀‖ = 1 := by
  set V := U.eval (weightOracleStep M) A_w
  set ψ₀ := V φ₀
  have hψ₀ : ‖ψ₀‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hφ₀]
  set Step := (QProg.longStep U O_M (initPhaseShift φ₀ (-α))).eval (weightOracleStep M) A_w
  have hstep_eq : ∀ x ∈ V_post,
      Step x = genGrover MSub ψ₀ α (-α) x ∧ Step x ∈ V_post := by
    intro x hx
    have hS : Step x =
        V (initPhaseShift φ₀ (-α) (V.symm (O_M.eval (weightOracleStep M) A_w x))) := by
      dsimp only [Step]
      rw [QProg.longStep, QProg.eval_comp, QProg.eval_comp, QProg.eval_comp, QProg.eval_ofUnitary,
        QProg.eval_symm U (weightOracleStep M) (weightOracleStep_symm M) A_w]
      simp only [LinearIsometryEquiv.trans_apply, V]
    rw [hS, hO_M x hx, conj_initPhaseShift V hφ₀ (-α)]
    refine ⟨rfl, ?_⟩
    have hm1 : markedPhaseShift MSub α x ∈ V_post := by
      rw [markedPhaseShift_apply]
      exact Submodule.add_mem _ hx
        (Submodule.smul_mem _ _ (hM_le (Submodule.starProjection_apply_mem MSub x)))
    rw [initPhaseShift_span_singleton hψ₀ (-α)]
    exact Submodule.add_mem _ hm1 (Submodule.smul_mem _ _ hψ₀_mem)
  have hiter : ∀ m : ℕ, Step^[m] ψ₀ = (genGrover MSub ψ₀ α (-α))^[m] ψ₀ ∧ Step^[m] ψ₀ ∈ V_post := by
    intro m; induction m with
    | zero => exact ⟨rfl, hψ₀_mem⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      obtain ⟨heq, hmem⟩ := hstep_eq (Step^[m] ψ₀) ih.2
      exact ⟨by rw [heq, ih.1], hmem⟩
  have heval :
      (QProg.longBoost U O_M (initPhaseShift φ₀ (-α)) k).eval (weightOracleStep M) A_w φ₀ =
        (genGrover MSub ψ₀ α (-α))^[k] ψ₀ := by
    rw [QProg.longBoost, QProg.eval_comp, LinearIsometryEquiv.trans_apply, QProg.eval_pow_apply]
    exact (hiter k).1
  have hnorm :
      ‖(QProg.longBoost U O_M (initPhaseShift φ₀ (-α)) k).eval
          (weightOracleStep M) A_w φ₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hφ₀]
  have hlam : 0 < ‖MSub.starProjection ψ₀‖ ^ 2 := by positivity
  have hα' : Real.sin (Real.pi / (4 * k + 2)) =
      Real.sqrt (‖MSub.starProjection ψ₀‖ ^ 2) * Real.sin (α / 2) := by
    rwa [Real.sqrt_sq hpos.le]
  have hlong := long_exact_search hψ₀ hlam hα'
  rw [← heval] at hlong
  exact ⟨mem_of_norm_inner_ketTarget_eq_one hpos hnorm hlong, hnorm⟩

/-- **Preservation on an unmarked fiber**: if `U φ₀ ∈ V_post` and `O_M` acts as the identity on
`V_post`, then `longBoost` keeps `φ₀` inside `V_post`. -/
theorem QProg.eval_longBoost_unmarked {n M : ℕ} {W : Type*} [Fintype W]
    (U O_M : QProg (Fin n × Fin n) (WeightBits M) W) (A_w : Fin n × Fin n → Fin M)
    (V_post : Submodule ℂ (ValueState (Fin n × Fin n) (WeightBits M) W))
    (φ₀ : ValueState (Fin n × Fin n) (WeightBits M) W) (hφ₀ : ‖φ₀‖ = 1)
    (hψ₀_mem : U.eval (weightOracleStep M) A_w φ₀ ∈ V_post)
    (k : ℕ) (α : ℝ)
    (hO_id : ∀ x ∈ V_post, O_M.eval (weightOracleStep M) A_w x = x) :
    (QProg.longBoost U O_M (initPhaseShift φ₀ (-α)) k).eval
        (weightOracleStep M) A_w φ₀ ∈ V_post := by
  set V := U.eval (weightOracleStep M) A_w
  set ψ₀ := V φ₀
  have hψ₀ : ‖ψ₀‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hφ₀]
  set Step := (QProg.longStep U O_M (initPhaseShift φ₀ (-α))).eval (weightOracleStep M) A_w
  have hstep : ∀ x ∈ V_post, Step x ∈ V_post := fun x hx ↦ by
    have hS : Step x =
        V (initPhaseShift φ₀ (-α) (V.symm (O_M.eval (weightOracleStep M) A_w x))) := by
      dsimp only [Step]
      rw [QProg.longStep, QProg.eval_comp, QProg.eval_comp, QProg.eval_comp, QProg.eval_ofUnitary,
        QProg.eval_symm U (weightOracleStep M) (weightOracleStep_symm M) A_w]
      simp only [LinearIsometryEquiv.trans_apply, V]
    rw [hS, hO_id x hx, conj_initPhaseShift V hφ₀ (-α), initPhaseShift_span_singleton hψ₀ (-α)]
    exact Submodule.add_mem _ hx (Submodule.smul_mem _ _ hψ₀_mem)
  rw [QProg.longBoost, QProg.eval_comp, LinearIsometryEquiv.trans_apply, QProg.eval_pow_apply]
  have hiter : ∀ m : ℕ, Step^[m] ψ₀ ∈ V_post := fun m ↦ by
    induction m with
    | zero => exact hψ₀_mem
    | succ m ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  exact hiter k

/-! ### 3. Long Phase Angle, Diagonal Phase Unitaries, and Deterministic Readout -/

/-- Exact Long phase angle `α = 2 arcsin(sin(π / (4k + 2)) / p)` for Lemma 2. -/
noncomputable def longAlpha (p : ℝ) (k : ℕ) : ℝ :=
  2 * Real.arcsin (Real.sin (Real.pi / (4 * (k : ℝ) + 2)) / p)

/-- Whenever `0 < p` and `sin(π / (4k + 2)) ≤ p`, `longAlpha p k` solves Lemma 2's phase equation
`sin(π / (4k + 2)) = p * sin(α / 2)`. -/
theorem sin_eq_mul_sin_longAlpha {p : ℝ} {k : ℕ} (hp : 0 < p)
    (hle : Real.sin (Real.pi / (4 * (k : ℝ) + 2)) ≤ p) :
    Real.sin (Real.pi / (4 * (k : ℝ) + 2)) = p * Real.sin (longAlpha p k / 2) := by
  have hden : (0 : ℝ) < 4 * (k : ℝ) + 2 := by positivity
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (4 * (k : ℝ) + 2)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hden.le)
      (by rw [div_le_iff₀ hden]; nlinarith [Real.pi_pos])
  have harg_nn : 0 ≤ Real.sin (Real.pi / (4 * (k : ℝ) + 2)) / p := div_nonneg hsin_nn hp.le
  have harg_le : Real.sin (Real.pi / (4 * (k : ℝ) + 2)) / p ≤ 1 := (div_le_one hp).mpr hle
  rw [longAlpha, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.sin_arcsin (by linarith) harg_le, mul_div_cancel₀ _ hp.ne']

/-- Diagonal phase unitary multiplying every basis state `|(i, v, w)⟩` with `P w` by `e^{iθ}`. -/
noncomputable def diagPhaseUnitary {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (P : W → Prop) [DecidablePred P] (θ : ℝ) :
    ValueState ι V W ≃ₗᵢ[ℂ] ValueState ι V W where
  toFun ψ := WithLp.toLp 2 fun p ↦
    (if P p.2.2 then Complex.exp (Complex.I * (θ : ℂ)) else 1) * ψ.ofLp p
  invFun ψ := WithLp.toLp 2 fun p ↦
    (if P p.2.2 then Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) else 1) * ψ.ofLp p
  left_inv ψ := by
    ext p; dsimp only
    by_cases h : P p.2.2
    · simp only [h, ↓reduceIte, ← mul_assoc, ← Complex.exp_add]
      have hz : Complex.I * ((-θ : ℝ) : ℂ) + Complex.I * (θ : ℂ) = 0 := by push_cast; ring
      rw [hz, Complex.exp_zero, one_mul]
    · simp [h]
  right_inv ψ := by
    ext p; dsimp only
    by_cases h : P p.2.2
    · simp only [h, ↓reduceIte, ← mul_assoc, ← Complex.exp_add]
      have hz : Complex.I * (θ : ℂ) + Complex.I * ((-θ : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [hz, Complex.exp_zero, one_mul]
    · simp [h]
  map_add' ψ₁ ψ₂ := by ext p; simp [mul_add]
  map_smul' c ψ := by ext p; simp [mul_left_comm]
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : ι × V × W ↦
        (if P p.2.2 then Complex.exp (Complex.I * (θ : ℂ)) else 1) * ψ.ofLp p)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h : P p.2.2
      · simp only [h, ↓reduceIte, norm_mul]
        have he : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
        rw [he, one_mul]
      · simp [h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Action of `diagPhaseUnitary` on a computational basis ket. -/
theorem diagPhaseUnitary_ket {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq ι] [DecidableEq V] [DecidableEq W]
    (P : W → Prop) [DecidablePred P] (θ : ℝ) (i : ι) (v : V) (w : W) :
    diagPhaseUnitary P θ (ket (i, v, w)) =
      (if P w then Complex.exp (Complex.I * (θ : ℂ)) else 1) • ket (i, v, w) := by
  ext ⟨i', v', w'⟩
  change (if P w' then Complex.exp (Complex.I * (θ : ℂ)) else 1) *
      (ket (i, v, w)).ofLp (i', v', w') = _
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, Prod.mk.injEq]
  by_cases h : i' = i ∧ v' = v ∧ w' = w
  · rcases h with ⟨rfl, rfl, rfl⟩; simp
  · simp [h]

/-- Coordinatewise subspace of states supported on `{ p : P p.2.2 }`. -/
@[expose] def diagSubspace {ι V W : Type*}
    (P : W → Prop) : Submodule ℂ (ValueState ι V W) where
  carrier := { ψ | ∀ p, ¬ P p.2.2 → ψ.ofLp p = 0 }
  add_mem' ha hb p hp := by simp [ha p hp, hb p hp]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha p hp := by simp [ha p hp]

/-- `diagPhaseUnitary P θ` agrees identically with `markedPhaseShift (diagSubspace P) θ`. -/
theorem diagPhaseUnitary_eq_markedPhaseShift {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (P : W → Prop) [DecidablePred P] (θ : ℝ) (ψ : ValueState ι V W) :
    diagPhaseUnitary P θ ψ = markedPhaseShift (diagSubspace P) θ ψ := by
  set ψP : ValueState ι V W := WithLp.toLp 2 fun p ↦ if P p.2.2 then ψ.ofLp p else 0
  set ψQ : ValueState ι V W := WithLp.toLp 2 fun p ↦ if P p.2.2 then 0 else ψ.ofLp p
  have hsplit : ψ = ψP + ψQ := by
    ext p; simp only [PiLp.add_apply, ψP, ψQ]; split_ifs <;> simp
  have hmem : ψP ∈ diagSubspace P := fun p hp ↦ by simp [ψP, hp]
  have horth : ψQ ∈ (diagSubspace P)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : P p.2.2
    · simp [ψQ, hp]
    · simp [hu p hp]
  rw [hsplit, map_add, map_add, markedPhaseShift_of_mem _ hmem,
    markedPhaseShift_of_mem_orthogonal _ horth]
  ext p
  change (if P p.2.2 then Complex.exp (Complex.I * (θ : ℂ)) else 1) * (ψP.ofLp p) +
      (if P p.2.2 then Complex.exp (Complex.I * (θ : ℂ)) else 1) * (ψQ.ofLp p) = _
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ψP, ψQ]
  by_cases hp : P p.2.2 <;> simp [hp]

/-! ### 4. Universal Unit-Vector Unitary and Deterministic Readout -/

private noncomputable def unitPhaseOf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u v : E) : ℂ :=
  if ⟪u, v⟫_ℂ = 0 then 1 else -(star ⟪u, v⟫_ℂ / (‖⟪u, v⟫_ℂ‖ : ℂ))

private theorem unitPhaseOf_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u v : E) : ‖unitPhaseOf u v‖ = 1 := by
  unfold unitPhaseOf
  split_ifs with hc
  · simp
  · have hpos : (0 : ℝ) < ‖⟪u, v⟫_ℂ‖ := norm_pos_iff.mpr hc
    rw [norm_neg, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_self hpos.ne']

private theorem unitPhaseOf_mul_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (u v : E) :
    unitPhaseOf u v * ⟪u, v⟫_ℂ = -((‖⟪u, v⟫_ℂ‖ : ℝ) : ℂ) := by
  unfold unitPhaseOf
  split_ifs with hc
  · simp [hc]
  · have hpos : (0 : ℝ) < ‖⟪u, v⟫_ℂ‖ := norm_pos_iff.mpr hc
    have hne : ((‖⟪u, v⟫_ℂ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hmul : star ⟪u, v⟫_ℂ * ⟪u, v⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul']
    rw [neg_mul, div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀ _ hne]

private noncomputable def scalarUnitEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ω : ℂ) (hω : ‖ω‖ = 1) : E ≃ₗᵢ[ℂ] E where
  toFun x := ω • x
  invFun x := star ω • x
  left_inv x := by
    dsimp only; rw [smul_smul, Complex.star_def, Complex.conj_mul', hω]; simp
  right_inv x := by
    dsimp only; rw [smul_smul, Complex.star_def, Complex.mul_conj', hω]; simp
  map_add' x y := smul_add ω x y
  map_smul' c x := smul_comm ω c x
  norm_map' x := by change ‖ω • x‖ = ‖x‖; rw [norm_smul, hω, one_mul]

/-- Universal Householder unitary mapping any unit vector `u` to any unit vector `v` in a
finite-dimensional complex Hilbert space. -/
noncomputable def unitaryMapUnit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (u v : E) : E ≃ₗᵢ[ℂ] E :=
  let ω := unitPhaseOf u v
  (phaseShift (ℂ ∙ (u - ω • v)) Real.pi).trans
    (scalarUnitEquiv (star ω) (by rw [norm_star, unitPhaseOf_norm]))

/-- `unitaryMapUnit u v` maps `u` identically to `v` whenever `‖u‖ = 1` and `‖v‖ = 1`. -/
theorem unitaryMapUnit_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    unitaryMapUnit u v u = v := by
  set ω := unitPhaseOf u v
  have hω : ‖ω‖ = 1 := unitPhaseOf_norm u v
  have hωc : ω * ⟪u, v⟫_ℂ = -((‖⟪u, v⟫_ℂ‖ : ℝ) : ℂ) := unitPhaseOf_mul_inner u v
  set w : E := u - ω • v
  have huu : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]; simp [Complex.coe_algebraMap]
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]; simp [Complex.coe_algebraMap]
  have hω_sq : (starRingEnd ℂ) ω * ω = 1 := by
    rw [Complex.conj_mul', hω]; simp
  have hwu : ⟪w, u⟫_ℂ = 1 + ((‖⟪u, v⟫_ℂ‖ : ℝ) : ℂ) := by
    rw [inner_sub_left, huu, inner_smul_left]
    have hvu : ⟪v, u⟫_ℂ = (starRingEnd ℂ) ⟪u, v⟫_ℂ := (inner_conj_symm v u).symm
    rw [hvu, ← map_mul, hωc, map_neg, Complex.conj_ofReal]
    ring
  have hww : ⟪w, w⟫_ℂ = 2 * (1 + ((‖⟪u, v⟫_ℂ‖ : ℝ) : ℂ)) := by
    rw [inner_sub_right, hwu, inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hvv, mul_one, hωc, hω_sq]
    ring
  have hwnorm_pos : 0 < ‖w‖ := by
    have hsq : (‖w‖ ^ 2 : ℝ) = 2 * (1 + ‖⟪u, v⟫_ℂ‖) := by
      have hC : ((‖w‖ ^ 2 : ℝ) : ℂ) = 2 * (1 + ((‖⟪u, v⟫_ℂ‖ : ℝ) : ℂ)) := by
        rw [← hww, inner_self_eq_norm_sq_to_K]; simp [Complex.coe_algebraMap]
      exact_mod_cast hC
    have hpos2 : 0 < ‖w‖ ^ 2 := by linarith [norm_nonneg ⟪u, v⟫_ℂ]
    exact norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, zero_pow (by norm_num)] at hpos2; linarith
  set w' : E := ((‖w‖ : ℂ)⁻¹) • w
  have hw' : ‖w'‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hwnorm_pos.le,
      inv_mul_cancel₀ hwnorm_pos.ne']
  have hspan : (ℂ ∙ w) = (ℂ ∙ w') := by
    have hne : ((‖w‖ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hwnorm_pos.ne')
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hne) w).symm
  have hph : phaseShift (ℂ ∙ w) Real.pi u = ω • v := by
    rw [hspan, phaseShift_span_singleton hw' Real.pi]
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hexp]
    have hcoeff : (((-1 : ℂ) - 1) * ⟪w', u⟫_ℂ) • w' = -w := by
      simp only [w', inner_smul_left, smul_smul, map_inv₀, Complex.conj_ofReal]
      have hden : ((‖w‖ : ℂ)⁻¹ * (‖w‖ : ℂ)⁻¹) = (2 * (1 + ((‖⟪u, v⟫_ℂ‖ : ℝ) : ℂ)))⁻¹ := by
        rw [← mul_inv, ← sq, ← hww, inner_self_eq_norm_sq_to_K]
        simp [Complex.coe_algebraMap]
      have h1p : (1 + ((‖⟪u, v⟫_ℂ‖ : ℝ) : ℂ)) ≠ 0 := by
        have : (0 : ℝ) < 1 + ‖⟪u, v⟫_ℂ‖ := by linarith [norm_nonneg ⟪u, v⟫_ℂ]
        exact_mod_cast this.ne'
      have hval : ((-1 : ℂ) - 1) * ((‖w‖ : ℂ)⁻¹ * ⟪w, u⟫_ℂ) * (‖w‖ : ℂ)⁻¹ = -1 := by
        have hre : ((-1 : ℂ) - 1) * ((‖w‖ : ℂ)⁻¹ * ⟪w, u⟫_ℂ) * (‖w‖ : ℂ)⁻¹ =
            (-2) * ⟪w, u⟫_ℂ * ((‖w‖ : ℂ)⁻¹ * (‖w‖ : ℂ)⁻¹) := by ring
        rw [hre, hden, hwu, mul_inv]
        have h2ne : (2 : ℂ) ≠ 0 := by norm_num
        field_simp [h2ne, h1p]
      rw [hval, neg_one_smul]
    rw [hcoeff]; simp [w]
  rw [unitaryMapUnit, LinearIsometryEquiv.trans_apply]
  change (scalarUnitEquiv (star ω) _) (phaseShift (ℂ ∙ w) Real.pi u) = v
  rw [hph]
  change star ω • (ω • v) = v
  rw [smul_smul, Complex.star_def, hω_sq, one_smul]

/-- Lift a unitary on `EuclideanSpace ℂ A` to `ValueState ι V (A × B)` acting identically on
`(ι, V, B)`. -/
noncomputable def liftWalkUnitary {ι V A B : Type*} [Fintype ι] [Fintype V] [Fintype A] [Fintype B]
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A) :
    ValueState ι V (A × B) ≃ₗᵢ[ℂ] ValueState ι V (A × B) :=
  let e : (ι × V × (A × B)) ≃ ((ι × V × B) × A) :=
    { toFun := fun (i, v, a, b) ↦ ((i, v, b), a)
      invFun := fun ((i, v, b), a) ↦ (i, v, a, b)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let iso1 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let curry :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sigmaEquivProd (ι × V × B) A).symm).trans
      (LinearIsometryEquiv.piLpCurry ℂ 2 (fun _ : ι × V × B ↦ fun _ : A ↦ ℂ))
  (iso1.trans curry).trans
    ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : ι × V × B ↦ U).trans (iso1.trans curry).symm)

/-- Action of `liftWalkUnitary U` on `∑ a, φ a • ket (i, v, a, b)` with fixed `(i, v, b)`. -/
theorem liftWalkUnitary_ket_sum {ι V A B : Type*} [Fintype ι] [Fintype V] [Fintype A]
    [Fintype B] [DecidableEq ι] [DecidableEq V] [DecidableEq A] [DecidableEq B]
    (U : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A)
    (i : ι) (v : V) (b : B) (φ : EuclideanSpace ℂ A) :
    liftWalkUnitary U (∑ a : A, φ a • ket (i, v, a, b)) =
      ∑ a : A, (U φ) a • ket (i, v, a, b) := by
  ext ⟨i', v', a', b'⟩
  change (U (WithLp.toLp 2 fun a : A ↦
      (∑ x : A, φ x • ket (i, v, x, b)).ofLp (i', v', a, b'))).ofLp a' = _
  conv_rhs => rw [WithLp.ofLp_sum, Finset.sum_apply]
  by_cases h : i' = i ∧ v' = v ∧ b' = b
  · rcases h with ⟨rfl, rfl, rfl⟩
    have hslice : (WithLp.toLp 2 fun a : A ↦
        (∑ x : A, φ x • ket (i', v', x, b')).ofLp (i', v', a, b')) = φ := by
      ext a; dsimp only; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
      · simp [ket_apply]
      · intro x _ hxa; simp [ket_apply, hxa.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hslice, Finset.sum_eq_single a']
    · simp [ket_apply]
    · intro x _ hxa; simp [ket_apply, hxa.symm]
    · intro ha; exact absurd (Finset.mem_univ a') ha
  · have hzero : (WithLp.toLp 2 fun a : A ↦
        (∑ x : A, φ x • ket (i, v, x, b)).ofLp (i', v', a, b')) = 0 := by
      ext a; dsimp only; rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, Prod.mk.injEq]
      have hne : ¬ (i' = i ∧ v' = v ∧ a = x ∧ b' = b) := fun ⟨h1, h2, _, h4⟩ ↦ h ⟨h1, h2, h4⟩
      simp [hne]
    rw [hzero, map_zero]
    symm; refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, Prod.mk.injEq]
    have hne : ¬ (i' = i ∧ v' = v ∧ a' = x ∧ b' = b) := fun ⟨h1, h2, _, h4⟩ ↦ h ⟨h1, h2, h4⟩
    simp [hne]

/-- If `S = span (range g)` has generators `g f` supported inside fibers `fiber a = f` of
`fiber : A → F`, and `d : A → B` depends only on `fiber a`, then `liftWalkUnitary (phaseShift S θ)`
commutes with attaching `a ↦ d a`. -/
theorem liftWalkUnitary_phaseShift_fiber {ι V A B F : Type*} [Fintype ι] [Fintype V]
    [Fintype A] [Fintype B] [Finite F]
    [DecidableEq ι] [DecidableEq V] [DecidableEq A] [DecidableEq B]
    (fiber : A → F) (g : F → EuclideanSpace ℂ A)
    (hg : ∀ f a, fiber a ≠ f → g f a = 0)
    (d : A → B) (hd : ∀ a₁ a₂, fiber a₁ = fiber a₂ → d a₁ = d a₂)
    (θ : ℝ) (i : ι) (v : V) (φ : EuclideanSpace ℂ A) :
    let S : Submodule ℂ (EuclideanSpace ℂ A) := Submodule.span ℂ (Set.range g)
    liftWalkUnitary (phaseShift S θ) (∑ a : A, φ a • ket (i, v, a, d a)) =
      ∑ a : A, (phaseShift S θ φ) a • ket (i, v, a, d a) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  intro S
  have hfiber_pres : ∀ (f₀ : F) (ψ : EuclideanSpace ℂ A),
      (∀ a, fiber a ≠ f₀ → ψ a = 0) →
      ∀ a, fiber a ≠ f₀ → (phaseShift S θ ψ) a = 0 := by
    intro f₀ ψ hψ a ha
    have hproj_supp : ∀ x, fiber x ≠ f₀ → (S.starProjection ψ : EuclideanSpace ℂ A) x = 0 := by
      by_cases hg0 : g f₀ = 0
      · have horth : ψ ∈ Sᗮ := by
          rw [Submodule.mem_orthogonal]; intro u hu
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
            (fun c _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hu
          rintro _ ⟨f, rfl⟩
          by_cases hff : f = f₀
          · subst hff; rw [hg0, inner_zero_left]
          · rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun y _ ↦ ?_
            by_cases hy : fiber y = f₀
            · rw [hg f y (by rw [hy]; exact Ne.symm hff)]; simp
            · rw [hψ y hy]; simp
        have hzero : S.starProjection ψ = 0 :=
          LinearMap.mem_ker.mp ((Submodule.ker_starProjection S).symm ▸ horth)
        intro x _; rw [hzero]; rfl
      · set u := ((‖g f₀‖ : ℂ)⁻¹) • g f₀
        have hgn : 0 < ‖g f₀‖ := norm_pos_iff.mpr hg0
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hgn.le,
            inv_mul_cancel₀ hgn.ne']
        have hu_mem : u ∈ S := Submodule.smul_mem S _ (Submodule.subset_span ⟨f₀, rfl⟩)
        have hdiff_orth : ψ - ⟪u, ψ⟫_ℂ • u ∈ Sᗮ := by
          rw [Submodule.mem_orthogonal]; intro w hw
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
            (fun c _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hw
          rintro _ ⟨f, rfl⟩
          by_cases hff : f = f₀
          · subst hff
            have hgf : g f = (‖g f‖ : ℂ) • u := by
              simp only [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hgn.ne'),
                one_smul]
            rw [hgf, inner_smul_left, inner_sub_right, inner_smul_right,
              inner_self_eq_norm_sq_to_K, hu_norm]
            simp [Complex.coe_algebraMap]
          · rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun y _ ↦ ?_
            by_cases hy : fiber y = f₀
            · rw [hg f y (by rw [hy]; exact Ne.symm hff)]; simp
            · have hu0 : u y = 0 := by simp [u, hg f₀ y hy]
              simp [hψ y hy, hu0]
        have hstar : (S.starProjection ψ : EuclideanSpace ℂ A) = ⟪u, ψ⟫_ℂ • u := by
          have hker : S.starProjection (ψ - ⟪u, ψ⟫_ℂ • u) = 0 :=
            LinearMap.mem_ker.mp ((Submodule.ker_starProjection S).symm ▸ hdiff_orth)
          conv_lhs => rw [show ψ = ⟪u, ψ⟫_ℂ • u + (ψ - ⟪u, ψ⟫_ℂ • u) by abel]
          rw [map_add, Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem S _ hu_mem),
            hker, add_zero]
        intro x hx; rw [hstar]; simp [u, hg f₀ x hx]
    rw [phaseShift_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, hψ a ha, hproj_supp a ha, smul_zero, add_zero]
  have hfiber_eq : ∀ f₀ : F,
      let ψ : EuclideanSpace ℂ A := WithLp.toLp 2 fun a ↦ if fiber a = f₀ then φ a else 0
      liftWalkUnitary (phaseShift S θ) (∑ a : A, ψ a • ket (i, v, a, d a)) =
        ∑ a : A, (phaseShift S θ ψ) a • ket (i, v, a, d a) := by
    intro f₀ ψ
    have hψ_supp : ∀ a, fiber a ≠ f₀ → ψ a = 0 := fun a ha ↦ by simp [ψ, ha]
    by_cases hnon : ∃ a₀ : A, fiber a₀ = f₀
    · obtain ⟨a₀, ha₀⟩ := hnon
      have hL : (∑ a : A, ψ a • ket (i, v, a, d a)) = ∑ a : A, ψ a • ket (i, v, a, d a₀) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : fiber a = f₀
        · rw [hd a a₀ (ha.trans ha₀.symm)]
        · simp [hψ_supp a ha]
      rw [hL, liftWalkUnitary_ket_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : fiber a = f₀
      · rw [hd a a₀ (ha.trans ha₀.symm)]
      · simp [hfiber_pres f₀ ψ hψ_supp a ha]
    · have hψ0 : ψ = 0 := by
        ext a; simp only [ψ, PiLp.zero_apply]
        split_ifs with ha
        · exact absurd ⟨a, ha⟩ hnon
        · rfl
      simp [hψ0]
  have hφ_sum : φ = ∑ f₀ : F, WithLp.toLp 2 fun a : A ↦ if fiber a = f₀ then φ a else 0 := by
    ext a; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (fiber a)]
    · simp
    · intro f _ hf; simp [hf.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_L : (∑ a : A, φ a • ket (i, v, a, d a)) =
      ∑ f₀ : F, ∑ a : A, (WithLp.toLp 2 fun x : A ↦ if fiber x = f₀ then φ x else 0) a •
        ket (i, v, a, d a) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (fiber a)]
    · simp
    · intro f _ hf; simp [hf.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_R : (∑ a : A, (phaseShift S θ φ) a • ket (i, v, a, d a)) =
      ∑ f₀ : F, ∑ a : A, (phaseShift S θ
        (WithLp.toLp 2 fun x : A ↦ if fiber x = f₀ then φ x else 0)) a • ket (i, v, a, d a) := by
    conv_lhs => rw [hφ_sum, map_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_smul]
  rw [hsum_L, hsum_R, map_sum]
  exact Finset.sum_congr rfl fun f₀ _ ↦ hfiber_eq f₀

/-- If every computational basis state `p` in the support of a unit state `ψ` decodes to `b₀`
under `out`, then measuring `ψ` and reading out `out` returns `PMF.pure b₀` with certainty. -/
theorem measureOut_eq_pure_of_support {ι β : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (out : ι → β) (b₀ : β)
    (hsupp : ∀ p : ι, ψ.ofLp p ≠ 0 → out p = b₀) :
    measureOut ψ hψ out = PMF.pure b₀ := by
  classical
  ext b
  rw [measureOut_apply, PMF.pure_apply]
  by_cases hb : b = b₀
  · subst hb
    simp only [↓reduceIte]
    have hsum_eq :
        (∑ a : ι, if b = out a then Cslib.Quantum.measure ψ hψ a else 0) =
          ∑ a : ι, Cslib.Quantum.measure ψ hψ a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h0 : ψ.ofLp a = 0
      · have hm : Cslib.Quantum.measure ψ hψ a = 0 := by simp [Cslib.Quantum.measure, h0]
        simp [hm]
      · simp [(hsupp a h0).symm]
    have htsum := (Cslib.Quantum.measure ψ hψ).tsum_coe
    rw [tsum_fintype] at htsum
    convert hsum_eq.trans htsum
  · simp only [hb, ↓reduceIte]
    have hzero :
        (∑ a : ι, if b = out a then Cslib.Quantum.measure ψ hψ a else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases h0 : ψ.ofLp a = 0
      · have hm : Cslib.Quantum.measure ψ hψ a = 0 := by simp [Cslib.Quantum.measure, h0]
        simp [hm]
      · have hout : b ≠ out a := by rw [hsupp a h0]; exact hb
        simp [hout]
    convert hzero

end Papers.arxiv_2309_13268
