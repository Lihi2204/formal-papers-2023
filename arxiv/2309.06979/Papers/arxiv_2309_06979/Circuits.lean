module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eran Malach, "Auto-Regressive Next-Token
   Predictors are Universal Learners", arXiv:2309.06979, https://arxiv.org/abs/2309.06979.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.OnlineToBatch
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Perceptron
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2309_06979.Learnability
import Cslib.Computability.Circuit.Complexity
import CslibFrontier.Computability.Circuit.Boolean.Threshold
import CslibFrontier.Computability.Circuit.Boolean.Unbounded
import CslibFrontier.Computability.Circuit.MapOp
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Threshold Circuits and Turing Universality of Linear AR Predictors

Formalizes Section 3.2 (Definition 3.7, Theorem 3.8 / `thm:boolean_circuit`, and Corollary 3.9)
of Eran Malach, *"Auto-Regressive Next-Token Predictors are Universal Learners"*
(`arXiv:2309.06979`).

Linear threshold circuits are modeled directly via `Cslib`'s canonical weighted threshold circuit
carrier `Cslib.Circuits.Circuit Cslib.Circuits.Boolean.WeightedThreshold.signature n 1` under
`Cslib.Circuits.Boolean.WeightedThreshold.interpretation`.

## Main definitions

- `deMorganToWeightedThreshold`: meaning-preserving signature homomorphism embedding De Morgan
  Boolean circuits gate-for-gate into linear threshold circuits.
- `bitBiasFeature`, `LargeMarginClass`, `perceptronStepLearner`, `perceptronARLearner`:
  explicit margin-separated feature map and Perceptron online-to-batch AR learner.

## Main results

- `oneHotEmbedding_linearIndependent`: the canonical one-hot embedding of `Bool` into `ℝ²` is
  linearly independent.
- `exists_linearPredictor_eq_ltf`: every linear threshold function on `{0, 1}^{n+t}` (`n ≥ 1`)
  is realized by a linear next-token predictor `h_W ∈ H^Lin_t` for any linearly independent token
  embedding `ψ`.
- `theorem_boolean_circuit`, `theorem_boolean_circuit_oneHot`: Theorem 3.8
  (`thm:boolean_circuit`, `main.tex:820-823`, proof `main.tex:1078-1080`): every Boolean function
  computed by a linear threshold circuit with at most `T` gates (`T ≥ 1`) is computed by a linear
  AR function `h ∈ H^Lin` in `T` steps.
- `turing_computable_by_linearAR`: any function computable by a multi-tape Turing machine in
  time `t(n)` is computed on length-`n` inputs by a linear AR function in
  `O((n + t n)^2)` steps.
- `corollary_turing_computable_linear_ar_learnable`: Corollary 3.9 (`main.tex:829-831`, also
  formalizing Theorem 1.1 / `thm:informal`, `main.tex:684-687`): proper linear AR learnability
  from polynomial-length CoT sequences and polynomial sample complexity.
- `corollary_turing_computable_perceptron_ar_learnable`: constructive Perceptron online-to-batch
  AR learnability of every Turing-computable function via Novikoff's mistake bound.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2309_06979

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MachineLearning.PACLearning
open Cslib.MachineLearning.OnlineLearning.MistakeBound

/-! ### Linearly Independent Embeddings and Realizing Linear Threshold Functions -/

section LinearThresholdRealization

/-- The canonical one-hot embedding `Bool → (Fin 2 → ℝ)` is linearly independent over `ℝ`. -/
theorem oneHotEmbedding_linearIndependent : LinearIndependent ℝ oneHotEmbedding := by
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have h0 : (∑ a : Bool, g a • oneHotEmbedding a) 0 = 0 := congrFun hg 0
  have h1 : (∑ a : Bool, g a • oneHotEmbedding a) 1 = 0 := congrFun hg 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_bool,
    oneHotEmbedding_false_zero, oneHotEmbedding_true_zero, oneHotEmbedding_false_one,
    oneHotEmbedding_true_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
  cases b
  · exact h0
  · exact h1

/-- Any linearly independent embedding `ψ : Bool → (Fin d → ℝ)` admits a dual vector realizing any
prescribed target values `(α, β)` on `(false, true)`. -/
theorem exists_dual_vector_of_linearIndependent {d : ℕ} {ψ : Bool → Fin d → ℝ}
    (hψ : LinearIndependent ℝ ψ) (target : Bool → ℝ) :
    ∃ u : Fin d → ℝ, ∀ b : Bool, ∑ j : Fin d, u j * ψ b j = target b := by
  let B := Module.Basis.span hψ
  let f : Submodule.span ℝ (Set.range ψ) →ₗ[ℝ] ℝ := B.constr ℝ target
  obtain ⟨g, hg⟩ := f.exists_extend
  refine ⟨fun j ↦ g (Pi.single j 1), fun b ↦ ?_⟩
  have hdecomp : ∑ j : Fin d, ψ b j • Pi.single j (1 : ℝ) = ψ b := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∑ j : Fin d, g (Pi.single j 1) * ψ b j = g (ψ b) := by
    calc ∑ j : Fin d, g (Pi.single j 1) * ψ b j
        = ∑ j : Fin d, ψ b j * g (Pi.single j 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = g (∑ j : Fin d, ψ b j • Pi.single j 1) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul]
      _ = g (ψ b) := by rw [hdecomp]
  rw [hsum]
  have hmem : ψ b ∈ Submodule.span ℝ (Set.range ψ) := Submodule.subset_span ⟨b, rfl⟩
  have hgb : g (ψ b) = f ⟨ψ b, hmem⟩ :=
    congrArg (fun L : Submodule.span ℝ (Set.range ψ) →ₗ[ℝ] ℝ ↦ L ⟨ψ b, hmem⟩) hg
  rw [hgb]
  have hBb : B b = ⟨ψ b, hmem⟩ := by
    ext k
    simp [B, Module.Basis.span_apply]
  rw [← hBb]
  exact B.constr_basis ℝ target b

/-- **Linear threshold functions are linear next-token predictors** (`main.tex:825, 1079`):
for `n ≥ 1` and any linearly independent embedding `ψ : Bool → ℝ^d`, every linear threshold
function `(x, z) ↦ 1_{θ ≤ ∑ wx_i x_i + ∑ wz_k z_k}` lies in `LinearPredictorClass ψ n t`. -/
theorem exists_linearPredictor_eq_ltf {d n t : ℕ} (hn : 1 ≤ n) {ψ : Bool → Fin d → ℝ}
    (hψ : LinearIndependent ℝ ψ) (wx : Fin n → ℝ) (wz : Fin t → ℝ) (θ : ℝ) :
    ∃ W : Bool → Fin d → Fin (n + t) → ℝ,
      ∀ (x : Fin n → Bool) (z : Fin t → Bool),
        linearPredictor ψ W (x, z) =
          decide (θ ≤ (∑ i : Fin n, wx i * (x i).toNat) + ∑ k : Fin t, wz k * (z k).toNat) := by
  obtain ⟨uBit, huBit⟩ := exists_dual_vector_of_linearIndependent hψ (fun b ↦ (b.toNat : ℝ))
  obtain ⟨uConst, huConst⟩ := exists_dual_vector_of_linearIndependent hψ (fun _ ↦ 1)
  have hnpos : 0 < n := Nat.pos_of_ne_zero (by omega)
  let i₀ : Fin (n + t) := Fin.castAdd t ⟨0, hnpos⟩
  let W : Bool → Fin d → Fin (n + t) → ℝ := fun tok j idx ↦
    if tok then
      (if h : idx.val < n then wx ⟨idx.val, h⟩ * uBit j
       else wz ⟨idx.val - n, by omega⟩ * uBit j) -
      if idx = i₀ then θ * uConst j else 0
    else
      0
  refine ⟨W, fun x z ↦ ?_⟩
  rw [linearPredictor_apply, argmaxToken_bool_eq_decide]
  have hfalse : linearScore ψ W false x z = 0 := by
    simp [linearScore_eq, W]
  have htrue : linearScore ψ W true x z =
      ((∑ i : Fin n, wx i * (x i).toNat) + ∑ k : Fin t, wz k * (z k).toNat) - θ := by
    rw [linearScore_eq, Finset.sum_comm]
    have hterm : ∀ idx : Fin (n + t),
        ∑ j : Fin d, W true j idx * ψ (Fin.append x z idx) j =
          (if h : idx.val < n then wx ⟨idx.val, h⟩ * ((x ⟨idx.val, h⟩).toNat : ℝ)
           else wz ⟨idx.val - n, by omega⟩ * ((z ⟨idx.val - n, by omega⟩).toNat : ℝ)) -
          if idx = i₀ then θ else 0 := by
      intro idx
      simp only [W, ite_true, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · by_cases h : idx.val < n
        · simp only [h, dite_true]
          have happ : Fin.append x z idx = x ⟨idx.val, h⟩ := by
            have hcast : idx = Fin.castAdd t ⟨idx.val, h⟩ := Fin.ext rfl
            calc Fin.append x z idx
                = Fin.append x z (Fin.castAdd t ⟨idx.val, h⟩) := congrArg (Fin.append x z) hcast
              _ = x ⟨idx.val, h⟩ := Fin.append_left x z _
          rw [happ]
          calc ∑ j : Fin d, wx ⟨idx.val, h⟩ * uBit j * ψ (x ⟨idx.val, h⟩) j
              = wx ⟨idx.val, h⟩ * ∑ j : Fin d, uBit j * ψ (x ⟨idx.val, h⟩) j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = wx ⟨idx.val, h⟩ * (x ⟨idx.val, h⟩).toNat := by rw [huBit]
        · simp only [h, dite_false]
          have happ : Fin.append x z idx = z ⟨idx.val - n, by omega⟩ := by
            have hcast : idx = Fin.natAdd n ⟨idx.val - n, by omega⟩ := Fin.ext (by simp; omega)
            calc Fin.append x z idx
                = Fin.append x z (Fin.natAdd n ⟨idx.val - n, by omega⟩) :=
                  congrArg (Fin.append x z) hcast
              _ = z ⟨idx.val - n, by omega⟩ := Fin.append_right x z _
          rw [happ]
          calc ∑ j : Fin d, wz ⟨idx.val - n, by omega⟩ * uBit j *
                ψ (z ⟨idx.val - n, by omega⟩) j
              = wz ⟨idx.val - n, by omega⟩ *
                ∑ j : Fin d, uBit j * ψ (z ⟨idx.val - n, by omega⟩) j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = wz ⟨idx.val - n, by omega⟩ * (z ⟨idx.val - n, by omega⟩).toNat := by rw [huBit]
      · by_cases hi : idx = i₀
        · simp only [hi, ite_true]
          calc ∑ j : Fin d, θ * uConst j * ψ (Fin.append x z i₀) j
              = θ * ∑ j : Fin d, uConst j * ψ (Fin.append x z i₀) j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = θ := by rw [huConst, mul_one]
        · simp [hi]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.val_castAdd, i.isLt]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
  rw [hfalse, htrue]
  congr 1
  exact propext (by constructor <;> intro h <;> linarith)

/-- Realizing a single input coordinate projection `x i` as a linear next-token predictor. -/
private theorem exists_linearPredictor_input {d n t : ℕ} (hn : 1 ≤ n) {ψ : Bool → Fin d → ℝ}
    (hψ : LinearIndependent ℝ ψ) (i : Fin n) :
    (fun p : (Fin n → Bool) × (Fin t → Bool) ↦ p.1 i) ∈ LinearPredictorClass ψ n t := by
  obtain ⟨W, hW⟩ := exists_linearPredictor_eq_ltf (t := t) hn hψ
    (fun j ↦ if j = i then 1 else 0) (fun _ ↦ 0) 1
  refine mem_linearPredictorClass.mpr ⟨W, funext fun ⟨x, z⟩ ↦ ?_⟩
  rw [hW x z]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero, add_zero]
  cases x i <;> norm_num

/-- Realizing a previous generated token projection `z k` as a linear next-token predictor. -/
private theorem exists_linearPredictor_prev {d n t : ℕ} (hn : 1 ≤ n) {ψ : Bool → Fin d → ℝ}
    (hψ : LinearIndependent ℝ ψ) (k : Fin t) :
    (fun p : (Fin n → Bool) × (Fin t → Bool) ↦ p.2 k) ∈ LinearPredictorClass ψ n t := by
  obtain ⟨W, hW⟩ := exists_linearPredictor_eq_ltf (t := t) hn hψ
    (fun _ ↦ 0) (fun j ↦ if j = k then 1 else 0) 1
  refine mem_linearPredictorClass.mpr ⟨W, funext fun ⟨x, z⟩ ↦ ?_⟩
  rw [hW x z]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  cases z k <;> norm_num

/-- Helper: evaluating `arAssembleInf stepFn` on `(x, arRollout (arAssembleInf stepFn) x k)`
evaluates `stepFn k` on the vector of elements of `arRollout`. -/
private theorem arAssembleInf_eval_arRollout {n : ℕ}
    (stepFn : ∀ t : ℕ, (Fin n → Bool) × (Fin t → Bool) → Bool) (x : Fin n → Bool) (k : ℕ) :
    arAssembleInf stepFn (x, arRollout (arAssembleInf stepFn) x k) =
      stepFn k (x, fun j : Fin k ↦
        (arRollout (arAssembleInf stepFn) x k)[j.val]'(by
          rw [length_arRollout]; exact j.isLt)) := by
  let h := arAssembleInf stepFn
  let zVec : Fin k → Bool := fun j ↦
    (arRollout h x k)[j.val]'(by rw [length_arRollout]; exact j.isLt)
  have hofFn : List.ofFn zVec = arRollout h x k :=
    List.ext_getElem (by simp [length_arRollout]) fun j hj _ ↦ by simp [zVec]
  calc h (x, arRollout h x k)
      = h (x, List.ofFn zVec) := by rw [hofFn]
    _ = arRestrict h k (x, zVec) := (arRestrict_apply h k x zVec).symm
    _ = stepFn k (x, zVec) := congrFun (arRestrict_arAssembleInf stepFn k) (x, zVec)

end LinearThresholdRealization

/-! ### Theorem 3.8 (`thm:boolean_circuit`) -/

section TheoremBooleanCircuit

/-- **Theorem 3.8 (`thm:boolean_circuit`, `main.tex:820-823`, proof `main.tex:1078-1080`)**:
if `f : {0, 1}^n → {0, 1}` (`n ≥ 1`) is computed by a linear threshold circuit `c` with at most
`T` gates (`T ≥ 1`), then `f` is computed in `T` auto-regressive steps by a linear AR function
`h ∈ LinearARClass ψ n` for any linearly independent embedding `ψ : Bool → ℝ^d`. -/
theorem theorem_boolean_circuit {d n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    {ψ : Bool → Fin d → ℝ} (hψ : LinearIndependent ℝ ψ)
    {f : BitString n → Bool}
    (c : Circuit WeightedThreshold.signature n 1)
    (hsize : c.size ≤ T)
    (hcomp : c.Computes WeightedThreshold.interpretation (single f)) :
    ∃ h ∈ LinearARClass ψ n, ARComputes h T f := by
  cases hout : c.outputs 0 with
  | input i =>
    let stepFn : ∀ t : ℕ, (Fin n → Bool) × (Fin t → Bool) → Bool := fun _ p ↦ p.1 i
    refine ⟨arAssembleInf stepFn, ?_, ?_⟩
    · refine mem_linearARClass.mpr fun t ↦ ?_
      rw [arRestrict_arAssembleInf]
      exact exists_linearPredictor_input hn hψ i
    · rw [arComputes_iff]
      intro x
      have hfx : f x = x i := by
        have hc := congrFun (hcomp x) 0
        rw [single, Circuit.eval, Function.comp_apply, hout, Program.trace_input] at hc
        exact hc.symm
      rw [hfx, arOutput_eq, arAssembleInf_eval_arRollout]
  | gate gOut =>
    have hgOut_lt : gOut.val < T := lt_of_lt_of_le gOut.isLt hsize
    let stepFn : ∀ t : ℕ, (Fin n → Bool) × (Fin t → Bool) → Bool := fun t p ↦
      if ht : t ≤ gOut.val then
        let gate : Fin c.size := ⟨t, lt_of_le_of_lt ht gOut.isLt⟩
        decide ((c.program.lines gate).op.threshold ≤
          (∑ i : Fin n, WeightedThreshold.inputWeight c.program gate i * (p.1 i).toNat) +
          ∑ k : Fin t,
            WeightedThreshold.gateWeight c.program gate
              ⟨k.val, lt_trans k.isLt (lt_of_le_of_lt ht gOut.isLt)⟩ * (p.2 k).toNat)
      else
        p.2 ⟨gOut.val, by omega⟩
    let h : ARFunction Bool n := arAssembleInf stepFn
    refine ⟨h, ?_, ?_⟩
    · refine mem_linearARClass.mpr fun t ↦ ?_
      rw [arRestrict_arAssembleInf]
      by_cases ht : t ≤ gOut.val
      · let gate : Fin c.size := ⟨t, lt_of_le_of_lt ht gOut.isLt⟩
        obtain ⟨W, hW⟩ := exists_linearPredictor_eq_ltf (t := t) hn hψ
          (WeightedThreshold.inputWeight c.program gate)
          (fun k : Fin t ↦ WeightedThreshold.gateWeight c.program gate
            ⟨k.val, lt_trans k.isLt (lt_of_le_of_lt ht gOut.isLt)⟩)
          (c.program.lines gate).op.threshold
        refine mem_linearPredictorClass.mpr ⟨W, funext fun ⟨x, z⟩ ↦ ?_⟩
        rw [hW x z]
        simp [stepFn, ht, gate]
      · have hcopy := exists_linearPredictor_prev (t := t) hn hψ ⟨gOut.val, by omega⟩
        convert hcopy using 1
        ext ⟨x, z⟩
        simp [stepFn, ht]
    · have hroll : ∀ (x : Fin n → Bool) (t : ℕ) (ht : t ≤ gOut.val + 1),
          ∀ (k : ℕ) (hk : k < t),
            (arRollout h x t)[k]'(by rw [length_arRollout]; exact hk) =
              c.program.eval WeightedThreshold.interpretation x ⟨k, by omega⟩ := by
        intro x t
        induction t with
        | zero => intro _ k hk; omega
        | succ t ih =>
          intro ht k hk
          have hprev := ih (Nat.le_of_succ_le ht)
          have ht_le : t ≤ gOut.val := Nat.le_of_succ_le_succ ht
          by_cases hkt : k < t
          · rw [getElem_arRollout_succ_lt h x t k hkt]
            exact hprev k hkt
          · have hkeq : k = t := by omega
            subst hkeq
            rw [getElem_arRollout_succ_self h x k]
            dsimp only [h]
            rw [arAssembleInf_eval_arRollout]
            let gate : Fin c.size := ⟨k, lt_of_le_of_lt ht_le gOut.isLt⟩
            simp only [stepFn, ht_le, dite_true]
            rw [WeightedThreshold.eval_gate_eq c.program x gate]
            congr 2
            have hsum_eq :
                (∑ j : Fin k, WeightedThreshold.gateWeight c.program gate
                    ⟨j.val, lt_trans j.isLt gate.isLt⟩ *
                    ((arRollout h x k)[j.val]'(by rw [length_arRollout]; exact j.isLt)).toNat) =
                ∑ j : Fin c.size, WeightedThreshold.gateWeight c.program gate j *
                    (c.program.eval WeightedThreshold.interpretation x j).toNat := by
              have hfilter :
                  ∑ j : Fin c.size, WeightedThreshold.gateWeight c.program gate j *
                    (c.program.eval WeightedThreshold.interpretation x j).toNat =
                  ∑ j ∈ Finset.univ.filter (fun j : Fin c.size ↦ j.val < k),
                    WeightedThreshold.gateWeight c.program gate j *
                    (c.program.eval WeightedThreshold.interpretation x j).toNat := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
                have hge : gate ≤ j := hj
                rw [WeightedThreshold.gateWeight_eq_zero_of_le c.program gate j hge, zero_mul]
              rw [hfilter]
              refine Finset.sum_bij (fun (j : Fin k) _ ↦ (⟨j.val, lt_trans j.isLt gate.isLt⟩ :
                Fin c.size)) ?_ ?_ ?_ ?_
              · intro j _
                simp [j.isLt]
              · intro j₁ _ j₂ _ heq
                exact Fin.ext (Fin.mk.inj heq)
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩
              · intro j _
                rw [hprev j.val j.isLt]
            rw [hsum_eq]
      have hstable : ∀ (x : Fin n → Bool) (t : ℕ) (ht : gOut.val + 1 ≤ t),
          (arRollout h x t)[gOut.val]'(by rw [length_arRollout]; omega) =
            c.program.eval WeightedThreshold.interpretation x gOut := by
        intro x t ht
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases hgt : gOut.val + 1 ≤ t
          · rw [getElem_arRollout_succ_lt h x t gOut.val (by omega)]
            exact ih hgt
          · have heq : t = gOut.val := by omega
            subst heq
            exact hroll x (gOut.val + 1) le_rfl gOut.val (Nat.lt_succ_self _)
      rw [arComputes_iff]
      intro x
      have hfx : f x = c.program.eval WeightedThreshold.interpretation x gOut := by
        have hc := congrFun (hcomp x) 0
        rw [single, Circuit.eval_of_output_eq_gate hout] at hc
        exact hc.symm
      rw [hfx, arOutput_eq]
      by_cases hEq : T - 1 = gOut.val
      · rw [hEq, ← getElem_arRollout_succ_self h x gOut.val]
        exact hroll x (gOut.val + 1) le_rfl gOut.val (Nat.lt_succ_self _)
      · have hgt : gOut.val + 1 ≤ T - 1 := by omega
        have hnotle : ¬ T - 1 ≤ gOut.val := by omega
        dsimp only [h]
        rw [arAssembleInf_eval_arRollout]
        simp only [stepFn, hnotle, dite_false]
        exact hstable x (T - 1) hgt

/-- Specialization of **Theorem 3.8 (`thm:boolean_circuit`)** to the canonical one-hot embedding
`oneHotEmbedding : Bool → ℝ²`. -/
theorem theorem_boolean_circuit_oneHot {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    {f : BitString n → Bool}
    (c : Circuit WeightedThreshold.signature n 1)
    (hsize : c.size ≤ T)
    (hcomp : c.Computes WeightedThreshold.interpretation (single f)) :
    ∃ h ∈ LinearARClass oneHotEmbedding n, ARComputes h T f :=
  theorem_boolean_circuit hn hT oneHotEmbedding_linearIndependent c hsize hcomp

end TheoremBooleanCircuit

/-! ### De Morgan Circuits to Linear Threshold Circuits and Turing Universality -/

section TuringUniversality

open Turing.MultiTapeTM

/-- Gate-for-gate signature homomorphism from the De Morgan Boolean basis (`const`, `not`, `and`,
`or`) into the real-weight linear threshold basis `WeightedThreshold.signature`. -/
def deMorganToWeightedThreshold :
    Cslib.Circuits.Boolean.signature.Hom WeightedThreshold.signature :=
  WeightedThreshold.ofThreshold.comp
    (Threshold.ofUnbounded.comp Unbounded.deMorganToUnbounded)

/-- `deMorganToWeightedThreshold` preserves Boolean semantics. -/
theorem preserves_deMorganToWeightedThreshold :
    deMorganToWeightedThreshold.Preserves
      Cslib.Circuits.Boolean.interpretation WeightedThreshold.interpretation :=
  WeightedThreshold.preserves_ofThreshold.comp
    (Threshold.preserves_ofUnbounded.comp Unbounded.preserves_deMorganToUnbounded)

/-- Every De Morgan Boolean circuit translates with identical gate count to a linear threshold
circuit computing the same function. -/
theorem exists_weightedThreshold_of_deMorgan {n m : ℕ}
    (c : Circuit Cslib.Circuits.Boolean.signature n m)
    {f : (Fin n → Bool) → Fin m → Bool}
    (hcomp : c.Computes Cslib.Circuits.Boolean.interpretation f) :
    ∃ c' : Circuit WeightedThreshold.signature n m,
      c'.size = c.size ∧ c'.Computes WeightedThreshold.interpretation f := by
  have : deMorganToWeightedThreshold.Preserves
      Cslib.Circuits.Boolean.interpretation WeightedThreshold.interpretation :=
    preserves_deMorganToWeightedThreshold
  exact ⟨c.mapOp deMorganToWeightedThreshold, Circuit.size_mapOp c, hcomp.mapOp⟩

/-- **Turing-computable functions are computed by polynomial-length linear AR predictors**
(`main.tex:827-828`): for any `f : List Bool → Bool` computable by a multi-tape Turing machine in
time `t(n)` and space `s(n)`, there is a constant `C` such that for every `n ≥ 1`, `f` restricted
to length-`n` bitstrings is computed by a linear AR function `h ∈ LinearARClass oneHotEmbedding n`
in `S = max 1 (C * (n + t n + 1)^2)` steps. -/
theorem turing_computable_by_linearAR {f : List Bool → Bool} {t s : ℕ → ℕ}
    (hf : ComputableInTimeAndSpaceOfLength f encBits encBool t s) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      let S := max 1 (C * (n + t n + 1) ^ 2)
      ∃ h ∈ LinearARClass oneHotEmbedding n,
        ARComputes h S (fun x : BitString n ↦ f (List.ofFn x)) := by
  obtain ⟨L, C, hL, hcomp⟩ := exists_complexity_slice_le_of_computableInTime hf
  refine ⟨C, fun n hn ↦ ?_⟩
  dsimp only
  obtain ⟨cBM, hcBM_comp, hcBM_size⟩ := exists_computes_size_eq_complexity
    (I := Cslib.Circuits.Boolean.interpretation) (f := single (L.slice n))
  obtain ⟨cLT, hcLT_size, hcLT_comp⟩ := exists_weightedThreshold_of_deMorgan cBM hcBM_comp
  have hslice : L.slice n = fun x : BitString n ↦ f (List.ofFn x) := by
    ext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    exact (hL (List.ofFn x)).symm
  rw [hslice] at hcLT_comp
  have hle : cLT.size ≤ max 1 (C * (n + t n + 1) ^ 2) :=
    le_trans (hcLT_size.trans_le (hcBM_size.le.trans (hcomp n))) (le_max_right _ _)
  exact theorem_boolean_circuit_oneHot hn (le_max_left 1 _) cLT hle hcLT_comp

/-- **Corollary 3.9 (`main.tex:829-831`) and formalization of Theorem 1.1 (`thm:informal`,
`main.tex:684-687`)**: for any function `f : List Bool → Bool` computable by a multi-tape Turing
machine in time `t(n)` and space `s(n)`, there exists a constant `C` such that for every input
length `n ≥ 1`, letting `S = max 1 (C * (n + t n + 1)^2)` (polynomial in `n + t(n)`), there
exists a linear AR target `h ∈ LinearARClass oneHotEmbedding n` computing `f` in `S` steps such
that for every input probability distribution `μX` on `{0, 1}^n` and every `ε, δ ∈ (0, 1)`,
training a proper linear AR learner on `m = ⌈vcSampleSize (2 * (n + S)) (ε / S) (δ / S)⌉₊`
i.i.d. CoT sequences from `μ = arRealizableMeasure h S μX` fails with probability at most `δ` to
return `ĥ ∈ LinearARClass oneHotEmbedding n` whose `S`-step rollout `ε`-approximates `f` w.r.t.
`μX`. -/
theorem corollary_turing_computable_linear_ar_learnable {f : List Bool → Bool} {t s : ℕ → ℕ}
    (hf : ComputableInTimeAndSpaceOfLength f encBits encBool t s) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      let S := max 1 (C * (n + t n + 1) ^ 2)
      ∃ h ∈ LinearARClass oneHotEmbedding n,
        ARComputes h S (fun x : BitString n ↦ f (List.ofFn x)) ∧
        ∀ (ε δ : Set.Ioo (0 : ℝ≥0) 1),
          let m := ⌈vcSampleSize (2 * (n + S))
            (divIoo ε (le_max_left 1 (C * (n + t n + 1) ^ 2))).val
            (divIoo δ (le_max_left 1 (C * (n + t n + 1) ^ 2))).val⌉₊
          ∃ A : ARLearner Bool n S m,
            (∀ sample, A sample ∈ LinearARClass oneHotEmbedding n) ∧
            ∀ (μX : Measure (BitString n)) [IsProbabilityMeasure μX],
              Measure.pi (fun _ : Fin m ↦ arRealizableMeasure h S μX)
                {sample | ¬ AREpsApproximates μX (ε.val : ℝ≥0∞) (A sample) S
                  (fun x : BitString n ↦ f (List.ofFn x))} ≤ (δ.val : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := turing_computable_by_linearAR hf
  refine ⟨C, fun n hn ↦ ?_⟩
  set S : ℕ := max 1 (C * (n + t n + 1) ^ 2)
  have hS : 1 ≤ S := le_max_left 1 _
  obtain ⟨h, hhLin, hhComp⟩ := hC n hn
  refine ⟨h, hhLin, hhComp, fun ε δ ↦ ?_⟩
  let m : ℕ := ⌈vcSampleSize (2 * (n + S)) (divIoo ε hS).val (divIoo δ hS).val⌉₊
  have hLearn : IsProperARLearnerFor S m ε δ (LinearARClass oneHotEmbedding n) :=
    isProperARLearnerFor_linearARClass_bool hS oneHotEmbedding (Nat.le_ceil _)
  obtain ⟨A, hAprop, hAerr⟩ := isProperARLearnerFor_iff.mp hLearn
  refine ⟨A, hAprop, fun μX _ ↦ ?_⟩
  have hprob := isProbabilityMeasure_arRealizableMeasure h S μX
  have hrealFun : IsARRealizableByFun S (arRealizableMeasure h S μX) h :=
    isARRealizableByFun_arRealizableMeasure h S μX
  have hreal : IsARRealizableBy S (arRealizableMeasure h S μX) (LinearARClass oneHotEmbedding n) :=
    isARRealizableBy_iff.mpr ⟨h, hhLin, hrealFun⟩
  have hfun_eq : arOutput h S = fun x : BitString n ↦ f (List.ofFn x) :=
    funext (arComputes_iff.mp hhComp)
  refine le_trans (measure_mono ?_) (hAerr (arRealizableMeasure h S μX) hreal)
  intro sample hnot
  simp only [Set.mem_ofPred_eq, arEpsApproximates_iff, not_le] at hnot ⊢
  have hmarg : (arRealizableMeasure h S μX).map Prod.fst = μX :=
    map_fst_arRealizableMeasure h S μX
  have hbound := measure_arOutput_ne_le_arError hS hrealFun (A sample)
  rw [hmarg, hfun_eq] at hbound
  exact lt_of_lt_of_le hnot hbound

end TuringUniversality

/-! ### Constructive Perceptron Online-to-Batch AR Learning of Turing-Computable Functions -/

section PerceptronLearning

open Turing.MultiTapeTM

/-- Bias-augmented binary feature map `(x, z) ↦ (x₀, …, x_{n-1}, z₀, …, z_{t-1}, 1)` in
`EuclideanSpace ℝ (Fin (n + t + 1))`. -/
noncomputable def bitBiasFeature {n t : ℕ} (p : (Fin n → Bool) × (Fin t → Bool)) :
    EuclideanSpace ℝ (Fin (n + t + 1)) :=
  WithLp.toLp 2 fun idx : Fin (n + t + 1) ↦
    if h : idx.val < n + t then
      ((Fin.append p.1 p.2 ⟨idx.val, h⟩).toNat : ℝ)
    else
      1

/-- Every bias-augmented binary feature vector has squared Euclidean norm at most `n + t + 1`. -/
theorem norm_bitBiasFeature_sq_le {n t : ℕ} (p : (Fin n → Bool) × (Fin t → Bool)) :
    ‖bitBiasFeature p‖ ^ 2 ≤ (n + t + 1 : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ idx : Fin (n + t + 1), ‖(bitBiasFeature p).ofLp idx‖ ^ 2 ≤ 1 := by
    intro idx
    simp only [bitBiasFeature, Real.norm_eq_abs, sq_abs]
    split_ifs with h
    · cases Fin.append p.1 p.2 ⟨idx.val, h⟩ <;> norm_num
    · norm_num
  calc ∑ idx : Fin (n + t + 1), ‖(bitBiasFeature p).ofLp idx‖ ^ 2
      ≤ ∑ _idx : Fin (n + t + 1), (1 : ℝ) := Finset.sum_le_sum fun idx _ ↦ hterm idx
    _ = (n + t + 1 : ℝ) := by simp

/-- The class of Boolean functions on `(Fin n → Bool) × (Fin t → Bool)` linearly separable in
`bitBiasFeature` with margin `1` and squared weight norm at most `25`. Every De Morgan gate
(and wire copy) belongs to this class. -/
def LargeMarginClass (n t : ℕ) : ConceptClass ((Fin n → Bool) × (Fin t → Bool)) Bool :=
  {g | ∃ u : EuclideanSpace ℝ (Fin (n + t + 1)),
    ‖u‖ ^ 2 ≤ 25 ∧ ∀ p, (1 : ℝ) ≤ signedLabel (g p) * ⟪u, bitBiasFeature p⟫}

/-- The online Perceptron learner pulled back along `bitBiasFeature`. -/
noncomputable def perceptronStepLearner (n t : ℕ) :
    OnlineLearner ((Fin n → Bool) × (Fin t → Bool)) Bool :=
  fun hist p ↦ perceptron (hist.map fun q ↦ (bitBiasFeature q.1, q.2)) (bitBiasFeature p)

/-- Explicit constructive AR learner applying the Perceptron online-to-batch majority vote
independently at each step `t < T`. -/
noncomputable def perceptronARLearner (n T m : ℕ) : ARLearner Bool n T m :=
  arProductLearner false fun t ↦ prefixMajority (perceptronStepLearner n t.val)

private theorem mistakesFrom_perceptronStepLearner (n t : ℕ)
    (h S : List (((Fin n → Bool) × (Fin t → Bool)) × Bool)) :
    mistakesFrom (perceptronStepLearner n t) h S =
      mistakesFrom (perceptron (E := EuclideanSpace ℝ (Fin (n + t + 1))))
        (h.map fun q ↦ (bitBiasFeature q.1, q.2))
        (S.map fun q ↦ (bitBiasFeature q.1, q.2)) := by
  induction S generalizing h with
  | nil => simp
  | cons q S ih =>
    rw [List.map_cons, mistakesFrom_cons, mistakesFrom_cons]
    have hstep := ih (h ++ [q])
    simp only [List.map_append, List.map_singleton] at hstep
    rw [hstep]
    rfl

/-- **Novikoff mistake bound for `perceptronStepLearner` on `LargeMarginClass n t`**:
the Perceptron makes at most `25 * (n + t + 1)` mistakes on any realizable sequence. -/
theorem mistakeBound_perceptronStepLearner_le (n t : ℕ) :
    mistakeBound (perceptronStepLearner n t) (LargeMarginClass n t) ≤
      ((25 * (n + t + 1) : ℕ) : ℕ∞) := by
  rw [mistakeBound_le_iff]
  intro S hS
  obtain ⟨g, ⟨u, huNorm, huMargin⟩, hgS⟩ := realizable_iff.mp hS
  let S' := S.map fun q ↦ (bitBiasFeature q.1, q.2)
  have hm : mistakes (perceptronStepLearner n t) S =
      mistakes (perceptron (E := EuclideanSpace ℝ (Fin (n + t + 1)))) S' := by
    simpa only [mistakes, List.map_nil] using mistakesFrom_perceptronStepLearner n t [] S
  rw [hm]
  have hnonneg : (0 : ℝ) ≤ (n + t + 1 : ℝ) := by positivity
  have hR : ∀ q ∈ S', ‖q.1‖ ≤ Real.sqrt (n + t + 1 : ℝ) := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    rw [Real.le_sqrt (norm_nonneg _) hnonneg]
    exact norm_bitBiasFeature_sq_le p.1
  have hmargin : ∀ q ∈ S', (1 : ℝ) ≤ signedLabel q.2 * ⟪u, q.1⟫ := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    rw [← hgS p hp]
    exact huMargin p.1
  have hnov := mistakes_perceptron_mul_sq_le u (γ := 1) (R := Real.sqrt (n + t + 1 : ℝ))
    (by norm_num) S' hmargin hR
  rw [one_pow, mul_one, Real.sq_sqrt hnonneg] at hnov
  have hreal : (mistakes (perceptron (E := EuclideanSpace ℝ (Fin (n + t + 1)))) S' : ℝ) ≤
      ((25 * (n + t + 1) : ℕ) : ℝ) := by
    calc (mistakes (perceptron (E := EuclideanSpace ℝ (Fin (n + t + 1)))) S' : ℝ)
        ≤ (n + t + 1 : ℝ) * ‖u‖ ^ 2 := hnov
      _ ≤ (n + t + 1 : ℝ) * 25 := mul_le_mul_of_nonneg_left huNorm hnonneg
      _ = ((25 * (n + t + 1) : ℕ) : ℝ) := by push_cast; ring
  exact Nat.cast_le.mpr (Nat.cast_le.mp hreal)

private theorem inner_bitBiasFeature_eq {n t : ℕ} (u : EuclideanSpace ℝ (Fin (n + t + 1)))
    (p : (Fin n → Bool) × (Fin t → Bool)) :
    ⟪u, bitBiasFeature p⟫ =
      (∑ idx : Fin (n + t), u.ofLp idx.castSucc * (Fin.append p.1 p.2 idx).toNat) +
        u.ofLp (Fin.last (n + t)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]
  simp only [star_trivial, bitBiasFeature]
  congr 1
  · refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp [Fin.val_castSucc, idx.isLt, mul_comm]
  · simp [Fin.val_last]

private theorem mem_largeMarginClass_const (n t : ℕ) (b : Bool) :
    (fun _ : (Fin n → Bool) × (Fin t → Bool) ↦ b) ∈ LargeMarginClass n t := by
  let u : EuclideanSpace ℝ (Fin (n + t + 1)) :=
    WithLp.toLp 2 fun idx ↦ if idx = Fin.last (n + t) then signedLabel b else 0
  refine ⟨u, ?_, fun p ↦ ?_⟩
  · rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ idx : Fin (n + t + 1),
        ‖u.ofLp idx‖ ^ 2 = if idx = Fin.last (n + t) then 1 else 0 := by
      intro idx
      split_ifs with h
      · simp [u, h, signedLabel_sq]
      · simp [u, h]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  · rw [inner_bitBiasFeature_eq]
    have hzero : ∀ idx : Fin (n + t), u.ofLp idx.castSucc = 0 := fun idx ↦ by
      simp [u, Fin.castSucc_ne_last]
    simp_rw [hzero, zero_mul, Finset.sum_const_zero, zero_add]
    have hlast : u.ofLp (Fin.last (n + t)) = signedLabel b := by simp [u]
    rw [hlast, ← sq, signedLabel_sq]

private theorem mem_largeMarginClass_wire {n t : ℕ} (w : Wire n t) (neg : Bool) :
    (fun p : (Fin n → Bool) × (Fin t → Bool) ↦
      if neg then !Wire.elim p.1 p.2 w else Wire.elim p.1 p.2 w) ∈ LargeMarginClass n t := by
  let j₀ : Fin (n + t) := match w with
    | .input i => Fin.castAdd t i
    | .gate k => Fin.natAdd n k
  have hj₀ : ∀ p : (Fin n → Bool) × (Fin t → Bool),
      Fin.append p.1 p.2 j₀ = Wire.elim p.1 p.2 w := by
    intro p
    cases w with
    | input i => simp [j₀, Wire.elim]
    | gate k => simp [j₀, Wire.elim]
  let c : ℝ := if neg then -2 else 2
  let b : ℝ := if neg then 1 else -1
  let u : EuclideanSpace ℝ (Fin (n + t + 1)) :=
    WithLp.toLp 2 fun idx ↦
      if idx = j₀.castSucc then c else if idx = Fin.last (n + t) then b else 0
  refine ⟨u, ?_, fun p ↦ ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hne : j₀.castSucc ≠ Fin.last (n + t) := Fin.castSucc_ne_last j₀
    have hlast : ‖u.ofLp (Fin.last (n + t))‖ ^ 2 = 1 := by
      simp only [u, hne.symm, ite_false, ite_true, Real.norm_eq_abs, sq_abs]
      cases neg <;> norm_num [b]
    have hcast : ∑ idx : Fin (n + t), ‖u.ofLp idx.castSucc‖ ^ 2 = 4 := by
      have hterm : ∀ idx : Fin (n + t),
          ‖u.ofLp idx.castSucc‖ ^ 2 = if idx = j₀ then 4 else 0 := by
        intro idx
        by_cases h : idx = j₀
        · subst h
          simp only [u, ite_true, Real.norm_eq_abs, sq_abs]
          cases neg <;> norm_num [c]
        · have h1 : idx.castSucc ≠ j₀.castSucc := fun heq ↦ h (Fin.castSucc_injective _ heq)
          have h2 : idx.castSucc ≠ Fin.last (n + t) := Fin.castSucc_ne_last idx
          simp [u, h, h1, h2]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hcast, hlast]
    norm_num
  · rw [inner_bitBiasFeature_eq]
    have hne : j₀.castSucc ≠ Fin.last (n + t) := Fin.castSucc_ne_last j₀
    have hlast : u.ofLp (Fin.last (n + t)) = b := by simp [u, hne.symm]
    have hcast : ∑ idx : Fin (n + t), u.ofLp idx.castSucc * (Fin.append p.1 p.2 idx).toNat =
        c * (Fin.append p.1 p.2 j₀).toNat := by
      have hterm : ∀ idx : Fin (n + t),
          u.ofLp idx.castSucc * (Fin.append p.1 p.2 idx).toNat =
            if idx = j₀ then c * (Fin.append p.1 p.2 j₀).toNat else 0 := by
        intro idx
        by_cases h : idx = j₀
        · subst h; simp [u]
        · have h1 : idx.castSucc ≠ j₀.castSucc := fun heq ↦ h (Fin.castSucc_injective _ heq)
          have h2 : idx.castSucc ≠ Fin.last (n + t) := Fin.castSucc_ne_last idx
          simp [u, h, h1, h2]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hcast, hlast, hj₀ p]
    cases neg <;> cases hw : Wire.elim p.1 p.2 w <;>
      simp [hw, c, b] <;> norm_num

private theorem mem_largeMarginClass_binary {n t : ℕ} (w₁ w₂ : Wire n t) (isAnd : Bool) :
    (fun p : (Fin n → Bool) × (Fin t → Bool) ↦
      if isAnd then Wire.elim p.1 p.2 w₁ && Wire.elim p.1 p.2 w₂
      else Wire.elim p.1 p.2 w₁ || Wire.elim p.1 p.2 w₂) ∈ LargeMarginClass n t := by
  let j₁ : Fin (n + t) := match w₁ with
    | .input i => Fin.castAdd t i
    | .gate k => Fin.natAdd n k
  let j₂ : Fin (n + t) := match w₂ with
    | .input i => Fin.castAdd t i
    | .gate k => Fin.natAdd n k
  have hj₁ : ∀ p : (Fin n → Bool) × (Fin t → Bool),
      Fin.append p.1 p.2 j₁ = Wire.elim p.1 p.2 w₁ := by
    intro p; cases w₁ <;> simp [j₁, Wire.elim]
  have hj₂ : ∀ p : (Fin n → Bool) × (Fin t → Bool),
      Fin.append p.1 p.2 j₂ = Wire.elim p.1 p.2 w₂ := by
    intro p; cases w₂ <;> simp [j₂, Wire.elim]
  let b : ℝ := if isAnd then -3 else -1
  let u : EuclideanSpace ℝ (Fin (n + t + 1)) :=
    WithLp.toLp 2 fun idx ↦
      (if idx = j₁.castSucc then (2 : ℝ) else 0) +
      (if idx = j₂.castSucc then (2 : ℝ) else 0) +
      (if idx = Fin.last (n + t) then b else 0)
  refine ⟨u, ?_, fun p ↦ ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hlast : ‖u.ofLp (Fin.last (n + t))‖ ^ 2 ≤ 9 := by
      simp only [u, (Fin.castSucc_ne_last j₁).symm, (Fin.castSucc_ne_last j₂).symm,
        ite_false, ite_true, zero_add, Real.norm_eq_abs, sq_abs]
      cases isAnd <;> norm_num [b]
    have hcast : ∑ idx : Fin (n + t), ‖u.ofLp idx.castSucc‖ ^ 2 ≤ 16 := by
      have hterm : ∀ idx : Fin (n + t),
          ‖u.ofLp idx.castSucc‖ ^ 2 =
            ((if idx = j₁ then (2 : ℝ) else 0) + (if idx = j₂ then (2 : ℝ) else 0)) ^ 2 := by
        intro idx
        simp only [u, Fin.castSucc_ne_last, ite_false, add_zero, Real.norm_eq_abs, sq_abs,
          Fin.castSucc_inj]
      simp_rw [hterm]
      by_cases h12 : j₁ = j₂
      · rw [h12]
        have hsq : ∀ idx : Fin (n + t),
            ((if idx = j₂ then (2 : ℝ) else 0) + (if idx = j₂ then (2 : ℝ) else 0)) ^ 2 =
              if idx = j₂ then 16 else 0 := fun idx ↦ by split_ifs <;> norm_num
        simp_rw [hsq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num
      · have hsq : ∀ idx : Fin (n + t),
            ((if idx = j₁ then (2 : ℝ) else 0) + (if idx = j₂ then (2 : ℝ) else 0)) ^ 2 =
              (if idx = j₁ then 4 else 0) + (if idx = j₂ then 4 else 0) := fun idx ↦ by
          by_cases h1 : idx = j₁
          · rw [h1]; simp [h12]; norm_num
          · by_cases h2 : idx = j₂
            · rw [h2]; simp [Ne.symm h12]; norm_num
            · simp [h1, h2]
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num
    linarith
  · rw [inner_bitBiasFeature_eq]
    have hlast : u.ofLp (Fin.last (n + t)) = b := by
      simp [u, (Fin.castSucc_ne_last j₁).symm, (Fin.castSucc_ne_last j₂).symm]
    have hcast : ∑ idx : Fin (n + t), u.ofLp idx.castSucc * ((Fin.append p.1 p.2 idx).toNat : ℝ) =
        (2 : ℝ) * ((Fin.append p.1 p.2 j₁).toNat : ℝ) +
          (2 : ℝ) * ((Fin.append p.1 p.2 j₂).toNat : ℝ) := by
      have hterm : ∀ idx : Fin (n + t),
          u.ofLp idx.castSucc * ((Fin.append p.1 p.2 idx).toNat : ℝ) =
            (if idx = j₁ then (2 : ℝ) * ((Fin.append p.1 p.2 j₁).toNat : ℝ) else 0) +
            (if idx = j₂ then (2 : ℝ) * ((Fin.append p.1 p.2 j₂).toNat : ℝ) else 0) := by
        intro idx
        simp only [u, Fin.castSucc_ne_last, ite_false, add_zero, Fin.castSucc_inj, add_mul]
        congr 1
        · split_ifs with h
          · rw [h]
          · simp
        · split_ifs with h
          · rw [h]
          · simp
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hcast, hlast, hj₁ p, hj₂ p]
    cases isAnd <;> cases hw₁ : Wire.elim p.1 p.2 w₁ <;> cases hw₂ : Wire.elim p.1 p.2 w₂ <;>
      simp [hw₁, hw₂, b] <;> norm_num

private theorem deMorgan_line_mem_largeMarginClass {n t : ℕ}
    (line : Line Cslib.Circuits.Boolean.signature n t) :
    (fun p : (Fin n → Bool) × (Fin t → Bool) ↦
      line.eval Cslib.Circuits.Boolean.interpretation p.1 p.2) ∈ LargeMarginClass n t := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const b =>
    exact mem_largeMarginClass_const n t b
  | not =>
    change (fun p : (Fin n → Bool) × (Fin t → Bool) ↦ !Wire.elim p.1 p.2 (wires 0)) ∈
      LargeMarginClass n t
    simpa only [ite_true] using mem_largeMarginClass_wire (n := n) (t := t) (wires 0) true
  | and =>
    change (fun p : (Fin n → Bool) × (Fin t → Bool) ↦
        Wire.elim p.1 p.2 (wires 0) && Wire.elim p.1 p.2 (wires 1)) ∈
      LargeMarginClass n t
    simpa only [ite_true] using
      mem_largeMarginClass_binary (n := n) (t := t) (wires 0) (wires 1) true
  | or =>
    change (fun p : (Fin n → Bool) × (Fin t → Bool) ↦
        Wire.elim p.1 p.2 (wires 0) || Wire.elim p.1 p.2 (wires 1)) ∈
      LargeMarginClass n t
    simpa only [Bool.false_eq_true, ite_false] using
      mem_largeMarginClass_binary (n := n) (t := t) (wires 0) (wires 1) false

private def narrowWire {n t g : ℕ} (w : Wire n g) (hw : ∀ j, w = .gate j → j.val < t) :
    Wire n t :=
  match w with
  | .input i => .input i
  | .gate j => .gate ⟨j.val, hw j rfl⟩

private theorem wireElim_narrowWire {n t g : ℕ} (x : Fin n → Bool) (z : Fin t → Bool)
    (v : Fin g → Bool) (hv : ∀ (j : Fin g) (hj : j.val < t), z ⟨j.val, hj⟩ = v j)
    (w : Wire n g) (hw : ∀ j, w = .gate j → j.val < t) :
    Wire.elim x z (narrowWire w hw) = Wire.elim x v w := by
  cases w with
  | input i => rfl
  | gate j => exact hv j (hw j rfl)

/-- Every De Morgan circuit of size `≤ T` (`T ≥ 1`) is computed in `T` steps by an AR function
in `arInfProductClass (LargeMarginClass n)` whose step transitions are all margin-`1` linear
separators of norm `≤ 5`. -/
theorem deMorgan_circuit_computable_by_largeMarginAR {n T : ℕ} (hT : 1 ≤ T)
    {f : BitString n → Bool}
    (c : Circuit Cslib.Circuits.Boolean.signature n 1)
    (hsize : c.size ≤ T)
    (hcomp : c.Computes Cslib.Circuits.Boolean.interpretation (single f)) :
    ∃ h ∈ arInfProductClass (LargeMarginClass n), ARComputes h T f := by
  cases hout : c.outputs 0 with
  | input i =>
    let stepFn : ∀ t : ℕ, (Fin n → Bool) × (Fin t → Bool) → Bool := fun _ p ↦ p.1 i
    refine ⟨arAssembleInf stepFn, ?_, ?_⟩
    · refine mem_arInfProductClass.mpr fun t ↦ ?_
      rw [arRestrict_arAssembleInf]
      simpa only [Bool.false_eq_true, ite_false, Wire.elim] using
        mem_largeMarginClass_wire (n := n) (t := t) (.input i) false
    · rw [arComputes_iff]
      intro x
      have hfx : f x = x i := by
        have hc := congrFun (hcomp x) 0
        rw [single, Circuit.eval, Function.comp_apply, hout, Program.trace_input] at hc
        exact hc.symm
      rw [hfx, arOutput_eq, arAssembleInf_eval_arRollout]
  | gate gOut =>
    have hgOut_lt : gOut.val < T := lt_of_lt_of_le gOut.isLt hsize
    let narrowLine : ∀ {t : ℕ} (ht : t ≤ gOut.val),
        Line Cslib.Circuits.Boolean.signature n t := fun {t} ht ↦
      let gate : Fin c.size := ⟨t, lt_of_le_of_lt ht gOut.isLt⟩
      let line := c.program.lines gate
      ⟨line.op, fun a ↦ narrowWire (line.wires a) fun g hg ↦
        c.program.lt_of_lines_wires_eq_gate gate a g hg⟩
    let stepFn : ∀ t : ℕ, (Fin n → Bool) × (Fin t → Bool) → Bool := fun t p ↦
      if ht : t ≤ gOut.val then
        (narrowLine ht).eval Cslib.Circuits.Boolean.interpretation p.1 p.2
      else
        p.2 ⟨gOut.val, by omega⟩
    let h : ARFunction Bool n := arAssembleInf stepFn
    refine ⟨h, ?_, ?_⟩
    · refine mem_arInfProductClass.mpr fun t ↦ ?_
      rw [arRestrict_arAssembleInf]
      by_cases ht : t ≤ gOut.val
      · have hstep_eq : stepFn t = fun p ↦
            (narrowLine ht).eval Cslib.Circuits.Boolean.interpretation p.1 p.2 := by
          ext p; simp [stepFn, ht]
        rw [hstep_eq]
        exact deMorgan_line_mem_largeMarginClass (narrowLine ht)
      · have hcopy := mem_largeMarginClass_wire (n := n) (t := t)
          (.gate ⟨gOut.val, by omega⟩) false
        convert hcopy using 1
        ext p
        simp [stepFn, ht, Wire.elim]
    · have hroll : ∀ (x : Fin n → Bool) (t : ℕ) (ht : t ≤ gOut.val + 1),
          ∀ (k : ℕ) (hk : k < t),
            (arRollout h x t)[k]'(by rw [length_arRollout]; exact hk) =
              c.program.eval Cslib.Circuits.Boolean.interpretation x ⟨k, by omega⟩ := by
        intro x t
        induction t with
        | zero => intro _ k hk; omega
        | succ t ih =>
          intro ht k hk
          have hprev := ih (Nat.le_of_succ_le ht)
          have ht_le : t ≤ gOut.val := Nat.le_of_succ_le_succ ht
          by_cases hkt : k < t
          · rw [getElem_arRollout_succ_lt h x t k hkt]
            exact hprev k hkt
          · have hkeq : k = t := by omega
            subst hkeq
            rw [getElem_arRollout_succ_self h x k]
            dsimp only [h]
            rw [arAssembleInf_eval_arRollout]
            let gate : Fin c.size := ⟨k, lt_of_le_of_lt ht_le gOut.isLt⟩
            simp only [stepFn, ht_le, dite_true]
            rw [← c.program.lines_eval Cslib.Circuits.Boolean.interpretation x gate]
            unfold Line.eval narrowLine
            congr 1
            ext a
            simp only [Function.comp_apply]
            exact wireElim_narrowWire x
              (fun j : Fin k ↦ (arRollout h x k)[j.val]'(by rw [length_arRollout]; exact j.isLt))
              (c.program.eval Cslib.Circuits.Boolean.interpretation x)
              (fun g hg ↦ by simpa only [Fin.eta] using hprev g.val hg)
              ((c.program.lines gate).wires a)
              (fun g hg ↦ c.program.lt_of_lines_wires_eq_gate gate a g hg)
      have hstable : ∀ (x : Fin n → Bool) (t : ℕ) (ht : gOut.val + 1 ≤ t),
          (arRollout h x t)[gOut.val]'(by rw [length_arRollout]; omega) =
            c.program.eval Cslib.Circuits.Boolean.interpretation x gOut := by
        intro x t ht
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases hgt : gOut.val + 1 ≤ t
          · rw [getElem_arRollout_succ_lt h x t gOut.val (by omega)]
            exact ih hgt
          · have heq : t = gOut.val := by omega
            subst heq
            exact hroll x (gOut.val + 1) le_rfl gOut.val (Nat.lt_succ_self _)
      rw [arComputes_iff]
      intro x
      have hfx : f x = c.program.eval Cslib.Circuits.Boolean.interpretation x gOut := by
        have hc := congrFun (hcomp x) 0
        rw [single, Circuit.eval_of_output_eq_gate hout] at hc
        exact hc.symm
      rw [hfx, arOutput_eq]
      by_cases hEq : T - 1 = gOut.val
      · rw [hEq, ← getElem_arRollout_succ_self h x gOut.val]
        exact hroll x (gOut.val + 1) le_rfl gOut.val (Nat.lt_succ_self _)
      · have hgt : gOut.val + 1 ≤ T - 1 := by omega
        have hnotle : ¬ T - 1 ≤ gOut.val := by omega
        dsimp only [h]
        rw [arAssembleInf_eval_arRollout]
        simp only [stepFn, hnotle, dite_false]
        exact hstable x (T - 1) hgt

/-- **Constructive Perceptron online-to-batch version of Corollary 3.9 (`main.tex:781, 829-831`)**:
for any function `f : List Bool → Bool` computable by a multi-tape Turing machine in time `t(n)`
and space `s(n)`, there exists `C : ℕ` such that for every `n ≥ 1`, letting
`S = max 1 (C * (n + t n + 1)^2)`, there exists a margin-`1` linear AR target `h` computing `f`
in `S` steps such that for every input distribution `μX` and every `ε, δ ∈ (0, 1)`, running the
explicit `perceptronARLearner n S m` on `m` i.i.d. CoT samples from `arRealizableMeasure h S μX`
with `50 * (n + S + 1) ≤ (ε / S) * (δ / S) * (m + 1)` fails with probability at most `δ` to
`ε`-approximate `f` w.r.t. `μX`. -/
theorem corollary_turing_computable_perceptron_ar_learnable {f : List Bool → Bool} {t s : ℕ → ℕ}
    (hf : ComputableInTimeAndSpaceOfLength f encBits encBool t s) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      let S := max 1 (C * (n + t n + 1) ^ 2)
      ∃ h ∈ arInfProductClass (LargeMarginClass n),
        ARComputes h S (fun x : BitString n ↦ f (List.ofFn x)) ∧
        ∀ (ε δ : Set.Ioo (0 : ℝ≥0) 1) (m : ℕ),
          (50 * (n + S + 1) : ℝ≥0) ≤
            (divIoo ε (le_max_left 1 (C * (n + t n + 1) ^ 2))).val *
            (divIoo δ (le_max_left 1 (C * (n + t n + 1) ^ 2))).val * (m + 1) →
          ∀ (μX : Measure (BitString n)) [IsProbabilityMeasure μX],
            Measure.pi (fun _ : Fin m ↦ arRealizableMeasure h S μX)
              {sample | ¬ AREpsApproximates μX (ε.val : ℝ≥0∞)
                (perceptronARLearner n S m sample) S
                (fun x : BitString n ↦ f (List.ofFn x))} ≤ (δ.val : ℝ≥0∞) := by
  obtain ⟨L, C, hL, hcomp⟩ := exists_complexity_slice_le_of_computableInTime hf
  refine ⟨C, fun n _ ↦ ?_⟩
  set S : ℕ := max 1 (C * (n + t n + 1) ^ 2)
  have hS : 1 ≤ S := le_max_left 1 _
  obtain ⟨cBM, hcBM_comp, hcBM_size⟩ := exists_computes_size_eq_complexity
    (I := Cslib.Circuits.Boolean.interpretation) (f := single (L.slice n))
  have hslice : L.slice n = fun x : BitString n ↦ f (List.ofFn x) := by
    ext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    exact (hL (List.ofFn x)).symm
  rw [hslice] at hcBM_comp
  have hle : cBM.size ≤ S :=
    le_trans (hcBM_size.le.trans (hcomp n)) (le_max_right _ _)
  obtain ⟨h, hhLM, hhComp⟩ := deMorgan_circuit_computable_by_largeMarginAR hS cBM hle hcBM_comp
  refine ⟨h, hhLM, hhComp, fun ε δ m hm μX _ ↦ ?_⟩
  have hprob := isProbabilityMeasure_arRealizableMeasure h S μX
  have hrealFun : IsARRealizableByFun S (arRealizableMeasure h S μX) h :=
    isARRealizableByFun_arRealizableMeasure h S μX
  have hrealProd : IsARRealizableBy S (arRealizableMeasure h S μX)
      (arProductClass fun step : Fin S ↦ LargeMarginClass n step.val) :=
    isARRealizableBy_iff.mpr
      ⟨h, mem_arProductClass.mpr fun step ↦ mem_arInfProductClass.mp hhLM step.val, hrealFun⟩
  have hA : ∀ step : Fin S,
      ∀ (ν : Measure (((Fin n → Bool) × (Fin step.val → Bool)) × Bool))
        [IsProbabilityMeasure ν],
        IsRealizableBy ν (LargeMarginClass n step.val) →
        Measure.pi (fun _ : Fin m ↦ ν)
          {S' | ((divIoo ε hS).val : ℝ≥0∞) <
            error ν (prefixMajority (perceptronStepLearner n step.val) S')} ≤
          ((divIoo δ hS).val : ℝ≥0∞) := by
    intro step ν _ hν
    have hm_step : 2 * ((25 * (n + step.val + 1) : ℕ) : ℝ≥0) ≤
        (divIoo ε hS).val * (divIoo δ hS).val * (m + 1) := by
      refine le_trans ?_ hm
      have hst : step.val ≤ S := step.isLt.le
      have hnat : 2 * (25 * (n + step.val + 1)) ≤ 50 * (n + S + 1) := by omega
      exact_mod_cast hnat
    have hε : ((divIoo ε hS).val : ℝ≥0∞) ≠ 0 := by simpa using (divIoo ε hS).prop.1.ne'
    have hpos : ((m + 1 : ℝ≥0∞)) ≠ 0 := by positivity
    have hmeas : Measurable fun S' : LabeledSample ((Fin n → Bool) × (Fin step.val → Bool)) Bool m ↦
        (m + 1 : ℝ≥0∞) * error ν (prefixMajority (perceptronStepLearner n step.val) S') :=
      measurable_of_countable _
    have hint := lintegral_error_prefixMajority_le
      (isMeasurableLearner_of_countable (perceptronStepLearner n step.val))
      (mistakeBound_perceptronStepLearner_le n step.val) hν m
    have hsub : {S' : LabeledSample ((Fin n → Bool) × (Fin step.val → Bool)) Bool m |
        ((divIoo ε hS).val : ℝ≥0∞) <
          error ν (prefixMajority (perceptronStepLearner n step.val) S')} ⊆
      {S' | ((divIoo ε hS).val : ℝ≥0∞) * (m + 1 : ℝ≥0∞) ≤
        (m + 1 : ℝ≥0∞) * error ν (prefixMajority (perceptronStepLearner n step.val) S')} := by
      intro S' hlt
      simp only [Set.mem_ofPred_eq] at hlt ⊢
      calc ((divIoo ε hS).val : ℝ≥0∞) * (m + 1 : ℝ≥0∞)
          ≤ error ν (prefixMajority (perceptronStepLearner n step.val) S') * (m + 1 : ℝ≥0∞) := by
            gcongr
        _ = (m + 1 : ℝ≥0∞) * error ν (prefixMajority (perceptronStepLearner n step.val) S') :=
            mul_comm _ _
    calc Measure.pi (fun _ : Fin m ↦ ν)
          {S' | ((divIoo ε hS).val : ℝ≥0∞) <
            error ν (prefixMajority (perceptronStepLearner n step.val) S')}
        ≤ Measure.pi (fun _ : Fin m ↦ ν)
          {S' | ((divIoo ε hS).val : ℝ≥0∞) * (m + 1 : ℝ≥0∞) ≤
            (m + 1 : ℝ≥0∞) * error ν (prefixMajority (perceptronStepLearner n step.val) S')} :=
          measure_mono hsub
      _ ≤ (∫⁻ S', (m + 1 : ℝ≥0∞) *
            error ν (prefixMajority (perceptronStepLearner n step.val) S')
            ∂Measure.pi (fun _ : Fin m ↦ ν)) /
            (((divIoo ε hS).val : ℝ≥0∞) * (m + 1 : ℝ≥0∞)) :=
          meas_ge_le_lintegral_div hmeas.aemeasurable (mul_ne_zero hε hpos)
            (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp))
      _ = ((m + 1 : ℝ≥0∞) * ∫⁻ S', error ν (prefixMajority (perceptronStepLearner n step.val) S')
            ∂Measure.pi (fun _ : Fin m ↦ ν)) /
            (((divIoo ε hS).val : ℝ≥0∞) * (m + 1 : ℝ≥0∞)) := by
          rw [lintegral_const_mul' _ _ (by simp)]
      _ ≤ (2 * ((25 * (n + step.val + 1) : ℕ) : ℝ≥0∞)) /
            (((divIoo ε hS).val : ℝ≥0∞) * (m + 1 : ℝ≥0∞)) := by
          gcongr
      _ ≤ ((divIoo δ hS).val : ℝ≥0∞) := by
          rw [ENNReal.div_le_iff (mul_ne_zero hε hpos)
            (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)),
            mul_left_comm ((divIoo δ hS).val : ℝ≥0∞), ← mul_assoc]
          exact_mod_cast hm_step
  have hbound := arProductLearner_error_bound hS false hA (arRealizableMeasure h S μX) hrealProd
  have hfun_eq : arOutput h S = fun x : BitString n ↦ f (List.ofFn x) :=
    funext (arComputes_iff.mp hhComp)
  refine le_trans (measure_mono ?_) hbound
  intro sample hnot
  simp only [Set.mem_ofPred_eq, arEpsApproximates_iff, not_le] at hnot ⊢
  have hmarg : (arRealizableMeasure h S μX).map Prod.fst = μX :=
    map_fst_arRealizableMeasure h S μX
  have happ := measure_arOutput_ne_le_arError hS hrealFun (perceptronARLearner n S m sample)
  rw [hmarg, hfun_eq] at happ
  exact lt_of_lt_of_le hnot happ

end PerceptronLearning

end Papers.arxiv_2309_06979
