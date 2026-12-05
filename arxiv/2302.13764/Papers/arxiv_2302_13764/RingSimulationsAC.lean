module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.ConstantDepthCounterexample
public import Papers.arxiv_2302_13764.RingSimulationsNC

import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

/-!
# Section 5 (`AC^i` Simulations, Corollary 5.4, and Lemmas 5.5–5.6)

This module formalizes Theorem 5.3(2)–(3), Corollary 5.4, and Lemmas 5.5–5.6
(`arxiv_ringcircs.tex:1763-1816`) of Timon Barlag, Florian Chudigiewitsch, and Sabrina Alexandra
Gaube, *"Logical Characterization of Algebraic Circuit Classes over Integral Domains"*
(`arXiv:2302.13764`; see `RingSimulationsRefutation.lean` for the refutation of
Theorem 5.3(1)):

* **Lemma 5.5** (`nc_simEq_int_rat`, `ac_simEq_int_rat`): `NC^i_ℤ =_sim NC^i_ℚ` and
  `AC^i_ℤ =_sim AC^i_ℚ` for all `i : ℕ`.
* **Lemma 5.6** (`not_simSub_real_rat`, `nc_simStrictSub_rat_real`, `ac_simStrictSub_rat_real`):
  `NC^i_ℚ ⊂_sim NC^i_ℝ` and `AC^i_ℚ ⊂_sim AC^i_ℝ` by uncountability of `ℝ`.
* **Theorem 5.3(2)–(3)** (`ac_simEq_field_negCyclic`, `ac_simEq_real_negCyclic`,
  `ac_simEq_rat_negCyclic`, `ac_simEq_int_negCyclic`): `AC^i_ℤ =_sim AC^i_{ℤ[j_k]}` and
  `AC^i_ℝ =_sim AC^i_{ℝ[j_k]}` for all `k ≥ 1` and `i : ℕ`, proved via Lagrange interpolation
  in constant depth.
* **Corollary 5.4** (`nc_simEq_real_lexComplex`, `ac_simEq_real_lexComplex`):
  `NC^i_ℝ =_sim NC^i_ℂ` and `AC^i_ℝ =_sim AC^i_ℂ` on lexicographically ordered `ℂ = LexComplex`.
-/

namespace Papers.arxiv_2302_13764

open PaperLib PaperLib.OrderedRingCircuit Cslib Cslib.Circuits Polynomial

universe u

public section

/-! ## Lemma 5.5: `NC^i_ℤ =_sim NC^i_ℚ` and `AC^i_ℤ =_sim AC^i_ℚ` -/

section Lemma55

private def ratNumWire (m : ℕ) (a : Fin m) : AlgebraicCircuit ℤ (m * 2) 1 :=
  inputCirc ℤ (m * 2) (finProdFinEquiv (a, 0))

private def ratDenWire (m : ℕ) (a : Fin m) : AlgebraicCircuit ℤ (m * 2) 1 :=
  inputCirc ℤ (m * 2) (finProdFinEquiv (a, 1))

private noncomputable def ratGadget (op : AlgOp ℚ) : AlgebraicCircuit ℤ (op.arity * 2) 2 :=
  match op with
  | .const q => Circuit.pi ![constCirc 0 q.num, constCirc 0 (q.den : ℤ)]
  | .add 0 => Circuit.pi ![ratNumWire 1 0, ratDenWire 1 0]
  | .add 1 =>
    Circuit.pi ![
      addCirc (mulCirc (ratNumWire 2 0) (ratDenWire 2 1))
        (mulCirc (ratNumWire 2 1) (ratDenWire 2 0)),
      mulCirc (ratDenWire 2 0) (ratDenWire 2 1)]
  | .add (r + 2) =>
    let m := r + 3
    Circuit.pi ![
      bigSumCirc fun a : Fin m =>
        mulCirc (ratNumWire m a)
          (bigProdCirc fun b : ↥(Finset.univ.erase a : Finset (Fin m)) => ratDenWire m b.1),
      bigProdCirc fun a : Fin m => ratDenWire m a]
  | .mul 0 => Circuit.pi ![ratNumWire 1 0, ratDenWire 1 0]
  | .mul 1 =>
    Circuit.pi ![mulCirc (ratNumWire 2 0) (ratNumWire 2 1),
      mulCirc (ratDenWire 2 0) (ratDenWire 2 1)]
  | .mul (r + 2) =>
    let m := r + 3
    Circuit.pi ![bigProdCirc fun a : Fin m => ratNumWire m a,
      bigProdCirc fun a : Fin m => ratDenWire m a]
  | .lt =>
    Circuit.pi ![
      ltCirc (mulCirc (ratNumWire 2 0) (ratDenWire 2 1))
        (mulCirc (ratNumWire 2 1) (ratDenWire 2 0)),
      constCirc 4 1]

private theorem ratGadget_depth_le (op : AlgOp ℚ) : (ratGadget op).depth ≤ 4 := by
  cases op with
  | const q =>
    refine Circuit.depth_pi_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · exact (depth_constCirc (0 * 2) q.num).le.trans (by omega)
    · exact (depth_constCirc (0 * 2) (q.den : ℤ)).le.trans (by omega)
  | add r =>
    match r with
    | 0 =>
      refine Circuit.depth_pi_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact (depth_inputCirc ℤ (1 * 2) _).le.trans (by omega)
      · exact (depth_inputCirc ℤ (1 * 2) _).le.trans (by omega)
    | 1 =>
      refine Circuit.depth_pi_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact (depth_addCirc_le _ _
          (depth_mulCirc_le _ _ (by rw [ratNumWire, depth_inputCirc])
            (by rw [ratDenWire, depth_inputCirc]))
          (depth_mulCirc_le _ _ (by rw [ratNumWire, depth_inputCirc])
            (by rw [ratDenWire, depth_inputCirc]))).trans (by omega)
      · exact (depth_mulCirc_le _ _ (by rw [ratDenWire, depth_inputCirc])
          (by rw [ratDenWire, depth_inputCirc])).trans (by omega)
    | r + 2 =>
      refine Circuit.depth_pi_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · refine (depth_bigSumCirc_le (D := 2) _ fun a => ?_).trans (by omega)
        refine depth_mulCirc_le _ _ (by rw [ratNumWire, depth_inputCirc]; omega) ?_
        exact depth_bigProdCirc_le (D := 0) _ fun b => by rw [ratDenWire, depth_inputCirc]
      · exact (depth_bigProdCirc_le (D := 0) _ fun a =>
          by rw [ratDenWire, depth_inputCirc]).trans (by omega)
  | mul r =>
    match r with
    | 0 =>
      refine Circuit.depth_pi_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact (depth_inputCirc ℤ (1 * 2) _).le.trans (by omega)
      · exact (depth_inputCirc ℤ (1 * 2) _).le.trans (by omega)
    | 1 =>
      refine Circuit.depth_pi_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact (depth_mulCirc_le _ _ (by rw [ratNumWire, depth_inputCirc])
          (by rw [ratNumWire, depth_inputCirc])).trans (by omega)
      · exact (depth_mulCirc_le _ _ (by rw [ratDenWire, depth_inputCirc])
          (by rw [ratDenWire, depth_inputCirc])).trans (by omega)
    | r + 2 =>
      refine Circuit.depth_pi_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact (depth_bigProdCirc_le (D := 0) _ fun a =>
          by rw [ratNumWire, depth_inputCirc]).trans (by omega)
      · exact (depth_bigProdCirc_le (D := 0) _ fun a =>
          by rw [ratDenWire, depth_inputCirc]).trans (by omega)
  | lt =>
    refine Circuit.depth_pi_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · exact (depth_ltCirc_le _ _
        (depth_mulCirc_le _ _ (by rw [ratNumWire, depth_inputCirc])
          (by rw [ratDenWire, depth_inputCirc]))
        (depth_mulCirc_le _ _ (by rw [ratNumWire, depth_inputCirc])
          (by rw [ratDenWire, depth_inputCirc]))).trans (by omega)
    · exact (depth_constCirc 4 1).le.trans (by omega)

private theorem ratGadget_size_le (op : AlgOp ℚ) :
    (ratGadget op).size ≤ 4 * (op.arity + 1) ^ 2 := by
  cases op with
  | const q =>
    change _ ≤ 4 * (0 + 1) ^ 2
    simp [ratGadget, Circuit.size_pi, Fin.sum_univ_two, size_constCirc]
  | add r =>
    match r with
    | 0 =>
      simp [ratGadget, Circuit.size_pi, Fin.sum_univ_two, ratNumWire, ratDenWire, size_inputCirc]
    | 1 =>
      change _ ≤ 4 * (2 + 1) ^ 2
      simp [ratGadget, Circuit.size_pi, Fin.sum_univ_two, size_addCirc, size_mulCirc,
        ratNumWire, ratDenWire, size_inputCirc]
    | r + 2 =>
      change _ ≤ 4 * (r + 2 + 1 + 1) ^ 2
      simp only [ratGadget, Circuit.size_pi, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hnum : (bigSumCirc fun a : Fin (r + 3) =>
          mulCirc (ratNumWire (r + 3) a)
            (bigProdCirc fun b : ↥(Finset.univ.erase a : Finset (Fin (r + 3))) =>
              ratDenWire (r + 3) b.1)).size ≤ (r + 3) * 2 + 1 := by
        refine (size_bigSumCirc_le (S := 2) _ fun a => ?_).trans (by simp)
        rw [size_mulCirc, ratNumWire, size_inputCirc]
        have hp := size_bigProdCirc_le (S := 0)
          (fun b : ↥(Finset.univ.erase a : Finset (Fin (r + 3))) => ratDenWire (r + 3) b.1)
          (fun b => by rw [ratDenWire, size_inputCirc])
        omega
      have hden : (bigProdCirc fun a : Fin (r + 3) => ratDenWire (r + 3) a).size ≤ 1 := by
        simpa using size_bigProdCirc_le (S := 0)
          (fun a : Fin (r + 3) => ratDenWire (r + 3) a)
          (fun a => by rw [ratDenWire, size_inputCirc])
      nlinarith
  | mul r =>
    match r with
    | 0 =>
      simp [ratGadget, Circuit.size_pi, Fin.sum_univ_two, ratNumWire, ratDenWire, size_inputCirc]
    | 1 =>
      change _ ≤ 4 * (2 + 1) ^ 2
      simp [ratGadget, Circuit.size_pi, Fin.sum_univ_two, size_mulCirc, ratNumWire, ratDenWire,
        size_inputCirc]
    | r + 2 =>
      change _ ≤ 4 * (r + 2 + 1 + 1) ^ 2
      simp only [ratGadget, Circuit.size_pi, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h1 : (bigProdCirc fun a : Fin (r + 3) => ratNumWire (r + 3) a).size ≤ 1 := by
        simpa using size_bigProdCirc_le (S := 0)
          (fun a : Fin (r + 3) => ratNumWire (r + 3) a)
          (fun a => by rw [ratNumWire, size_inputCirc])
      have h2 : (bigProdCirc fun a : Fin (r + 3) => ratDenWire (r + 3) a).size ≤ 1 := by
        simpa using size_bigProdCirc_le (S := 0)
          (fun a : Fin (r + 3) => ratDenWire (r + 3) a)
          (fun a => by rw [ratDenWire, size_inputCirc])
      have hsq : 1 ≤ (r + 2 + 1 + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      omega
  | lt =>
    change _ ≤ 4 * (2 + 1) ^ 2
    simp [ratGadget, Circuit.size_pi, Fin.sum_univ_two, size_ltCirc, size_mulCirc,
      size_constCirc, ratNumWire, ratDenWire, size_inputCirc]

private theorem ratGadget_fanIn_AC (op : AlgOp ℚ) :
    (ratGadget op).FanInAtMost (2 * (op.arity + 1) ^ 1) := by
  have h2 : 2 ≤ 2 * (op.arity + 1) ^ 1 := by simp
  cases op with
  | const q =>
    refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨fanIn_constCirc _ _ _,
      fanIn_constCirc _ _ _⟩)
  | add r =>
    match r with
    | 0 =>
      refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨fanIn_inputCirc _ _ _ _,
        fanIn_inputCirc _ _ _ _⟩)
    | 1 =>
      refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact fanIn_addCirc _ _
          (fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) h2)
          (fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) h2) h2
      · exact fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) h2
    | r + 2 =>
      change (ratGadget (.add (r + 2))).FanInAtMost (2 * (r + 2 + 1 + 1) ^ 1)
      refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · refine fanIn_bigSumCirc _ (fun a => ?_) (by simp; omega)
        refine fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) ?_ h2
        refine fanIn_bigProdCirc _ (fun b => fanIn_inputCirc _ _ _ _) ?_
        have hcard : Fintype.card ↥(Finset.univ.erase a : Finset (Fin (r + 3))) ≤ r + 3 := by
          rw [Fintype.card_coe]
          exact (Finset.card_le_univ _).trans (by simp)
        simp only [pow_one]
        omega
      · exact fanIn_bigProdCirc _ (fun a => fanIn_inputCirc _ _ _ _)
          (by simp; omega)
  | mul r =>
    match r with
    | 0 =>
      refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨fanIn_inputCirc _ _ _ _,
        fanIn_inputCirc _ _ _ _⟩)
    | 1 =>
      refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) h2
      · exact fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) h2
    | r + 2 =>
      change (ratGadget (.mul (r + 2))).FanInAtMost (2 * (r + 2 + 1 + 1) ^ 1)
      refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact fanIn_bigProdCirc _ (fun a => fanIn_inputCirc _ _ _ _)
          (by simp; omega)
      · exact fanIn_bigProdCirc _ (fun a => fanIn_inputCirc _ _ _ _)
          (by simp; omega)
  | lt =>
    refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨?_, fanIn_constCirc _ _ _⟩)
    exact fanIn_ltCirc _ _
      (fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) h2)
      (fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) h2) h2

private theorem ratGadget_fanIn_NC (op : AlgOp ℚ) (hop : op.arity ≤ 2) :
    (ratGadget op).FanInAtMost 2 := by
  cases op with
  | const q =>
    refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨fanIn_constCirc _ _ _,
      fanIn_constCirc _ _ _⟩)
  | add r =>
    match r with
    | 0 =>
      refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨fanIn_inputCirc _ _ _ _,
        fanIn_inputCirc _ _ _ _⟩)
    | 1 =>
      refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact fanIn_addCirc _ _
          (fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) le_rfl)
          (fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) le_rfl) le_rfl
      · exact fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) le_rfl
    | r + 2 => change r + 2 + 1 ≤ 2 at hop; omega
  | mul r =>
    match r with
    | 0 =>
      refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨fanIn_inputCirc _ _ _ _,
        fanIn_inputCirc _ _ _ _⟩)
    | 1 =>
      refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · exact fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) le_rfl
      · exact fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) le_rfl
    | r + 2 => change r + 2 + 1 ≤ 2 at hop; omega
  | lt =>
    refine Circuit.fanInAtMost_pi (Fin.forall_fin_two.mpr ⟨?_, fanIn_constCirc _ _ _⟩)
    exact fanIn_ltCirc _ _
      (fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) le_rfl)
      (fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) le_rfl) le_rfl

private theorem ratGadget_trace (op : AlgOp ℚ) (u : Fin (op.arity * 2) → ℤ)
    (hu : ∀ a : Fin op.arity, 0 < u (finProdFinEquiv (a, 1))) :
    0 < (ratGadget op).eval (algInterpretation ℤ) u 1 ∧
      ((((ratGadget op).eval (algInterpretation ℤ) u 0 : ℤ) : ℚ) /
          (((ratGadget op).eval (algInterpretation ℤ) u 1 : ℤ) : ℚ)) =
        algInterpretation ℚ op
          (fun a => (u (finProdFinEquiv (a, 0)) : ℚ) / (u (finProdFinEquiv (a, 1)) : ℚ)) := by
  cases op with
  | const q =>
    simp only [ratGadget, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one,
      algInterpretation_const]
    have h0 : (constCirc 0 q.num).eval (algInterpretation ℤ) u 0 = q.num :=
      eval_constCirc q.num u 0
    have h1 : (constCirc 0 (q.den : ℤ)).eval (algInterpretation ℤ) u 0 = (q.den : ℤ) :=
      eval_constCirc (q.den : ℤ) u 0
    rw [h0, h1, Int.cast_natCast]
    exact ⟨Int.natCast_pos.mpr q.den_pos, Rat.num_div_den q⟩
  | add r =>
    match r with
    | 0 =>
      simp only [ratGadget, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one,
        ratNumWire, ratDenWire, eval_inputCirc, algInterpretation_add]
      exact ⟨hu 0, by rw [Fin.sum_univ_one]⟩
    | 1 =>
      simp only [ratGadget, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one,
        eval_addCirc, eval_mulCirc, ratNumWire, ratDenWire, eval_inputCirc,
        algInterpretation_add]
      have h0 : (0 : ℚ) < (u (finProdFinEquiv (0, 1)) : ℚ) := Int.cast_pos.mpr (hu 0)
      have h1 : (0 : ℚ) < (u (finProdFinEquiv (1, 1)) : ℚ) := Int.cast_pos.mpr (hu 1)
      refine ⟨mul_pos (hu 0) (hu 1), ?_⟩
      change (((u (finProdFinEquiv (0, 0)) * u (finProdFinEquiv (1, 1)) +
          u (finProdFinEquiv (1, 0)) * u (finProdFinEquiv (0, 1))) : ℤ) : ℚ) /
          (((u (finProdFinEquiv (0, 1)) * u (finProdFinEquiv (1, 1))) : ℤ) : ℚ) =
        ∑ a : Fin 2, (u (finProdFinEquiv (a, 0)) : ℚ) / (u (finProdFinEquiv (a, 1)) : ℚ)
      rw [Fin.sum_univ_two]
      push_cast
      field_simp [ne_of_gt h0, ne_of_gt h1]
    | r + 2 =>
      let m := r + 3
      simp only [ratGadget, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one,
        eval_bigSumCirc, eval_mulCirc, eval_bigProdCirc, ratNumWire, ratDenWire,
        eval_inputCirc, algInterpretation_add]
      have hdenPos : 0 < ∏ a : Fin m, u (finProdFinEquiv (a, 1)) :=
        Finset.prod_pos fun a _ => hu a
      refine ⟨hdenPos, ?_⟩
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hcoe : (∏ b : ↥(Finset.univ.erase a : Finset (Fin m)),
            (u (finProdFinEquiv (b.1, 1)) : ℚ)) =
          ∏ b ∈ Finset.univ.erase a, (u (finProdFinEquiv (b, 1)) : ℚ) :=
        Finset.prod_coe_sort (Finset.univ.erase a) fun b => (u (finProdFinEquiv (b, 1)) : ℚ)
      rw [hcoe]
      have hprodEq : (∏ b : Fin m, (u (finProdFinEquiv (b, 1)) : ℚ)) =
          (u (finProdFinEquiv (a, 1)) : ℚ) *
            ∏ b ∈ Finset.univ.erase a, (u (finProdFinEquiv (b, 1)) : ℚ) :=
        (Finset.mul_prod_erase Finset.univ (fun b => (u (finProdFinEquiv (b, 1)) : ℚ))
          (Finset.mem_univ a)).symm
      have heraseNe : (∏ b ∈ Finset.univ.erase a, (u (finProdFinEquiv (b, 1)) : ℚ)) ≠ 0 :=
        ne_of_gt (Finset.prod_pos fun b _ => Int.cast_pos.mpr (hu b))
      rw [hprodEq, mul_div_mul_right _ _ heraseNe]
  | mul r =>
    match r with
    | 0 =>
      simp only [ratGadget, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one,
        ratNumWire, ratDenWire, eval_inputCirc, algInterpretation_mul]
      exact ⟨hu 0, by rw [Fin.prod_univ_one]⟩
    | 1 =>
      simp only [ratGadget, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one,
        eval_mulCirc, ratNumWire, ratDenWire, eval_inputCirc, algInterpretation_mul]
      refine ⟨mul_pos (hu 0) (hu 1), ?_⟩
      change (((u (finProdFinEquiv (0, 0)) * u (finProdFinEquiv (1, 0))) : ℤ) : ℚ) /
          (((u (finProdFinEquiv (0, 1)) * u (finProdFinEquiv (1, 1))) : ℤ) : ℚ) =
        ∏ a : Fin 2, (u (finProdFinEquiv (a, 0)) : ℚ) / (u (finProdFinEquiv (a, 1)) : ℚ)
      rw [Fin.prod_univ_two]
      push_cast
      exact mul_div_mul_comm _ _ _ _
    | r + 2 =>
      let m := r + 3
      simp only [ratGadget, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one,
        eval_bigProdCirc, ratNumWire, ratDenWire, eval_inputCirc, algInterpretation_mul]
      refine ⟨Finset.prod_pos fun a _ => hu a, ?_⟩
      push_cast
      exact (Finset.prod_div_distrib (s := Finset.univ)
        (fun a : Fin m => (u (finProdFinEquiv (a, 0)) : ℚ))
        (fun a : Fin m => (u (finProdFinEquiv (a, 1)) : ℚ))).symm
  | lt =>
    simp only [ratGadget, Circuit.eval_pi, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_ltCirc, eval_mulCirc, ratNumWire, ratDenWire, eval_inputCirc, algInterpretation_lt]
    have hconst1 : (constCirc 4 (1 : ℤ)).eval (algInterpretation ℤ) u 0 = 1 :=
      eval_constCirc (1 : ℤ) u 0
    rw [hconst1]
    refine ⟨Int.zero_lt_one, ?_⟩
    have h0 : (0 : ℚ) < (u (finProdFinEquiv (0, 1)) : ℚ) := Int.cast_pos.mpr (hu 0)
    have h1 : (0 : ℚ) < (u (finProdFinEquiv (1, 1)) : ℚ) := Int.cast_pos.mpr (hu 1)
    have hltIff :
        ((u (finProdFinEquiv (0, 0)) : ℚ) / (u (finProdFinEquiv (0, 1)) : ℚ) <
          (u (finProdFinEquiv (1, 0)) : ℚ) / (u (finProdFinEquiv (1, 1)) : ℚ)) ↔
        (u (finProdFinEquiv (0, 0)) * u (finProdFinEquiv (1, 1)) <
          u (finProdFinEquiv (1, 0)) * u (finProdFinEquiv (0, 1))) := by
      rw [div_lt_div_iff₀ h0 h1]
      exact_mod_cast Iff.rfl
    by_cases h : u (finProdFinEquiv (0, 0)) * u (finProdFinEquiv (1, 1)) <
        u (finProdFinEquiv (1, 0)) * u (finProdFinEquiv (0, 1))
    · have h' : (u (finProdFinEquiv (0, 0)) : ℚ) / (u (finProdFinEquiv (0, 1)) : ℚ) <
          (u (finProdFinEquiv (1, 0)) : ℚ) / (u (finProdFinEquiv (1, 1)) : ℚ) := hltIff.mpr h
      simp only [h, h', ↓reduceIte, Int.cast_one, div_one]
    · have h' : ¬ ((u (finProdFinEquiv (0, 0)) : ℚ) / (u (finProdFinEquiv (0, 1)) : ℚ) <
          (u (finProdFinEquiv (1, 0)) : ℚ) / (u (finProdFinEquiv (1, 1)) : ℚ)) :=
        fun hc => h (hltIff.mp hc)
      simp only [h, h', ↓reduceIte, Int.cast_zero, Int.cast_one, zero_div]

private theorem rat_simSub_int_core (bounded : Bool) (i : ℕ) :
    SimSub (if bounded then NCRing ℚ i else ACRing ℚ i)
      (if bounded then NCRing ℤ i else ACRing ℤ i) := by
  let enc : ℚ ↪ (Fin 2 → ℤ) :=
    ⟨fun q => ![q.num, (q.den : ℤ)], fun q₁ q₂ h => by
      have h0 : q₁.num = q₂.num := congrFun h 0
      have h1 : (q₁.den : ℤ) = (q₂.den : ℤ) := congrFun h 1
      have hden : q₁.den = q₂.den := Int.ofNat.inj h1
      rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂, h0, hden]⟩
  let Inv : (Fin 2 → ℤ) → Prop := fun v => 0 < v 1
  let dec : (Fin 2 → ℤ) → ℚ := fun v => (v 0 : ℚ) / (v 1 : ℚ)
  have hInvEnc : ∀ q : ℚ, Inv (enc q) := fun q => Int.natCast_pos.mpr q.den_pos
  have hDecEnc : ∀ q : ℚ, dec (enc q) = q := fun q => by
    change ((q.num : ℚ) / (((q.den : ℤ) : ℚ))) = q
    rw [Int.cast_natCast]
    exact Rat.num_div_den q
  let C_out : AlgebraicCircuit ℤ 2 1 := signCirc (inputCirc ℤ 2 0)
  have hOutBool : ∀ v, C_out.eval (algInterpretation ℤ) v 0 = 0 ∨
      C_out.eval (algInterpretation ℤ) v 0 = 1 := fun v => by
    rw [eval_signCirc, eval_inputCirc, signFromOrder_eq_orderSign]
    exact orderSign_eq_zero_or_one _
  have hOut0 : ∀ v, Inv v → dec v = 0 → C_out.eval (algInterpretation ℤ) v 0 = 0 := by
    intro v hv h0
    have hd : (v 1 : ℚ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hv)
    have hn : (v 0 : ℚ) = 0 := (div_eq_zero_iff.mp h0).resolve_right hd
    have hv0 : v 0 = 0 := Int.cast_eq_zero.mp hn
    rw [eval_signCirc, eval_inputCirc, hv0, signFromOrder_eq_orderSign, orderSign_zero]
  have hOut1 : ∀ v, Inv v → dec v = 1 → C_out.eval (algInterpretation ℤ) v 0 = 1 := by
    intro v hv h1
    have hd : (v 1 : ℚ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hv)
    have hq : (v 0 : ℚ) = (v 1 : ℚ) := (div_eq_one_iff_eq hd).mp h1
    have hv0 : v 0 = v 1 := Int.cast_injective hq
    rw [eval_signCirc, eval_inputCirc, hv0, signFromOrder_eq_orderSign, orderSign_of_pos hv]
  have hOutFan : C_out.FanInAtMost 2 :=
    fanIn_signCirc (inputCirc ℤ 2 0) (fanIn_inputCirc _ _ _ _) le_rfl
  cases bounded
  · exact simSub_AC_of_gate_compiler (by omega : 0 < 2) enc Inv dec hInvEnc hDecEnc C_out hOutBool
      hOut0 hOut1 ratGadget 4 4 2 2 1 ratGadget_depth_le ratGadget_size_le ratGadget_fanIn_AC
      ratGadget_trace i
  · exact simSub_NC_of_gate_compiler (by omega : 0 < 2) enc Inv dec hInvEnc hDecEnc C_out hOutBool
      hOut0 hOut1 hOutFan ratGadget 4 36 (fun op _ => ratGadget_depth_le op)
      (fun op hop => (ratGadget_size_le op).trans (by
        have h3 : op.arity + 1 ≤ 3 := by omega
        have h9 : (op.arity + 1) ^ 2 ≤ 9 := Nat.pow_le_pow_left h3 2
        omega))
      ratGadget_fanIn_NC (fun op _ => ratGadget_trace op) i

/-- **Lemma 5.5 (`NC^i` part)** (`arxiv_ringcircs.tex:1793`):
`NC^i_ℤ =_sim NC^i_ℚ` for every `i : ℕ`. -/
theorem nc_simEq_int_rat (i : ℕ) : SimEq (NCRing ℤ i) (NCRing ℚ i) :=
  simEq_iff.mpr
    ⟨simSub_NC_of_orderPreserving_ringHom (zero_lt_one : (0 : ℚ) < 1) (Int.castRingHom ℚ)
        Int.cast_injective (fun _ _ => Int.cast_lt.symm) i,
      rat_simSub_int_core true i⟩

/-- **Lemma 5.5 (`AC^i` part)** (`arxiv_ringcircs.tex:1793-1797`):
`AC^i_ℤ =_sim AC^i_ℚ` for every `i : ℕ`.
(Note: line 1793 of `arxiv_ringcircs.tex` contains a copy-paste typo printing
`AC^i_ℝ =_sim AC^i_ℂ` in place of `AC^i_ℤ =_sim AC^i_ℚ`; the proof at line 1797 establishes
`AC^i_ℤ =_sim AC^i_ℚ`, while `AC^i_ℝ =_sim AC^i_ℂ` is Corollary 5.4.) -/
theorem ac_simEq_int_rat (i : ℕ) : SimEq (ACRing ℤ i) (ACRing ℚ i) :=
  simEq_iff.mpr
    ⟨simSub_AC_of_orderPreserving_ringHom (zero_lt_one : (0 : ℚ) < 1) (Int.castRingHom ℚ)
        Int.cast_injective (fun _ _ => Int.cast_lt.symm) i,
      rat_simSub_int_core false i⟩

end Lemma55

/-! ## Lemma 5.6: `NC^i_ℚ ⊂_sim NC^i_ℝ` and `AC^i_ℚ ⊂_sim AC^i_ℝ` -/

section Lemma56

/-- No simulation map can embed `ℝ` into `ℚ`, because `ℝ` is uncountable whereas `List ℚ` is
countable (`arxiv_ringcircs.tex:1810-1816`). -/
theorem not_simSub_real_rat (C₁ : Set (Language ℝ)) (C₂ : Set (Language ℚ)) :
    ¬ SimSub C₁ C₂ := by
  rw [simSub_iff]
  rintro ⟨f, hf⟩
  have hfinj : Function.Injective f := isSimMap_injective hf
  have hsinj : Function.Injective (fun r : ℝ => f [r]) := fun a b hab =>
    List.cons.inj (hfinj hab) |>.1
  have hCount : Countable ℝ := hsinj.countable
  exact Cardinal.not_countable_real (Set.to_countable Set.univ)

/-- **Lemma 5.6 (`NC^i` part)** (`arxiv_ringcircs.tex:1810-1816`):
`NC^i_ℚ ⊂_sim NC^i_ℝ` for every `i : ℕ`. -/
theorem nc_simStrictSub_rat_real (i : ℕ) : SimStrictSub (NCRing ℚ i) (NCRing ℝ i) :=
  simStrictSub_iff.mpr
    ⟨simSub_NC_of_orderPreserving_ringHom Real.zero_lt_one (Rat.castHom ℝ)
        (by simpa only [Rat.coe_castHom] using Rat.cast_injective)
        (fun _ _ => by simpa only [Rat.coe_castHom] using Rat.cast_lt.symm) i,
      not_simSub_real_rat (NCRing ℝ i) (NCRing ℚ i)⟩

/-- **Lemma 5.6 (`AC^i` part)** (`arxiv_ringcircs.tex:1810-1816`):
`AC^i_ℚ ⊂_sim AC^i_ℝ` for every `i : ℕ`. -/
theorem ac_simStrictSub_rat_real (i : ℕ) : SimStrictSub (ACRing ℚ i) (ACRing ℝ i) :=
  simStrictSub_iff.mpr
    ⟨simSub_AC_of_orderPreserving_ringHom Real.zero_lt_one (Rat.castHom ℝ)
        (by simpa only [Rat.coe_castHom] using Rat.cast_injective)
        (fun _ _ => by simpa only [Rat.coe_castHom] using Rat.cast_lt.symm) i,
      not_simSub_real_rat (ACRing ℝ i) (ACRing ℚ i)⟩

end Lemma56

/-! ## Theorem 5.3(2)–(3): `AC^i_F =_sim AC^i_{F[j_k]}` via Lagrange Interpolation, and `ℤ`, `ℝ` -/

section Theorem53Items2And3

private theorem ofBase_mul_coeff {R : Type u} [CommRing R] {k : ℕ} (hk : 0 < k)
    (c : R) (y : NegCyclicRing R k) (ℓ : Fin k) :
    (NegCyclicRing.ofBase R hk c * y).coeff ℓ = c * y.coeff ℓ := by
  rw [NegCyclicRing.mul_coeff]
  rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
  · rw [Finset.sum_eq_single ℓ]
    · simp [NegCyclicRing.ofBase_coeff, Nat.mod_eq_of_lt ℓ.2, ℓ.2]
    · intro v _ hv
      have hne : v.1 % k ≠ ℓ.1 := by
        rw [Nat.mod_eq_of_lt v.2]
        exact fun h => hv (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    have hu0 : u.1 ≠ 0 := fun h => hu (Fin.ext h)
    simp [hu0]
  · intro h; exact absurd (Finset.mem_univ (⟨0, hk⟩ : Fin k)) h

private theorem gen_pow_coeff_of_lt {R : Type u} [CommRing R] {k : ℕ}
    (s : ℕ) (hs : s < k) (ℓ : Fin k) :
    ((NegCyclicRing.gen (R := R) k) ^ s).coeff ℓ = if ℓ.1 = s then 1 else 0 := by
  induction s generalizing ℓ with
  | zero =>
    simp [NegCyclicRing.one_coeff]
  | succ s ih =>
    have hlt : s < k := by omega
    have h1lt : 1 < k := by omega
    rw [pow_succ, NegCyclicRing.mul_coeff]
    rw [Finset.sum_eq_single (⟨s, hlt⟩ : Fin k)]
    · rw [Finset.sum_eq_single (⟨1, h1lt⟩ : Fin k)]
      · rw [ih hlt ⟨s, hlt⟩]
        have hgen1 : (NegCyclicRing.gen (R := R) k).coeff ⟨1, h1lt⟩ = 1 := by
          simp [NegCyclicRing.gen_coeff]
        have hmod : (s + 1) % k = s + 1 := Nat.mod_eq_of_lt hs
        rw [hgen1]
        by_cases hℓ : ℓ.1 = s + 1
        · simp [hℓ, hs, hmod]
        · simp [hℓ, Ne.symm hℓ, hmod]
      · intro v _ hv
        have hv1 : v.1 ≠ 1 := fun h => hv (Fin.ext h)
        simp [hv1]
      · intro h; exact absurd (Finset.mem_univ (⟨1, h1lt⟩ : Fin k)) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [ih hlt u]
      have hus : u.1 ≠ s := fun h => hu (Fin.ext h)
      simp [hus]
    · intro h; exact absurd (Finset.mem_univ (⟨s, hlt⟩ : Fin k)) h

private def negCyclicEvalPoly (F : Type u) [CommRing F] {k : ℕ} (hk : 0 < k) :
    F[X] →+* NegCyclicRing F k :=
  Polynomial.eval₂RingHom (NegCyclicRing.ofBase F hk) (NegCyclicRing.gen k)

private theorem negCyclicEvalPoly_C {F : Type u} [CommRing F] {k : ℕ} (hk : 0 < k) (r : F) :
    negCyclicEvalPoly F hk (Polynomial.C r) = NegCyclicRing.ofBase F hk r := by
  rw [negCyclicEvalPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

private theorem negCyclicEvalPoly_X {F : Type u} [CommRing F] {k : ℕ} (hk : 0 < k) :
    negCyclicEvalPoly F hk Polynomial.X = NegCyclicRing.gen k := by
  rw [negCyclicEvalPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private noncomputable def negCyclicEmbedPoly {F : Type u} [CommRing F] {k : ℕ}
    (x : NegCyclicRing F k) : F[X] :=
  ∑ s : Fin k, Polynomial.C (x.coeff s) * Polynomial.X ^ s.1

private theorem negCyclicEvalPoly_embed {F : Type u} [CommRing F] {k : ℕ} (hk : 0 < k)
    (x : NegCyclicRing F k) :
    negCyclicEvalPoly F hk (negCyclicEmbedPoly x) = x := by
  ext ℓ
  simp only [negCyclicEmbedPoly, map_sum, map_mul, map_pow, negCyclicEvalPoly_C,
    negCyclicEvalPoly_X, NegCyclicRing.coeff_sum_fin]
  rw [Finset.sum_eq_single ℓ]
  · rw [ofBase_mul_coeff hk, gen_pow_coeff_of_lt ℓ.1 ℓ.2 ℓ]
    simp
  · intro s _ hs
    rw [ofBase_mul_coeff hk, gen_pow_coeff_of_lt s.1 s.2 ℓ]
    have hne : ℓ.1 ≠ s.1 := fun h => hs (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

private theorem degree_negCyclicEmbedPoly_le {F : Type u} [CommRing F] {k : ℕ}
    (x : NegCyclicRing F k) :
    (negCyclicEmbedPoly x).degree ≤ ((k - 1 : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le Finset.univ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s _
  calc (Polynomial.C (x.coeff s) * Polynomial.X ^ s.1).degree
      ≤ (Polynomial.C (x.coeff s)).degree + (Polynomial.X ^ s.1 : F[X]).degree :=
        Polynomial.degree_mul_le _ _
    _ ≤ 0 + (s.1 : WithBot ℕ) :=
        add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le s.1)
    _ = (s.1 : WithBot ℕ) := zero_add _
    _ ≤ ((k - 1 : ℕ) : WithBot ℕ) := by
        exact_mod_cast (Nat.le_sub_one_of_lt s.2)

private theorem negCyclic_prod_coeff_lagrange {F : Type u} [Field F] [CharZero F]
    {k : ℕ} (hk : 0 < k) {m : ℕ} (xs : Fin m → NegCyclicRing F k) (ℓ : Fin k) :
    let N := m * (k - 1) + 1
    let v : Fin N → F := fun t => (t.1 : F)
    (∏ j : Fin m, xs j).coeff ℓ =
      ∑ t : Fin N,
        (∏ j : Fin m, ∑ s : Fin k, (xs j).coeff s * (t.1 : F) ^ s.1) *
          (negCyclicEvalPoly F hk (Lagrange.ringBasis Finset.univ v t)).coeff ℓ := by
  intro N v
  let P : F[X] := ∏ j : Fin m, negCyclicEmbedPoly (xs j)
  have hdeg : P.degree < (Finset.univ : Finset (Fin N)).card := by
    have hle : P.degree ≤ ((m * (k - 1) : ℕ) : WithBot ℕ) := by
      calc P.degree
          ≤ ∑ j : Fin m, (negCyclicEmbedPoly (xs j)).degree :=
            Polynomial.degree_prod_le Finset.univ _
        _ ≤ ∑ _ : Fin m, ((k - 1 : ℕ) : WithBot ℕ) :=
            Finset.sum_le_sum fun j _ => degree_negCyclicEmbedPoly_le (xs j)
        _ = ((m * (k - 1) : ℕ) : WithBot ℕ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hlt : ((m * (k - 1) : ℕ) : WithBot ℕ) < ((N : ℕ) : WithBot ℕ) := by
      exact_mod_cast Nat.lt_succ_self (m * (k - 1))
    simpa only [Finset.card_univ, Fintype.card_fin] using hle.trans_lt hlt
  have hvs : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise
      fun a b => IsUnit (v a - v b) := by
    intro a _ b _ hab
    rw [isUnit_iff_ne_zero, sub_ne_zero]
    intro heq
    exact hab (Fin.ext (Nat.cast_injective heq))
  have hinterp := Lagrange.eq_ringInterpolate hvs hdeg
  rw [Lagrange.ringInterpolate_apply] at hinterp
  have hevalP : negCyclicEvalPoly F hk P = ∏ j : Fin m, xs j := by
    simp only [P, map_prod, negCyclicEvalPoly_embed]
  have hPeval : ∀ t : Fin N, P.eval (t.1 : F) =
      ∏ j : Fin m, ∑ s : Fin k, (xs j).coeff s * (t.1 : F) ^ s.1 := fun t => by
    change Polynomial.evalRingHom (t.1 : F) P = _
    simp only [P, negCyclicEmbedPoly, map_prod, map_sum, map_mul, map_pow,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  have hcoeff := congrArg (fun z : NegCyclicRing F k => z.coeff ℓ)
    (congrArg (negCyclicEvalPoly F hk) hinterp)
  rw [hevalP, map_sum, NegCyclicRing.coeff_sum_fin] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, negCyclicEvalPoly_C, ofBase_mul_coeff hk, hPeval t]

/-- General `AC^i` simulation `AC^i_{F[j_k]} ⊆_sim AC^i_F` over any linearly ordered
characteristic-0 field `F` with `0 < 1` (`k ≥ 1`, all `i : ℕ`), proved in constant depth via
Lagrange interpolation. -/
theorem ac_simSub_negCyclic_field (F : Type u) [Field F] [CharZero F] [LinearOrder F]
    (h01 : (0 : F) < 1) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    SimSub (ACRing (NegCyclicRing F k) i) (ACRing F i) := by
  classical
  let enc : NegCyclicRing F k ↪ (Fin k → F) :=
    ⟨NegCyclicRing.coeff, fun _ _ h => NegCyclicRing.ext h⟩
  let Inv : (Fin k → F) → Prop := fun _ => True
  let dec : (Fin k → F) → NegCyclicRing F k := NegCyclicRing.mk
  let C_out : AlgebraicCircuit F k 1 := signCirc (inputCirc F k ⟨0, hk⟩)
  have hOutBool : ∀ v, C_out.eval (algInterpretation F) v 0 = 0 ∨
      C_out.eval (algInterpretation F) v 0 = 1 := fun v => by
    rw [eval_signCirc, eval_inputCirc, signFromOrder_eq_orderSign]
    exact orderSign_eq_zero_or_one _
  have hOut0 : ∀ v, Inv v → dec v = 0 → C_out.eval (algInterpretation F) v 0 = 0 := by
    intro v _ h0
    have hv0 : v ⟨0, hk⟩ = 0 := by
      have := congrArg (fun z : NegCyclicRing F k => z.coeff ⟨0, hk⟩) h0
      simpa using this
    rw [eval_signCirc, eval_inputCirc, hv0, signFromOrder_eq_orderSign, orderSign_zero]
  have hOut1 : ∀ v, Inv v → dec v = 1 → C_out.eval (algInterpretation F) v 0 = 1 := by
    intro v _ h1
    have hv1 : v ⟨0, hk⟩ = 1 := by
      have := congrArg (fun z : NegCyclicRing F k => z.coeff ⟨0, hk⟩) h1
      simpa using this
    rw [eval_signCirc, eval_inputCirc, hv1, signFromOrder_eq_orderSign, orderSign_of_pos h01]
  -- Constant-depth equality indicator and lexicographic `<` circuit over `F`.
  let eqCirc : ∀ {W : ℕ}, AlgebraicCircuit F W 1 → AlgebraicCircuit F W 1 →
      AlgebraicCircuit F W 1 := fun C₁ C₂ =>
    mulCirc (notCirc (ltCirc C₁ C₂)) (notCirc (ltCirc C₂ C₁))
  have hEqEval : ∀ {W : ℕ} (C₁ C₂ : AlgebraicCircuit F W 1) (u : Fin W → F),
      (eqCirc C₁ C₂).eval (algInterpretation F) u 0 =
        if C₁.eval (algInterpretation F) u 0 = C₂.eval (algInterpretation F) u 0 then 1 else 0 := by
    intro W C₁ C₂ u
    simp only [eqCirc, eval_mulCirc, eval_notCirc, eval_ltCirc]
    rcases lt_trichotomy (C₁.eval (algInterpretation F) u 0)
        (C₂.eval (algInterpretation F) u 0) with hlt | heq | hgt
    · have hne : C₁.eval (algInterpretation F) u 0 ≠ C₂.eval (algInterpretation F) u 0 :=
        ne_of_lt hlt
      have hng : ¬ (C₂.eval (algInterpretation F) u 0 < C₁.eval (algInterpretation F) u 0) :=
        not_lt_of_gt hlt
      simp [hlt, hng, hne]
    · simp [heq]
    · have hne : C₁.eval (algInterpretation F) u 0 ≠ C₂.eval (algInterpretation F) u 0 :=
        ne_of_gt hgt
      have hnl : ¬ (C₁.eval (algInterpretation F) u 0 < C₂.eval (algInterpretation F) u 0) :=
        not_lt_of_gt hgt
      simp [hnl, hgt, hne]
  let w2 (a : Fin 2) (s : Fin k) : AlgebraicCircuit F (2 * k) 1 :=
    inputCirc F (2 * k) (finProdFinEquiv (a, s))
  let lexLtCirc : AlgebraicCircuit F (2 * k) 1 :=
    bigSumCirc fun r : Fin k =>
      mulCirc (ltCirc (w2 0 r) (w2 1 r))
        (bigProdCirc fun t : ↥(Finset.univ.filter fun t : Fin k => t < r) =>
          eqCirc (w2 0 t.1) (w2 1 t.1))
  have hLexEval : ∀ u : Fin (2 * k) → F,
      lexLtCirc.eval (algInterpretation F) u 0 =
        @ite F (dec (fun r => u (finProdFinEquiv (0, r))) <
          dec (fun r => u (finProdFinEquiv (1, r)))) (Classical.propDecidable _) 1 0 := by
    intro u
    simp only [lexLtCirc, eval_bigSumCirc, eval_mulCirc, eval_ltCirc, eval_bigProdCirc, w2,
      eval_inputCirc]
    have hterm : ∀ r : Fin k,
        ((if u (finProdFinEquiv (0, r)) < u (finProdFinEquiv (1, r)) then (1 : F) else 0) *
          ∏ t : ↥(Finset.univ.filter fun t : Fin k => t < r),
            (eqCirc (inputCirc F (2 * k) (finProdFinEquiv (0, t.1)))
              (inputCirc F (2 * k) (finProdFinEquiv (1, t.1)))).eval
                (algInterpretation F) u 0) =
        @ite F ((∀ t : Fin k, t < r →
            u (finProdFinEquiv (0, t)) = u (finProdFinEquiv (1, t))) ∧
          u (finProdFinEquiv (0, r)) < u (finProdFinEquiv (1, r)))
          (Classical.propDecidable _) 1 0 := by
      intro r
      have hprod : (∏ t : ↥(Finset.univ.filter fun t : Fin k => t < r),
            (eqCirc (inputCirc F (2 * k) (finProdFinEquiv (0, t.1)))
              (inputCirc F (2 * k) (finProdFinEquiv (1, t.1)))).eval
                (algInterpretation F) u 0) =
          @ite F (∀ t : Fin k, t < r →
            u (finProdFinEquiv (0, t)) = u (finProdFinEquiv (1, t)))
            (Classical.propDecidable _) 1 0 := by
        simp_rw [hEqEval, eval_inputCirc]
        split_ifs with hall
        · exact Finset.prod_eq_one fun t _ => by
            have htEq := hall t.1 (Finset.mem_filter.mp t.2).2
            simp [htEq]
        · push Not at hall
          obtain ⟨t₀, ht₀, hne⟩ := hall
          let t₀' : ↥(Finset.univ.filter fun t : Fin k => t < r) :=
            ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩
          exact Finset.prod_eq_zero (Finset.mem_univ t₀') (by simp [t₀', hne])
      rw [hprod]
      split_ifs <;> first | exact mul_one 1 | exact mul_zero 1 | exact zero_mul _ | tauto
    simp_rw [hterm]
    by_cases hlt : dec (fun r => u (finProdFinEquiv (0, r))) <
        dec (fun r => u (finProdFinEquiv (1, r)))
    · simp only [hlt, ↓reduceIte]
      rw [NegCyclicRing.lt_iff_lex] at hlt
      obtain ⟨r₀, hpre, hr₀⟩ := hlt
      dsimp only [dec] at hpre hr₀
      rw [Finset.sum_eq_single r₀]
      · split_ifs with h
        · rfl
        · exact absurd ⟨hpre, hr₀⟩ h
      · intro r _ hne
        have hnot : ¬ ((∀ t : Fin k, t < r →
            u (finProdFinEquiv (0, t)) = u (finProdFinEquiv (1, t))) ∧
          u (finProdFinEquiv (0, r)) < u (finProdFinEquiv (1, r))) := by
          rintro ⟨hpre', hr'⟩
          rcases lt_or_gt_of_ne hne with hrr₀ | hr₀r
          · exact ne_of_lt hr' (hpre r hrr₀)
          · exact ne_of_lt hr₀ (hpre' r₀ hr₀r)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnot : ¬ ((∀ t : Fin k, t < r →
          u (finProdFinEquiv (0, t)) = u (finProdFinEquiv (1, t))) ∧
        u (finProdFinEquiv (0, r)) < u (finProdFinEquiv (1, r))) := by
        rintro ⟨hpre', hr'⟩
        exact hlt ((NegCyclicRing.lt_iff_lex _ _).mpr ⟨r, hpre', hr'⟩)
      simp [hnot]
  -- Constant-depth Lagrange multiplication gadget for unbounded arity `m = r + 1`.
  let mulACCoord (m : ℕ) (ℓ : Fin k) : AlgebraicCircuit F (m * k) 1 :=
    let N := m * (k - 1) + 1
    let v : Fin N → F := fun t => (t.1 : F)
    bigSumCirc fun t : Fin N =>
      mulCirc
        (bigProdCirc fun j : Fin m =>
          bigSumCirc fun s : Fin k =>
            mulCirc (inputCirc F (m * k) (finProdFinEquiv (j, s)))
              (constCirc (m * k) ((t.1 : F) ^ s.1)))
        (constCirc (m * k)
          ((negCyclicEvalPoly F hk (Lagrange.ringBasis Finset.univ v t)).coeff ℓ))
  let gadget : (op : AlgOp (NegCyclicRing F k)) → AlgebraicCircuit F (op.arity * k) k
    | .const c => Circuit.pi fun s => constCirc (0 * k) (c.coeff s)
    | .add r =>
      Circuit.pi fun s =>
        bigSumCirc fun j : Fin (r + 1) => inputCirc F ((r + 1) * k) (finProdFinEquiv (j, s))
    | .mul r => Circuit.pi (mulACCoord (r + 1))
    | .lt => Circuit.pi fun s => if s.1 = 0 then lexLtCirc else constCirc (2 * k) 0
  let c_s : ℕ := k * (k * (2 * k + 20) + 20)
  let c_f : ℕ := k + 2
  refine simSub_AC_of_gate_compiler hk enc Inv dec (fun _ => trivial) (fun _ => rfl) C_out
    hOutBool hOut0 hOut1 gadget 8 c_s 2 c_f 1 ?_ ?_ ?_ ?_ i
  · -- Depth ≤ 8
    intro op
    cases op with
    | const c =>
      exact Circuit.depth_pi_le _ fun s => by rw [depth_constCirc]; omega
    | add r =>
      exact Circuit.depth_pi_le _ fun s =>
        (depth_bigSumCirc_le (D := 0) _ fun j => by rw [depth_inputCirc]).trans (by omega)
    | mul r =>
      refine Circuit.depth_pi_le _ fun ℓ => ?_
      refine (depth_bigSumCirc_le (D := 5) _ fun t => ?_).trans (by omega)
      refine depth_mulCirc_le _ _ ?_ (by rw [depth_constCirc]; omega)
      refine depth_bigProdCirc_le (D := 3) _ fun j => ?_
      refine depth_bigSumCirc_le (D := 2) _ fun s => ?_
      exact depth_mulCirc_le _ _ (by rw [depth_inputCirc]; omega) (by rw [depth_constCirc])
    | lt =>
      refine Circuit.depth_pi_le _ fun s => ?_
      split_ifs
      · refine (depth_bigSumCirc_le (D := 7) _ fun r => ?_).trans (by omega)
        refine depth_mulCirc_le _ _
          ((depth_ltCirc_le _ _ (by dsimp only [w2]; rw [depth_inputCirc])
            (by dsimp only [w2]; rw [depth_inputCirc])).trans (by omega)) ?_
        refine depth_bigProdCirc_le (D := 5) _ fun t => ?_
        refine depth_mulCirc_le _ _
          (depth_notCirc_le _ (depth_ltCirc_le _ _ (by dsimp only [w2]; rw [depth_inputCirc])
            (by dsimp only [w2]; rw [depth_inputCirc])))
          (depth_notCirc_le _ (depth_ltCirc_le _ _ (by dsimp only [w2]; rw [depth_inputCirc])
            (by dsimp only [w2]; rw [depth_inputCirc])))
      · rw [depth_constCirc]; omega
  · -- Size ≤ c_s * (op.arity + 1)^2
    intro op
    cases op with
    | const c =>
      change _ ≤ c_s * (0 + 1) ^ 2
      simp only [gadget, Circuit.size_pi, size_constCirc, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, c_s]
      have hge1 : 1 ≤ k * (2 * k + 20) + 20 := by omega
      nlinarith
    | add r =>
      change _ ≤ c_s * (r + 1 + 1) ^ 2
      simp only [gadget, Circuit.size_pi, c_s]
      have h1 : ∀ s : Fin k,
          (bigSumCirc fun j : Fin (r + 1) =>
            inputCirc F ((r + 1) * k) (finProdFinEquiv (j, s))).size ≤ 1 := fun s => by
        simpa using size_bigSumCirc_le (S := 0)
          (fun j : Fin (r + 1) => inputCirc F ((r + 1) * k) (finProdFinEquiv (j, s)))
          (fun j => by rw [size_inputCirc])
      calc ∑ s : Fin k, (bigSumCirc fun j : Fin (r + 1) =>
              inputCirc F ((r + 1) * k) (finProdFinEquiv (j, s))).size
          ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun s _ => h1 s
        _ = k := by simp
        _ ≤ k * (k * (2 * k + 20) + 20) * (r + 1 + 1) ^ 2 := by
            have hge1 : 1 ≤ k * (2 * k + 20) + 20 := by omega
            have hge2 : 1 ≤ (r + 1 + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
            have hge : 1 ≤ (k * (2 * k + 20) + 20) * (r + 1 + 1) ^ 2 := Nat.mul_le_mul hge1 hge2
            nlinarith
    | mul r =>
      change _ ≤ c_s * (r + 1 + 1) ^ 2
      simp only [gadget, Circuit.size_pi, c_s]
      let m := r + 1
      let N := m * (k - 1) + 1
      have hcoord : ∀ ℓ : Fin k, (mulACCoord m ℓ).size ≤ N * (m * (2 * k + 1) + 3) + 1 := by
        intro ℓ
        refine (size_bigSumCirc_le (S := m * (2 * k + 1) + 3) _ fun t => ?_).trans (by simp [N])
        rw [size_mulCirc, size_constCirc]
        have hp : (bigProdCirc fun j : Fin m =>
            bigSumCirc fun s : Fin k =>
              mulCirc (inputCirc F (m * k) (finProdFinEquiv (j, s)))
                (constCirc (m * k) ((t.1 : F) ^ s.1))).size ≤ m * (2 * k + 1) + 1 := by
          refine (size_bigProdCirc_le (S := 2 * k + 1) _ fun j => ?_).trans (by simp)
          refine (size_bigSumCirc_le (S := 2) _ fun s => ?_).trans (by simp; omega)
          rw [size_mulCirc, size_inputCirc, size_constCirc]
        omega
      have hNle : N ≤ k * (m + 1) := by
        have hk1 : k - 1 ≤ k := Nat.sub_le k 1
        dsimp only [N]
        nlinarith
      have hterm : N * (m * (2 * k + 1) + 3) + 1 ≤ (k * (2 * k + 20) + 20) * (m + 1) ^ 2 := by
        have h1 : m * (2 * k + 1) + 3 ≤ (2 * k + 4) * (m + 1) := by nlinarith
        have h2 : N * (m * (2 * k + 1) + 3) ≤ k * (m + 1) * ((2 * k + 4) * (m + 1)) :=
          Nat.mul_le_mul hNle h1
        nlinarith
      calc ∑ ℓ : Fin k, (mulACCoord m ℓ).size
          ≤ ∑ _ : Fin k, (k * (2 * k + 20) + 20) * (m + 1) ^ 2 :=
            Finset.sum_le_sum fun ℓ _ => (hcoord ℓ).trans hterm
        _ = k * (k * (2 * k + 20) + 20) * (m + 1) ^ 2 := by
            simp [Finset.sum_const, smul_eq_mul, mul_assoc]
    | lt =>
      change _ ≤ c_s * (2 + 1) ^ 2
      simp only [gadget, Circuit.size_pi, c_s]
      have hlexSz : lexLtCirc.size ≤ k * (11 * k + 3) + 1 := by
        refine (size_bigSumCirc_le (S := 11 * k + 3) _ fun r => ?_).trans (by simp)
        dsimp only [w2]
        rw [size_mulCirc, size_ltCirc, size_inputCirc, size_inputCirc]
        have hp : (bigProdCirc fun t : ↥(Finset.univ.filter fun t : Fin k => t < r) =>
            eqCirc (inputCirc F (2 * k) (finProdFinEquiv (0, t.1)))
              (inputCirc F (2 * k) (finProdFinEquiv (1, t.1)))).size ≤ k * 11 + 1 := by
          have hS := size_bigProdCirc_le (S := 11)
            (fun t : ↥(Finset.univ.filter fun t : Fin k => t < r) =>
              eqCirc (inputCirc F (2 * k) (finProdFinEquiv (0, t.1)))
                (inputCirc F (2 * k) (finProdFinEquiv (1, t.1))))
            (fun t => by
              simp [eqCirc, size_mulCirc, size_notCirc, size_ltCirc, size_inputCirc])
          have hcard : Fintype.card ↥(Finset.univ.filter fun t : Fin k => t < r) ≤ k := by
            rw [Fintype.card_coe]
            exact (Finset.card_le_univ _).trans (by simp)
          exact hS.trans (Nat.add_le_add_right (Nat.mul_le_mul_right 11 hcard) 1)
        omega
      calc ∑ s : Fin k, (if s.1 = 0 then lexLtCirc else constCirc (2 * k) 0).size
          ≤ ∑ _ : Fin k, (k * (11 * k + 3) + 1) := Finset.sum_le_sum fun s _ => by
            split_ifs
            · exact hlexSz
            · rw [size_constCirc]; nlinarith
        _ = k * (k * (11 * k + 3) + 1) := by simp
        _ ≤ k * (k * (2 * k + 20) + 20) * (2 + 1) ^ 2 := by nlinarith
  · -- Fan-in ≤ c_f * (op.arity + 1)^1
    intro op
    have h2 : 2 ≤ c_f * (op.arity + 1) ^ 1 := by dsimp only [c_f]; rw [pow_one]; nlinarith
    have hkLe : k ≤ c_f * (op.arity + 1) ^ 1 := by dsimp only [c_f]; simp; nlinarith
    cases op with
    | const c =>
      exact Circuit.fanInAtMost_pi fun _ => fanIn_constCirc _ _ _
    | add r =>
      change (gadget (.add r)).FanInAtMost (c_f * (r + 1 + 1) ^ 1)
      refine Circuit.fanInAtMost_pi fun s =>
        fanIn_bigSumCirc _ (fun _ => fanIn_inputCirc _ _ _ _) ?_
      dsimp only [c_f]; simp; nlinarith
    | mul r =>
      change (gadget (.mul r)).FanInAtMost (c_f * (r + 1 + 1) ^ 1)
      refine Circuit.fanInAtMost_pi fun ℓ => ?_
      have hN : (r + 1) * (k - 1) + 1 ≤ c_f * (r + 1 + 1) ^ 1 := by
        have hk1 : k - 1 ≤ k := Nat.sub_le k 1
        dsimp only [c_f]; simp; nlinarith
      refine fanIn_bigSumCirc _ (fun t => ?_) (by simpa using hN)
      refine fanIn_mulCirc _ _ ?_ (fanIn_constCirc _ _ _) h2
      refine fanIn_bigProdCirc _ (fun j => ?_) (by dsimp only [c_f]; simp; nlinarith)
      refine fanIn_bigSumCirc _ (fun s => ?_) (by simpa using hkLe)
      exact fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_constCirc _ _ _) h2
    | lt =>
      refine Circuit.fanInAtMost_pi fun s => ?_
      split_ifs
      · refine fanIn_bigSumCirc _ (fun r => ?_) (by simpa using hkLe)
        refine fanIn_mulCirc _ _
          (fanIn_ltCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) h2) ?_ h2
        refine fanIn_bigProdCirc _ (fun t => ?_) ?_
        · exact fanIn_mulCirc _ _
            (fanIn_notCirc _ (fanIn_ltCirc _ _ (fanIn_inputCirc _ _ _ _)
              (fanIn_inputCirc _ _ _ _) h2) h2)
            (fanIn_notCirc _ (fanIn_ltCirc _ _ (fanIn_inputCirc _ _ _ _)
              (fanIn_inputCirc _ _ _ _) h2) h2) h2
        · have hcard : Fintype.card ↥(Finset.univ.filter fun t : Fin k => t < r) ≤ k := by
            rw [Fintype.card_coe]
            exact (Finset.card_le_univ _).trans (by simp)
          exact hcard.trans hkLe
      · exact fanIn_constCirc _ _ _
  · -- Trace preservation
    intro op u _
    refine ⟨trivial, ?_⟩
    cases op with
    | const c =>
      ext s
      simp [dec, gadget, Circuit.eval_pi, eval_constCirc]
    | add r =>
      ext s
      simp [dec, gadget, Circuit.eval_pi, eval_bigSumCirc, eval_inputCirc,
        algInterpretation_add, NegCyclicRing.coeff_sum_fin]
    | mul r =>
      ext ℓ
      simp only [dec, gadget, Circuit.eval_pi, mulACCoord, eval_bigSumCirc, eval_mulCirc,
        eval_bigProdCirc, eval_inputCirc, eval_constCirc, algInterpretation_mul]
      exact (negCyclic_prod_coeff_lagrange hk
        (fun j : Fin (r + 1) => (⟨fun s => u (finProdFinEquiv (j, s))⟩ : NegCyclicRing F k)) ℓ).symm
    | lt =>
      ext s
      simp only [dec, gadget, Circuit.eval_pi, algInterpretation_lt]
      by_cases hs : s.1 = 0
      · simp only [hs, ↓reduceIte, hLexEval u]
        dsimp only [dec]
        split_ifs
        · simp [hs]
        · simp
      · simp only [hs, ↓reduceIte, eval_constCirc]
        split_ifs
        · simp [hs]
        · simp

/-- General `AC^i` simulation equivalence `AC^i_F =_sim AC^i_{F[j_k]}` over any linearly ordered
characteristic-0 field `F` with `0 < 1` (`k ≥ 1`, all `i : ℕ`). -/
theorem ac_simEq_field_negCyclic (F : Type u) [Field F] [CharZero F] [LinearOrder F]
    (h01 : (0 : F) < 1) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    SimEq (ACRing F i) (ACRing (NegCyclicRing F k) i) := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  exact simEq_iff.mpr
    ⟨simSub_AC_of_orderPreserving_ringHom (NegCyclicRing.zero_lt_one_lex hk h01)
        (NegCyclicRing.ofBase F hk) (NegCyclicRing.ofBase_injective hk)
        (fun a b => (NegCyclicRing.ofBase_lt_iff hk a b).symm) i,
      ac_simSub_negCyclic_field F h01 hk i⟩

/-- **Theorem 5.3(3)** (`\label{theorem:ac-sim}`, `arxiv_ringcircs.tex:1768`):
`AC^i_ℝ =_sim AC^i_{ℝ[j_k]}` for all `k ≥ 1` and `i : ℕ`. -/
theorem ac_simEq_real_negCyclic {k : ℕ} (hk : 0 < k) (i : ℕ) :
    SimEq (ACRing ℝ i) (ACRing (NegCyclicRing ℝ k) i) :=
  ac_simEq_field_negCyclic ℝ Real.zero_lt_one hk i

/-- Rational specialization of Theorem 5.3: `AC^i_ℚ =_sim AC^i_{ℚ[j_k]}` for all `k ≥ 1` and
`i : ℕ`. -/
theorem ac_simEq_rat_negCyclic {k : ℕ} (hk : 0 < k) (i : ℕ) :
    SimEq (ACRing ℚ i) (ACRing (NegCyclicRing ℚ k) i) :=
  ac_simEq_field_negCyclic ℚ (zero_lt_one : (0 : ℚ) < 1) hk i

/-- **Theorem 5.3(2)** (`\label{theorem:ac-sim}`, `arxiv_ringcircs.tex:1767`):
`AC^i_ℤ =_sim AC^i_{ℤ[j_k]}` for all `k ≥ 1` and `i : ℕ`, deduced via
`ℤ[j_k] ⊆_sim ℚ[j_k] ⊆_sim ℚ ⊆_sim ℤ`. -/
theorem ac_simEq_int_negCyclic {k : ℕ} (hk : 0 < k) (i : ℕ) :
    SimEq (ACRing ℤ i) (ACRing (NegCyclicRing ℤ k) i) := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hfwd : SimSub (ACRing ℤ i) (ACRing (NegCyclicRing ℤ k) i) :=
    simSub_AC_of_orderPreserving_ringHom (NegCyclicRing.zero_lt_one_lex hk Int.zero_lt_one)
      (NegCyclicRing.ofBase ℤ hk) (NegCyclicRing.ofBase_injective hk)
      (fun a b => (NegCyclicRing.ofBase_lt_iff hk a b).symm) i
  have h1 : SimSub (ACRing (NegCyclicRing ℤ k) i) (ACRing (NegCyclicRing ℚ k) i) :=
    simSub_AC_of_orderPreserving_ringHom
      (NegCyclicRing.zero_lt_one_lex hk (zero_lt_one : (0 : ℚ) < 1))
      (NegCyclicRing.map (Int.castRingHom ℚ) k) (NegCyclicRing.map_injective Int.cast_injective k)
      (NegCyclicRing.map_lt_iff (fun _ _ => Int.cast_lt.symm) Int.cast_injective) i
  have h2 : SimSub (ACRing (NegCyclicRing ℚ k) i) (ACRing ℚ i) :=
    (simEq_iff.mp (ac_simEq_rat_negCyclic hk i)).2
  have h3 : SimSub (ACRing ℚ i) (ACRing ℤ i) := (simEq_iff.mp (ac_simEq_int_rat i)).2
  exact simEq_iff.mpr ⟨hfwd, simSub_trans (simSub_trans h1 h2) h3⟩

end Theorem53Items2And3

/-! ## Corollary 5.4: `NC^i_ℝ =_sim NC^i_ℂ` and `AC^i_ℝ =_sim AC^i_ℂ` -/

section Corollary54

/-- Order-preserving ring isomorphism between `NegCyclicRing ℝ 2` (`ℝ[j_2]`) and `LexComplex`
(lexicographically ordered `ℂ = ℝ[i]`). -/
def negCyclicTwoEquivLexComplex : NegCyclicRing ℝ 2 ≃+* LexComplex where
  toFun x := ⟨⟨x.coeff 0, x.coeff 1⟩⟩
  invFun z := ⟨![z.toAdjoin.re, z.toAdjoin.im]⟩
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := by ext <;> rfl
  map_mul' x y := by
    ext
    · simp [NegCyclicRing.mul_coeff, Fin.sum_univ_two]
    · simp [NegCyclicRing.mul_coeff, Fin.sum_univ_two]
  map_add' x y := by ext <;> simp

theorem negCyclicTwoEquivLexComplex_lt_iff (x y : NegCyclicRing ℝ 2) :
    x < y ↔ negCyclicTwoEquivLexComplex x < negCyclicTwoEquivLexComplex y := by
  rw [NegCyclicRing.lt_iff_lex, LexComplex.lt_iff_coords]
  dsimp only [negCyclicTwoEquivLexComplex, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨r, hpre, hr⟩
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr ⟨hpre 0 (by decide), hr⟩
  · rintro (h0 | ⟨heq, h1⟩)
    · exact ⟨0, fun t ht => absurd ht (by omega), h0⟩
    · refine ⟨1, fun t ht => ?_, h1⟩
      have ht0 : t = 0 := by fin_cases t <;> [rfl; omega]
      simpa [ht0] using heq

theorem lexComplex_zero_lt_one : (0 : LexComplex) < 1 := by
  have h : (0 : NegCyclicRing ℝ 2) < 1 :=
    NegCyclicRing.zero_lt_one_lex (by omega : 0 < 2) Real.zero_lt_one
  simpa only [map_zero, map_one] using (negCyclicTwoEquivLexComplex_lt_iff 0 1).mp h

/-- **Corollary 5.4 (`NC^i` part)** (`arxiv_ringcircs.tex:1785`):
`NC^i_ℝ =_sim NC^i_ℂ` for all `i : ℕ` on lexicographically ordered `ℂ = LexComplex`. -/
theorem nc_simEq_real_lexComplex (i : ℕ) : SimEq (NCRing ℝ i) (NCRing LexComplex i) := by
  have h1 : SimEq (NCRing ℝ i) (NCRing (NegCyclicRing ℝ 2) i) :=
    nc_simEq_real_negCyclic (by omega : 0 < 2) i
  have h2 : SimEq (NCRing (NegCyclicRing ℝ 2) i) (NCRing LexComplex i) :=
    simEq_iff.mpr
      ⟨simSub_NC_of_orderPreserving_ringHom lexComplex_zero_lt_one
          negCyclicTwoEquivLexComplex.toRingHom negCyclicTwoEquivLexComplex.injective
          negCyclicTwoEquivLexComplex_lt_iff i,
        simSub_NC_of_orderPreserving_ringHom
          (NegCyclicRing.zero_lt_one_lex (by omega : 0 < 2) Real.zero_lt_one)
          negCyclicTwoEquivLexComplex.symm.toRingHom negCyclicTwoEquivLexComplex.symm.injective
          (fun a b => by
            have h := negCyclicTwoEquivLexComplex_lt_iff
              (negCyclicTwoEquivLexComplex.symm a) (negCyclicTwoEquivLexComplex.symm b)
            change a < b ↔ negCyclicTwoEquivLexComplex.symm a < negCyclicTwoEquivLexComplex.symm b
            simpa only [RingEquiv.apply_symm_apply] using h.symm) i⟩
  exact simEq_trans h1 h2

/-- **Corollary 5.4 (`AC^i` part)** (`arxiv_ringcircs.tex:1785`):
`AC^i_ℝ =_sim AC^i_ℂ` for all `i : ℕ` on lexicographically ordered `ℂ = LexComplex`. -/
theorem ac_simEq_real_lexComplex (i : ℕ) : SimEq (ACRing ℝ i) (ACRing LexComplex i) := by
  have h1 : SimEq (ACRing ℝ i) (ACRing (NegCyclicRing ℝ 2) i) :=
    ac_simEq_real_negCyclic (by omega : 0 < 2) i
  have h2 : SimEq (ACRing (NegCyclicRing ℝ 2) i) (ACRing LexComplex i) :=
    simEq_iff.mpr
      ⟨simSub_AC_of_orderPreserving_ringHom lexComplex_zero_lt_one
          negCyclicTwoEquivLexComplex.toRingHom negCyclicTwoEquivLexComplex.injective
          negCyclicTwoEquivLexComplex_lt_iff i,
        simSub_AC_of_orderPreserving_ringHom
          (NegCyclicRing.zero_lt_one_lex (by omega : 0 < 2) Real.zero_lt_one)
          negCyclicTwoEquivLexComplex.symm.toRingHom negCyclicTwoEquivLexComplex.symm.injective
          (fun a b => by
            have h := negCyclicTwoEquivLexComplex_lt_iff
              (negCyclicTwoEquivLexComplex.symm a) (negCyclicTwoEquivLexComplex.symm b)
            change a < b ↔ negCyclicTwoEquivLexComplex.symm a < negCyclicTwoEquivLexComplex.symm b
            simpa only [RingEquiv.apply_symm_apply] using h.symm) i⟩
  exact simEq_trans h1 h2

end Corollary54

end

end Papers.arxiv_2302_13764
