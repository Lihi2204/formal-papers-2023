module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v1,
   https://arxiv.org/abs/2312.13934v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13934.LatticeIterates

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Unilateral Backward Shifts and Salas's Mixing Theorem

This module defines the unilateral backward shift $B_0$ on $\ell^p(\mathbb{N}, \mu)$
($1 \le p < \infty$) and $c_0(\mathbb{N}, \mu)$, proves its edgewise weight-ratio
boundedness criterion, and proves Salas's theorem (`[sal]`; `[gp]`, Theorem 8.2) that $I + B_0$
is topologically mixing whenever $B_0$ is bounded, all under standard Lean axioms
(`arXiv:2312.13934v1`, Section 5).

## Main declarations

- **Unilateral backward shift on $\mathbb{N}$**:
  `Papers.arxiv_2312_13934.unilateralNatDigraph`, `Papers.arxiv_2312_13934.unilateralShiftLp`,
  `Papers.arxiv_2312_13934.unilateralShiftC0`,
  `Papers.arxiv_2312_13934.exists_unilateralShift_lp_iff`,
  `Papers.arxiv_2312_13934.exists_unilateralShift_c0_iff`.
- **Salas's theorem**:
  `Papers.arxiv_2312_13934.salas_one_add_shift_isTopologicallyMixing_lp`,
  `Papers.arxiv_2312_13934.salas_one_add_shift_isTopologicallyMixing_c0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v1`, Section 5,
lines 927–945), proving Salas's theorem (`[sal]`; `[gp]`, Theorem 8.2) directly under standard
Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 3. Unilateral backward shift on $\mathbb{N}$ and boundedness criteria -/

section UnilateralShift

/-- The unilateral directed ray graph on $\mathbb{N}$ with edges $n \to n + 1$. -/
def unilateralNatDigraph : Digraph ℕ where
  Adj n m := m = n + 1

lemma unilateralNatDigraph_def : unilateralNatDigraph = ⟨fun n m ↦ m = n + 1⟩ := by rfl

@[simp, grind =] lemma unilateralNatDigraph_adj (n m : ℕ) :
    unilateralNatDigraph.Adj n m ↔ m = n + 1 := by rfl

/-- Every vertex in `unilateralNatDigraph` has a finite set of children `{n + 1}`. -/
theorem chi_finite_unilateralNat (n : ℕ) : (chi unilateralNatDigraph n).Finite :=
  (Set.finite_singleton (n + 1)).subset fun _ hm ↦ Set.mem_singleton_iff.mpr (mem_chi_iff.mp hm)

/-- Pointwise formula for `backwardShiftFun` on `unilateralNatDigraph`: `(B_0 f)(n) = f(n + 1)`. -/
@[simp] theorem backwardShiftFun_unilateralNat
    (hfin : ∀ n, (chi unilateralNatDigraph n).Finite) (f : ℕ → ℂ) (n : ℕ) :
    backwardShiftFun unilateralNatDigraph hfin f n = f (n + 1) := by
  rw [backwardShiftFun_eq_sum_finset _ hfin f (s := {n + 1}) (fun m ↦ by simp)]; simp

private lemma sum_unilateralShiftLp_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    {μ : ℕ → ℂ} {hμ : ∀ n, μ n ≠ 0} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ n, ‖μ n‖ ≤ C * ‖μ (n + 1)‖) (f : WeightedLp μ hμ p) (s : Finset ℕ) :
    ∑ n ∈ s, ‖μ n * f (n + 1)‖ ^ p.toReal ≤ (C * ‖f‖) ^ p.toReal := by
  have hpt : ∀ n, ‖μ n * f (n + 1)‖ ≤ C * ‖μ (n + 1) * f (n + 1)‖ := fun n ↦ by
    rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbdd n) (norm_nonneg _)
  calc ∑ n ∈ s, ‖μ n * f (n + 1)‖ ^ p.toReal
      ≤ ∑ n ∈ s, (C * ‖μ (n + 1) * f (n + 1)‖) ^ p.toReal := Finset.sum_le_sum fun n _ ↦
        Real.rpow_le_rpow (norm_nonneg _) (hpt n) hp.le
    _ = C ^ p.toReal * ∑ m ∈ s.map (addLeftEmbedding 1), ‖μ m * f m‖ ^ p.toReal := by
        rw [Finset.mul_sum, Finset.sum_map]
        exact Finset.sum_congr rfl fun n _ ↦ by
          rw [Real.mul_rpow hC (norm_nonneg _)]; simp only [addLeftEmbedding_apply, add_comm]
    _ ≤ C ^ p.toReal * ‖f‖ ^ p.toReal := by
        rw [← norm_toUnweightedLp f]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC _)
        simpa only [toUnweightedLp_apply] using lp.sum_rpow_le_norm_rpow hp (toUnweightedLp f) _
    _ = (C * ‖f‖) ^ p.toReal := (Real.mul_rpow hC (norm_nonneg f)).symm

private lemma memℓp_unilateralShift_aux {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : ℕ → ℂ}
    {hμ : ∀ n, μ n ≠ 0} {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ n, ‖μ n‖ ≤ C * ‖μ (n + 1)‖)
    (f : WeightedLp μ hμ p) : Memℓp (fun n : ℕ ↦ μ n * f (n + 1)) p := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine memℓp_infty ⟨C * ‖f‖, ?_⟩; rintro _ ⟨n, rfl⟩
    dsimp only; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hbdd n) (norm_nonneg _)).trans <| by
      rw [mul_assoc, ← norm_mul]
      exact mul_le_mul_of_nonneg_left (weightedLp_norm_mul_apply_le_norm f (n + 1)) hC
  · exact mem_of_forall_sum_le_weightedLp (sum_unilateralShiftLp_rpow_le
      (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top) hC hbdd f)

private lemma norm_unilateralShiftLp_raw_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : ℕ → ℂ}
    {hμ : ∀ n, μ n ≠ 0} {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ n, ‖μ n‖ ≤ C * ‖μ (n + 1)‖)
    (f : WeightedLp μ hμ p) :
    ‖mkWeightedLp (μ := μ) (hμ := hμ) (fun n ↦ f (n + 1))
      (memℓp_unilateralShift_aux hC hbdd f)‖ ≤ C * ‖f‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [← norm_toUnweightedLp]
    refine lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg f)) fun n ↦ ?_
    simp only [toUnweightedLp_apply, mkWeightedLp_apply, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hbdd n) (norm_nonneg _)).trans <| by
      rw [mul_assoc, ← norm_mul]
      exact mul_le_mul_of_nonneg_left (weightedLp_norm_mul_apply_le_norm f (n + 1)) hC
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
    refine norm_le_of_forall_sum_le_weightedLp hp_pos (mul_nonneg hC (norm_nonneg f)) fun s ↦ ?_
    simpa only [mkWeightedLp_apply] using sum_unilateralShiftLp_rpow_le hp_pos hC hbdd f s

/-- Continuous linear unilateral backward shift `(B_0 f)(n) = f(n + 1)` on `WeightedLp μ hμ p`. -/
noncomputable def unilateralShiftLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : ℕ → ℂ) (hμ : ∀ n, μ n ≠ 0)
    (C : ℝ) (hbdd : ∀ n, ‖μ n‖ ≤ C * ‖μ (n + 1)‖) :
    WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkWeightedLp (μ := μ) (hμ := hμ) (fun n ↦ f (n + 1))
        (memℓp_unilateralShift_aux (le_max_right C 0)
          (fun n ↦ (hbdd n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))) f)
      map_add' := fun _ _ ↦ SequenceSpace.WeightedLp.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ SequenceSpace.WeightedLp.ext fun _ ↦ by simp }
    (max C 0) (norm_unilateralShiftLp_raw_le (le_max_right C 0)
      (fun n ↦ (hbdd n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))))

@[simp, grind =] lemma unilateralShiftLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ : ℕ → ℂ) (hμ : ∀ n, μ n ≠ 0) (C : ℝ) (hbdd : ∀ n, ‖μ n‖ ≤ C * ‖μ (n + 1)‖)
    (f : WeightedLp μ hμ p) (n : ℕ) :
    unilateralShiftLp μ hμ C hbdd f n = f (n + 1) := by
  simp [unilateralShiftLp]

private lemma tendsto_unilateralShiftC0_aux {μ : ℕ → ℂ} {hμ : ∀ n, μ n ≠ 0} {C : ℝ}
    (hbdd : ∀ n, ‖μ n‖ ≤ C * ‖μ (n + 1)‖) (f : WeightedC0 μ hμ) :
    Filter.Tendsto (fun n : ℕ ↦ μ n * f (n + 1)) Filter.cofinite (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hf := (tendsto_zero_iff_norm_tendsto_zero.mp f.tendsto_mul).comp
    Nat.succ_injective.tendsto_cofinite
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [Function.comp_apply, mul_zero] using hf.const_mul C)
  change ‖μ n * f (n + 1)‖ ≤ C * ‖μ (n + 1) * f (n + 1)‖
  rw [norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbdd n) (norm_nonneg _)

/-- Continuous linear unilateral backward shift `(B_0 f)(n) = f(n + 1)` on `WeightedC0 μ hμ`. -/
noncomputable def unilateralShiftC0 (μ : ℕ → ℂ) (hμ : ∀ n, μ n ≠ 0)
    (C : ℝ) (hbdd : ∀ n, ‖μ n‖ ≤ C * ‖μ (n + 1)‖) :
    WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ f (n + 1), tendsto_unilateralShiftC0_aux
        (C := max C 0) (fun n ↦ (hbdd n).trans
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))) f⟩
      map_add' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl }
    (max C 0) fun f ↦ WeightedC0.norm_le_of_forall_le
      (mul_nonneg (le_max_right C 0) (norm_nonneg f)) fun n ↦ by
        change ‖μ n * f (n + 1)‖ ≤ max C 0 * ‖f‖
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right
          ((hbdd n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)))
          (norm_nonneg _)).trans <| by
            rw [mul_assoc, ← norm_mul]
            exact mul_le_mul_of_nonneg_left
              (WeightedC0.norm_mul_apply_le_norm f (n + 1)) (le_max_right C 0)

@[simp, grind =] lemma unilateralShiftC0_apply (μ : ℕ → ℂ) (hμ : ∀ n, μ n ≠ 0)
    (C : ℝ) (hbdd : ∀ n, ‖μ n‖ ≤ C * ‖μ (n + 1)‖) (f : WeightedC0 μ hμ) (n : ℕ) :
    unilateralShiftC0 μ hμ C hbdd f n = f (n + 1) := by
  simp [unilateralShiftC0]

/-- **Boundedness criterion for the unilateral backward shift on $\ell^p(\mathbb{N}, \mu)$**. -/
theorem exists_unilateralShift_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : ℕ → ℂ}
    {hμ : ∀ n, μ n ≠ 0} :
    (∃ B₀ : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      ∀ f n, B₀ f n = backwardShiftFun unilateralNatDigraph chi_finite_unilateralNat f n) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖μ n‖ ≤ C * ‖μ (n + 1)‖ :=
  ⟨fun ⟨B₀, hB₀⟩ ↦ ⟨‖B₀‖ + 1, by positivity, fun n ↦
    (norm_mul_le_opNorm_mul_adj_lp hB₀ (rfl : n + 1 = n + 1)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩,
    fun ⟨C, _, hbdd⟩ ↦ ⟨unilateralShiftLp μ hμ C hbdd, fun f n ↦ by
      rw [unilateralShiftLp_apply, backwardShiftFun_unilateralNat]⟩⟩

/-- **Boundedness criterion for the unilateral backward shift on $c_0(\mathbb{N}, \mu)$**. -/
theorem exists_unilateralShift_c0_iff {μ : ℕ → ℂ} {hμ : ∀ n, μ n ≠ 0} :
    (∃ B₀ : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      ∀ f n, B₀ f n = backwardShiftFun unilateralNatDigraph chi_finite_unilateralNat f n) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖μ n‖ ≤ C * ‖μ (n + 1)‖ :=
  ⟨fun ⟨B₀, hB₀⟩ ↦ ⟨‖B₀‖ + 1, by positivity, fun n ↦
    (norm_mul_le_opNorm_mul_adj_c0 hB₀ (rfl : n + 1 = n + 1)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩,
    fun ⟨C, _, hbdd⟩ ↦ ⟨unilateralShiftC0 μ hμ C hbdd, fun f n ↦ by
      rw [unilateralShiftC0_apply, backwardShiftFun_unilateralNat]⟩⟩

end UnilateralShift

/-! ### 4. Salas's theorem: $I + B_0$ is topologically mixing whenever $B_0$ is bounded -/

section SalasTheorem

private noncomputable def fallingPoly (d : ℕ) : Polynomial ℂ :=
  ∏ k ∈ Finset.range d, (Polynomial.X - Polynomial.C (k : ℂ))

private lemma monic_fallingPoly (d : ℕ) : (fallingPoly d).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (k : ℂ)

private lemma natDegree_fallingPoly (d : ℕ) : (fallingPoly d).natDegree = d := by
  dsimp only [fallingPoly]
  rw [Polynomial.natDegree_prod_of_monic (s := Finset.range d)
    (f := fun k : ℕ ↦ Polynomial.X - Polynomial.C (k : ℂ))
    (fun k _ ↦ Polynomial.monic_X_sub_C (k : ℂ))]
  calc ∑ k ∈ Finset.range d, (Polynomial.X - Polynomial.C (k : ℂ)).natDegree
      = ∑ _k ∈ Finset.range d, 1 := Finset.sum_congr rfl fun k _ ↦ Polynomial.natDegree_X_sub_C _
    _ = d := by simp

private lemma eval_fallingPoly (d : ℕ) (z : ℂ) :
    (fallingPoly d).eval z = ∏ k ∈ Finset.range d, (z - (k : ℂ)) := by
  simp [fallingPoly, Polynomial.eval_prod]

private noncomputable def salasLimitMatrix (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.of fun i j ↦ (fallingPoly i.1).eval ((M + 1 + j.1 : ℕ) : ℂ)

private lemma det_salasLimitMatrix_ne_zero (M : ℕ) : (salasLimitMatrix M).det ≠ 0 := by
  let v : Fin (M + 1) → ℂ := fun j ↦ ((M + 1 + j.1 : ℕ) : ℂ)
  have hv : Function.Injective v := fun j₁ j₂ h ↦
    Fin.ext (by have := Nat.cast_inj.mp h; omega)
  have heval : (Matrix.vandermonde v).det =
      (Matrix.of fun j i : Fin (M + 1) ↦ (fallingPoly i.1).eval (v j)).det :=
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v (fun i ↦ fallingPoly i.1)
      (fun i ↦ natDegree_fallingPoly i.1) (fun i ↦ monic_fallingPoly i.1)
  have htr : (salasLimitMatrix M).transpose =
      Matrix.of fun j i : Fin (M + 1) ↦ (fallingPoly i.1).eval (v j) := by ext j i; rfl
  rw [← Matrix.det_transpose, htr, ← heval]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hv

private lemma cast_factorial_add_eq_mul_falling (m d : ℕ) :
    (((m + d).factorial : ℕ) : ℂ) =
      (m.factorial : ℂ) * ∏ k ∈ Finset.range d, (((m + d : ℕ) : ℂ) - (k : ℂ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ']
    have hshift : (∏ k ∈ Finset.range d, (((m + (d + 1) : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ))) =
        ∏ k ∈ Finset.range d, (((m + d : ℕ) : ℂ) - (k : ℂ)) :=
      Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
    rw [hshift, Nat.cast_zero, sub_zero, ← mul_assoc, ← ih,
      show m + (d + 1) = (m + d) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma cast_descFactorial_eq_prod {n m : ℕ} (hnm : m ≤ n) :
    ((n.descFactorial m : ℕ) : ℂ) = ∏ r ∈ Finset.range m, ((n : ℂ) - (r : ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), Finset.prod_range_succ,
      Nat.cast_sub (by omega), mul_comm]

private lemma choose_le_pow_nat (n l : ℕ) : Nat.choose n l ≤ n ^ l :=
  (Nat.le_mul_of_pos_left (Nat.choose n l) (Nat.factorial_pos l)).trans
    (Nat.descFactorial_eq_factorial_mul_choose n l ▸ Nat.descFactorial_le_pow n l)

private lemma tendsto_factorial_mul_choose_div_pow (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((m.factorial : ℕ) : ℂ) * (Nat.choose n m : ℂ) / (n : ℂ) ^ m)
      Filter.atTop (nhds (1 : ℂ)) := by
  have h1 : ∀ r : ℕ, Filter.Tendsto (fun n : ℕ ↦ (1 : ℂ) - (r : ℂ) / (n : ℂ))
      Filter.atTop (nhds (1 : ℂ)) := fun r ↦ by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) Filter.atTop (nhds (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (hinv.const_mul (r : ℂ))
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ ∏ r ∈ Finset.range m, ((1 : ℂ) - (r : ℂ) / (n : ℂ)))
      Filter.atTop (nhds (1 : ℂ)) := by
    simpa using tendsto_finsetProd (Finset.range m) fun r _ ↦ h1 r
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max m 1)] with n hn
  have hm_le : m ≤ n := (le_max_left m 1).trans hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (le_max_right m 1).trans hn; omega)
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
    cast_descFactorial_eq_prod hm_le, show (n : ℂ) ^ m = ∏ _r ∈ Finset.range m, (n : ℂ) by simp,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [sub_div, div_self hn0]

private noncomputable def salasMatrix (M n : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.of fun i j ↦
    (((M + 1 + j.1).factorial : ℕ) : ℂ) * (Nat.choose n (M + 1 + j.1 - i.1) : ℂ) /
      (n : ℂ) ^ (M + 1 + j.1 - i.1)

private lemma tendsto_salasMatrix (M : ℕ) :
    Filter.Tendsto (salasMatrix M) Filter.atTop (nhds (salasLimitMatrix M)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  dsimp only [salasMatrix, salasLimitMatrix, Matrix.of_apply]
  let m : ℕ := M + 1 + j.1 - i.1
  have hmi : m + i.1 = M + 1 + j.1 := by dsimp only [m]; omega
  have hm_fac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hconst : (((M + 1 + j.1).factorial : ℕ) : ℂ) / ((m.factorial : ℕ) : ℂ) =
      (fallingPoly i.1).eval ((M + 1 + j.1 : ℕ) : ℂ) := by
    rw [eval_fallingPoly, ← hmi, cast_factorial_add_eq_mul_falling m i.1,
      mul_div_cancel_left₀ _ hm_fac]
  have hlim := (tendsto_factorial_mul_choose_div_pow m).const_mul
    ((((M + 1 + j.1).factorial : ℕ) : ℂ) / ((m.factorial : ℕ) : ℂ))
  rw [mul_one, hconst] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [← hconst]
  change (((M + 1 + j.1).factorial : ℕ) : ℂ) / ((m.factorial : ℕ) : ℂ) *
      (((m.factorial : ℕ) : ℂ) * (Nat.choose n m : ℂ) / (n : ℂ) ^ m) =
    (((M + 1 + j.1).factorial : ℕ) : ℂ) * (Nat.choose n m : ℂ) / (n : ℂ) ^ m
  field_simp [hm_fac]

private lemma one_add_shift_pow_eval {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (eval : Z →ₗ[ℂ] (ℕ → ℂ)) {B₀ : Z →L[ℂ] Z}
    (hB₀ : ∀ z s, eval (B₀ z) s = eval z (s + 1)) (n : ℕ) (z : Z) (s : ℕ) :
    eval (((ContinuousLinearMap.id ℂ Z + B₀) ^ n) z) s =
      ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * eval z (s + l) := by
  let T : Z →L[ℂ] Z := ContinuousLinearMap.id ℂ Z + B₀
  change eval ((T ^ n) z) s = _
  induction n generalizing z s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp]
    have hTz : T z = z + B₀ z := by
      dsimp only [T]
      rw [add_apply, ContinuousLinearMap.coe_id', id_eq]
    rw [hTz, map_add (T ^ n), map_add eval, Pi.add_apply, ih z s,
      show eval ((T ^ n) (B₀ z)) s =
        ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * eval z (s + (l + 1)) by
        rw [ih (B₀ z) s]; exact Finset.sum_congr rfl fun l _ ↦ by
          rw [hB₀, show s + l + 1 = s + (l + 1) by omega]]
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n,
      Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero, Nat.choose_self]
    have hmid :
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℂ) * eval z (s + (k + 1))) +
        (∑ k ∈ Finset.range n, (Nat.choose n k : ℂ) * eval z (s + (k + 1))) =
        ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℂ) * eval z (s + (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.choose_succ_succ n k, Nat.cast_add, add_mul]; ring
    linear_combination hmid

private lemma one_add_shift_pow_basis {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (eval : Z →ₗ[ℂ] (ℕ → ℂ)) (e : ℕ → Z)
    (he : ∀ m s, eval (e m) s = if s = m then 1 else 0)
    {B₀ : Z →L[ℂ] Z} (hB₀ : ∀ z s, eval (B₀ z) s = eval z (s + 1)) (n m s : ℕ) :
    eval (((ContinuousLinearMap.id ℂ Z + B₀) ^ n) (e m)) s =
      if s ≤ m then (Nat.choose n (m - s) : ℂ) else 0 := by
  rw [one_add_shift_pow_eval eval hB₀]
  by_cases hsm : s ≤ m
  · simp only [hsm, ↓reduceIte]
    by_cases hmn : m - s ≤ n
    · rw [Finset.sum_eq_single (m - s)]
      · rw [he m (s + (m - s)), show s + (m - s) = m by omega]; simp
      · intro l _ hne; rw [he m (s + l)]; simp [show s + l ≠ m by omega]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      exact Finset.sum_eq_zero fun l hl ↦ by
        have := Finset.mem_range.mp hl
        rw [he m (s + l)]; simp [show s + l ≠ m by omega]
  · simp only [hsm, ↓reduceIte]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [he m (s + l)]; simp [show s + l ≠ m by omega]

private noncomputable def salasBVec {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (M : ℕ) (eval : Z →ₗ[ℂ] (ℕ → ℂ)) (T : Z →L[ℂ] Z) (u' v' : Z) (n : ℕ)
    (i : Fin (M + 1)) : ℂ :=
  (eval v' i.1 - eval ((T ^ n) u') i.1) / (n : ℂ) ^ (M - i.1)

private noncomputable def salasCTilde (M : ℕ) (bVec : ℕ → Fin (M + 1) → ℂ) (n : ℕ) :
    Fin (M + 1) → ℂ :=
  ((salasMatrix M n).det)⁻¹ • ((salasMatrix M n).adjugate.mulVec (bVec n))

private noncomputable def salasAlpha (M : ℕ) (cTilde : ℕ → Fin (M + 1) → ℂ) (n : ℕ)
    (j : Fin (M + 1)) : ℂ :=
  cTilde n j * (((M + 1 + j.1).factorial : ℕ) : ℂ) / (n : ℂ) ^ (j.1 + 1)

private noncomputable def salasWSeq {Z : Type*} [AddCommMonoid Z] [Module ℂ Z]
    (M : ℕ) (e : ℕ → Z) (αCoeff : ℕ → Fin (M + 1) → ℂ) (n : ℕ) : Z :=
  ∑ j : Fin (M + 1), αCoeff n j • e (M + 1 + j.1)

private lemma salas_bVec_bdd {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (M : ℕ) (eval : Z →ₗ[ℂ] (ℕ → ℂ)) {B₀ : Z →L[ℂ] Z}
    (hB₀ : ∀ z s, eval (B₀ z) s = eval z (s + 1))
    (u' v' : Z) (hu' : ∀ s > M, eval u' s = 0) {n : ℕ} (hn1 : 1 ≤ n) (i : Fin (M + 1)) :
    ‖salasBVec M eval (ContinuousLinearMap.id ℂ Z + B₀) u' v' n i‖ ≤
      (∑ k : Fin (M + 1), ‖eval v' k.1‖) + (∑ r ∈ Finset.range (M + 1), ‖eval u' r‖) := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpow_ge1 : (1 : ℝ) ≤ ‖(n : ℂ) ^ (M - i.1)‖ := by
    rw [norm_pow, Complex.norm_natCast]; exact one_le_pow₀ hn_pos
  have hTu' : eval (((ContinuousLinearMap.id ℂ Z + B₀) ^ n) u') i.1 =
      ∑ l ∈ Finset.range (M - i.1 + 1), (Nat.choose n l : ℂ) * eval u' (i.1 + l) := by
    rw [one_add_shift_pow_eval eval hB₀]
    by_cases hle : M - i.1 ≤ n
    · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l hl₁ hl₂ ↦ ?_).symm
      rw [Finset.mem_range] at hl₂
      rw [hu' (i.1 + l) (by omega), mul_zero]
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun l hl₁ hl₂ ↦ ?_
      rw [Finset.mem_range] at hl₂
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  dsimp only [salasBVec]
  rw [sub_div, hTu', Finset.sum_div]
  have hv_le : ‖eval v' i.1 / (n : ℂ) ^ (M - i.1)‖ ≤ ∑ k : Fin (M + 1), ‖eval v' k.1‖ := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hpow_ge1).trans
      (Finset.single_le_sum (f := fun k : Fin (M + 1) ↦ ‖eval v' k.1‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
  have hu_le : ‖∑ l ∈ Finset.range (M - i.1 + 1),
      ((Nat.choose n l : ℂ) * eval u' (i.1 + l)) / (n : ℂ) ^ (M - i.1)‖ ≤
      ∑ r ∈ Finset.range (M + 1), ‖eval u' r‖ := by
    calc ‖∑ l ∈ Finset.range (M - i.1 + 1),
            ((Nat.choose n l : ℂ) * eval u' (i.1 + l)) / (n : ℂ) ^ (M - i.1)‖
        ≤ ∑ l ∈ Finset.range (M - i.1 + 1), ‖eval u' (i.1 + l)‖ :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun l hl ↦ by
            have hlM : l ≤ M - i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            have hch : (Nat.choose n l : ℝ) ≤ (n : ℝ) ^ (M - i.1) :=
              (by exact_mod_cast choose_le_pow_nat n l : (Nat.choose n l : ℝ) ≤ (n : ℝ) ^ l).trans
                (pow_le_pow_right₀ hn_pos hlM)
            rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast,
              mul_div_right_comm]
            exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr hch)
      _ = ∑ r ∈ (Finset.range (M - i.1 + 1)).map (addLeftEmbedding i.1), ‖eval u' r‖ := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ r ∈ Finset.range (M + 1), ‖eval u' r‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
            obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hr
            simp only [addLeftEmbedding_apply]
            exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega))
            (fun _ _ _ ↦ norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add hv_le hu_le)

private lemma salas_cTilde_bdd (M : ℕ) (bVec : ℕ → Fin (M + 1) → ℂ) {B_rhs : ℝ}
    (hB_rhs : 0 ≤ B_rhs) (hbVec : ∀ n ≥ 1, ∀ i : Fin (M + 1), ‖bVec n i‖ ≤ B_rhs) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ᶠ n in Filter.atTop, (salasMatrix M n).det ≠ 0) ∧
      (∀ᶠ n in Filter.atTop, ∀ j : Fin (M + 1), ‖salasCTilde M bVec n j‖ ≤ K) := by
  have hdet_lim : Filter.Tendsto (fun n ↦ (salasMatrix M n).det)
      Filter.atTop (nhds (salasLimitMatrix M).det) :=
    (continuous_id.matrix_det.tendsto _).comp (tendsto_salasMatrix M)
  have hadj_lim : Filter.Tendsto (fun n ↦ (salasMatrix M n).adjugate)
      Filter.atTop (nhds (salasLimitMatrix M).adjugate) :=
    (continuous_id.matrix_adjugate.tendsto _).comp (tendsto_salasMatrix M)
  have hdet0 : (salasLimitMatrix M).det ≠ 0 := det_salasLimitMatrix_ne_zero M
  have hev_det : ∀ᶠ n in Filter.atTop, (salasMatrix M n).det ≠ 0 := hdet_lim.eventually_ne hdet0
  let invEntry : Fin (M + 1) → Fin (M + 1) → ℝ := fun j i ↦
    ‖((salasLimitMatrix M).det)⁻¹ * (salasLimitMatrix M).adjugate j i‖ + 1
  let C_inv : ℝ := ∑ j : Fin (M + 1), ∑ i : Fin (M + 1), invEntry j i
  have hev_inv_bdd : ∀ᶠ n in Filter.atTop, ∀ j i : Fin (M + 1),
      ‖((salasMatrix M n).det)⁻¹ * (salasMatrix M n).adjugate j i‖ ≤ invEntry j i := by
    rw [Filter.eventually_all]; intro j; rw [Filter.eventually_all]; intro i
    have hlim := (hdet_lim.inv₀ hdet0).mul ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hadj_lim j)) i)
    exact (Metric.tendsto_nhds.mp hlim.norm 1 one_pos).mono fun n hn ↦ by
      rw [Real.dist_eq] at hn; dsimp only [invEntry]; linarith [abs_lt.mp hn]
  have hC_inv : 0 ≤ C_inv :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp only [invEntry]; positivity
  refine ⟨C_inv * B_rhs, mul_nonneg hC_inv hB_rhs, hev_det, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hev_inv_bdd] with n hn1 hinv j
  dsimp only [salasCTilde, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
  rw [Finset.mul_sum]
  calc ‖∑ i : Fin (M + 1),
          ((salasMatrix M n).det)⁻¹ * ((salasMatrix M n).adjugate j i * bVec n i)‖
      ≤ ∑ i : Fin (M + 1), invEntry j i * B_rhs :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
          rw [← mul_assoc, norm_mul]
          exact mul_le_mul (hinv j i) (hbVec n hn1 i) (norm_nonneg _)
            (by dsimp only [invEntry]; positivity)
    _ = (∑ i : Fin (M + 1), invEntry j i) * B_rhs := (Finset.sum_mul _ _ _).symm
    _ ≤ C_inv * B_rhs := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun x : Fin (M + 1) ↦ ∑ i : Fin (M + 1), invEntry x i)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp only [invEntry]; positivity)
          (Finset.mem_univ j))
        hB_rhs

private lemma salas_alpha_tendsto (M : ℕ) (cTilde : ℕ → Fin (M + 1) → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ᶠ n in Filter.atTop, ∀ j : Fin (M + 1), ‖cTilde n j‖ ≤ K) (j : Fin (M + 1)) :
    Filter.Tendsto (fun n ↦ salasAlpha M cTilde n j) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1n : Filter.Tendsto
      (fun n : ℕ ↦ K * ((M + 1 + j.1).factorial : ℝ) * ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr
      fun _ ↦ rfl).const_mul (K * ((M + 1 + j.1).factorial : ℝ))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1n
  filter_upwards [Filter.eventually_ge_atTop 1, hc] with n hn1 hcj
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpow1 : (n : ℝ) ^ 1 ≤ (n : ℝ) ^ (j.1 + 1) := pow_le_pow_right₀ hn_pos (by omega)
  dsimp only [salasAlpha]
  rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
  calc ‖cTilde n j‖ * ((M + 1 + j.1).factorial : ℝ) / (n : ℝ) ^ (j.1 + 1)
      ≤ K * ((M + 1 + j.1).factorial : ℝ) / (n : ℝ) ^ 1 :=
        div_le_div₀ (mul_nonneg hK (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (hcj j) (Nat.cast_nonneg _))
          (by positivity) hpow1
    _ = K * ((M + 1 + j.1).factorial : ℝ) * ((n : ℝ))⁻¹ := by rw [pow_one, div_eq_mul_inv]

private lemma salas_rem_eq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (M : ℕ) (eval : Z →ₗ[ℂ] (ℕ → ℂ)) (e : ℕ → Z)
    (hext : ∀ z₁ z₂ : Z, (∀ s, eval z₁ s = eval z₂ s) → z₁ = z₂)
    (he : ∀ m s, eval (e m) s = if s = m then 1 else 0)
    {B₀ : Z →L[ℂ] Z} (hB₀ : ∀ z s, eval (B₀ z) s = eval z (s + 1))
    (u' v' : Z) (hu' : ∀ s > M, eval u' s = 0) (hv' : ∀ s > M, eval v' s = 0)
    (hev_det : ∀ᶠ n in Filter.atTop, (salasMatrix M n).det ≠ 0) :
    let T : Z →L[ℂ] Z := ContinuousLinearMap.id ℂ Z + B₀
    let bVec := salasBVec M eval T u' v'
    let cTilde := salasCTilde M bVec
    let wSeq := salasWSeq M e (salasAlpha M cTilde)
    ∀ᶠ n in Filter.atTop,
      (T ^ n) (u' + wSeq n) - v' =
        ∑ r ∈ Finset.Icc (M + 1) (2 * M + 1), eval ((T ^ n) (wSeq n)) r • e r := by
  intro T bVec cTilde wSeq
  filter_upwards [Filter.eventually_ge_atTop 1, hev_det] with n hn1 hdet_ne
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul_c : (salasMatrix M n).mulVec (cTilde n) = bVec n := by
    dsimp only [cTilde, salasCTilde]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  refine hext _ _ fun s ↦ ?_
  rw [map_sub, Pi.sub_apply, ContinuousLinearMap.map_add, map_add, Pi.add_apply,
    map_sum, Finset.sum_apply]
  have hrhs : (∑ r ∈ Finset.Icc (M + 1) (2 * M + 1),
        eval (eval ((T ^ n) (wSeq n)) r • e r) s) =
      if s ∈ Finset.Icc (M + 1) (2 * M + 1) then eval ((T ^ n) (wSeq n)) s else 0 := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, he, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
  rw [hrhs]
  by_cases hsM : s ≤ M
  · have hnot : s ∉ Finset.Icc (M + 1) (2 * M + 1) := by rw [Finset.mem_Icc]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    let i : Fin (M + 1) := ⟨s, by omega⟩
    have hTw : eval ((T ^ n) (wSeq n)) s =
        (n : ℂ) ^ (M - i.1) * ((salasMatrix M n).mulVec (cTilde n) i) := by
      simp only [wSeq, salasWSeq, map_sum, ContinuousLinearMap.map_smul, LinearMap.map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, T, one_add_shift_pow_basis eval e he hB₀]
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs_le : s ≤ M + 1 + j.1 := by omega
      simp only [hs_le, ↓reduceIte, salasAlpha, salasMatrix, Matrix.of_apply]
      have hexp : M + 1 + j.1 - s = (M - s) + (j.1 + 1) := by omega
      have hp0 : (n : ℂ) ^ (M - s) ≠ 0 := pow_ne_zero _ hn0
      have hp1 : (n : ℂ) ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ hn0
      dsimp only [i]; rw [hexp, pow_add, pow_succ]; field_simp [hp0, hp1]; ring
    rw [hTw, hmul_c]; dsimp only [bVec, salasBVec, i]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hn0)]; ring
  · have hTu_zero : eval ((T ^ n) u') s = 0 := by
      rw [one_add_shift_pow_eval eval hB₀]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [hu' (s + l) (by omega), mul_zero]
    rw [hTu_zero, hv' s (by omega), zero_add, sub_zero]
    by_cases hs2 : s ≤ 2 * M + 1
    · exact (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hs2⟩) h).symm
    · have hnot : s ∉ Finset.Icc (M + 1) (2 * M + 1) := by rw [Finset.mem_Icc]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      simp only [wSeq, salasWSeq, map_sum, ContinuousLinearMap.map_smul, LinearMap.map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, T, one_add_shift_pow_basis eval e he hB₀]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show ¬(s ≤ M + 1 + j.1) by omega]

private lemma salas_mid_tendsto {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (M : ℕ) (eval : Z →ₗ[ℂ] (ℕ → ℂ)) (e : ℕ → Z)
    (he : ∀ m s, eval (e m) s = if s = m then 1 else 0)
    {B₀ : Z →L[ℂ] Z} (hB₀ : ∀ z s, eval (B₀ z) s = eval z (s + 1))
    (cTilde : ℕ → Fin (M + 1) → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ᶠ n in Filter.atTop, ∀ j : Fin (M + 1), ‖cTilde n j‖ ≤ K)
    {r : ℕ} (hr : r ∈ Finset.Icc (M + 1) (2 * M + 1)) :
    Filter.Tendsto
      (fun n ↦ eval (((ContinuousLinearMap.id ℂ Z + B₀) ^ n)
        (salasWSeq M e (salasAlpha M cTilde) n)) r)
      Filter.atTop (nhds 0) := by
  have hr_ge : M + 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hterm : ∀ j : Fin (M + 1), Filter.Tendsto
      (fun n ↦ salasAlpha M cTilde n j *
        eval (((ContinuousLinearMap.id ℂ Z + B₀) ^ n) (e (M + 1 + j.1))) r)
      Filter.atTop (nhds 0) := fun j ↦ by
    by_cases hrj : r ≤ M + 1 + j.1
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1n : Filter.Tendsto
          (fun n : ℕ ↦ K * ((M + 1 + j.1).factorial : ℝ) * ((n : ℝ))⁻¹)
          Filter.atTop (nhds 0) := by
        simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr
          fun _ ↦ rfl).const_mul (K * ((M + 1 + j.1).factorial : ℝ))
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h1n
      filter_upwards [Filter.eventually_ge_atTop 1, hc] with n hn1 hcj
      have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      rw [one_add_shift_pow_basis eval e he hB₀]
      simp only [hrj, ↓reduceIte, salasAlpha]
      rw [div_mul_eq_mul_div, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast, norm_pow, Complex.norm_natCast]
      have hch : (Nat.choose n (M + 1 + j.1 - r) : ℝ) ≤ (n : ℝ) ^ j.1 :=
        (by exact_mod_cast choose_le_pow_nat n (M + 1 + j.1 - r) :
          (Nat.choose n (M + 1 + j.1 - r) : ℝ) ≤ (n : ℝ) ^ (M + 1 + j.1 - r)).trans
          (pow_le_pow_right₀ hn_pos (by omega))
      have hn_ne : (n : ℝ) ^ j.1 ≠ 0 := pow_ne_zero _ (by linarith)
      have hden_nonneg : 0 ≤ (n : ℝ) ^ j.1 * (n : ℝ) :=
        mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg n)
      calc ‖cTilde n j‖ * ((M + 1 + j.1).factorial : ℝ) *
              (Nat.choose n (M + 1 + j.1 - r) : ℝ) / (n : ℝ) ^ (j.1 + 1)
          ≤ K * ((M + 1 + j.1).factorial : ℝ) * (n : ℝ) ^ j.1 / ((n : ℝ) ^ j.1 * (n : ℝ)) := by
            rw [pow_succ]
            exact div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_right (hcj j) (Nat.cast_nonneg _)) hch
                (Nat.cast_nonneg _) (mul_nonneg hK (Nat.cast_nonneg _)))
              hden_nonneg
        _ = K * ((M + 1 + j.1).factorial : ℝ) * ((n : ℝ))⁻¹ := by
            rw [mul_comm ((n : ℝ) ^ j.1) (n : ℝ), mul_div_mul_right _ _ hn_ne, div_eq_mul_inv]
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [one_add_shift_pow_basis eval e he hB₀]; simp [hrj]
  have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
  simp only [Finset.sum_const_zero] at hsum
  exact hsum.congr fun n ↦ by
    simp only [salasWSeq, map_sum, ContinuousLinearMap.map_smul, LinearMap.map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem salas_one_add_shift_mixing_aux {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (eval : Z →ₗ[ℂ] (ℕ → ℂ)) (e : ℕ → Z)
    (hext : ∀ z₁ z₂ : Z, (∀ s, eval z₁ s = eval z₂ s) → z₁ = z₂)
    (he : ∀ m s, eval (e m) s = if s = m then 1 else 0)
    (hhasSum : ∀ z : Z, HasSum (fun s : ℕ ↦ eval z s • e s) z)
    {B₀ : Z →L[ℂ] Z} (hB₀ : ∀ z s, eval (B₀ z) s = eval z (s + 1)) :
    Dynamics.IsTopologicallyMixing ⇑(1 + B₀) := by
  let T : Z →L[ℂ] Z := ContinuousLinearMap.id ℂ Z + B₀
  change Dynamics.IsTopologicallyMixing ⇑T
  rw [Dynamics.isTopologicallyMixing_clm_iff]
  intro U V hU ⟨u₀, hu₀⟩ hV ⟨v₀, hv₀⟩
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  obtain ⟨εV, hεV, hballV⟩ := Metric.isOpen_iff.mp hV v₀ hv₀
  obtain ⟨S₁, hS₁⟩ := Metric.tendsto_atTop.mp (hhasSum u₀) (ε / 2) (half_pos hε)
  obtain ⟨S₂, hS₂⟩ := Metric.tendsto_atTop.mp (hhasSum v₀) (εV / 2) (half_pos hεV)
  let M : ℕ := (S₁ ∪ S₂).sup id
  let u' : Z := ∑ s ∈ Finset.range (M + 1), eval u₀ s • e s
  let v' : Z := ∑ s ∈ Finset.range (M + 1), eval v₀ s • e s
  have hu' : dist u' u₀ < ε / 2 := hS₁ (Finset.range (M + 1)) fun s hs ↦ Finset.mem_range.mpr <|
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left S₂ hs))
  have hv' : dist v' v₀ < εV / 2 := hS₂ (Finset.range (M + 1)) fun s hs ↦ Finset.mem_range.mpr <|
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right S₁ hs))
  have heval_u'_gt : ∀ s > M, eval u' s = 0 := fun s hs ↦ by
    simp only [u', map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, he]
    exact Finset.sum_eq_zero fun r hr ↦ by
      have := Finset.mem_range.mp hr; simp [show s ≠ r by omega]
  have heval_v'_gt : ∀ s > M, eval v' s = 0 := fun s hs ↦ by
    simp only [v', map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, he]
    exact Finset.sum_eq_zero fun r hr ↦ by
      have := Finset.mem_range.mp hr; simp [show s ≠ r by omega]
  let bVec := salasBVec M eval T u' v'
  let cTilde := salasCTilde M bVec
  let αCoeff := salasAlpha M cTilde
  let wSeq := salasWSeq M e αCoeff
  let B_rhs : ℝ := (∑ k : Fin (M + 1), ‖eval v' k.1‖) +
    (∑ r ∈ Finset.range (M + 1), ‖eval u' r‖)
  have hB_rhs : 0 ≤ B_rhs :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  obtain ⟨K, hK, hev_det, hev_c_bdd⟩ := salas_cTilde_bdd M bVec hB_rhs fun n hn1 i ↦
    salas_bVec_bdd M eval hB₀ u' v' heval_u'_gt hn1 i
  have hw_tendsto : Filter.Tendsto wSeq Filter.atTop (nhds 0) := by
    have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ by
      simpa only [zero_smul] using
        (salas_alpha_tendsto M cTilde hK hev_c_bdd j).smul_const (e (M + 1 + j.1))
    simp only [Finset.sum_const_zero] at hsum
    exact hsum
  have hrem_eq := salas_rem_eq M eval e hext he hB₀ u' v' heval_u'_gt heval_v'_gt hev_det
  have hdiff_tendsto : Filter.Tendsto
      (fun n ↦ (T ^ n) (u' + wSeq n) - v') Filter.atTop (nhds 0) := by
    have hsum := tendsto_finsetSum (Finset.Icc (M + 1) (2 * M + 1)) fun r hr ↦ by
      simpa only [zero_smul] using
        (salas_mid_tendsto M eval e he hB₀ cTilde hK hev_c_bdd hr).smul_const (e r)
    simp only [Finset.sum_const_zero] at hsum
    exact hsum.congr' (hrem_eq.mono fun _ h ↦ h.symm)
  have hev_u : ∀ᶠ n in Filter.atTop, u' + wSeq n ∈ U :=
    (Metric.tendsto_nhds.mp hw_tendsto (ε / 2) (half_pos hε)).mono fun n hn ↦
      hballU <| Metric.mem_ball.mpr <|
        (dist_triangle _ u' u₀).trans_lt
          ((add_lt_add (by simpa [dist_eq_norm] using hn) hu').trans_eq (add_halves ε))
  have hev_v : ∀ᶠ n in Filter.atTop, (T ^ n) (u' + wSeq n) ∈ V :=
    (Metric.tendsto_nhds.mp hdiff_tendsto (εV / 2) (half_pos hεV)).mono fun n hn ↦
      hballV <| Metric.mem_ball.mpr <|
        (dist_triangle _ v' v₀).trans_lt
          ((add_lt_add (by simpa [dist_eq_norm] using hn) hv').trans_eq (add_halves εV))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev_u.and hev_v)
  exact ⟨N, fun n hn ↦ ⟨(T ^ n) (u' + wSeq n), ⟨u' + wSeq n, (hN n hn).1, rfl⟩,
    (hN n hn).2⟩⟩

/-- **Salas's theorem on $\ell^p(\mathbb{N}, \mu)$ (`1 ≤ p < ∞`)**: for any bounded unilateral
backward shift $B_0$ on `WeightedLp μ hμ p`, $1 + B_0$ is topologically mixing. -/
theorem salas_one_add_shift_isTopologicallyMixing_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ → ℂ} {hμ : ∀ n, μ n ≠ 0} {B₀ : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB₀ : ∀ f n, B₀ f n = f (n + 1)) :
    Dynamics.IsTopologicallyMixing ⇑(1 + B₀) :=
  salas_one_add_shift_mixing_aux
    { toFun := fun f : WeightedLp μ hμ p ↦ (f : ℕ → ℂ)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (weightedLpBasisVec μ hμ p) (fun _ _ h ↦ SequenceSpace.WeightedLp.ext h)
    (fun m s ↦ weightedLpBasisVec_apply m s) (fun f ↦ hasSum_weightedLpBasisVec hp f) hB₀

/-- **Salas's theorem on $c_0(\mathbb{N}, \mu)$**: for any bounded unilateral backward shift $B_0$
on `WeightedC0 μ hμ`, $1 + B_0$ is topologically mixing. -/
theorem salas_one_add_shift_isTopologicallyMixing_c0 {μ : ℕ → ℂ} {hμ : ∀ n, μ n ≠ 0}
    {B₀ : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB₀ : ∀ f n, B₀ f n = f (n + 1)) :
    Dynamics.IsTopologicallyMixing ⇑(1 + B₀) :=
  salas_one_add_shift_mixing_aux
    { toFun := fun f : WeightedC0 μ hμ ↦ (f : ℕ → ℂ)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (WeightedC0.basisVec μ hμ) (fun _ _ h ↦ WeightedC0.ext h)
    (fun m s ↦ WeightedC0.basisVec_apply m s) (fun f ↦ WeightedC0.hasSum_basisVec f) hB₀

end SalasTheorem

end Papers.arxiv_2312_13934
