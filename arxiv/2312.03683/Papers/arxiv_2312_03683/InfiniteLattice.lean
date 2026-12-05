module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Fotopoulos, Nikos I. Karachalios,
   Vassilis Koukouloyannis, Paris Kyriazopoulos, Kostas Vetas, "The discrete nonlinear
   Schr\"odinger equation with linear gain and nonlinear loss: the infinite lattice with nonzero
   boundary conditions and its finite dimensional approximations", arXiv:2312.03683 (v1),
   https://arxiv.org/abs/2312.03683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03683.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall

/-!
# Infinite Lattice Well-Posedness, Generalized NZBC & Finite Lattice Norm Equivalence

Formalizes Section 2 (Theorem 2.1, Subsection 2.1 including counterexamples and the sharp
`h`-dependent repair for the finite-lattice norm equivalence) and Subsection 5.5 (Corollary 5.1)
of Fotopoulos–Karachalios–Koukouloyannis–Kyriazopoulos–Vetas (`arXiv:2312.03683v1`), under
standard Lean axioms.

## Main results

- `Papers.«arxiv-2312.03683».infSeq_norm_le_of_le`: embedding `‖U‖_p ≤ ‖U‖_q` for `1 ≤ q ≤ p ≤ ∞`.
- `Papers.«arxiv-2312.03683».infLaplacianCLM`, `infShiftedVF`: bounded discrete Laplacian and
  `C¹` shifted evolution vector field on `InfSeq p`.
- `Papers.«arxiv-2312.03683».exists_maximal_solution_infShiftedVF`,
  `tendsto_norm_atTop_of_bddAbove`, `continuous_dependence_infShiftedVF`: maximal `C¹` solution,
  blow-up alternative, and continuous dependence on initial data in `InfSeq p`.
- `Papers.«arxiv-2312.03683».corollary_5_1_genNZBC_iff`: necessary and sufficient existence and
  uniqueness criterion `G² = ζ² ∧ ζ = A_*` for generalized nonzero boundary conditions.
- `Papers.«arxiv-2312.03683».theorem_2_1_infLattice_iff`, `theorem_2_1_nonvacuous`: necessary and
  sufficient existence and uniqueness criterion `A = A_*` for constant nonzero boundary conditions.
- `Papers.«arxiv-2312.03683».eq_2_21_left_counterexample`, `eq_2_21_right_counterexample`,
  `perNorm_equiv_repaired`, `dirNorm_equiv_repaired`, `perNorm_equiv_h_one`: counterexamples and
  sharp `h`-dependent repair for the finite-lattice norm equivalence.
- `Papers.«arxiv-2312.03683».periodic_shifted_local_existence_arbitrary_A`: local `C¹` existence on
  the finite periodic lattice for arbitrary background amplitude `A : ℝ`.
-/

public section

namespace Papers.arxiv_2312_03683

open scoped BigOperators ComplexConjugate ENNReal NNReal
open Filter Topology Set

/-! ### Part A: Sequence Space `InfSeq p` Estimates & `C¹` Shifted Vector Field -/

/-- Pointwise coordinate bound `‖U n‖ ≤ ‖U‖` in `InfSeq p` for `1 ≤ p`. -/
lemma infSeq_norm_apply_le {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (U : InfSeq p) (n : ℤ) :
    ‖U n‖ ≤ ‖U‖ :=
  lp.norm_apply_le_norm (ne_of_gt (lt_of_lt_of_le zero_lt_one hp.out)) U n

/-- Sequence space embedding `Memℓp f q → Memℓp f p` for `q ≤ p`. -/
lemma infSeq_memℓp_of_le {q p : ℝ≥0∞} (hqp : q ≤ p) {f : ℤ → ℂ} (hf : Memℓp f q) :
    Memℓp f p :=
  hf.of_exponent_ge hqp

/-- Monotonicity of `ℓ^p(ℤ, ℂ)` norms: `‖U‖_p ≤ ‖U‖_q` for `1 ≤ q ≤ p ≤ ∞`. -/
theorem infSeq_norm_le_of_le {q p : ℝ≥0∞} [hq : Fact (1 ≤ q)] [hp : Fact (1 ≤ p)]
    (hqp : q ≤ p) (U : InfSeq q) :
    ‖(⟨U, U.2.of_exponent_ge hqp⟩ : InfSeq p)‖ ≤ ‖U‖ := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    exact lp.norm_le_of_forall_le (norm_nonneg U) fun n ↦ infSeq_norm_apply_le U n
  · have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top hp_top hqp
    have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hq.out)) hq_top
    have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp.out)) hp_top
    by_cases hU0 : ‖U‖ = 0
    · obtain rfl : U = 0 := norm_eq_zero.mp hU0
      have hz : (⟨(0 : InfSeq q), (0 : InfSeq q).2.of_exponent_ge hqp⟩ : InfSeq p) = 0 := by
        ext n; rfl
      rw [hz, norm_zero, norm_zero]
    · have hUp : 0 < ‖U‖ := lt_of_le_of_ne (norm_nonneg U) (Ne.symm hU0)
      refine lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg U) fun s ↦ ?_
      have hdiv : ∑ n ∈ s, (‖U n‖ / ‖U‖) ^ p.toReal ≤ 1 := by
        calc ∑ n ∈ s, (‖U n‖ / ‖U‖) ^ p.toReal
            ≤ ∑ n ∈ s, (‖U n‖ / ‖U‖) ^ q.toReal :=
              Finset.sum_le_sum fun n _ ↦ Real.rpow_le_rpow_of_exponent_ge'
                (div_nonneg (norm_nonneg _) hUp.le)
                ((div_le_one hUp).mpr (infSeq_norm_apply_le U n)) hq_pos.le
                (ENNReal.toReal_mono hp_top hqp)
          _ = (∑ n ∈ s, ‖U n‖ ^ q.toReal) / ‖U‖ ^ q.toReal := by
              simp_rw [Real.div_rpow (norm_nonneg _) hUp.le, Finset.sum_div]
          _ ≤ (∑' n : ℤ, ‖U n‖ ^ q.toReal) / ‖U‖ ^ q.toReal := by
              gcongr
              exact (U.2.summable hq_pos).sum_le_tsum s fun _ _ ↦
                Real.rpow_nonneg (norm_nonneg _) _
          _ = 1 := by
              rw [← lp.norm_rpow_eq_tsum hq_pos U, div_self (Real.rpow_pos_of_pos hUp _).ne']
      have h1 : (∑ n ∈ s, ‖U n‖ ^ p.toReal) / ‖U‖ ^ p.toReal ≤ 1 := by
        simpa [Real.div_rpow (norm_nonneg _) hUp.le, Finset.sum_div] using hdiv
      exact (div_le_one (Real.rpow_pos_of_pos hUp _)).mp h1

private lemma infSeq_memℓp_and_norm_le {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {f : ℤ → ℂ} {U : InfSeq p} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C * ‖U n‖) :
    ∃ hmem : Memℓp f p, ‖(⟨f, hmem⟩ : InfSeq p)‖ ≤ C * ‖U‖ := by
  have hmem : Memℓp f p := (U.2.const_smul C).mono' fun n ↦ by
    change ‖f n‖ ≤ ‖C • U n‖; rw [norm_smul, Real.norm_of_nonneg hC]; exact hf n
  refine ⟨hmem, ?_⟩
  by_cases hp_top : p = ⊤
  · subst hp_top
    exact lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg U)) fun n ↦
      (hf n).trans (mul_le_mul_of_nonneg_left (infSeq_norm_apply_le U n) hC)
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp.out)) hp_top
    refine lp.norm_le_of_forall_sum_le hp_pos (mul_nonneg hC (norm_nonneg U)) fun s ↦ ?_
    calc ∑ n ∈ s, ‖f n‖ ^ p.toReal
        ≤ ∑ n ∈ s, (C * ‖U n‖) ^ p.toReal :=
          Finset.sum_le_sum fun n _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hf n) hp_pos.le
      _ = C ^ p.toReal * ∑ n ∈ s, ‖U n‖ ^ p.toReal := by
          simp_rw [Real.mul_rpow hC (norm_nonneg _), Finset.mul_sum]
      _ ≤ C ^ p.toReal * ∑' n : ℤ, ‖U n‖ ^ p.toReal := by
          gcongr
          exact (U.2.summable hp_pos).sum_le_tsum s fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _
      _ = (C * ‖U‖) ^ p.toReal := by
          rw [← lp.norm_rpow_eq_tsum hp_pos U, Real.mul_rpow hC (norm_nonneg U)]

private lemma infSeq_shift_memℓp_and_norm_le {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (m : ℤ) (U : InfSeq p) :
    ∃ hmem : Memℓp (fun n : ℤ ↦ U (n + m)) p, ‖(⟨fun n ↦ U (n + m), hmem⟩ : InfSeq p)‖ ≤ ‖U‖ := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    exact ⟨memℓp_infty ⟨‖U‖, by rintro _ ⟨n, rfl⟩; exact infSeq_norm_apply_le U (n + m)⟩,
      lp.norm_le_of_forall_le (norm_nonneg U) fun n ↦ infSeq_norm_apply_le U (n + m)⟩
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp.out)) hp_top
    refine ⟨memℓp_gen ((U.2.summable hp_pos).comp_injective (Equiv.addRight m).injective),
      lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg U) fun s ↦ ?_⟩
    have hmap : ∑ n ∈ s, ‖U (n + m)‖ ^ p.toReal =
        ∑ k ∈ s.map (Equiv.addRight m).toEmbedding, ‖U k‖ ^ p.toReal := by
      rw [Finset.sum_map]; rfl
    rw [hmap, lp.norm_rpow_eq_tsum hp_pos U]
    exact (U.2.summable hp_pos).sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- Isometric lattice shift operator `(S_m U)_n = U_{n + m}` on `InfSeq p`. -/
noncomputable def infShiftCLM (m : ℤ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    InfSeq p →L[ℝ] InfSeq p :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ ⟨fun n ↦ U (n + m), (infSeq_shift_memℓp_and_norm_le m U).1⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1 (fun U ↦ by rw [one_mul]; exact (infSeq_shift_memℓp_and_norm_le m U).2)

@[simp]
lemma infShiftCLM_apply (m : ℤ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) (n : ℤ) :
    infShiftCLM m p U n = U (n + m) := by rfl

lemma norm_infShiftCLM_le (m : ℤ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) :
    ‖infShiftCLM m p U‖ ≤ ‖U‖ := by
  have h1 : ‖infShiftCLM m p‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖infShiftCLM m p U‖ ≤ ‖infShiftCLM m p‖ * ‖U‖ := (infShiftCLM m p).le_opNorm U
    _ ≤ 1 * ‖U‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg U)
    _ = ‖U‖ := one_mul _

/-- Bounded discrete Laplacian `Δ_d : InfSeq p →L[ℝ] InfSeq p` from (2.12). -/
noncomputable def infLaplacianCLM (k : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    InfSeq p →L[ℝ] InfSeq p :=
  k • (infShiftCLM 1 p - (2 : ℝ) • ContinuousLinearMap.id ℝ (InfSeq p) + infShiftCLM (-1) p)

@[simp]
lemma infLaplacianCLM_apply (k : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) (n : ℤ) :
    infLaplacianCLM k p U n = infLaplacian k U n := by
  simp only [infLaplacianCLM, infLaplacian_def, FunLike.coe_smul, FunLike.coe_sub,
    FunLike.coe_add, ContinuousLinearMap.coe_id', Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    id_eq, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub, infShiftCLM_apply, Complex.real_smul,
    show n + (-1 : ℤ) = n - 1 by omega]
  push_cast
  ring

/-- Operator norm estimate `‖Δ_d U‖_p ≤ 4 |k| ‖U‖_p` from (2.12). -/
theorem norm_infLaplacianCLM_le (k : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) :
    ‖infLaplacianCLM k p U‖ ≤ 4 * |k| * ‖U‖ := by
  have h1 : ‖infShiftCLM 1 p U - (2 : ℝ) • U + infShiftCLM (-1) p U‖ ≤ 4 * ‖U‖ := by
    calc ‖infShiftCLM 1 p U - (2 : ℝ) • U + infShiftCLM (-1) p U‖
        ≤ ‖infShiftCLM 1 p U - (2 : ℝ) • U‖ + ‖infShiftCLM (-1) p U‖ := norm_add_le _ _
      _ ≤ (‖infShiftCLM 1 p U‖ + ‖(2 : ℝ) • U‖) + ‖infShiftCLM (-1) p U‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (‖U‖ + 2 * ‖U‖) + ‖U‖ := by
          have h2 : ‖(2 : ℝ) • U‖ = 2 * ‖U‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          linarith [norm_infShiftCLM_le 1 p U, norm_infShiftCLM_le (-1) p U]
      _ = 4 * ‖U‖ := by ring
  calc ‖infLaplacianCLM k p U‖
      = |k| * ‖infShiftCLM 1 p U - (2 : ℝ) • U + infShiftCLM (-1) p U‖ := by
          simp only [infLaplacianCLM, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add,
            ContinuousLinearMap.coe_id', Pi.smul_apply, Pi.add_apply, Pi.sub_apply, id_eq,
            norm_smul, Real.norm_eq_abs]
    _ ≤ |k| * (4 * ‖U‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg k)
    _ = 4 * |k| * ‖U‖ := by ring

/-- Discrete Laplacian of `stepBackground ζm ζp` vanishes outside `{-1, 0}`. -/
lemma infLaplacian_stepBackground_eq_zero {k : ℝ} {ζm ζp : ℂ} {n : ℤ}
    (hn1 : n ≠ -1) (hn0 : n ≠ 0) :
    infLaplacian k (stepBackground ζm ζp) n = 0 := by
  rw [infLaplacian_def]
  rcases lt_or_gt_of_ne hn0 with hlt | hgt
  · rw [stepBackground_of_neg _ _ hlt, stepBackground_of_neg _ _ (by omega : n + 1 < 0),
      stepBackground_of_neg _ _ (by omega : n - 1 < 0)]; ring
  · rw [stepBackground_of_nonneg _ _ (by omega : 0 ≤ n),
      stepBackground_of_nonneg _ _ (by omega : 0 ≤ n + 1),
      stepBackground_of_nonneg _ _ (by omega : 0 ≤ n - 1)]; ring

/-- The finitely supported sequence `Δ_d ζ ∈ InfSeq p` for `ζ = stepBackground ζm ζp`. -/
noncomputable def stepBackgroundLaplacian (k : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    InfSeq p :=
  ⟨infLaplacian k (stepBackground ζm ζp), by
    by_cases hp_top : p = ⊤
    · subst hp_top
      refine memℓp_infty ⟨max ‖infLaplacian k (stepBackground ζm ζp) (-1)‖
        ‖infLaplacian k (stepBackground ζm ζp) 0‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      by_cases h1 : n = -1
      · subst h1; exact le_max_left _ _
      · by_cases h0 : n = 0
        · subst h0; exact le_max_right _ _
        · rw [infLaplacian_stepBackground_eq_zero h1 h0, norm_zero]
          exact le_trans (norm_nonneg _) (le_max_left _ _)
    · have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp.out)) hp_top
      refine memℓp_gen (summable_of_ne_finset_zero (s := ({-1, 0} : Finset ℤ)) fun n hn ↦ ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [infLaplacian_stepBackground_eq_zero hn.1 hn.2, norm_zero, Real.zero_rpow hp_pos.ne']⟩

@[simp]
lemma stepBackgroundLaplacian_apply (k : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    stepBackgroundLaplacian k ζm ζp p n = infLaplacian k (stepBackground ζm ζp) n := by rfl

/-- Pointwise cubic Lipschitz inequality from Section 2 (line 180):
`| |u|² u - |v|² v | ≤ (|v|² + |u| (|v| + |u|)) |u - v|`. -/
theorem norm_cubicNL_sub_le (u v : ℂ) :
    ‖cubicNL u - cubicNL v‖ ≤ (‖v‖ ^ 2 + ‖u‖ * (‖v‖ + ‖u‖)) * ‖u - v‖ := by
  have hsplit : cubicNL u - cubicNL v =
      ((‖v‖ ^ 2 : ℝ) : ℂ) * (u - v) + (((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ)) * u := by
    simp only [cubicNL_def, Complex.ofReal_sub]; ring
  rw [hsplit]
  have hdiff : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ (‖v‖ + ‖u‖) * ‖u - v‖ := by
    have hfac : ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
    calc |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) ≤ ‖u - v‖ * (‖u‖ + ‖v‖) :=
          mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v) (by positivity)
      _ = (‖v‖ + ‖u‖) * ‖u - v‖ := by ring
  calc ‖((‖v‖ ^ 2 : ℝ) : ℂ) * (u - v) + (((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ)) * u‖
      ≤ ‖((‖v‖ ^ 2 : ℝ) : ℂ) * (u - v)‖ + ‖(((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ)) * u‖ :=
        norm_add_le _ _
    _ = ‖v‖ ^ 2 * ‖u - v‖ + |‖u‖ ^ 2 - ‖v‖ ^ 2| * ‖u‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖)]
    _ ≤ ‖v‖ ^ 2 * ‖u - v‖ + ((‖v‖ + ‖u‖) * ‖u - v‖) * ‖u‖ := by gcongr
    _ = (‖v‖ ^ 2 + ‖u‖ * (‖v‖ + ‖u‖)) * ‖u - v‖ := by ring

/-- Pointwise multiplication by a uniformly bounded complex sequence `w` on `InfSeq p`. -/
noncomputable def infWeightMulCLM (w : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : InfSeq p →L[ℝ] InfSeq p :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ ⟨fun n ↦ w n * U n,
        (infSeq_memℓp_and_norm_le (U := U) hC fun n ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)).1⟩
      map_add' := fun U V ↦ by ext n; exact mul_add (w n) (U n) (V n)
      map_smul' := fun c U ↦ by
        ext n; change w n * (c • U n) = c • (w n * U n); simp only [Complex.real_smul]; ring }
    C (fun U ↦ (infSeq_memℓp_and_norm_le (U := U) hC fun n ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)).2)

@[simp]
lemma infWeightMulCLM_apply (w : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) (n : ℤ) :
    infWeightMulCLM w C hC hw p U n = w n * U n := by rfl

private lemma norm_infWeightMulCLM_le (w : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) :
    ‖infWeightMulCLM w C hC hw p U‖ ≤ C * ‖U‖ :=
  ((infWeightMulCLM w C hC hw p).le_opNorm U).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg U))

/-- Pointwise multiplication by a complex constant `c` as an `ℝ`-linear CLM on `InfSeq p`. -/
noncomputable def infConstMulCLM (c : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    InfSeq p →L[ℝ] InfSeq p :=
  infWeightMulCLM (fun _ ↦ c) ‖c‖ (norm_nonneg c) (fun _ ↦ le_rfl) p

@[simp]
lemma infConstMulCLM_apply (c : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) (n : ℤ) :
    infConstMulCLM c p U n = c * U n := by rfl

private lemma norm_infConstMulCLM_le (c : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) :
    ‖infConstMulCLM c p U‖ ≤ ‖c‖ * ‖U‖ :=
  norm_infWeightMulCLM_le _ _ _ _ p U

/-- Pointwise complex conjugation as a continuous `ℝ`-linear map on `InfSeq p`. -/
noncomputable def infConjCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] : InfSeq p →L[ℝ] InfSeq p :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ ⟨fun n ↦ conj (U n),
        (infSeq_memℓp_and_norm_le (U := U) zero_le_one fun n ↦ by simp).1⟩
      map_add' := fun U V ↦ by ext n; exact map_add (starRingEnd ℂ) (U n) (V n)
      map_smul' := fun c U ↦ by
        ext n; change conj (c • U n) = c • conj (U n); simp [Complex.real_smul] }
    1 (fun U ↦ (infSeq_memℓp_and_norm_le (U := U) zero_le_one fun n ↦ by simp).2)

@[simp]
lemma infConjCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) (n : ℤ) :
    infConjCLM p U n = conj (U n) := by rfl

lemma norm_infConjCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) :
    ‖infConjCLM p U‖ ≤ ‖U‖ := by
  have h1 : ‖infConjCLM p‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖infConjCLM p U‖ ≤ ‖infConjCLM p‖ * ‖U‖ := (infConjCLM p).le_opNorm U
    _ ≤ 1 * ‖U‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg U)
    _ = ‖U‖ := one_mul _

/-- Pointwise bilinear multiplication `(U, V) ↦ (n ↦ U n * V n)` on `InfSeq p`. -/
noncomputable def infMulBilin (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    InfSeq p →L[ℝ] InfSeq p →L[ℝ] InfSeq p :=
  LinearMap.mkContinuous₂
    { toFun := fun U ↦
        { toFun := fun V ↦ ⟨fun n ↦ U n * V n,
            (infSeq_memℓp_and_norm_le (U := V) (norm_nonneg U) fun n ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (infSeq_norm_apply_le U n) (norm_nonneg _)).1⟩
          map_add' := fun V W ↦ by ext n; exact mul_add (U n) (V n) (W n)
          map_smul' := fun c V ↦ by
            ext n; change U n * (c • V n) = c • (U n * V n); simp only [Complex.real_smul]; ring }
      map_add' := fun U₁ U₂ ↦ by ext V n; exact add_mul (U₁ n) (U₂ n) (V n)
      map_smul' := fun c U ↦ by
        ext V n; change (c • U n) * V n = c • (U n * V n); simp only [Complex.real_smul]; ring }
    1 (fun U V ↦ by
      rw [one_mul]
      exact (infSeq_memℓp_and_norm_le (U := V) (norm_nonneg U) fun n ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (infSeq_norm_apply_le U n) (norm_nonneg _)).2)

@[simp]
lemma infMulBilin_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (U V : InfSeq p) (n : ℤ) :
    infMulBilin p U V n = U n * V n := by rfl

lemma norm_infMulBilin_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (U V : InfSeq p) :
    ‖infMulBilin p U V‖ ≤ ‖U‖ * ‖V‖ := by
  have hnorm : ‖infMulBilin p‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  calc ‖infMulBilin p U V‖ ≤ ‖infMulBilin p‖ * ‖U‖ * ‖V‖ := (infMulBilin p).le_opNorm₂ U V
    _ ≤ 1 * ‖U‖ * ‖V‖ := by gcongr
    _ = ‖U‖ * ‖V‖ := by ring

private lemma stepBackground_norm_le_max (ζm ζp : ℂ) (n : ℤ) :
    ‖stepBackground ζm ζp n‖ ≤ max ‖ζm‖ ‖ζp‖ := by
  rw [stepBackground_def]; split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The `ℓ^p`-valued perturbation part of `|U_n + ζ_n|² (U_n + ζ_n) - |ζ_n|² ζ_n`. -/
noncomputable def infCubicPerturb (ζm ζp : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) :
    InfSeq p :=
  let M : ℝ := max ‖ζm‖ ‖ζp‖
  have hM : 0 ≤ M := le_trans (norm_nonneg ζm) (le_max_left _ _)
  let W1 := infWeightMulCLM (fun n ↦ (2 : ℂ) * stepBackground ζm ζp n) (2 * M) (by positivity)
    (fun n ↦ by
      rw [norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (stepBackground_norm_le_max ζm ζp n) zero_le_two) p
  let W2 := infWeightMulCLM
    (fun n ↦ (2 : ℂ) * ((‖stepBackground ζm ζp n‖ ^ 2 : ℝ) : ℂ)) (2 * M ^ 2) (by positivity)
    (fun n ↦ by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      gcongr; exact stepBackground_norm_le_max ζm ζp n) p
  let W3 := infWeightMulCLM (fun n ↦ conj (stepBackground ζm ζp n)) M hM
    (fun n ↦ by rw [Complex.norm_conj]; exact stepBackground_norm_le_max ζm ζp n) p
  let W4 := infWeightMulCLM (fun n ↦ stepBackground ζm ζp n ^ 2) (M ^ 2) (sq_nonneg M)
    (fun n ↦ by rw [norm_pow]; gcongr; exact stepBackground_norm_le_max ζm ζp n) p
  infMulBilin p (infMulBilin p U (infConjCLM p U)) U +
    W1 (infMulBilin p U (infConjCLM p U)) +
    W2 U + W3 (infMulBilin p U U) + W4 (infConjCLM p U)

lemma infCubicPerturb_apply (ζm ζp : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) (n : ℤ) :
    infCubicPerturb ζm ζp p U n =
      cubicNL (U n + stepBackground ζm ζp n) - cubicNL (stepBackground ζm ζp n) := by
  simp only [infCubicPerturb, lp.coeFn_add, Pi.add_apply, infMulBilin_apply, infConjCLM_apply,
    infWeightMulCLM_apply, cubicNL_eq_mul_conj, map_add]
  have hsq : ((‖stepBackground ζm ζp n‖ ^ 2 : ℝ) : ℂ) =
      stepBackground ζm ζp n * conj (stepBackground ζm ζp n) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq]; ring

/-- The `ℓ^p`-valued part of `ℱ_1`. -/
noncomputable def infF1Part (G : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) :
    InfSeq p :=
  -(G ^ 2 : ℝ) • U + infCubicPerturb ζm ζp p U

/-- The `ℓ^p`-valued part of `ℱ_2`. -/
noncomputable def infF2Part (γ δ : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (U : InfSeq p) :
    InfSeq p :=
  infConstMulCLM (Complex.I * (γ : ℂ)) p U +
    infConstMulCLM (Complex.I * (δ : ℂ)) p (infCubicPerturb ζm ζp p U)

/-- Shifted evolution vector field on `InfSeq p` corresponding to `i U̇_n + Δ_d U_n + Δ_d ζ_n
+ ℱ_1(U)_n = ℱ_2(U)_n` with the non-decaying background forcing removed. Dividing by `i` multiplies
by `-i`, yielding `-infRHS` (correcting the sign typo in eq. (2.16)). -/
noncomputable def infShiftedVF (k γ δ G : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (U : InfSeq p) : InfSeq p :=
  infConstMulCLM (-Complex.I) p
    (-infLaplacianCLM k p U - stepBackgroundLaplacian k ζm ζp p -
      infF1Part G ζm ζp p U + infF2Part γ δ ζm ζp p U)

/-- Exact pointwise decomposition relating `-infRHS` and `infShiftedVF`. -/
lemma neg_infRHS_sub_infShiftedVF (k γ δ G : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (U : InfSeq p) (n : ℤ) :
    -infRHS k γ δ G (stepBackground ζm ζp) U n - infShiftedVF k γ δ G ζm ζp p U n =
      ((((γ + δ * ‖stepBackground ζm ζp n‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((G ^ 2 - ‖stepBackground ζm ζp n‖ ^ 2 : ℝ) : ℂ))) *
        stepBackground ζm ζp n := by
  simp only [infShiftedVF, infF1Part, infF2Part, infRHS_def, infF1_def, infF2_def,
    infConstMulCLM_apply, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, infLaplacianCLM_apply,
    stepBackgroundLaplacian_apply, infCubicPerturb_apply, Complex.real_smul, cubicNL_def]
  push_cast
  linear_combination
    -(((γ : ℂ) + (δ : ℂ) * ((‖stepBackground ζm ζp n‖ : ℂ) ^ 2)) * stepBackground ζm ζp n) *
      Complex.I_sq

/-- When `G² = ζ²`, `|ζ_-| = |ζ_+| = ζ`, and `γ + δ ζ² = 0`, `infShiftedVF` agrees pointwise
with `-infRHS` (the exact shifted evolution RHS for `IsInfDNLSSolution`). -/
theorem infShiftedVF_apply_eq_neg_infRHS {k γ δ G ζ : ℝ} {ζm ζp : ℂ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hζm : ‖ζm‖ = ζ) (hζp : ‖ζp‖ = ζ)
    (hG : G ^ 2 = ζ ^ 2) (hγδ : γ + δ * ζ ^ 2 = 0) (U : InfSeq p) (n : ℤ) :
    infShiftedVF k γ δ G ζm ζp p U n = -infRHS k γ δ G (stepBackground ζm ζp) U n := by
  have h := neg_infRHS_sub_infShiftedVF k γ δ G ζm ζp p U n
  rw [norm_stepBackground hζm hζp n, hγδ, hG, sub_self] at h
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, zero_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- Fréchet smoothness `ContDiff ℝ 1` of `infCubicPerturb`. -/
lemma contDiff_infCubicPerturb (ζm ζp : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContDiff ℝ 1 (infCubicPerturb ζm ζp p) := by
  unfold infCubicPerturb; dsimp only
  have hid : ContDiff ℝ 1 (fun U : InfSeq p ↦ U) := contDiff_id
  have hconj : ContDiff ℝ 1 (fun U : InfSeq p ↦ infConjCLM p U) := (infConjCLM p).contDiff
  have hUUbar : ContDiff ℝ 1 (fun U : InfSeq p ↦ infMulBilin p U (infConjCLM p U)) :=
    (infMulBilin p).isBoundedBilinearMap.contDiff.comp (hid.prodMk hconj)
  have hcub : ContDiff ℝ 1
      (fun U : InfSeq p ↦ infMulBilin p (infMulBilin p U (infConjCLM p U)) U) :=
    (infMulBilin p).isBoundedBilinearMap.contDiff.comp (hUUbar.prodMk hid)
  have hUU : ContDiff ℝ 1 (fun U : InfSeq p ↦ infMulBilin p U U) :=
    (infMulBilin p).isBoundedBilinearMap.contDiff.comp (hid.prodMk hid)
  exact (((hcub.add ((ContinuousLinearMap.contDiff _).comp hUUbar)).add
    (ContinuousLinearMap.contDiff _)).add
    ((ContinuousLinearMap.contDiff _).comp hUU)).add
    ((ContinuousLinearMap.contDiff _).comp hconj)

/-- Fréchet smoothness `ContDiff ℝ 1` of the shifted vector field `infShiftedVF`. -/
theorem contDiff_infShiftedVF (k γ δ G : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContDiff ℝ 1 (infShiftedVF k γ δ G ζm ζp p) := by
  unfold infShiftedVF infF1Part infF2Part
  have hcp := contDiff_infCubicPerturb ζm ζp p
  have hF1 : ContDiff ℝ 1 (fun U : InfSeq p ↦ -(G ^ 2 : ℝ) • U + infCubicPerturb ζm ζp p U) :=
    (contDiff_id.const_smul (-(G ^ 2 : ℝ))).add hcp
  have hF2 : ContDiff ℝ 1 (fun U : InfSeq p ↦
      infConstMulCLM (Complex.I * (γ : ℂ)) p U +
        infConstMulCLM (Complex.I * (δ : ℂ)) p (infCubicPerturb ζm ζp p U)) :=
    (infConstMulCLM _ p).contDiff.add ((infConstMulCLM _ p).contDiff.comp hcp)
  exact (infConstMulCLM (-Complex.I) p).contDiff.comp
    ((((infLaplacianCLM k p).contDiff.neg.sub contDiff_const).sub hF1).add hF2)

private lemma norm_infMulBilin_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A₁ A₂ B₁ B₂ : InfSeq p) :
    ‖infMulBilin p A₁ B₁ - infMulBilin p A₂ B₂‖ ≤
      ‖A₁‖ * ‖B₁ - B₂‖ + ‖A₁ - A₂‖ * ‖B₂‖ := by
  have h : infMulBilin p A₁ B₁ - infMulBilin p A₂ B₂ =
      infMulBilin p A₁ (B₁ - B₂) + infMulBilin p (A₁ - A₂) B₂ := by
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_infMulBilin_le p _ _) (norm_infMulBilin_le p _ _))

/-- Local Lipschitz bound on closed balls for `infCubicPerturb`. -/
lemma lipschitzOnWith_infCubicPerturb (ζm ζp : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (infCubicPerturb ζm ζp p) (Metric.closedBall 0 R) := by
  set M : ℝ := max ‖ζm‖ ‖ζp‖
  have hM : 0 ≤ M := le_trans (norm_nonneg ζm) (le_max_left _ _)
  let L : ℝ := 3 * R ^ 2 + 6 * M * R + 3 * M ^ 2
  refine ⟨⟨L, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hU hV
  rw [dist_eq_norm, dist_eq_norm]
  have hUbar : ‖infConjCLM p U‖ ≤ R := (norm_infConjCLM_le p U).trans hU
  have hVbar : ‖infConjCLM p V‖ ≤ R := (norm_infConjCLM_le p V).trans hV
  have hbar : ‖infConjCLM p U - infConjCLM p V‖ ≤ ‖U - V‖ := by
    rw [← map_sub]; exact norm_infConjCLM_le p (U - V)
  have hq1 : ‖infMulBilin p U (infConjCLM p U) - infMulBilin p V (infConjCLM p V)‖ ≤
      2 * R * ‖U - V‖ := by
    calc _ ≤ ‖U‖ * ‖infConjCLM p U - infConjCLM p V‖ + ‖U - V‖ * ‖infConjCLM p V‖ :=
          norm_infMulBilin_sub_le _ _ _ _
      _ ≤ R * ‖U - V‖ + ‖U - V‖ * R := by gcongr
      _ = 2 * R * ‖U - V‖ := by ring
  have hq2 : ‖infMulBilin p U U - infMulBilin p V V‖ ≤ 2 * R * ‖U - V‖ := by
    calc _ ≤ ‖U‖ * ‖U - V‖ + ‖U - V‖ * ‖V‖ := norm_infMulBilin_sub_le _ _ _ _
      _ ≤ R * ‖U - V‖ + ‖U - V‖ * R := by gcongr
      _ = 2 * R * ‖U - V‖ := by ring
  have hcub : ‖infMulBilin p (infMulBilin p U (infConjCLM p U)) U -
      infMulBilin p (infMulBilin p V (infConjCLM p V)) V‖ ≤ 3 * R ^ 2 * ‖U - V‖ := by
    have hUUbar : ‖infMulBilin p U (infConjCLM p U)‖ ≤ R ^ 2 := by
      calc _ ≤ ‖U‖ * ‖infConjCLM p U‖ := norm_infMulBilin_le p _ _
        _ ≤ R * R := by gcongr
        _ = R ^ 2 := (sq R).symm
    calc _ ≤ ‖infMulBilin p U (infConjCLM p U)‖ * ‖U - V‖ +
          ‖infMulBilin p U (infConjCLM p U) - infMulBilin p V (infConjCLM p V)‖ * ‖V‖ :=
          norm_infMulBilin_sub_le _ _ _ _
      _ ≤ R ^ 2 * ‖U - V‖ + (2 * R * ‖U - V‖) * R := by gcongr
      _ = 3 * R ^ 2 * ‖U - V‖ := by ring
  unfold infCubicPerturb; dsimp only
  have hW : ∀ (w : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C) (X Y : InfSeq p),
      ‖infWeightMulCLM w C hC hw p X - infWeightMulCLM w C hC hw p Y‖ ≤ C * ‖X - Y‖ :=
    fun w C hC hw X Y ↦ by rw [← map_sub]; exact norm_infWeightMulCLM_le w C hC hw p (X - Y)
  have hsplit : ∀ (a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : InfSeq p),
      ‖(a₁ + b₁ + c₁ + d₁ + e₁) - (a₂ + b₂ + c₂ + d₂ + e₂)‖ ≤
        ‖a₁ - a₂‖ + ‖b₁ - b₂‖ + ‖c₁ - c₂‖ + ‖d₁ - d₂‖ + ‖e₁ - e₂‖ := by
    intro a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂
    rw [show (a₁ + b₁ + c₁ + d₁ + e₁) - (a₂ + b₂ + c₂ + d₂ + e₂) =
        (a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) + (d₁ - d₂) + (e₁ - e₂) by abel]
    calc _ ≤ ‖(a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂) + (d₁ - d₂)‖ + ‖e₁ - e₂‖ := norm_add_le _ _
      _ ≤ ‖(a₁ - a₂) + (b₁ - b₂) + (c₁ - c₂)‖ + ‖d₁ - d₂‖ + ‖e₁ - e₂‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖(a₁ - a₂) + (b₁ - b₂)‖ + ‖c₁ - c₂‖ + ‖d₁ - d₂‖ + ‖e₁ - e₂‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖a₁ - a₂‖ + ‖b₁ - b₂‖ + ‖c₁ - c₂‖ + ‖d₁ - d₂‖ + ‖e₁ - e₂‖ := by
          gcongr; exact norm_add_le _ _
  refine (hsplit _ _ _ _ _ _ _ _ _ _).trans ?_
  calc _ ≤ 3 * R ^ 2 * ‖U - V‖ + (2 * M) * (2 * R * ‖U - V‖) + (2 * M ^ 2) * ‖U - V‖ +
        M * (2 * R * ‖U - V‖) + M ^ 2 * ‖U - V‖ := by
          gcongr
          · exact (hW _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left hq1 (by positivity))
          · exact hW _ _ _ _ _ _
          · exact (hW _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left hq2 hM)
          · exact (hW _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left hbar (sq_nonneg M))
    _ = L * ‖U - V‖ := by dsimp only [L]; ring

/-- Local Lipschitz property of `infShiftedVF` on closed balls (2.14). -/
theorem lipschitzOnWith_infShiftedVF (k γ δ G : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (infShiftedVF k γ δ G ζm ζp p) (Metric.closedBall 0 R) := by
  obtain ⟨Kc, hKc⟩ := lipschitzOnWith_infCubicPerturb ζm ζp p hR
  let L : ℝ := 4 * |k| + G ^ 2 + |γ| + (1 + |δ|) * (Kc : ℝ)
  refine ⟨⟨L, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hcp : ‖infCubicPerturb ζm ζp p U - infCubicPerturb ζm ζp p V‖ ≤ (Kc : ℝ) * ‖U - V‖ := by
    simpa [dist_eq_norm] using hKc.dist_le_mul U hU V hV
  unfold infShiftedVF infF1Part infF2Part
  rw [← map_sub]
  refine (norm_infConstMulCLM_le (-Complex.I) p _).trans ?_
  rw [norm_neg, Complex.norm_I, one_mul]
  have heq :
      (-infLaplacianCLM k p U - stepBackgroundLaplacian k ζm ζp p -
          (-(G ^ 2 : ℝ) • U + infCubicPerturb ζm ζp p U) +
          (infConstMulCLM (Complex.I * (γ : ℂ)) p U +
           infConstMulCLM (Complex.I * (δ : ℂ)) p (infCubicPerturb ζm ζp p U))) -
      (-infLaplacianCLM k p V - stepBackgroundLaplacian k ζm ζp p -
          (-(G ^ 2 : ℝ) • V + infCubicPerturb ζm ζp p V) +
          (infConstMulCLM (Complex.I * (γ : ℂ)) p V +
           infConstMulCLM (Complex.I * (δ : ℂ)) p (infCubicPerturb ζm ζp p V))) =
      (-infLaplacianCLM k p (U - V)) + (G ^ 2 : ℝ) • (U - V) -
        (infCubicPerturb ζm ζp p U - infCubicPerturb ζm ζp p V) +
        infConstMulCLM (Complex.I * (γ : ℂ)) p (U - V) +
        infConstMulCLM (Complex.I * (δ : ℂ)) p
          (infCubicPerturb ζm ζp p U - infCubicPerturb ζm ζp p V) := by
    simp only [map_sub, smul_sub, neg_smul]; abel
  rw [heq]
  have h1 : ‖-infLaplacianCLM k p (U - V)‖ ≤ 4 * |k| * ‖U - V‖ := by
    rw [norm_neg]; exact norm_infLaplacianCLM_le k p (U - V)
  have h2 : ‖(G ^ 2 : ℝ) • (U - V)‖ = G ^ 2 * ‖U - V‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg G)]
  have h3 : ‖infConstMulCLM (Complex.I * (γ : ℂ)) p (U - V)‖ ≤ |γ| * ‖U - V‖ := by
    simpa [Complex.norm_real] using norm_infConstMulCLM_le (Complex.I * (γ : ℂ)) p (U - V)
  have h4 : ‖infConstMulCLM (Complex.I * (δ : ℂ)) p
      (infCubicPerturb ζm ζp p U - infCubicPerturb ζm ζp p V)‖ ≤ |δ| * ((Kc : ℝ) * ‖U - V‖) := by
    have := norm_infConstMulCLM_le (Complex.I * (δ : ℂ)) p
      (infCubicPerturb ζm ζp p U - infCubicPerturb ζm ζp p V)
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left hcp (abs_nonneg δ))
  have htri : ∀ a b c d e : InfSeq p,
      ‖a + b - c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
    intro a b c d e
    calc _ ≤ ‖a + b - c + d‖ + ‖e‖ := norm_add_le _ _
      _ ≤ ‖a + b - c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_add_le _ _
  refine (htri _ _ _ _ _).trans ?_
  change _ ≤ L * ‖U - V‖
  dsimp only [L]
  linarith

/-- Boundedness of `infShiftedVF` on closed balls (2.13). -/
theorem bounded_on_closedBall_infShiftedVF (k γ δ G : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {R : ℝ} (hR : 0 ≤ R) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ U : InfSeq p, ‖U‖ ≤ R → ‖infShiftedVF k γ δ G ζm ζp p U‖ ≤ K₁ := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_infShiftedVF k γ δ G ζm ζp p hR
  refine ⟨‖infShiftedVF k γ δ G ζm ζp p 0‖ + (K : ℝ) * R, by positivity, fun U hU ↦ ?_⟩
  have hlip := hK.dist_le_mul U (by simpa [Metric.mem_closedBall, dist_zero_right] using hU)
    0 (by simp [Metric.mem_closedBall, hR])
  rw [dist_eq_norm, dist_zero_right] at hlip
  calc ‖infShiftedVF k γ δ G ζm ζp p U‖
      ≤ ‖infShiftedVF k γ δ G ζm ζp p 0‖ +
        ‖infShiftedVF k γ δ G ζm ζp p U - infShiftedVF k γ δ G ζm ζp p 0‖ := norm_le_insert' _ _
    _ ≤ ‖infShiftedVF k γ δ G ζm ζp p 0‖ + (K : ℝ) * ‖U‖ := by gcongr
    _ ≤ ‖infShiftedVF k γ δ G ζm ζp p 0‖ + (K : ℝ) * R := by gcongr

/-! ### Part B: Maximal `C¹` Solution, Blow-Up Alternative & Continuous Dependence -/

/-- General Banach-space blow-up alternative for a maximal solution of an autonomous ODE whose
vector field is bounded on closed balls. -/
theorem tendsto_norm_atTop_of_bddAbove {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E}
    (hbdd_v : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖x‖ ≤ R → ‖v x‖ ≤ M)
    {J : Set ℝ} {γ : ℝ → E} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    (hγ_sol : ∀ t ∈ J, HasDerivAt γ (v (γ t)) t)
    (hescape : BddAbove J → ∀ K : Set E, IsCompact K → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K)
    (hJ_bdd : BddAbove J) :
    Tendsto (fun t ↦ ‖γ t‖) (𝓝[<] (sSup J)) atTop := by
  set Tstar := sSup J
  have h0_lt : 0 < Tstar := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    exact lt_of_lt_of_le (half_pos hε)
      (le_csSup hJ_bdd (hball (by simp [Metric.mem_ball, abs_of_pos hε]; linarith)))
  have hIco_sub : Ico 0 Tstar ⊆ J := fun t ⟨ht0, htt⟩ ↦ by
    obtain ⟨s, hsJ, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0J⟩ htt
    exact hJ_ord.out h0J hsJ ⟨ht0, hts.le⟩
  rw [Filter.tendsto_atTop]
  intro R
  set R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  obtain ⟨M, hM, hMbound⟩ := hbdd_v (R₀ + 1) (by linarith)
  set δ : ℝ := 1 / (M + 1)
  have hδ : 0 < δ := by positivity
  by_contra hnot
  have hfreq : ∃ᶠ t in 𝓝[<] Tstar, ‖γ t‖ < R :=
    (Filter.not_eventually.mp hnot).mono fun _ h ↦ not_le.mp h
  obtain ⟨t₁, ht₁_lt, ht₁_mem⟩ := (hfreq.and_eventually
    (Ioo_mem_nhdsLT (max_lt h0_lt (sub_lt_self Tstar hδ)))).exists
  have ht₁_pos : 0 < t₁ := lt_of_le_of_lt (le_max_left _ _) ht₁_mem.1
  have ht₁_gt : Tstar - δ < t₁ := lt_of_le_of_lt (le_max_right _ _) ht₁_mem.1
  have ht₁_lt_T : t₁ < Tstar := ht₁_mem.2
  have ht₁_norm : ‖γ t₁‖ ≤ R₀ := le_trans ht₁_lt.le (le_max_left R 0)
  have hstay : ∀ t ∈ Ico t₁ Tstar, ‖γ t‖ ≤ R₀ + 1 := by
    intro t ht
    by_contra hgt; push Not at hgt
    have hIcc_sub : Icc t₁ t ⊆ J := fun s hs ↦
      hIco_sub ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 ht.2⟩
    let S : Set ℝ := Icc t₁ t ∩ γ ⁻¹' {x : E | R₀ + 1 ≤ ‖x‖}
    have hS_closed : IsClosed S :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun s hs ↦ (hγ_sol s (hIcc_sub hs)).continuousAt.continuousWithinAt)
        isClosed_Icc (isClosed_le continuous_const continuous_norm)
    have hS_bdd : BddBelow S := ⟨t₁, fun s hs ↦ hs.1.1⟩
    set t₃ := sInf S
    have ht₃_mem : t₃ ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hgt.le⟩ hS_bdd
    have hbound_Ico : ∀ s ∈ Ico t₁ t₃, ‖v (γ s)‖ ≤ M := fun s hs ↦ by
      have hlt : ‖γ s‖ < R₀ + 1 := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₃_mem.1.2⟩, hge⟩)
      exact hMbound (γ s) hlt.le
    have hmvt : ‖γ t₃ - γ t₁‖ ≤ M * (t₃ - t₁) :=
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun s hs ↦ (hγ_sol s (hIcc_sub ⟨hs.1, hs.2.trans ht₃_mem.1.2⟩)).hasDerivWithinAt)
        hbound_Ico t₃ ⟨ht₃_mem.1.1, le_rfl⟩
    have hMδ : M * (t₃ - t₁) < 1 := by
      calc M * (t₃ - t₁) ≤ M * δ := mul_le_mul_of_nonneg_left (by linarith [ht.2, ht₃_mem.1.2]) hM
        _ = M / (M + 1) := by dsimp [δ]; ring
        _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact not_lt_of_ge ht₃_mem.2 (lt_of_le_of_lt (norm_le_insert' (γ t₃) (γ t₁)) (by linarith))
  have hlip : ∀ s ∈ Ico t₁ Tstar, ∀ t ∈ Ico t₁ Tstar, ‖γ t - γ s‖ ≤ M * |t - s| := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [norm_sub_rev, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    have hbd : ∀ u ∈ Ico s t, ‖v (γ u)‖ ≤ M := fun u hu ↦
      hMbound (γ u) (hstay u ⟨by linarith [hu.1, hs.1], hu.2.trans ht.2⟩)
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu ↦ (hγ_sol u (hIco_sub ⟨by linarith [hu.1, hs.1],
        lt_of_le_of_lt hu.2 ht.2⟩)).hasDerivWithinAt)
      hbd t ⟨hst, le_rfl⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hst)]
  have hcauchy : Cauchy (Filter.map γ (𝓝[<] Tstar)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    set η : ℝ := ε / (2 * (M + 1))
    have hη : 0 < η := by positivity
    refine ⟨γ '' Ioo (max t₁ (Tstar - η)) Tstar,
      Filter.image_mem_map (Ioo_mem_nhdsLT (max_lt ht₁_lt_T (sub_lt_self Tstar hη))), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm]
    have hxy : |x - y| ≤ η := by
      have hx1 : Tstar - η < x := lt_of_le_of_lt (le_max_right _ _) hx.1
      have hy1 : Tstar - η < y := lt_of_le_of_lt (le_max_right _ _) hy.1
      rw [abs_le]; constructor <;> linarith [hx.2, hy.2]
    calc ‖γ x - γ y‖ ≤ M * |x - y| :=
          hlip y ⟨(le_max_left _ _).trans hy.1.le, hy.2⟩ x ⟨(le_max_left _ _).trans hx.1.le, hx.2⟩
      _ ≤ M * η := mul_le_mul_of_nonneg_left hxy hM
      _ < ε := by
          have : M * η = ε * (M / (2 * (M + 1))) := by dsimp [η]; ring
          rw [this]
          exact mul_lt_of_lt_one_right hε ((div_lt_one (by linarith)).mpr (by linarith))
  obtain ⟨xstar, hxstar⟩ := cauchy_iff_exists_le_nhds.mp hcauchy
  let γext : ℝ → E := fun t ↦ if t < Tstar then γ t else xstar
  have hγext_cont : ContinuousOn γext (Icc t₁ Tstar) := by
    intro t ht
    by_cases hlt : t < Tstar
    · have heq : γext =ᶠ[𝓝 t] γ := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact ite_eq_left_iff.mpr fun h ↦ (h hs).elim
      exact ((hγ_sol t (hIco_sub ⟨by linarith [ht.1], hlt⟩)).continuousAt.congr
        heq.symm).continuousWithinAt
    · obtain rfl : t = Tstar := le_antisymm ht.2 (le_of_not_gt hlt)
      rw [ContinuousWithinAt, show γext Tstar = xstar by simp [γext],
        Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ', hδ', hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hxstar ε hε
      refine ⟨δ', hδ', fun s hs hdist ↦ ?_⟩
      by_cases hslt : s < Tstar
      · simpa [γext, hslt] using hball hslt hdist
      · obtain rfl : s = Tstar := le_antisymm hs.2 (le_of_not_gt hslt)
        simp [γext, hε]
  let K : Set E := γext '' Icc t₁ Tstar
  have hev_in : ∀ᶠ t in 𝓝[<] Tstar, γ t ∈ K := by
    filter_upwards [Ioo_mem_nhdsLT ht₁_lt_T] with t ht
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, by simp [γext, ht.2]⟩
  obtain ⟨t, ht_out, ht_in⟩ :=
    ((hescape hJ_bdd K (isCompact_Icc.image_of_continuousOn hγext_cont)).and hev_in).exists
  exact ht_out ht_in

/-- Maximal `C¹` solution to the shifted infinite-lattice ODE `U̇ = infShiftedVF ... U`, with
uniqueness and blow-up alternative. -/
theorem exists_maximal_solution_infShiftedVF (k γ δ G : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (U₀ : InfSeq p) :
    ∃ (J : Set ℝ) (U : ℝ → InfSeq p),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ U 0 = U₀ ∧
      (∀ t ∈ J, HasDerivAt U (infShiftedVF k γ δ G ζm ζp p (U t)) t) ∧
      (∀ (T : ℝ) (V : ℝ → InfSeq p), 0 < T → V 0 = U₀ →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt V (infShiftedVF k γ δ G ζm ζp p (V t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn V U (Ico 0 T)) ∧
      (BddAbove J → Tendsto (fun t ↦ ‖U t‖) (𝓝[<] (sSup J)) atTop) := by
  obtain ⟨J, U, hJ_open, hJ_ord, h0J, hU0, hU_sol, _, huniq_Ico, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ
      (contDiff_infShiftedVF k γ δ G ζm ζp p).contDiffOn (Set.mem_univ U₀)
  refine ⟨J, U, hJ_open, hJ_ord, h0J, hU0, fun t ht ↦ (hU_sol t ht).2,
    fun T V hT hV0 hV ↦ huniq_Ico T V hT hV0 fun t ht ↦ ⟨Set.mem_univ _, hV t ht⟩,
    fun hJ_bdd ↦ tendsto_norm_atTop_of_bddAbove
      (fun R hR ↦ bounded_on_closedBall_infShiftedVF k γ δ G ζm ζp p hR)
      hJ_open hJ_ord h0J (fun t ht ↦ (hU_sol t ht).2)
      (fun hbdd K hK ↦ hescape hbdd K hK (Set.subset_univ K)) hJ_bdd⟩

/-- Continuous dependence on initial data in `C([0, T], InfSeq p)` via Gronwall's inequality. -/
theorem continuous_dependence_infShiftedVF (k γ δ G : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {J : Set ℝ} {U : ℝ → InfSeq p}
    (hU_sol : ∀ t ∈ J, HasDerivAt U (infShiftedVF k γ δ G ζm ζp p (U t)) t)
    {T : ℝ} (hT : 0 ≤ T) (hTJ : Icc 0 T ⊆ J) :
    ∃ (η K : ℝ), 0 < η ∧ 0 ≤ K ∧
      ∀ V₀ : InfSeq p, ‖V₀ - U 0‖ ≤ η →
        ∃ (JV : Set ℝ) (V : ℝ → InfSeq p),
          IsOpen JV ∧ JV.OrdConnected ∧ (0 : ℝ) ∈ JV ∧ Icc 0 T ⊆ JV ∧ V 0 = V₀ ∧
          (∀ t ∈ JV, HasDerivAt V (infShiftedVF k γ δ G ζm ζp p (V t)) t) ∧
          (∀ t ∈ Icc 0 T, ‖V t - U t‖ ≤ Real.exp (K * T) * ‖V₀ - U 0‖) := by
  have hU_cont : ContinuousOn U (Icc 0 T) :=
    fun t ht ↦ (hU_sol t (hTJ ht)).continuousAt.continuousWithinAt
  obtain ⟨R, hR_bd⟩ := (isCompact_Icc.image_of_continuousOn hU_cont).isBounded.subset_closedBall 0
  set R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hU_norm : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ R₀ := fun t ht ↦ by
    have hmem : U t ∈ Metric.closedBall (0 : InfSeq p) R := hR_bd ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  obtain ⟨Knn, hKlip⟩ := lipschitzOnWith_infShiftedVF k γ δ G ζm ζp p (R := R₀ + 1) (by linarith)
  set K : ℝ := (Knn : ℝ)
  have hK : 0 ≤ K := Knn.coe_nonneg
  set η : ℝ := Real.exp (-(K * T)) / 2
  refine ⟨η, K, by positivity, hK, fun V₀ hV₀ ↦ ?_⟩
  obtain ⟨JV, V, hJV_open, hJV_ord, h0JV, hV0, hV_sol, _, hV_blowup⟩ :=
    exists_maximal_solution_infShiftedVF k γ δ G ζm ζp p V₀
  have hgron : ∀ t₂ ∈ Icc 0 T ∩ JV, (∀ s ∈ Icc 0 t₂, ‖V s‖ ≤ R₀ + 1) →
      ∀ s ∈ Icc 0 t₂, ‖V s - U s‖ ≤ Real.exp (K * s) * ‖V₀ - U 0‖ := by
    intro t₂ ht₂ hV_bd s hs
    have hIcc_JV : Icc 0 t₂ ⊆ JV := fun x hx ↦ hJV_ord.out h0JV ht₂.2 hx
    have hIcc_J : Icc 0 t₂ ⊆ J := fun x hx ↦ hTJ ⟨hx.1, hx.2.trans ht₂.1.2⟩
    have hVc : ContinuousOn V (Icc 0 t₂) :=
      fun x hx ↦ (hV_sol x (hIcc_JV hx)).continuousAt.continuousWithinAt
    have hUc : ContinuousOn U (Icc 0 t₂) :=
      fun x hx ↦ (hU_sol x (hIcc_J hx)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Ico 0 t₂,
        HasDerivWithinAt (V - U)
          (infShiftedVF k γ δ G ζm ζp p (V x) - infShiftedVF k γ δ G ζm ζp p (U x))
          (Ici x) x := fun x hx ↦
      ((hV_sol x (hIcc_JV ⟨hx.1, hx.2.le⟩)).sub
        (hU_sol x (hIcc_J ⟨hx.1, hx.2.le⟩))).hasDerivWithinAt
    have hbd : ∀ x ∈ Ico 0 t₂,
        ‖infShiftedVF k γ δ G ζm ζp p (V x) - infShiftedVF k γ δ G ζm ζp p (U x)‖ ≤
          K * ‖(V - U) x‖ + 0 := fun x hx ↦ by
      rw [add_zero]
      have hVx : V x ∈ Metric.closedBall (0 : InfSeq p) (R₀ + 1) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hV_bd x ⟨hx.1, hx.2.le⟩
      have hUx : U x ∈ Metric.closedBall (0 : InfSeq p) (R₀ + 1) := by
        have := hU_norm x ⟨hx.1, hx.2.le.trans ht₂.1.2⟩
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith
      simpa [dist_eq_norm, K] using hKlip.dist_le_mul (V x) hVx (U x) hUx
    have hres := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖V₀ - U 0‖)
      (hVc.sub hUc) hdiff (by simp [hV0]) hbd s hs
    rw [sub_zero, gronwallBound_ε0, mul_comm] at hres
    exact hres
  have hstay : ∀ t ∈ Icc 0 T ∩ JV, ‖V t‖ < R₀ + 1 := by
    intro t ht
    by_contra hge; push Not at hge
    have hIcc_JV : Icc 0 t ⊆ JV := fun x hx ↦ hJV_ord.out h0JV ht.2 hx
    let S : Set ℝ := Icc 0 t ∩ V ⁻¹' {x : InfSeq p | R₀ + 1 ≤ ‖x‖}
    have hS_closed : IsClosed S :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun x hx ↦ (hV_sol x (hIcc_JV hx)).continuousAt.continuousWithinAt)
        isClosed_Icc (isClosed_le continuous_const continuous_norm)
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
    set t₃ := sInf S
    have ht₃_mem : t₃ ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.1.1, le_rfl⟩, hge⟩ hS_bdd
    have ht₃_le_t : t₃ ≤ t := ht₃_mem.1.2
    have hV_bd₃ : ∀ s ∈ Icc 0 t₃, ‖V s‖ ≤ R₀ + 1 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · by_cases ht₃0 : t₃ = 0
        · rw [ht₃0, hV0]
          have hη1 : η ≤ 1 / 2 := by
            dsimp [η]; have : Real.exp (-(K * T)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            linarith
          have := hU_norm 0 ⟨le_rfl, hT⟩
          exact (norm_le_insert' V₀ (U 0)).trans (by linarith)
        · have ht₃_pos : 0 < t₃ := lt_of_le_of_ne ht₃_mem.1.1 (Ne.symm ht₃0)
          exact le_of_tendsto
            ((hV_sol t₃ (hIcc_JV ⟨ht₃_mem.1.1, ht₃_le_t⟩)).continuousAt.norm).continuousWithinAt
            (by filter_upwards [Ioo_mem_nhdsLT ht₃_pos] with x hx
                by_contra hgt; push Not at hgt
                exact not_le_of_gt hx.2
                  (csInf_le hS_bdd ⟨⟨hx.1.le, hx.2.le.trans ht₃_le_t⟩, hgt.le⟩))
      · by_contra hgt; push Not at hgt
        exact not_le_of_gt hslt (csInf_le hS_bdd ⟨⟨hs.1, hslt.le.trans ht₃_le_t⟩, hgt.le⟩)
    have hdiff₃ := hgron t₃
      ⟨⟨ht₃_mem.1.1, ht₃_le_t.trans ht.1.2⟩, hIcc_JV ⟨ht₃_mem.1.1, ht₃_le_t⟩⟩
      hV_bd₃ t₃ ⟨ht₃_mem.1.1, le_rfl⟩
    have hexp : Real.exp (K * t₃) * ‖V₀ - U 0‖ ≤ 1 / 2 := by
      calc Real.exp (K * t₃) * ‖V₀ - U 0‖
          ≤ Real.exp (K * T) * η :=
            mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (ht₃_le_t.trans ht.1.2) hK)) hV₀ (norm_nonneg _) (Real.exp_pos _).le
        _ = 1 / 2 := by
            dsimp [η]; rw [mul_div_assoc', ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hU₃ : ‖U t₃‖ ≤ R₀ := hU_norm t₃ ⟨ht₃_mem.1.1, ht₃_le_t.trans ht.1.2⟩
    exact not_lt_of_ge ht₃_mem.2 (lt_of_le_of_lt (norm_le_insert' (V t₃) (U t₃)) (by linarith))
  have hT_sub_JV : Icc 0 T ⊆ JV := by
    by_cases hbdd : BddAbove JV
    · have hT_lt : T < sSup JV := by
        by_contra hle; push Not at hle
        have h0_lt : 0 < sSup JV := by
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJV_open 0 h0JV
          exact lt_of_lt_of_le (half_pos hε)
            (le_csSup hbdd (hball (by simp [Metric.mem_ball, abs_of_pos hε]; linarith)))
        have hev_in : ∀ᶠ t in 𝓝[<] (sSup JV), t ∈ Icc 0 T ∩ JV := by
          filter_upwards [Ioo_mem_nhdsLT h0_lt] with t ht
          refine ⟨⟨ht.1.le, ht.2.le.trans hle⟩, ?_⟩
          obtain ⟨s, hsJV, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0JV⟩ ht.2
          exact hJV_ord.out h0JV hsJV ⟨ht.1.le, hts.le⟩
        obtain ⟨t, ht_ge, ht_in⟩ :=
          ((Filter.tendsto_atTop.mp (hV_blowup hbdd) (R₀ + 1)).and hev_in).exists
        exact not_lt_of_ge ht_ge (hstay t ht_in)
      obtain ⟨s, hsJV, hTs⟩ := exists_lt_of_lt_csSup ⟨0, h0JV⟩ hT_lt
      exact fun t ht ↦ hJV_ord.out h0JV hsJV ⟨ht.1, ht.2.trans hTs.le⟩
    · rw [not_bddAbove_iff] at hbdd
      obtain ⟨s, hsJV, hTs⟩ := hbdd T
      exact fun t ht ↦ hJV_ord.out h0JV hsJV ⟨ht.1, ht.2.trans hTs.le⟩
  refine ⟨JV, V, hJV_open, hJV_ord, h0JV, hT_sub_JV, hV0, hV_sol, fun t ht ↦ ?_⟩
  have hres := hgron T ⟨⟨hT, le_rfl⟩, hT_sub_JV ⟨hT, le_rfl⟩⟩
    (fun s hs ↦ (hstay s ⟨hs, hT_sub_JV hs⟩).le) t ht
  exact hres.trans (by gcongr; exact ht.2)

/-! ### Part C: Corollary 5.1 (`corol1`) & Theorem 2.1 (`TH1`) -/

/-- Any element `U : InfSeq p` with `1 ≤ p` and `p ≠ ⊤` vanishes along `cocompact ℤ`. -/
lemma infSeq_tendsto_cocompact_zero {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (U : InfSeq p) :
    Tendsto (fun n : ℤ ↦ U n) (cocompact ℤ) (𝓝 0) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp.out)) hp_top
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 / p.toReal)) 0 :=
    Real.continuousAt_rpow_const 0 (1 / p.toReal) (Or.inr (by positivity))
  have htend_norm : Tendsto (fun n : ℤ ↦ ‖U n‖) cofinite (𝓝 0) := by
    have hcomp := hcont.tendsto.comp (U.2.summable hp_pos).tendsto_cofinite_zero
    rw [Real.zero_rpow (by positivity)] at hcomp
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [Filter.cocompact_eq_cofinite]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr htend_norm

private lemma const_norm_eq_zero_of_memℓp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {f : ℤ → ℂ} (hf : Memℓp f p) {c : ℝ} (hnorm : ∀ n : ℤ, ‖f n‖ = c) :
    c = 0 := by
  have htend_norm : Tendsto (fun _ : ℤ ↦ c) (cocompact ℤ) (𝓝 0) := by
    simpa [hnorm] using (infSeq_tendsto_cocompact_zero hp_top ⟨f, hf⟩).norm
  have : NeBot (cocompact ℤ) := by
    rw [Filter.cocompact_eq_cofinite]; exact Filter.cofinite_neBot
  exact tendsto_nhds_unique tendsto_const_nhds htend_norm

private noncomputable def infEvalCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) : InfSeq p →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun U ↦ U n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun U ↦ by rw [one_mul]; exact infSeq_norm_apply_le U n)

private lemma infEvalCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) (U : InfSeq p) :
    infEvalCLM p n U = U n := by rfl

private lemma hasDerivAt_cexp_i_sq (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((c ^ 2 : ℝ) : ℂ) * (s : ℂ)))
      (Complex.exp (Complex.I * ((c ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
        (Complex.I * ((c ^ 2 : ℝ) : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((c ^ 2 : ℝ) : ℂ) * (s : ℂ))
      (Complex.I * ((c ^ 2 : ℝ) : ℂ)) t := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * ((c ^ 2 : ℝ) : ℂ))
  exact hlin.cexp

private lemma ungaugeShift_hasDerivWithinAt (G : ℝ) (ζ : ℤ → ℂ) (U : ℝ → ℤ → ℂ)
    {I : Set ℝ} {t : ℝ} {n : ℤ} {du' : ℂ}
    (hU : HasDerivWithinAt (fun s ↦ U s n) du' I t) :
    HasDerivWithinAt (fun s ↦ ungaugeShift G ζ U s n)
      ((du' + Complex.I * ((G ^ 2 : ℝ) : ℂ) * (U t n + ζ n)) *
        Complex.exp (Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ))) I t := by
  have hmul := (hU.add_const (ζ n)).mul (hasDerivAt_cexp_i_sq G t).hasDerivWithinAt
  have hfun : (fun s : ℝ ↦ ungaugeShift G ζ U s n) =
      (fun s : ℝ ↦ U s n + ζ n) *
        (fun s : ℝ ↦ Complex.exp (Complex.I * ((G ^ 2 : ℝ) : ℂ) * (s : ℂ))) := by
    funext s; rw [ungaugeShift_def]; rfl
  rw [hfun]
  convert hmul using 1
  ring

private lemma dnls_eq_iff_eq_neg_infRHS (k γ δ G : ℝ) (ζ : ℤ → ℂ) (U : ℝ → ℤ → ℂ)
    (t : ℝ) (n : ℤ) (du' : ℂ) :
    (Complex.I * ((du' + Complex.I * ((G ^ 2 : ℝ) : ℂ) * (U t n + ζ n)) *
        Complex.exp (Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ))) +
      infLaplacian k (ungaugeShift G ζ U t) n + cubicNL (ungaugeShift G ζ U t n) =
      Complex.I * (γ : ℂ) * ungaugeShift G ζ U t n +
        Complex.I * (δ : ℂ) * cubicNL (ungaugeShift G ζ U t n)) ↔
    du' = -infRHS k γ δ G ζ (U t) n := by
  set E : ℂ := Complex.exp (Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ))
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hE_norm : ‖E‖ = 1 := by
    dsimp only [E]
    rw [show Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ) = (((G ^ 2 * t : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hcub : cubicNL (ungaugeShift G ζ U t n) = cubicNL (U t n + ζ n) * E := by
    rw [ungaugeShift_def, cubicNL_def, cubicNL_def, norm_mul,
      show ‖Complex.exp _‖ = 1 from hE_norm, mul_one]
    change ((‖U t n + ζ n‖ ^ 2 : ℝ) : ℂ) * ((U t n + ζ n) * E) =
      ((‖U t n + ζ n‖ ^ 2 : ℝ) : ℂ) * (U t n + ζ n) * E
    ring
  have hlap : infLaplacian k (ungaugeShift G ζ U t) n =
      (infLaplacian k (U t) n + infLaplacian k ζ n) * E := by
    simp only [ungaugeShift_def, infLaplacian_def]; ring
  have hEq :
      (Complex.I * ((du' + Complex.I * ((G ^ 2 : ℝ) : ℂ) * (U t n + ζ n)) * E) +
        infLaplacian k (ungaugeShift G ζ U t) n + cubicNL (ungaugeShift G ζ U t n) =
        Complex.I * (γ : ℂ) * ungaugeShift G ζ U t n +
          Complex.I * (δ : ℂ) * cubicNL (ungaugeShift G ζ U t n)) ↔
      (Complex.I * du' + infLaplacian k (U t) n + infLaplacian k ζ n + infF1 G ζ (U t) n -
        infF2 γ δ ζ (U t) n) * E = 0 := by
    rw [hcub, hlap, ungaugeShift_def, infF1_def, infF2_def]
    constructor <;> intro h
    · linear_combination h - ((G ^ 2 : ℝ) : ℂ) * (U t n + ζ n) * E * Complex.I_sq
    · linear_combination h + ((G ^ 2 : ℝ) : ℂ) * (U t n + ζ n) * E * Complex.I_sq
  rw [hEq, mul_eq_zero, or_iff_left hE_ne, infRHS_def]
  constructor <;> intro h
  · linear_combination -Complex.I * h + du' * Complex.I_sq
  · linear_combination Complex.I * h -
      (-infLaplacian k (U t) n - infLaplacian k ζ n - infF1 G ζ (U t) n +
        infF2 γ δ ζ (U t) n) * Complex.I_sq

/-- Forward direction: a solution `U` to `infShiftedVF` (when `G² = ζ²` and `γ + δ ζ² = 0`)
produces via `ungaugeShift` a solution to `IsInfDNLSSolution` satisfying `HasGenInfNZBC`. -/
lemma ungaugeShift_isInfDNLSSolution_and_hasGenInfNZBC {k γ δ G ζ : ℝ} {ζm ζp : ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (hζm : ‖ζm‖ = ζ) (hζp : ‖ζp‖ = ζ) (hG : G ^ 2 = ζ ^ 2) (hγδ : γ + δ * ζ ^ 2 = 0)
    {I : Set ℝ} {U : ℝ → InfSeq p}
    (hU : ∀ t ∈ I, HasDerivWithinAt U (infShiftedVF k γ δ G ζm ζp p (U t)) I t) :
    IsInfDNLSSolution k γ δ (ungaugeShift G (stepBackground ζm ζp) (fun s m ↦ U s m)) I ∧
      HasGenInfNZBC G ζm ζp (ungaugeShift G (stepBackground ζm ζp) (fun s m ↦ U s m)) I := by
  constructor
  · rw [isInfDNLSSolution_iff]
    intro t ht n
    have hUn : HasDerivWithinAt (fun s ↦ U s n) (infShiftedVF k γ δ G ζm ζp p (U t) n) I t := by
      simpa only [Function.comp_def, infEvalCLM_apply] using
        (infEvalCLM p n).hasFDerivAt.comp_hasDerivWithinAt t (hU t ht)
    refine ⟨_, ungaugeShift_hasDerivWithinAt G (stepBackground ζm ζp) (fun s m ↦ U s m) hUn, ?_⟩
    exact (dnls_eq_iff_eq_neg_infRHS k γ δ G (stepBackground ζm ζp)
      (fun s m ↦ U s m) t n (infShiftedVF k γ δ G ζm ζp p (U t) n)).mpr
      (infShiftedVF_apply_eq_neg_infRHS hζm hζp hG hγδ (U t) n)
  · rw [hasGenInfNZBC_iff]
    intro t _
    have hmul : Tendsto
        (fun n : ℤ ↦ U t n * Complex.exp (Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ)))
        (cocompact ℤ) (𝓝 (0 * Complex.exp (Complex.I * ((G ^ 2 : ℝ) : ℂ) * (t : ℂ)))) :=
      (infSeq_tendsto_cocompact_zero hp_top (U t)).mul_const _
    rw [zero_mul] at hmul
    refine hmul.congr fun n ↦ ?_
    simp only [ungaugeShift_def]; ring

/-- Converse direction: if a differentiable `ℓ^p` perturbation `U` (`p ≠ ⊤`) produces a solution
to `IsInfDNLSSolution` on `[0, T]` (`T > 0`), then `G² = ζ²` and `ζ = criticalAmp γ δ`. -/
theorem nec_genNZBC_of_isInfDNLSSolution {k γ δ G ζ : ℝ} {ζm ζp : ℂ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (hγ : 0 < γ) (hδ : δ < 0) (hζ : 0 < ζ) (hζm : ‖ζm‖ = ζ) (hζp : ‖ζp‖ = ζ)
    {T : ℝ} (hT : 0 < T) {U : ℝ → InfSeq p} {U'0 : InfSeq p}
    (hU' : HasDerivWithinAt U U'0 (Icc 0 T) 0)
    (hsol : IsInfDNLSSolution k γ δ
      (ungaugeShift G (stepBackground ζm ζp) (fun s m ↦ U s m)) (Icc 0 T)) :
    G ^ 2 = ζ ^ 2 ∧ ζ = criticalAmp γ δ := by
  rw [isInfDNLSSolution_iff] at hsol
  have hcoord : ∀ n : ℤ,
      U'0 n = -infRHS k γ δ G (stepBackground ζm ζp) (U 0) n := fun n ↦ by
    have hUn : HasDerivWithinAt (fun s ↦ U s n) (U'0 n) (Icc 0 T) 0 := by
      simpa only [Function.comp_def, infEvalCLM_apply] using
        (infEvalCLM p n).hasFDerivAt.comp_hasDerivWithinAt 0 hU'
    have hdu1 := ungaugeShift_hasDerivWithinAt G (stepBackground ζm ζp) (fun s m ↦ U s m) hUn
    obtain ⟨du, hdu2, heq⟩ := hsol 0 ⟨le_rfl, hT.le⟩ n
    have huniq := uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩
    rw [(hdu2.derivWithin huniq).symm.trans (hdu1.derivWithin huniq)] at heq
    exact (dnls_eq_iff_eq_neg_infRHS k γ δ G (stepBackground ζm ζp)
      (fun s m ↦ U s m) 0 n (U'0 n)).mp heq
  let diff : InfSeq p := U'0 - infShiftedVF k γ δ G ζm ζp p (U 0)
  set c_complex : ℂ :=
    ((γ + δ * ζ ^ 2 : ℝ) : ℂ) - Complex.I * ((G ^ 2 - ζ ^ 2 : ℝ) : ℂ)
  have hnorm_const : ∀ n : ℤ, ‖diff n‖ = ‖c_complex‖ * ζ := fun n ↦ by
    have h1 : diff n = -infRHS k γ δ G (stepBackground ζm ζp) (U 0) n -
        infShiftedVF k γ δ G ζm ζp p (U 0) n := by simp [diff, hcoord n]
    rw [h1, neg_infRHS_sub_infShiftedVF, norm_stepBackground hζm hζp n, norm_mul,
      norm_stepBackground hζm hζp n]
  have hc0 : ‖c_complex‖ * ζ = 0 := const_norm_eq_zero_of_memℓp hp_top diff.2 hnorm_const
  have hcc : c_complex = 0 := norm_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_right hζ.ne')
  have hre : γ + δ * ζ ^ 2 = 0 := by
    have h := congrArg Complex.re hcc
    simp only [c_complex, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero, sub_self,
      mul_zero] at h
    exact h
  have him : G ^ 2 - ζ ^ 2 = 0 := by
    have h := congrArg Complex.im hcc
    simp only [c_complex, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, zero_mul, one_mul, zero_add,
      zero_sub, neg_eq_zero] at h
    exact h
  exact ⟨sub_eq_zero.mp him, (gain_add_loss_mul_sq_eq_zero_iff hγ hδ hζ).mp hre⟩

/-- **Corollary 5.1 (`corol1`, lines 957–960)**: for `γ > 0`, `δ < 0`, `ζ > 0`,
`|ζ_-| = |ζ_+| = ζ`, `1 ≤ p < ∞`, and any `U₀ ∈ ℓ^p(ℤ, ℂ)`:
(a) a local `C¹([0, T], ℓ^p)` solution `U` with `U 0 = U₀` whose gauge-shift solves `(1.1)`
and satisfies `(5.33)`–`(5.34)` exists **iff** `G² = ζ²` and `ζ = A_*`;
(b) when `G² = ζ²` and `ζ = A_*`, the maximal solution on `J ∋ 0` is unique, satisfies the
blow-up alternative, satisfies `HasGenInfNZBC`, and depends continuously on `U₀`. -/
theorem corollary_5_1_genNZBC_iff (k γ δ G ζ : ℝ) (ζm ζp : ℂ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (hγ : 0 < γ) (hδ : δ < 0) (hζ : 0 < ζ) (hζm : ‖ζm‖ = ζ) (hζp : ‖ζp‖ = ζ)
    (U₀ : InfSeq p) :
    ((∃ (T : ℝ) (U : ℝ → InfSeq p), 0 < T ∧ U 0 = U₀ ∧ ContDiffOn ℝ 1 U (Icc 0 T) ∧
        IsInfDNLSSolution k γ δ
          (ungaugeShift G (stepBackground ζm ζp) (fun s m ↦ U s m)) (Icc 0 T) ∧
        HasGenInfNZBC G ζm ζp
          (ungaugeShift G (stepBackground ζm ζp) (fun s m ↦ U s m)) (Icc 0 T)) ↔
      (G ^ 2 = ζ ^ 2 ∧ ζ = criticalAmp γ δ)) ∧
    ((G ^ 2 = ζ ^ 2 ∧ ζ = criticalAmp γ δ) →
      ∃ (J : Set ℝ) (U : ℝ → InfSeq p),
        IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ U 0 = U₀ ∧
        (∀ t ∈ J, HasDerivAt U (infShiftedVF k γ δ G ζm ζp p (U t)) t) ∧
        IsInfDNLSSolution k γ δ
          (ungaugeShift G (stepBackground ζm ζp) (fun s m ↦ U s m)) J ∧
        HasGenInfNZBC G ζm ζp
          (ungaugeShift G (stepBackground ζm ζp) (fun s m ↦ U s m)) J ∧
        (∀ (T : ℝ) (V : ℝ → InfSeq p), 0 < T → V 0 = U₀ →
          (∀ t ∈ Ico 0 T,
            HasDerivWithinAt V (infShiftedVF k γ δ G ζm ζp p (V t)) (Ici 0) t) →
          Ico 0 T ⊆ J ∧ EqOn V U (Ico 0 T)) ∧
        (¬ BddAbove J ∨ Tendsto (fun t ↦ ‖U t‖) (𝓝[<] (sSup J)) atTop) ∧
        (∀ T : ℝ, 0 ≤ T → Icc 0 T ⊆ J →
          ∃ (η K : ℝ), 0 < η ∧ 0 ≤ K ∧
            ∀ V₀ : InfSeq p, ‖V₀ - U₀‖ ≤ η →
              ∃ (JV : Set ℝ) (V : ℝ → InfSeq p),
                Icc 0 T ⊆ JV ∧ V 0 = V₀ ∧
                (∀ t ∈ JV, HasDerivAt V (infShiftedVF k γ δ G ζm ζp p (V t)) t) ∧
                (∀ t ∈ Icc 0 T, ‖V t - U t‖ ≤ Real.exp (K * T) * ‖V₀ - U₀‖))) := by
  constructor
  · constructor
    · rintro ⟨T, U, hT, _, hC1, hsol, _⟩
      exact nec_genNZBC_of_isInfDNLSSolution hp_top hγ hδ hζ hζm hζp hT
        ((hC1.differentiableOn (by simp)) 0 ⟨le_rfl, hT.le⟩).hasDerivWithinAt hsol
    · rintro ⟨hG, hζeq⟩
      have hγδ : γ + δ * ζ ^ 2 = 0 := (gain_add_loss_mul_sq_eq_zero_iff hγ hδ hζ).mpr hζeq
      obtain ⟨J, U, hJ_open, _, h0J, hU0, hU_sol, _, _⟩ :=
        exists_maximal_solution_infShiftedVF k γ δ G ζm ζp p U₀
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      set T : ℝ := ε / 2
      have hTJ : Icc 0 T ⊆ J := fun t ht ↦
        hball (by simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg ht.1]; dsimp [T] at ht; linarith [ht.2])
      have hC1_J : ContDiffOn ℝ 1 U J := by
        rw [contDiffOn_one_iff_derivWithin hJ_open.uniqueDiffOn]
        refine ⟨fun t ht ↦ (hU_sol t ht).differentiableAt.differentiableWithinAt, ?_⟩
        have heq : EqOn (derivWithin U J) (fun t ↦ infShiftedVF k γ δ G ζm ζp p (U t)) J :=
          fun t ht ↦ (hU_sol t ht).hasDerivWithinAt.derivWithin (hJ_open.uniqueDiffOn t ht)
        exact ((contDiff_infShiftedVF k γ δ G ζm ζp p).continuous.comp_continuousOn
          (fun t ht ↦ (hU_sol t ht).continuousAt.continuousWithinAt)).congr heq
      obtain ⟨hsol, hnzbc⟩ := ungaugeShift_isInfDNLSSolution_and_hasGenInfNZBC hp_top
        hζm hζp hG hγδ (fun t ht ↦ (hU_sol t (hTJ ht)).hasDerivWithinAt)
      exact ⟨T, U, half_pos hε, hU0, hC1_J.mono hTJ, hsol, hnzbc⟩
  · rintro ⟨hG, hζeq⟩
    have hγδ : γ + δ * ζ ^ 2 = 0 := (gain_add_loss_mul_sq_eq_zero_iff hγ hδ hζ).mpr hζeq
    obtain ⟨J, U, hJ_open, hJ_ord, h0J, hU0, hU_sol, huniq, hblow⟩ :=
      exists_maximal_solution_infShiftedVF k γ δ G ζm ζp p U₀
    obtain ⟨hsol, hnzbc⟩ := ungaugeShift_isInfDNLSSolution_and_hasGenInfNZBC hp_top
      hζm hζp hG hγδ (fun t ht ↦ (hU_sol t ht).hasDerivWithinAt)
    refine ⟨J, U, hJ_open, hJ_ord, h0J, hU0, hU_sol, hsol, hnzbc, huniq, ?_, ?_⟩
    · by_cases hbdd : BddAbove J
      · exact Or.inr (hblow hbdd)
      · exact Or.inl hbdd
    · intro T hT hTJ
      obtain ⟨η, K, hη, hK, hdep⟩ :=
        continuous_dependence_infShiftedVF k γ δ G ζm ζp p hU_sol hT hTJ
      refine ⟨η, K, hη, hK, fun V₀ hV₀ ↦ ?_⟩
      obtain ⟨JV, V, _, _, _, hT_JV, hV0, hV_sol, hV_est⟩ := hdep V₀ (by rwa [hU0])
      exact ⟨JV, V, hT_JV, hV0, hV_sol, by simpa [hU0] using hV_est⟩

/-- **Theorem 2.1 (`TH1`, lines 123–126)**: for `γ > 0`, `δ < 0`, `A > 0`, `1 ≤ p < ∞`, and any
initial perturbation `U₀ ∈ ℓ^p(ℤ, ℂ)`:
(a) a local `C¹([0, T], ℓ^p)` solution `U` with `U 0 = U₀` whose gauge-shift
`u_n(t) = (U_n(t) + A) exp(i A² t)` satisfies `(1.1)`–`(1.2)` and `u_n(0) = U₀ n + A` exists
**iff** `A = A_*`;
(b) when `A = A_*`, the maximal solution is unique, satisfies the blow-up alternative, satisfies
`HasInfNZBC A`, and depends continuously on `U₀`. -/
theorem theorem_2_1_infLattice_iff (k γ δ A : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (hγ : 0 < γ) (hδ : δ < 0) (hA : 0 < A) (U₀ : InfSeq p) :
    ((∃ (T : ℝ) (U : ℝ → InfSeq p), 0 < T ∧ U 0 = U₀ ∧ ContDiffOn ℝ 1 U (Icc 0 T) ∧
        (∀ n : ℤ, ungaugeShift A (fun _ ↦ (A : ℂ)) (fun s m ↦ U s m) 0 n = U₀ n + (A : ℂ)) ∧
        IsInfDNLSSolution k γ δ
          (ungaugeShift A (fun _ ↦ (A : ℂ)) (fun s m ↦ U s m)) (Icc 0 T) ∧
        HasInfNZBC A (ungaugeShift A (fun _ ↦ (A : ℂ)) (fun s m ↦ U s m)) (Icc 0 T)) ↔
      A = criticalAmp γ δ) ∧
    (A = criticalAmp γ δ →
      ∃ (J : Set ℝ) (U : ℝ → InfSeq p),
        IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ U 0 = U₀ ∧
        (∀ t ∈ J, HasDerivAt U (infShiftedVF k γ δ A (A : ℂ) (A : ℂ) p (U t)) t) ∧
        IsInfDNLSSolution k γ δ
          (ungaugeShift A (fun _ ↦ (A : ℂ)) (fun s m ↦ U s m)) J ∧
        HasInfNZBC A (ungaugeShift A (fun _ ↦ (A : ℂ)) (fun s m ↦ U s m)) J ∧
        (∀ (T : ℝ) (V : ℝ → InfSeq p), 0 < T → V 0 = U₀ →
          (∀ t ∈ Ico 0 T,
            HasDerivWithinAt V (infShiftedVF k γ δ A (A : ℂ) (A : ℂ) p (V t)) (Ici 0) t) →
          Ico 0 T ⊆ J ∧ EqOn V U (Ico 0 T)) ∧
        (¬ BddAbove J ∨ Tendsto (fun t ↦ ‖U t‖) (𝓝[<] (sSup J)) atTop) ∧
        (∀ T : ℝ, 0 ≤ T → Icc 0 T ⊆ J →
          ∃ (η K : ℝ), 0 < η ∧ 0 ≤ K ∧
            ∀ V₀ : InfSeq p, ‖V₀ - U₀‖ ≤ η →
              ∃ (JV : Set ℝ) (V : ℝ → InfSeq p),
                Icc 0 T ⊆ JV ∧ V 0 = V₀ ∧
                (∀ t ∈ JV, HasDerivAt V (infShiftedVF k γ δ A (A : ℂ) (A : ℂ) p (V t)) t) ∧
                (∀ t ∈ Icc 0 T, ‖V t - U t‖ ≤ Real.exp (K * T) * ‖V₀ - U₀‖))) := by
  have hstep : stepBackground (A : ℂ) (A : ℂ) = fun _ ↦ (A : ℂ) := by
    ext n; rw [stepBackground_def]; split_ifs <;> rfl
  have hAnorm : ‖(A : ℂ)‖ = A := by rw [Complex.norm_real, Real.norm_of_nonneg hA.le]
  have hnzbc_iff : ∀ (u : ℝ → ℤ → ℂ) (I : Set ℝ),
      HasGenInfNZBC A (A : ℂ) (A : ℂ) u I ↔ HasInfNZBC A u I := fun u I ↦ by
    simp only [hasGenInfNZBC_iff, hasInfNZBC_iff, hstep]
    refine forall₂_congr fun t _ ↦ ?_
    rw [tendsto_sub_nhds_zero_iff, mul_comm]
  obtain ⟨hcor_iff, hcor_max⟩ :=
    corollary_5_1_genNZBC_iff k γ δ A A (A : ℂ) (A : ℂ) p hp_top hγ hδ hA hAnorm hAnorm U₀
  rw [hstep] at hcor_iff hcor_max
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨T, U, hT, hU0, hC1, _, hsol, hnzbc⟩
    exact (hcor_iff.mp ⟨T, U, hT, hU0, hC1, hsol, (hnzbc_iff _ _).mpr hnzbc⟩).2
  · intro hAeq
    obtain ⟨T, U, hT, hU0, hC1, hsol, hnzbc⟩ := hcor_iff.mpr ⟨rfl, hAeq⟩
    refine ⟨T, U, hT, hU0, hC1, fun n ↦ ?_, hsol, (hnzbc_iff _ _).mp hnzbc⟩
    simp [ungaugeShift_def, hU0]
  · intro hAeq
    obtain ⟨J, U, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hcor_max ⟨rfl, hAeq⟩
    exact ⟨J, U, h1, h2, h3, h4, h5, h6, (hnzbc_iff _ _).mp h7, h8, h9, h10⟩

/-- Concrete non-vacuity witness for Theorem 2.1 (`k = 1, γ = 1, δ = -1, p = 2, A = 1, U₀ = 0`). -/
theorem theorem_2_1_nonvacuous :
    ∃ (T : ℝ) (U : ℝ → InfSeq 2),
      0 < T ∧ U 0 = 0 ∧ ContDiffOn ℝ 1 U (Icc 0 T) ∧
      IsInfDNLSSolution 1 1 (-1)
        (ungaugeShift 1 (fun _ ↦ (1 : ℂ)) (fun s m ↦ U s m)) (Icc 0 T) ∧
      HasInfNZBC 1 (ungaugeShift 1 (fun _ ↦ (1 : ℂ)) (fun s m ↦ U s m)) (Icc 0 T) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hcrit : (1 : ℝ) = criticalAmp 1 (-1) := by rw [criticalAmp_def]; norm_num
  obtain ⟨T, U, hT, hU0, hC1, _, hsol, hnzbc⟩ :=
    (theorem_2_1_infLattice_iff 1 1 (-1) 1 2 (by norm_num)
      zero_lt_one (by norm_num) zero_lt_one 0).1.mpr hcrit
  exact ⟨T, U, hT, hU0, hC1, hsol, hnzbc⟩

/-! ### Part D: Subsection 2.1 — Finite Lattice Norm Equivalence & Arbitrary-`A` Existence -/

/-- Counterexample to the literal left inequality `‖U‖_q ≤ ‖U‖_p` of (2.21):
for `h = 1/2`, `p = 1`, `q = 2`, `N = 2`, and `U = (1, 0)`, `‖U‖_2 > ‖U‖_1`. -/
theorem eq_2_21_left_counterexample :
    let U : PerSpace 2 := WithLp.toLp 2 fun n : ZMod 2 ↦ if n = 0 then (1 : ℂ) else 0
    perNorm 1 (1 / 2) U < perNorm 2 (1 / 2) U := by
  intro U
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum : ∀ r : ℝ, 0 < r → (∑ n : ZMod 2, ‖U n‖ ^ r) = 1 := fun r hr ↦ by
    rw [huniv, Finset.sum_pair (by decide)]; simp [U, Real.zero_rpow hr.ne']
  rw [perNorm_def, perNorm_def, hsum 1 zero_lt_one, hsum 2 (by norm_num)]
  simp only [mul_one, div_one, Real.rpow_one]
  have hsq : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  nlinarith

/-- Counterexample to the literal right inequality `‖U‖_p ≤ N^((q-p)/(qp)) ‖U‖_q` of (2.21):
for `h = 2`, `p = 1`, `q = 2`, `N = 2`, and `U = (1, 1)`, `2^((2-1)/(2*1)) ‖U‖_2 < ‖U‖_1`. -/
theorem eq_2_21_right_counterexample :
    let U : PerSpace 2 := WithLp.toLp 2 fun _ : ZMod 2 ↦ (1 : ℂ)
    (2 : ℝ) ^ (((2 : ℝ) - 1) / (2 * 1)) * perNorm 2 2 U < perNorm 1 2 U := by
  intro U
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum : ∀ r : ℝ, (∑ n : ZMod 2, ‖U n‖ ^ r) = 2 := fun r ↦ by
    rw [huniv, Finset.sum_pair (by decide)]; simp [U]; norm_num
  rw [perNorm_def, perNorm_def, hsum 1, hsum 2]
  have h1 : ((2 : ℝ) * 2) ^ (1 / (1 : ℝ)) = 4 := by norm_num
  have h2 : ((2 : ℝ) * 2) ^ (1 / (2 : ℝ)) = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h1, h2]
  have hsq : ((2 : ℝ) ^ (((2 : ℝ) - 1) / (2 * 1))) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hpos : 0 ≤ (2 : ℝ) ^ (((2 : ℝ) - 1) / (2 * 1)) := Real.rpow_nonneg (by norm_num) _
  nlinarith

private lemma fintype_weighted_norm_equiv {ι : Type*} [Fintype ι] {p q h : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hh : 0 < h) (f : ι → ℂ) :
    (h * ∑ i : ι, ‖f i‖ ^ q) ^ (1 / q) ≤
        h ^ (1 / q - 1 / p) * (h * ∑ i : ι, ‖f i‖ ^ p) ^ (1 / p) ∧
    (h * ∑ i : ι, ‖f i‖ ^ p) ^ (1 / p) ≤
        (h * (Fintype.card ι : ℝ)) ^ ((q - p) / (q * p)) *
          (h * ∑ i : ι, ‖f i‖ ^ q) ^ (1 / q) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hpq
  set Sp : ℝ := (∑ i : ι, ‖f i‖ ^ p) ^ (1 / p)
  set Sq : ℝ := (∑ i : ι, ‖f i‖ ^ q) ^ (1 / q)
  have hSp_nn : 0 ≤ Sp :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  rw [Real.mul_rpow hh.le (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    Real.mul_rpow hh.le (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  constructor
  · have hSq_le_Sp : Sq ≤ Sp := by
      by_cases hSp0 : Sp = 0
      · have hsum0 : ∑ i : ι, ‖f i‖ ^ p = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Ne.symm hne)) _).ne'
            hSp0
        have hall0 : ∀ i : ι, f i = 0 := fun i ↦ norm_eq_zero.mp
          ((Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
              Real.rpow_nonneg (norm_nonneg _) _).mp hsum0 i (Finset.mem_univ i)))
        have hSq0 : Sq = 0 := by
          dsimp [Sq]
          simp [hall0, Real.zero_rpow hq_pos.ne', Real.zero_rpow (inv_ne_zero hq_pos.ne')]
        rw [hSq0, hSp0]
      · have hSp_pos : 0 < Sp := lt_of_le_of_ne hSp_nn (Ne.symm hSp0)
        have hSp_pow : ∑ i : ι, ‖f i‖ ^ p = Sp ^ p := by
          dsimp [Sp]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hi_le : ∀ i : ι, ‖f i‖ ≤ Sp := fun i ↦
          (Real.rpow_le_rpow_iff (norm_nonneg _) hSp_pos.le hp_pos).mp
            (hSp_pow ▸ Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Finset.mem_univ i))
        have hdiv : ∑ i : ι, (‖f i‖ / Sp) ^ q ≤ 1 := by
          calc ∑ i : ι, (‖f i‖ / Sp) ^ q
              ≤ ∑ i : ι, (‖f i‖ / Sp) ^ p :=
                Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow_of_exponent_ge'
                  (div_nonneg (norm_nonneg _) hSp_pos.le)
                  ((div_le_one hSp_pos).mpr (hi_le i)) hp_pos.le hpq
            _ = (∑ i : ι, ‖f i‖ ^ p) / Sp ^ p := by
                simp_rw [Real.div_rpow (norm_nonneg _) hSp_pos.le, Finset.sum_div]
            _ = 1 := by rw [hSp_pow, div_self (Real.rpow_pos_of_pos hSp_pos _).ne']
        have hq_le : ∑ i : ι, ‖f i‖ ^ q ≤ Sp ^ q :=
          (div_le_one (Real.rpow_pos_of_pos hSp_pos _)).mp
            (by simpa [Real.div_rpow (norm_nonneg _) hSp_pos.le, Finset.sum_div] using hdiv)
        calc Sq ≤ (Sp ^ q) ^ (1 / q) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                hq_le (by positivity)
          _ = Sp := by
              rw [← Real.rpow_mul hSp_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    calc h ^ (1 / q) * Sq ≤ h ^ (1 / q) * Sp :=
          mul_le_mul_of_nonneg_left hSq_le_Sp (Real.rpow_nonneg hh.le _)
      _ = h ^ (1 / q - 1 / p) * (h ^ (1 / p) * Sp) := by
          rw [← mul_assoc, ← Real.rpow_add hh, sub_add_cancel]
  · rcases eq_or_lt_of_le hpq with rfl | hlt
    · simp
    · have hqp_pos : 0 < q - p := sub_pos.mpr hlt
      have hconj : Real.HolderConjugate (q / p) (q / (q - p)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div hp_pos).mpr hlt, ?_⟩
        field_simp [hq_pos.ne', hp_pos.ne', hqp_pos.ne']; ring
      have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
        (f := fun i : ι ↦ ‖f i‖ ^ p) (g := fun _ : ι ↦ (1 : ℝ)) hconj
        (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ _ ↦ zero_le_one)
      simp only [mul_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at hholder
      have hpow_simp : ∀ i : ι, (‖f i‖ ^ p) ^ (q / p) = ‖f i‖ ^ q := fun i ↦ by
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne']
      simp_rw [hpow_simp] at hholder
      have hSp_le : Sp ≤ (Fintype.card ι : ℝ) ^ ((q - p) / (q * p)) * Sq := by
        dsimp only [Sp, Sq]
        rw [show 1 / (q / p) = p / q by field_simp [hp_pos.ne', hq_pos.ne'],
          show 1 / (q / (q - p)) = (q - p) / q by field_simp [hqp_pos.ne', hq_pos.ne']] at hholder
        have hstep := Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hholder (one_div_nonneg.mpr hp_pos.le)
        rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (Nat.cast_nonneg _),
          show p / q * (1 / p) = 1 / q by field_simp [hp_pos.ne', hq_pos.ne'],
          show (q - p) / q * (1 / p) = (q - p) / (q * p) by field_simp [hp_pos.ne', hq_pos.ne'],
          mul_comm] at hstep
        exact hstep
      have hexp_h : (q - p) / (q * p) + 1 / q = 1 / p := by
        field_simp [hp_pos.ne', hq_pos.ne']; ring
      calc h ^ (1 / p) * Sp
          ≤ h ^ (1 / p) * ((Fintype.card ι : ℝ) ^ ((q - p) / (q * p)) * Sq) :=
            mul_le_mul_of_nonneg_left hSp_le (Real.rpow_nonneg hh.le _)
        _ = (h ^ ((q - p) / (q * p)) * (Fintype.card ι : ℝ) ^ ((q - p) / (q * p))) *
            (h ^ (1 / q) * Sq) := by rw [← hexp_h, Real.rpow_add hh]; ring
        _ = (h * (Fintype.card ι : ℝ)) ^ ((q - p) / (q * p)) * (h ^ (1 / q) * Sq) := by
            rw [Real.mul_rpow hh.le (Nat.cast_nonneg _)]

/-- Sharp repaired periodic finite-lattice norm equivalence for (2.21):
`‖U‖_q ≤ h^(1/q - 1/p) ‖U‖_p` and `‖U‖_p ≤ (h N)^((q - p)/(q p)) ‖U‖_q`. -/
theorem perNorm_equiv_repaired {N : ℕ} [NeZero N] {p q h : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hh : 0 < h) (U : PerSpace N) :
    perNorm q h U ≤ h ^ (1 / q - 1 / p) * perNorm p h U ∧
    perNorm p h U ≤ (h * (N : ℝ)) ^ ((q - p) / (q * p)) * perNorm q h U := by
  simpa [perNorm_def, ZMod.card] using fintype_weighted_norm_equiv hp hpq hh U

/-- Exact recovery of verbatim (2.21) on `PerSpace N` when `h = 1`. -/
theorem perNorm_equiv_h_one {N : ℕ} [NeZero N] {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (U : PerSpace N) :
    perNorm q 1 U ≤ perNorm p 1 U ∧
    perNorm p 1 U ≤ (N : ℝ) ^ ((q - p) / (q * p)) * perNorm q 1 U := by
  simpa using perNorm_equiv_repaired hp hpq zero_lt_one U

/-- Sharp repaired Dirichlet finite-lattice norm equivalence for (2.21) on `Fin (N - 1)`. -/
theorem dirNorm_equiv_repaired {N : ℕ} {p q h : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hh : 0 < h) (U : Fin (N - 1) → ℂ) :
    dirNorm q h U ≤ h ^ (1 / q - 1 / p) * dirNorm p h U ∧
    dirNorm p h U ≤ (h * ((N - 1 : ℕ) : ℝ)) ^ ((q - p) / (q * p)) * dirNorm q h U := by
  simpa [dirNorm_def, Fintype.card_fin] using fintype_weighted_norm_equiv hp hpq hh U

/-- Exact recovery of verbatim (2.21) on `Fin (N - 1)` when `h = 1`. -/
theorem dirNorm_equiv_h_one {N : ℕ} {p q : ℝ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (U : Fin (N - 1) → ℂ) :
    dirNorm q 1 U ≤ dirNorm p 1 U ∧
    dirNorm p 1 U ≤ ((N - 1 : ℕ) : ℝ) ^ ((q - p) / (q * p)) * dirNorm q 1 U := by
  simpa using dirNorm_equiv_repaired hp hpq zero_lt_one U

/-- Shifted periodic DNLS vector field on `PerSpace N` for background amplitude `A : ℝ`. -/
noncomputable def perShiftedVF {N : ℕ} (k γ δ A : ℝ) (U : PerSpace N) : PerSpace N :=
  WithLp.toLp 2 fun n : ZMod N ↦
    Complex.I * perLaplacian k U n -
      Complex.I * ((A ^ 2 : ℝ) : ℂ) * (U n + (A : ℂ)) +
      Complex.I * cubicNL (U n + (A : ℂ)) +
      (γ : ℂ) * (U n + (A : ℂ)) +
      (δ : ℂ) * cubicNL (U n + (A : ℂ))

@[simp]
lemma perShiftedVF_apply {N : ℕ} (k γ δ A : ℝ) (U : PerSpace N) (n : ZMod N) :
    perShiftedVF k γ δ A U n =
      Complex.I * perLaplacian k U n -
        Complex.I * ((A ^ 2 : ℝ) : ℂ) * (U n + (A : ℂ)) +
        Complex.I * cubicNL (U n + (A : ℂ)) +
        (γ : ℂ) * (U n + (A : ℂ)) +
        (δ : ℂ) * cubicNL (U n + (A : ℂ)) := by rfl

/-- Smoothness `ContDiff ℝ 1` of the shifted periodic vector field `perShiftedVF`. -/
lemma contDiff_perShiftedVF {N : ℕ} [NeZero N] (k γ δ A : ℝ) :
    ContDiff ℝ 1 (perShiftedVF (N := N) k γ δ A) := by
  let toPi : PerSpace N ≃L[ℝ] (ZMod N → ℂ) :=
    (WithLp.linearEquiv 2 ℝ (ZMod N → ℂ)).toContinuousLinearEquiv
  have hcomp : ContDiff ℝ 1 (fun U : PerSpace N ↦ toPi (perShiftedVF k γ δ A U)) := by
    rw [contDiff_pi]
    intro n
    have hcoord : ∀ m : ZMod N, ContDiff ℝ 1 (fun U : PerSpace N ↦ U m) := fun m ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℂ) m).comp
        toPi.toContinuousLinearMap).contDiff
    have hlap : ContDiff ℝ 1 (fun U : PerSpace N ↦ perLaplacian k U n) := by
      simp only [perLaplacian_apply]
      exact contDiff_const.mul
        (((hcoord (n + 1)).sub (contDiff_const.mul (hcoord n))).add (hcoord (n - 1)))
    have hshift : ContDiff ℝ 1 (fun U : PerSpace N ↦ U n + (A : ℂ)) :=
      (hcoord n).add contDiff_const
    have hcub : ContDiff ℝ 1 (fun U : PerSpace N ↦ cubicNL (U n + (A : ℂ))) := by
      simp only [cubicNL_eq_mul_conj]
      exact (hshift.mul (Complex.conjCLE.contDiff.comp hshift)).mul hshift
    exact ((((contDiff_const.mul hlap).sub (contDiff_const.mul hshift)).add
      (contDiff_const.mul hcub)).add (contDiff_const.mul hshift)).add
      (contDiff_const.mul hcub)
  simpa [Function.comp_def] using toPi.symm.contDiff.comp hcomp

/-- Subsection 2.1 (line 239): on the finite periodic lattice `PerSpace N`, for ANY real
background amplitude `A : ℝ` (not restricted to `A = A_*`), the shifted periodic DNLS ODE has a
unique local `C¹` solution for any initial data `U₀ : PerSpace N`, whose gauge-shift solves
`u̇ = perDNLSVF k γ δ u`. -/
theorem periodic_shifted_local_existence_arbitrary_A {N : ℕ} [NeZero N]
    (k γ δ A : ℝ) (U₀ : PerSpace N) :
    ∃ (T : ℝ) (U : ℝ → PerSpace N),
      0 < T ∧ U 0 = U₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt U (perShiftedVF k γ δ A (U t)) t) ∧
      (∀ V : ℝ → PerSpace N, V 0 = U₀ →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt V (perShiftedVF k γ δ A (V t)) (Ici 0) t) →
        EqOn V U (Ico 0 T)) ∧
      (let u : ℝ → PerSpace N := fun t ↦
          WithLp.toLp 2 fun n : ZMod N ↦
            (U t n + (A : ℂ)) * Complex.exp (Complex.I * ((A ^ 2 : ℝ) : ℂ) * (t : ℂ))
       ∀ t ∈ Icc 0 T, HasDerivAt u (perDNLSVF k γ δ (u t)) t) := by
  obtain ⟨J, U, hJ_open, _, h0J, hU0, hU_sol, _, huniq_Ico, _⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ
      (contDiff_perShiftedVF (N := N) k γ δ A).contDiffOn (Set.mem_univ U₀)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  set T : ℝ := ε / 2
  have hT : 0 < T := half_pos hε
  have hTJ : Icc 0 T ⊆ J := fun t ht ↦
    hball (by simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg ht.1]; dsimp [T] at ht; linarith [ht.2])
  refine ⟨T, U, hT, hU0, fun t ht ↦ (hU_sol t (hTJ ht)).2,
    fun V hV0 hV ↦ (huniq_Ico T V hT hV0 fun t ht ↦ ⟨Set.mem_univ _, hV t ht⟩).2, ?_⟩
  intro u t ht
  let toPi : PerSpace N ≃L[ℝ] (ZMod N → ℂ) :=
    (WithLp.linearEquiv 2 ℝ (ZMod N → ℂ)).toContinuousLinearEquiv
  have hpi : HasDerivAt (fun s ↦ toPi (u s)) (toPi (perDNLSVF k γ δ (u t))) t := by
    rw [hasDerivAt_pi]
    intro n
    have hUn : HasDerivAt (fun s ↦ U s n) (perShiftedVF k γ δ A (U t) n) t :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℂ) n).comp
        toPi.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t (hU_sol t (hTJ ht)).2
    have hmul := (hUn.add_const (A : ℂ)).mul (hasDerivAt_cexp_i_sq A t)
    have hfun : (fun s : ℝ ↦ toPi (u s) n) =
        (fun s : ℝ ↦ U s n + (A : ℂ)) *
          (fun s : ℝ ↦ Complex.exp (Complex.I * ((A ^ 2 : ℝ) : ℂ) * (s : ℂ))) := by
      funext s; rfl
    rw [hfun]
    convert hmul using 1
    set E : ℂ := Complex.exp (Complex.I * ((A ^ 2 : ℝ) : ℂ) * (t : ℂ))
    have hE_norm : ‖E‖ = 1 := by
      dsimp only [E]
      rw [show Complex.I * ((A ^ 2 : ℝ) : ℂ) * (t : ℂ) = (((A ^ 2 * t : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hcub : cubicNL (u t n) = cubicNL (U t n + (A : ℂ)) * E := by
      dsimp only [u]
      rw [cubicNL_def, cubicNL_def, norm_mul, show ‖Complex.exp _‖ = 1 from hE_norm, mul_one]
      change ((‖U t n + (A : ℂ)‖ ^ 2 : ℝ) : ℂ) * ((U t n + (A : ℂ)) * E) =
        ((‖U t n + (A : ℂ)‖ ^ 2 : ℝ) : ℂ) * (U t n + (A : ℂ)) * E
      ring
    have hlap : perLaplacian k (u t) n = perLaplacian k (U t) n * E := by
      simp only [u, perLaplacian_apply]; ring
    change perDNLSVF k γ δ (u t) n = _
    simp only [perDNLSVF_apply, perShiftedVF_apply, hcub, hlap]
    dsimp only [u]; ring
  simpa [Function.comp_def] using toPi.symm.hasFDerivAt.comp_hasDerivAt t hpi

end Papers.arxiv_2312_03683
