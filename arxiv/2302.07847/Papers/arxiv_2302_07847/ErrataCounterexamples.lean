/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila,
"Controlled *-K-operator frame for End_A^*(H)", arXiv:2302.07847,
https://arxiv.org/abs/2302.07847. Original paper copyright (c) 2023 Hatim Labrigui, Mohamed
Rossafi, Abdeslam Touri, and Nadia Assila, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2302_07847.Defs
public import Papers.arxiv_2302_07847.Examples
public import PaperLib.Analysis.HilbertCStarModule.Surjectivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2302_07847.Transformations
import Papers.arxiv_2302_07847.RangeAndInvertibility
import PaperLib.Analysis.HilbertCStarModule.OperatorRange

/-!
# Counterexamples for Source Discrepancies (`arXiv:2302.07847`)

This module provides compiling Lean 4 counterexamples on genuine Hilbert `C*`-modules demonstrating
why the extra hypotheses in `README.md#formalization-notes` are necessary:

1. `counterexample_douglas_nonclosed_range`: Section 1, Theorem 1.4 (Douglas factorization)
   without closed range of `T` on `A = ℕ →ᵇ ℂ`, `E = F = L2 ℕ A A`, `G = L2 Unit A A`.
2. `counterexample_example2_shift_not_module_linear`: Section 2, Example 2.2 (index-shifting map
   fails `ℓ^∞(ℕ)`-module linearity).
3. `counterexample_prop3_noncommuting_controls`: Section 2, Proposition 2.5 without mutual
   commutativity `C * C' = C' * C` on `A = ℂ`, `H = EuclideanSpace ℂ (Fin 2)`.
4. `counterexample_thm2_lower_bound_of_N`: Section 2, Theorem 2.7 showing
   `‖Q⁻¹‖⁻¹ • A ≤ N` fails when `A > B`, while the sharp bound `‖Q⁻¹‖⁻¹ • B ≤ N` holds.
5. `counterexample_thm2_best_bounds_not_guaranteed`: Section 2, Theorem 2.7 over `A = C([0,1], ℂ)`
   showing `{T i}` can have best positive bounds `(1, 1)` while `{T i * Q}` has no best
   positive bounds.
6. `counterexample_thm3_zero_homomorphism`: Section 2, Theorem 2.8 with bijective `θ = id` and
   projection `φ = Prod.fst : ℂ × ℂ → ℂ` sending a nonzero lower bound `(0, 1)` to `0`.
7. `counterexample_thm4_zero_divisors`: Section 3, Theorem 3.2 over `A = ℂ × ℂ` showing nonzero
   lower bounds `A₁, A₂ ≠ 0` with zero divisors allow non-invertible closed-range `U`.

## Main declarations

* `Papers.arxiv_2302_07847.counterexample_douglas_nonclosed_range`.
* `Papers.arxiv_2302_07847.counterexample_example2_shift_not_module_linear`.
* `Papers.arxiv_2302_07847.counterexample_prop3_noncommuting_controls`.
* `Papers.arxiv_2302_07847.counterexample_thm2_lower_bound_of_N`.
* `Papers.arxiv_2302_07847.counterexample_thm2_best_bounds_not_guaranteed`.
* `Papers.arxiv_2302_07847.counterexample_thm3_zero_homomorphism`.
* `Papers.arxiv_2302_07847.counterexample_thm4_zero_divisors`.

## Source correspondence

Corresponds to the formalization notes in `README.md#formalization-notes` for
`main.tex` (`arXiv:2302.07847`).

## Formalization Notes

Each theorem in this file proves an explicit counterexample to the unamended statement cited in
`README.md#formalization-notes`.
-/

public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace WithCStarModule
open BoundedContinuousFunction Filter Topology

namespace Papers.arxiv_2302_07847

open CStarModule

section Section1Counterexample

open scoped BoundedComplexOrder

private lemma summable_of_nonneg_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {u v : ℕ → A} (hu : ∀ n : ℕ, 0 ≤ u n) (huv : ∀ n : ℕ, u n ≤ v n)
    (hv : Summable v) : Summable u := by
  rw [summable_iff_vanishing_norm] at hv ⊢
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := hv ε hε
  refine ⟨s₀, fun t ht ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ n ∈ t, u n := Finset.sum_nonneg fun n _ ↦ hu n
  have hsum_le : ∑ n ∈ t, u n ≤ ∑ n ∈ t, v n := Finset.sum_le_sum fun n _ ↦ huv n
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hsum_le hsum_nn).trans_lt (hs₀ t ht)

/-- **Counterexample to Section 1, Theorem 1.4 (`main.tex` lines 160–171)**: over
`A = ℕ →ᵇ ℂ`, `E = F = L2 ℕ A A`, and `G = L2 Unit A A`, the diagonal operator
`(T x)_n = (n + 1)^{-1/2} x_n` has dense range (so `closure (range T^*) = E` is orthogonally
complemented) and satisfies `(1)` and `(2)` against `(T' g)_n = (n + 1)^{-1/2} g(())_n e_n`,
yet `T' 1 ∉ range T` because `T` does not have closed range. -/
theorem counterexample_douglas_nonclosed_range :
    (
    let A := ℕ →ᵇ ℂ
    let E := L2 ℕ A A
    let G := L2 Unit A A
    let Tfun : E → E := fun x ↦
      ⟨fun n : ℕ ↦ ((Real.sqrt (n + 1))⁻¹ : ℝ) • x n, by
        refine summable_of_nonneg_le (fun _ ↦ inner_self_nonneg) (fun n ↦ ?_) x.summable_inner
        rw [CStarModule.inner_smul_left_real, CStarModule.inner_smul_right_real, smul_smul,
          ← mul_inv, Real.mul_self_sqrt (by positivity)]
        intro m
        have hpt := Complex.nonneg_iff.mp
          ((inner_self_nonneg (A := A) (x := x n)) m)
        have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1))
        simp only [FunLike.coe_smul, Pi.smul_apply, Complex.real_smul,
          Complex.le_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.mul_im]
        refine ⟨?_, by simp [hpt.2.symm]⟩
        calc ((n : ℝ) + 1)⁻¹ * (⟪x n, x n⟫_A m).re
            ≤ 1 * (⟪x n, x n⟫_A m).re := mul_le_mul_of_nonneg_right h1 hpt.1
          _ = (⟪x n, x n⟫_A m).re := one_mul _⟩
    let T : AdjointableEnd A E :=
      AdjointableMap.ofIsAdjointPair Tfun Tfun fun x y ↦ by
        rw [L2.inner_eq_tsum, L2.inner_eq_tsum]
        refine tsum_congr fun n ↦ ?_
        dsimp [Tfun]
        rw [CStarModule.inner_smul_left_real, CStarModule.inner_smul_right_real]
    let mkDiag : ℕ → ℂ → A := fun n z ↦
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun m : ℕ ↦ if m = n then z else 0) ‖z‖ fun m ↦ by
          split_ifs <;> simp
    let T'fun : G → E := fun g ↦
      ⟨fun n : ℕ ↦ mkDiag n (((Real.sqrt (n + 1))⁻¹ : ℂ) * g () n), by
        rw [summable_iff_vanishing_norm]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (‖g ()‖ ^ 2 / (ε / 2))
        refine ⟨Finset.range N, fun t ht ↦ ?_⟩
        have hle : ‖∑ n ∈ t, ⟪mkDiag n (((Real.sqrt (n + 1))⁻¹ : ℂ) * g () n),
            mkDiag n (((Real.sqrt (n + 1))⁻¹ : ℂ) * g () n)⟫_A‖ ≤ ε / 2 := by
          rw [BoundedContinuousFunction.norm_le (by positivity)]
          intro m
          have hval : (∑ n ∈ t, ⟪mkDiag n (((Real.sqrt (n + 1))⁻¹ : ℂ) * g () n),
                mkDiag n (((Real.sqrt (n + 1))⁻¹ : ℂ) * g () n)⟫_A) m =
              if m ∈ t then (((m : ℝ) + 1)⁻¹ * Complex.normSq (g () m) : ℝ) else 0 := by
            simp only [FunLike.coe_sum, Finset.sum_apply, WithCStarModule.inner_def, mul_apply,
              mkDiag]
            by_cases hm : m ∈ t
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Finset.sum_eq_single m]
              · rw [BoundedContinuousFunction.star_apply,
                  BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
                simp only [↓reduceIte, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
                have hsq : (((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℂ) *
                    ((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℂ)) = (((m : ℝ) + 1)⁻¹ : ℂ) := by
                  norm_cast
                  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
                calc (((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℂ) * g () m) *
                        (starRingEnd ℂ (g () m) * ((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℂ))
                    = (((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℂ) *
                        ((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℂ)) *
                        (g () m * starRingEnd ℂ (g () m)) := by ring
                  _ = (((m : ℝ) + 1)⁻¹ : ℂ) * (Complex.normSq (g () m) : ℂ) := by
                        rw [hsq, Complex.mul_conj]
                  _ = (((m : ℝ) + 1)⁻¹ * Complex.normSq (g () m) : ℝ) := by push_cast; ring
              · intro n _ hnm
                rw [BoundedContinuousFunction.star_apply,
                  BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
                simp [Ne.symm hnm]
              · intro hnot; exact absurd hm hnot
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), Complex.ofReal_zero,
                Finset.sum_eq_zero]
              intro n hn
              have hmn : m ≠ n := fun h ↦ hm (h ▸ hn)
              rw [BoundedContinuousFunction.star_apply,
                BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
              simp [hmn]
          rw [hval]
          split_ifs with hm
          · have hm_ge : N ≤ m := by
              by_contra hlt
              push Not at hlt
              exact Finset.disjoint_left.mp ht hm (Finset.mem_range.mpr hlt)
            rw [Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (by positivity) (Complex.normSq_nonneg _))]
            have hgm : Complex.normSq (g () m) ≤ ‖g ()‖ ^ 2 := by
              rw [Complex.normSq_eq_norm_sq]
              exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
                (BoundedContinuousFunction.norm_coe_le_norm (g ()) m)
            have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            have hN_pos : (0 : ℝ) < (N : ℝ) := by
              have : (0 : ℝ) ≤ ‖g ()‖ ^ 2 / (ε / 2) := by positivity
              linarith
            have hNm : (N : ℝ) ≤ (m : ℝ) + 1 := by
              have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
              linarith
            calc ((m : ℝ) + 1)⁻¹ * Complex.normSq (g () m)
                ≤ ((m : ℝ) + 1)⁻¹ * ‖g ()‖ ^ 2 := by gcongr
              _ ≤ (N : ℝ)⁻¹ * ‖g ()‖ ^ 2 := by gcongr
              _ = ‖g ()‖ ^ 2 / (N : ℝ) := by ring
              _ ≤ ε / 2 := by
                  rw [div_le_iff₀ hN_pos]
                  rw [div_lt_iff₀ (half_pos hε)] at hN
                  linarith
          · simp [(half_pos hε).le]
        exact hle.trans_lt (half_lt_self hε)⟩
    let S'fun : E → G := fun y ↦
      L2.single () (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun n : ℕ ↦ ((Real.sqrt (n + 1))⁻¹ : ℂ) * y n n) ‖y‖ fun n ↦ by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have h1 : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n + 1)))
          calc (Real.sqrt ((n : ℝ) + 1))⁻¹ * ‖y n n‖
              ≤ 1 * ‖y n‖ := mul_le_mul h1 (BoundedContinuousFunction.norm_coe_le_norm (y n) n)
                (norm_nonneg _) zero_le_one
            _ = ‖y n‖ := one_mul _
            _ ≤ ‖y‖ := L2.norm_apply_le y n)
    let T' : AdjointableMap A G E :=
      AdjointableMap.ofIsAdjointPair T'fun S'fun fun g y ↦ by
        rw [L2.inner_eq_tsum, L2.inner_single_right]
        ext m
        have heval : (∑' n : ℕ, ⟪T'fun g n, y n⟫_A) m =
            ∑' n : ℕ, (⟪T'fun g n, y n⟫_A) m :=
          (BoundedContinuousFunction.evalCLM ℂ m).map_tsum (L2.summable_inner_cross (T'fun g) y)
        rw [heval, tsum_eq_single m]
        · dsimp only [T'fun, mkDiag]
          simp only [WithCStarModule.inner_def, mul_apply]
          rw [BoundedContinuousFunction.star_apply, BoundedContinuousFunction.star_apply,
            BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
            BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
          simp only [↓reduceIte, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          ring
        · intro n hnm
          dsimp only [T'fun, mkDiag]
          simp only [WithCStarModule.inner_def, mul_apply]
          rw [BoundedContinuousFunction.star_apply,
            BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
          simp [Ne.symm hnm]
    IsOrthComplemented A (LinearMap.range T.adjoint.toLinearMap).topologicalClosure ∧
    (∃ l : ℝ, 0 < l ∧ T'.comp T'.symm ≤ l • (T.comp T.symm)) ∧
    (∃ μ : ℝ, 0 < μ ∧ ∀ x : E, ‖T'.adjoint x‖ ≤ μ * ‖T.adjoint x‖) ∧
    ¬ (Set.range T' ⊆ Set.range T)
    ) := by
  intro A E G Tfun T mkDiag T'fun S'fun T'
  have hT_apply : ∀ x : E, T x = Tfun x := fun _ ↦ rfl
  have hT_adj : T.adjoint = T.toContinuousLinearMap := rfl
  have hT_dense : DenseRange T := by
    intro y
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp (L2.hasSum_single (A := A) y)) ε hε
    let u : E := ∑ n ∈ s, L2.single (A := A) n (Real.sqrt ((n : ℝ) + 1) • y n)
    refine ⟨u, ?_⟩
    have hTu : T u = ∑ n ∈ s, L2.single (A := A) n (y n) := by
      simp only [u, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      apply L2.ext
      intro m
      rw [hT_apply]
      dsimp only [Tfun]
      by_cases hm : m = n
      · subst hm
        simp only [L2.single_apply_self, smul_smul,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)).ne',
          one_smul]
      · simp [L2.single_apply_of_ne hm]
    rw [hTu, dist_comm]
    exact hs s le_rfl
  have hcl_top : (LinearMap.range T.adjoint.toLinearMap).topologicalClosure = ⊤ := by
    ext x
    refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact hT_dense x
  have hcomp : IsOrthComplemented A (LinearMap.range T.adjoint.toLinearMap).topologicalClosure := by
    intro x
    refine ⟨x, by rw [hcl_top]; exact Submodule.mem_top, 0, ?_, (add_zero x).symm⟩
    rw [mem_orthoCompl_iff]
    intro y _
    exact CStarModule.inner_zero_right
  have hnorm_bd : ∀ x : E, ‖T'.adjoint x‖ ≤ 1 * ‖T.adjoint x‖ := by
    intro x
    rw [one_mul, hT_adj]
    change ‖S'fun x‖ ≤ ‖T x‖
    rw [L2.norm_single, BoundedContinuousFunction.norm_le (norm_nonneg _)]
    intro n
    change ‖((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℂ) * x n n‖ ≤ ‖T x‖
    have hcoord : (T x n) n = ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℂ) * x n n := by
      change (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) • x n) n = _
      simp [Complex.real_smul]
    rw [← hcoord]
    exact (BoundedContinuousFunction.norm_coe_le_norm (T x n) n).trans (L2.norm_apply_le (T x) n)
  have hmaj : ∃ l : ℝ, 0 < l ∧ T'.comp T'.symm ≤ l • (T.comp T.symm) :=
    (AdjointableMap.majorization_iff_norm_adjoint_le T T').mpr ⟨1, zero_lt_one, hnorm_bd⟩
  refine ⟨hcomp, hmaj, ⟨1, zero_lt_one, hnorm_bd⟩, fun hrng ↦ ?_⟩
  let g₀ : G := L2.single () (1 : A)
  obtain ⟨e, he⟩ := hrng ⟨g₀, rfl⟩
  have hlim0 : Tendsto (fun n : ℕ ↦ ⟪e n, e n⟫_A) atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ e.summable_inner.tendsto_cofinite_zero
  have hnorm_ge : ∀ n : ℕ, 1 ≤ ‖⟪e n, e n⟫_A‖ := by
    intro n
    have hn_eq : (T e n) n = (T' g₀ n) n :=
      congrArg (fun f : A ↦ f n) (congrArg (fun v : E ↦ v n) he)
    have hsqrt_ne : ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℂ) ≠ 0 := by
      exact_mod_cast (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
    have henn : e n n = 1 := by
      have hLHS : ((T e) n) n = ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℂ) * e n n := by
        change (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) • e n) n = _
        simp [Complex.real_smul]
      have hRHS : ((T' g₀) n) n = ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℂ) * 1 := by
        have hg0 : g₀ () = (1 : A) := L2.single_apply_self () (1 : A)
        change (if n = n then ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℂ) * g₀ () n else 0) = _
        simp [hg0]
      exact mul_left_cancel₀ hsqrt_ne (hLHS.symm.trans (hn_eq.trans hRHS))
    have hval1 : (⟪e n, e n⟫_A) n = 1 := by
      simp only [WithCStarModule.inner_def, mul_apply]
      change e n n * star (e n n) = 1
      rw [henn]
      simp
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖(⟪e n, e n⟫_A) n‖ := by rw [hval1]
      _ ≤ ‖⟪e n, e n⟫_A‖ := BoundedContinuousFunction.norm_coe_le_norm _ n
  have hlim_norm := continuous_norm.continuousAt.tendsto.comp hlim0
  rw [norm_zero] at hlim_norm
  have h1le0 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hlim_norm (Eventually.of_forall hnorm_ge)
  linarith

end Section1Counterexample

section Section2Counterexamples

/-- **Counterexample to Section 2, Example 2.2 (`main.tex` line 250)**: the odd-index shift map
`{a_n} ↦ {a_{2k+1}}` on `ℕ →ᵇ ℂ` is not `(ℕ →ᵇ ℂ)`-module linear. -/
theorem counterexample_example2_shift_not_module_linear :
    (
    let Kshift : (ℕ →ᵇ ℂ) → (ℕ →ᵇ ℂ) := fun a ↦
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun k : ℕ ↦ a (2 * k + 1)) ‖a‖ fun _ ↦ BoundedContinuousFunction.norm_coe_le_norm a _
    ∃ c a : ℕ →ᵇ ℂ, Kshift (c * a) ≠ c * Kshift a
    ) := by
  intro Kshift
  let c : ℕ →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n : ℕ ↦ if n % 2 = 1 then (1 : ℂ) else 0) 1 fun n ↦ by
        split_ifs <;> norm_num
  let a : ℕ →ᵇ ℂ := 1
  refine ⟨c, a, fun h ↦ ?_⟩
  have h0 := congrArg (fun f : ℕ →ᵇ ℂ ↦ f 0) h
  simp [Kshift, c, a] at h0

/-- **Counterexample to Section 2, Theorem 2.7 (Eq. (2.7), `main.tex` line 371)**: over
`A = ℂ` and `H = ℂ`, taking `K = (1 / 4 : ℂ) • 1`, `T _ = 1`, `C = C' = 1`,
and `Q = (2 : ℂ) • 1` yields best positive frame bounds `(A, B) = (4, 1)` for `{T}` and
`(M, N) = (8, 2)` for `{T Q}`. The corrected inequality `‖Q⁻¹‖⁻¹ • B ≤ N` holds (`2 ≤ 2`),
whereas the printed inequality `‖Q⁻¹‖⁻¹ • A ≤ N` (`8 ≤ 2`) is false. -/
theorem counterexample_thm2_lower_bound_of_N :
    (
    let H := ℂ
    let K : AdjointableEnd ℂ H := ((1 / 4 : ℝ) : ℂ) • (1 : AdjointableEnd ℂ H)
    let Q : AdjointableEnd ℂ H := ((2 : ℝ) : ℂ) • (1 : AdjointableEnd ℂ H)
    let T : Unit → AdjointableEnd ℂ H := fun _ ↦ 1
    ∃ (hQ : IsUnit Q),
      IsBestPosFrameBounds 1 1 K T (4 : ℂ) (1 : ℂ) ∧
      IsBestPosFrameBounds 1 1 K (fun i : Unit ↦ T i * Q) (8 : ℂ) (2 : ℂ) ∧
      ¬ ((‖(↑hQ.unit⁻¹ : AdjointableEnd ℂ H)‖⁻¹ • (4 : ℂ)) ≤ (2 : ℂ))
    ) := by
  intro H K Q T
  let Qinv : AdjointableEnd ℂ H := ((1 / 2 : ℝ) : ℂ) • (1 : AdjointableEnd ℂ H)
  have hQQinv : Q * Qinv = 1 := by
    ext x
    simp [Q, Qinv]
  have hQinvQ : Qinv * Q = 1 := by
    ext x
    simp [Q, Qinv]
  have hQ : IsUnit Q := ⟨⟨Q, Qinv, hQQinv, hQinvQ⟩, rfl⟩
  have hunit_inv : (↑hQ.unit⁻¹ : AdjointableEnd ℂ H) = Qinv := by
    have hmul : (↑hQ.unit⁻¹ : AdjointableEnd ℂ H) * Q = 1 := by
      conv_lhs => arg 2; rw [← hQ.unit_spec]
      exact hQ.unit.inv_mul
    calc (↑hQ.unit⁻¹ : AdjointableEnd ℂ H)
        = (↑hQ.unit⁻¹ : AdjointableEnd ℂ H) * (Q * Qinv) := by rw [hQQinv, mul_one]
      _ = ((↑hQ.unit⁻¹ : AdjointableEnd ℂ H) * Q) * Qinv := by rw [mul_assoc]
      _ = Qinv := by rw [hmul, one_mul]
  have h1 : IsPosInvertible (1 : AdjointableEnd ℂ H) := isPosInvertible_one
  have hbest1 : IsBestPosFrameBounds 1 1 K T (4 : ℂ) (1 : ℂ) := by
    have hwith : IsControlledStarKOperatorFrameWith 1 1 K T (4 : ℂ) (1 : ℂ) := by
      refine ⟨⟨h1, h1, one_ne_zero, fun x ↦ (hasSum_fintype _).summable, fun x ↦ ?_⟩,
        by norm_num, fun x ↦ ?_⟩
      · simp [T]
      · simp only [(hasSum_fintype _).tsum_eq, Fintype.sum_unique, T, AdjointableMap.one_apply, K,
          AdjointableMap.adjoint_smul, AdjointableMap.adjoint_one, smul_apply,
          one_apply_eq_self, WithCStarModule.inner_def]
        norm_num
        ring_nf
        exact le_refl _
    refine ⟨by norm_num, by norm_num, hwith, fun A' B' hA'0 hB'0 hAB' ↦ ?_⟩
    let x₁ : H := 1
    have hlow1 := hAB'.lower_le x₁
    have hup1 := hAB'.upper_le x₁
    simp only [(hasSum_fintype _).tsum_eq, Fintype.sum_unique, T, AdjointableMap.one_apply, K,
      AdjointableMap.adjoint_smul, AdjointableMap.adjoint_one, smul_apply,
      one_apply_eq_self, WithCStarModule.inner_def, x₁] at hlow1 hup1
    have hA're := (Complex.nonneg_iff.mp hA'0).1
    have hA'im := (Complex.nonneg_iff.mp hA'0).2
    have hB're := (Complex.nonneg_iff.mp hB'0).1
    have hB'im := (Complex.nonneg_iff.mp hB'0).2
    have hlow_re := (Complex.le_def.mp hlow1).1
    have hup_re := (Complex.le_def.mp hup1).1
    simp [← hA'im, ← hB'im] at hlow_re hup_re
    rw [Complex.le_def]
    refine ⟨⟨?_, by simp [hA'im]⟩, ⟨?_, by simp [hB'im]⟩⟩
    · simp only [Complex.re_ofNat]
      nlinarith [sq_nonneg (A'.re - 4)]
    · simp only [Complex.one_re]
      nlinarith [sq_nonneg (B'.re - 1)]
  have hbest2 : IsBestPosFrameBounds 1 1 K (fun i : Unit ↦ T i * Q) (8 : ℂ) (2 : ℂ) := by
    have hwith :
        IsControlledStarKOperatorFrameWith 1 1 K (fun i : Unit ↦ T i * Q) (8 : ℂ) (2 : ℂ) := by
      refine ⟨⟨h1, h1, by norm_num, fun x ↦ (hasSum_fintype _).summable, fun x ↦ ?_⟩,
        by norm_num, fun x ↦ ?_⟩
      · simp only [(hasSum_fintype _).tsum_eq, Fintype.sum_unique, T, one_mul, Q,
          AdjointableMap.smul_apply', AdjointableMap.one_apply, WithCStarModule.inner_def]
        norm_num
        ring_nf
        exact le_refl _
      · simp only [(hasSum_fintype _).tsum_eq, Fintype.sum_unique, T, one_mul, Q,
          AdjointableMap.smul_apply', AdjointableMap.one_apply, K, AdjointableMap.adjoint_smul,
          AdjointableMap.adjoint_one, smul_apply, one_apply_eq_self, WithCStarModule.inner_def]
        norm_num
        ring_nf
        exact le_refl _
    refine ⟨by norm_num, by norm_num, hwith, fun M' N' hM'0 hN'0 hMN' ↦ ?_⟩
    let x₁ : H := 1
    have hlow1 := hMN'.lower_le x₁
    have hup1 := hMN'.upper_le x₁
    simp only [(hasSum_fintype _).tsum_eq, Fintype.sum_unique, T, one_mul, Q,
      AdjointableMap.smul_apply', AdjointableMap.one_apply, K, AdjointableMap.adjoint_smul,
      AdjointableMap.adjoint_one, smul_apply, one_apply_eq_self, WithCStarModule.inner_def,
      x₁] at hlow1 hup1
    have hM're := (Complex.nonneg_iff.mp hM'0).1
    have hM'im := (Complex.nonneg_iff.mp hM'0).2
    have hN're := (Complex.nonneg_iff.mp hN'0).1
    have hN'im := (Complex.nonneg_iff.mp hN'0).2
    have hlow_re := (Complex.le_def.mp hlow1).1
    have hup_re := (Complex.le_def.mp hup1).1
    simp [← hM'im, ← hN'im] at hlow_re hup_re
    rw [Complex.le_def]
    refine ⟨⟨?_, by simp [hM'im]⟩, ⟨?_, by simp [hN'im]⟩⟩
    · simp only [Complex.re_ofNat]
      nlinarith [sq_nonneg (M'.re - 8)]
    · simp only [Complex.re_ofNat]
      nlinarith [sq_nonneg (N'.re - 2)]
  have hnorm_Qinv : ‖(↑hQ.unit⁻¹ : AdjointableEnd ℂ H)‖ = (1 / 2 : ℝ) := by
    rw [hunit_inv]
    dsimp [Qinv]
    have h1norm : ‖(1 : AdjointableEnd ℂ H)‖ = 1 := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp) ?_
      let x₁ : H := 1
      have hle := (1 : AdjointableEnd ℂ H).le_opNorm x₁
      simpa [x₁] using hle
    rw [norm_smul, h1norm]
    norm_num
  refine ⟨hQ, hbest1, hbest2, fun hbad ↦ ?_⟩
  rw [hnorm_Qinv] at hbad
  norm_num [Complex.le_def] at hbad

/-- Wrapper around `ℂ` carrying a `ℂ × ℂ`-module action and `(ℂ × ℂ)`-valued inner product
supported on the first coordinate, used in `counterexample_thm3_zero_homomorphism`. -/
@[ext]
structure FstCStarMod where
  /-- Underlying complex scalar. -/
  val : ℂ

namespace FstCStarMod

instance : Zero FstCStarMod where zero := ⟨0⟩
instance : Add FstCStarMod where add x y := ⟨x.val + y.val⟩
instance : Neg FstCStarMod where neg x := ⟨-x.val⟩
instance : Sub FstCStarMod where sub x y := ⟨x.val - y.val⟩
instance : SMul ℕ FstCStarMod where smul n x := ⟨n • x.val⟩
instance : SMul ℤ FstCStarMod where smul n x := ⟨n • x.val⟩
instance : SMul ℂ FstCStarMod where smul z x := ⟨z * x.val⟩

instance : AddCommGroup FstCStarMod :=
  Function.Injective.addCommGroup FstCStarMod.val
    (fun _ _ h ↦ FstCStarMod.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ FstCStarMod :=
  Function.Injective.module ℂ
    { toFun := FstCStarMod.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ FstCStarMod.ext h)
    (fun _ _ ↦ rfl)

instance : SMul (ℂ × ℂ) FstCStarMod where
  smul a x := ⟨a.1 * x.val⟩

noncomputable instance : Norm FstCStarMod where
  norm x := ‖x.val‖

instance : Inner (ℂ × ℂ) FstCStarMod where
  inner x y := (star x.val * y.val, 0)

noncomputable instance : CStarModule (ℂ × ℂ) FstCStarMod where
  inner_add_right := fun {x y z} ↦ by
    ext
    · change star x.val * (y.val + z.val) = star x.val * y.val + star x.val * z.val
      ring
    · simp [Inner.inner]
  inner_self_nonneg := fun {x} ↦
    Prod.le_def.mpr ⟨star_mul_self_nonneg x.val, le_rfl⟩
  inner_self := fun {x} ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; change (star (0 : ℂ) * 0, (0 : ℂ)) = (0, 0); simp⟩
    have h1 := congrArg Prod.fst h
    simp only [Inner.inner, Prod.fst_zero, mul_eq_zero, star_eq_zero, or_self] at h1
    exact FstCStarMod.ext h1
  inner_op_smul_right := fun {a x y} ↦ by
    ext
    · change star x.val * (a.1 * y.val) = a.1 * (star x.val * y.val)
      ring
    · simp [Inner.inner]
  inner_smul_right_complex := fun {z x y} ↦ by
    ext
    · change star x.val * (z * y.val) = z * (star x.val * y.val)
      ring
    · simp [Inner.inner]
  star_inner := fun x y ↦ by
    ext <;> simp [Inner.inner, mul_comm]
  norm_eq_sqrt_norm_inner_self := fun x ↦ by
    change ‖x.val‖ = Real.sqrt ‖(star x.val * x.val, (0 : ℂ))‖
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_mul, norm_star, ← sq,
      Real.sqrt_sq (norm_nonneg _)]

noncomputable instance : NormedAddCommGroup FstCStarMod :=
  .ofCore (CStarModule.normedSpaceCore (ℂ × ℂ))

noncomputable instance : NormedSpace ℂ FstCStarMod :=
  .ofCore (CStarModule.normedSpaceCore (ℂ × ℂ))

noncomputable instance : CompleteSpace FstCStarMod := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hval : CauchySeq (fun n ↦ (f n).val) := by
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn ⊢
    exact hmn
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hval
  refine ⟨⟨z⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hz ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hz ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnz := hN n hn
  rw [dist_eq_norm] at hnz ⊢
  exact hnz

instance : Nontrivial FstCStarMod :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ one_ne_zero (congrArg FstCStarMod.val h).symm⟩⟩

end FstCStarMod

/-- **Counterexample to Section 2, Theorem 2.8 (`main.tex` line 426)**: even with nontrivial
spaces, a unital `*-homomorphism` `φ : ℂ × ℂ →⋆ₙₐ[ℂ] ℂ` (first projection), and the identity map
`θ = id` (which is bijective, hence surjective, satisfies `⟪ι (θ x), ι (θ y)⟫_ℂ = φ ⟪x, y⟫_A`,
and commutes with `T_i, T_i^*, C, C', K, K^*`), the nonzero lower frame bound `A_bd = (0, 1)`
satisfies `φ A_bd = 0`, violating the strictly nonzero bound requirement of Definition 2.1. -/
theorem counterexample_thm3_zero_homomorphism :
    (
    let A := ℂ × ℂ
    let B := ℂ
    let H₁ := FstCStarMod
    let H₂ := ℂ
    let ι : H₁ ≃ₗ[ℂ] H₂ :=
      { toFun := FstCStarMod.val
        invFun := FstCStarMod.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let φ : A →⋆ₙₐ[ℂ] B :=
      { toFun := Prod.fst
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_star' := fun _ ↦ rfl }
    let θ : H₁ → H₁ := id
    let C : AdjointableEnd A H₁ := 1
    let C' : AdjointableEnd A H₁ := 1
    let K : AdjointableEnd A H₁ := 1
    let T : Unit → AdjointableEnd A H₁ := fun _ ↦ 1
    let A_bd : A := ((0 : ℂ), (1 : ℂ))
    let B_bd : A := ((1 : ℂ), (1 : ℂ))
    Nontrivial H₁ ∧
    Function.Surjective θ ∧
    (∀ x y : H₁, ⟪ι (θ x), ι (θ y)⟫_B = φ ⟪x, y⟫_A) ∧
    (∀ (i : Unit) (x : H₁), θ (T i x) = T i (θ x)) ∧
    (∀ (i : Unit) (x : H₁), θ ((T i).adjoint x) = (T i).adjoint (θ x)) ∧
    (∀ x : H₁, θ (C x) = C (θ x)) ∧
    (∀ x : H₁, θ (C' x) = C' (θ x)) ∧
    (∀ x : H₁, θ (K x) = K (θ x)) ∧
    (∀ x : H₁, θ (K.adjoint x) = K.adjoint (θ x)) ∧
    IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd ∧
    φ A_bd = 0 ∧
    ¬ IsControlledStarKOperatorFrameWith (1 : AdjointableEnd B H₂) 1 1 (fun _ : Unit ↦ 1)
      (φ A_bd) (φ B_bd)
    ) := by
  intro A B H₁ H₂ ι φ θ C C' K T A_bd B_bd
  have h1 : IsPosInvertible (1 : AdjointableEnd A H₁) := isPosInvertible_one
  have hA_ne : A_bd ≠ 0 := by intro h; simpa [A_bd] using congrArg Prod.snd h
  have hB_ne : B_bd ≠ 0 := by intro h; simpa [B_bd] using congrArg Prod.fst h
  have hwith : IsControlledStarKOperatorFrameWith C C' K T A_bd B_bd := by
    refine ⟨⟨h1, h1, hB_ne, fun _ ↦ (hasSum_fintype _).summable, fun x ↦ ?_⟩, hA_ne, fun x ↦ ?_⟩
    · rw [(hasSum_fintype _).tsum_eq, Fintype.sum_unique]
      dsimp only [T, C, C', B_bd]
      simp only [AdjointableMap.one_apply]
      have hB_one : ((1 : ℂ), (1 : ℂ)) = (1 : A) := rfl
      rw [hB_one, one_mul, star_one, mul_one]
    · rw [(hasSum_fintype _).tsum_eq, Fintype.sum_unique]
      rw [show K.adjoint x = x by simp [K]]
      dsimp only [T, C, C', A_bd]
      simp only [AdjointableMap.one_apply]
      have hzero : ((0 : ℂ), (1 : ℂ)) * ⟪x, x⟫_A * star ((0 : ℂ), (1 : ℂ)) = 0 := by
        ext
        · change (0 : ℂ) * (star x.val * x.val) * star 0 = 0
          simp
        · change (1 : ℂ) * 0 * star 1 = 0
          simp
      rw [hzero]
      exact inner_self_nonneg
  refine ⟨inferInstance, Function.surjective_id, fun x y ↦ ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    hwith, rfl, fun hbad ↦ hbad.lower_ne_zero rfl⟩
  dsimp only [θ, id_eq, ι, φ, Inner.inner]
  exact mul_comm _ _

private noncomputable def thm2QFun (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  max 1 (min 2 (1 + ((n : ℝ) + 2) * ((t : ℝ) - 1 / 2)))

private lemma thm2QFun_continuous (n : ℕ) : Continuous (thm2QFun n) :=
  continuous_const.max (continuous_const.min
    (continuous_const.add (continuous_const.mul (continuous_subtype_val.sub continuous_const))))

private lemma thm2QFun_one_le (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : 1 ≤ thm2QFun n t :=
  le_max_left _ _

private lemma thm2QFun_le_two (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : thm2QFun n t ≤ 2 :=
  max_le (by norm_num) (min_le_left _ _)

private noncomputable def thm2QMap (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun t ↦ (thm2QFun n t : ℂ), Complex.continuous_ofReal.comp (thm2QFun_continuous n)⟩

private noncomputable def thm2QInvMap (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun t ↦ (((thm2QFun n t)⁻¹ : ℝ) : ℂ),
    Complex.continuous_ofReal.comp
      ((thm2QFun_continuous n).inv₀ fun t ↦ ne_of_gt (by linarith [thm2QFun_one_le n t]))⟩

private lemma thm2QMap_star (n : ℕ) : star (thm2QMap n) = thm2QMap n := by
  ext t
  change star (thm2QFun n t : ℂ) = (thm2QFun n t : ℂ)
  simp

private lemma thm2QInvMap_star (n : ℕ) : star (thm2QInvMap n) = thm2QInvMap n := by
  ext t
  change star (((thm2QFun n t)⁻¹ : ℝ) : ℂ) = (((thm2QFun n t)⁻¹ : ℝ) : ℂ)
  simp

private lemma thm2_eval_nonneg (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (hf : 0 ≤ f)
    (t : Set.Icc (0 : ℝ) 1) : 0 ≤ (f t).re ∧ (f t).im = 0 := by
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self] at hf
  obtain ⟨g, hg⟩ := hf
  have hft : f t = star (g t) * g t := congrArg (fun u : C(Set.Icc (0 : ℝ) 1, ℂ) ↦ u t) hg
  rw [hft]
  have hnn := Complex.nonneg_iff.mp (star_mul_self_nonneg (g t))
  exact ⟨hnn.1, hnn.2.symm⟩

private lemma thm2_eval_le (f g : C(Set.Icc (0 : ℝ) 1, ℂ)) (hfg : f ≤ g)
    (t : Set.Icc (0 : ℝ) 1) : (f t).re ≤ (g t).re ∧ (f t).im = (g t).im := by
  have h0 := thm2_eval_nonneg (g - f) (sub_nonneg.mpr hfg) t
  change 0 ≤ (g t - f t).re ∧ (g t - f t).im = 0 at h0
  simp only [Complex.sub_re, Complex.sub_im, sub_nonneg, sub_eq_zero] at h0
  exact ⟨h0.1, h0.2.symm⟩

private lemma thm2_nonneg_of_real (r : Set.Icc (0 : ℝ) 1 → ℝ) (hrc : Continuous r)
    (hr0 : ∀ t, 0 ≤ r t) :
    (0 : C(Set.Icc (0 : ℝ) 1, ℂ)) ≤ ⟨fun t ↦ (r t : ℂ), Complex.continuous_ofReal.comp hrc⟩ := by
  let s : C(Set.Icc (0 : ℝ) 1, ℂ) := ⟨fun t ↦ (Real.sqrt (r t) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hrc)⟩
  have hss : star s * s = ⟨fun t ↦ (r t : ℂ), Complex.continuous_ofReal.comp hrc⟩ := by
    ext t
    change star (Real.sqrt (r t) : ℂ) * (Real.sqrt (r t) : ℂ) = (r t : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hr0 t)]
  rw [← hss]
  exact star_mul_self_nonneg s

private lemma thm2_nonneg_of_re (D : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hre : ∀ t, 0 ≤ (D t).re) (him : ∀ t, (D t).im = 0) :
    (0 : C(Set.Icc (0 : ℝ) 1, ℂ)) ≤ D := by
  have hD : D = ⟨fun t ↦ ((D t).re : ℂ),
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp D.continuous)⟩ := by
    ext t
    exact Complex.ext rfl (him t)
  rw [hD]
  exact thm2_nonneg_of_real _ (Complex.continuous_re.comp D.continuous) hre

private noncomputable def thm2QOp :
    AdjointableEnd C(Set.Icc (0 : ℝ) 1, ℂ)
      (L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ)) :=
  let Qfun : L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ) →
      L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ) := fun x ↦
    ⟨fun n : ℕ ↦ thm2QMap n • x n, by
      refine summable_of_nonneg_le (fun _ ↦ inner_self_nonneg) (fun n ↦ ?_)
        (x.summable_inner.const_smul (4 : ℝ))
      rw [CStarModule.inner_op_smul_left, CStarModule.inner_op_smul_right, thm2QMap_star n]
      refine sub_nonneg.mp (thm2_nonneg_of_re _ (fun t ↦ ?_) (fun t ↦ ?_))
      · have hre := (thm2_eval_nonneg ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).1
        have him := (thm2_eval_nonneg ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).2
        have hDre : (((4 : ℝ) • ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) -
            thm2QMap n * ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) * thm2QMap n) t).re =
            (4 - thm2QFun n t ^ 2) * (⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re := by
          change ((4 : ℝ) • ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t -
            (thm2QFun n t : ℂ) * ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t *
              (thm2QFun n t : ℂ)).re = _
          simp [Complex.real_smul, Complex.mul_re, him]
          ring
        rw [hDre]
        have h0q : 0 ≤ thm2QFun n t := by linarith [thm2QFun_one_le n t]
        have h4 : 0 ≤ 4 - thm2QFun n t ^ 2 := by nlinarith [thm2QFun_le_two n t]
        exact mul_nonneg h4 hre
      · have him := (thm2_eval_nonneg ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).2
        change ((4 : ℝ) • ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t -
          (thm2QFun n t : ℂ) * ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t *
            (thm2QFun n t : ℂ)).im = 0
        simp [Complex.real_smul, Complex.mul_im, him]⟩
  AdjointableMap.ofIsAdjointPair Qfun Qfun fun x y ↦ by
    rw [L2.inner_eq_tsum, L2.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change ⟪thm2QMap n * x n, y n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) =
      ⟪x n, thm2QMap n * y n⟫_C(Set.Icc (0 : ℝ) 1, ℂ)
    simp only [WithCStarModule.inner_def, star_mul, thm2QMap_star n]
    ring

private noncomputable def thm2QInvOp :
    AdjointableEnd C(Set.Icc (0 : ℝ) 1, ℂ)
      (L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ)) :=
  let QinvFun : L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ) →
      L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ) := fun x ↦
    ⟨fun n : ℕ ↦ thm2QInvMap n • x n, by
      refine summable_of_nonneg_le (fun _ ↦ inner_self_nonneg) (fun n ↦ ?_) x.summable_inner
      rw [CStarModule.inner_op_smul_left, CStarModule.inner_op_smul_right, thm2QInvMap_star n]
      refine sub_nonneg.mp (thm2_nonneg_of_re _ (fun t ↦ ?_) (fun t ↦ ?_))
      · have hre := (thm2_eval_nonneg ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).1
        have him := (thm2_eval_nonneg ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).2
        have hDre : ((⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) -
            thm2QInvMap n * ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) * thm2QInvMap n) t).re =
            (1 - (thm2QFun n t)⁻¹ ^ 2) * (⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re := by
          change (⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t -
            (((thm2QFun n t)⁻¹ : ℝ) : ℂ) * ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t *
              (((thm2QFun n t)⁻¹ : ℝ) : ℂ)).re = _
          simp [Complex.mul_re, him]
          ring
        rw [hDre]
        have h0inv : 0 ≤ (thm2QFun n t)⁻¹ :=
          inv_nonneg.mpr (by linarith [thm2QFun_one_le n t])
        have h1inv : (thm2QFun n t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (thm2QFun_one_le n t)
        have h1 : 0 ≤ 1 - (thm2QFun n t)⁻¹ ^ 2 := by nlinarith
        exact mul_nonneg h1 hre
      · have him := (thm2_eval_nonneg ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).2
        change (⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t -
          (((thm2QFun n t)⁻¹ : ℝ) : ℂ) * ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t *
            (((thm2QFun n t)⁻¹ : ℝ) : ℂ)).im = 0
        simp [Complex.mul_im, him]⟩
  AdjointableMap.ofIsAdjointPair QinvFun QinvFun fun x y ↦ by
    rw [L2.inner_eq_tsum, L2.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change ⟪thm2QInvMap n * x n, y n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) =
      ⟪x n, thm2QInvMap n * y n⟫_C(Set.Icc (0 : ℝ) 1, ℂ)
    simp only [WithCStarModule.inner_def, star_mul, thm2QInvMap_star n]
    ring

private lemma thm2QMap_mul_inv (n : ℕ) : thm2QMap n * thm2QInvMap n = 1 := by
  ext t
  change (thm2QFun n t : ℂ) * (((thm2QFun n t)⁻¹ : ℝ) : ℂ) = 1
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith [thm2QFun_one_le n t]),
    Complex.ofReal_one]

private lemma thm2QOp_mul_inv : thm2QOp * thm2QInvOp = 1 := by
  refine AdjointableMap.ext fun x ↦ L2.ext fun n ↦ ?_
  simp only [AdjointableMap.mul_apply, AdjointableMap.one_apply]
  change thm2QMap n * (thm2QInvMap n * x n) = x n
  rw [← mul_assoc, thm2QMap_mul_inv n, one_mul]

private lemma thm2QInvOp_mul_self : thm2QInvOp * thm2QOp = 1 := by
  refine AdjointableMap.ext fun x ↦ L2.ext fun n ↦ ?_
  simp only [AdjointableMap.mul_apply, AdjointableMap.one_apply]
  change thm2QInvMap n * (thm2QMap n * x n) = x n
  rw [← mul_assoc, mul_comm (thm2QInvMap n), thm2QMap_mul_inv n, one_mul]

private lemma thm2_l2_inner_re_tsum
    (x : L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ)) (t : Set.Icc (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ (⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re) ∧
      (⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re =
        ∑' n : ℕ, (⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re := by
  let ev : C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f t
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by simpa using ContinuousMap.norm_coe_le_norm f t
  let evalRe : C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ev.restrictScalars ℝ)
  refine ⟨(evalRe.hasSum x.summable_inner.hasSum).summable, ?_⟩
  rw [L2.inner_eq_tsum]
  exact evalRe.map_tsum x.summable_inner

private lemma thm2QOp_inner_coord_re
    (x : L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ))
    (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    (⟪(thm2QOp x) n, (thm2QOp x) n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re =
      thm2QFun n t ^ 2 * (⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re := by
  have him := (thm2_eval_nonneg ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).2
  have hQn : ⟪(thm2QOp x) n, (thm2QOp x) n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) =
      thm2QMap n * ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) * thm2QMap n := by
    change ⟪thm2QMap n * x n, thm2QMap n * x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) = _
    simp only [WithCStarModule.inner_def, star_mul, thm2QMap_star n]
    ring
  rw [hQn]
  change ((thm2QFun n t : ℂ) * ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t * (thm2QFun n t : ℂ)).re = _
  simp [Complex.mul_re, him]
  ring

private noncomputable def thm2NkFun (k : ℕ) (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  max 1 (min 2 (2 + ((k : ℝ) + 3) * ((t : ℝ) - 1 / 2)))

private lemma thm2NkFun_continuous (k : ℕ) : Continuous (thm2NkFun k) :=
  continuous_const.max (continuous_const.min (continuous_const.add
    (continuous_const.mul (continuous_subtype_val.sub continuous_const))))

private lemma thm2NkFun_one_le (k : ℕ) (t : Set.Icc (0 : ℝ) 1) : 1 ≤ thm2NkFun k t :=
  le_max_left _ _

private lemma thm2QFun_le_nkFun (k n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    thm2QFun n t ≤ thm2NkFun k t := by
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have hq1 : thm2QFun n t = 1 := by
      dsimp [thm2QFun]
      have hle1 : 1 + ((n : ℝ) + 2) * ((t : ℝ) - 1 / 2) ≤ 1 := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity]
      rw [min_eq_right (by linarith), max_eq_left hle1]
    rw [hq1]
    exact thm2NkFun_one_le k t
  · have hnk2 : thm2NkFun k t = 2 := by
      dsimp [thm2NkFun]
      have hge2 : 2 ≤ 2 + ((k : ℝ) + 3) * ((t : ℝ) - 1 / 2) := by
        nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 3 by positivity]
      rw [min_eq_left hge2, max_eq_right (by norm_num)]
    rw [hnk2]
    exact thm2QFun_le_two n t

private noncomputable def thm2Nk (k : ℕ) : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun t ↦ (thm2NkFun k t : ℂ), Complex.continuous_ofReal.comp (thm2NkFun_continuous k)⟩

private lemma thm2Nk_nonneg (k : ℕ) : (0 : C(Set.Icc (0 : ℝ) 1, ℂ)) ≤ thm2Nk k :=
  thm2_nonneg_of_real (thm2NkFun k) (thm2NkFun_continuous k)
    (fun t ↦ by linarith [thm2NkFun_one_le k t])

private lemma thm2Nk_upper_le (k : ℕ)
    (x : L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ)) :
    ⟪thm2QOp x, thm2QOp x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) ≤
      thm2Nk k * ⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) * star (thm2Nk k) := by
  have hNk_sa : star (thm2Nk k) = thm2Nk k := by
    ext t
    change star (thm2NkFun k t : ℂ) = (thm2NkFun k t : ℂ)
    simp
  rw [hNk_sa]
  refine sub_nonneg.mp (thm2_nonneg_of_re _ (fun t ↦ ?_) (fun t ↦ ?_))
  · have him_xx := (thm2_eval_nonneg ⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).2
    obtain ⟨hsum1, htsum1⟩ := thm2_l2_inner_re_tsum x t
    obtain ⟨hsum2, htsum2⟩ := thm2_l2_inner_re_tsum (thm2QOp x) t
    have hterm_le : ∀ n : ℕ,
        (⟪(thm2QOp x) n, (thm2QOp x) n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re ≤
          thm2NkFun k t ^ 2 * (⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re := by
      intro n
      have hre_n := (thm2_eval_nonneg ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).1
      rw [thm2QOp_inner_coord_re]
      have hsq : thm2QFun n t ^ 2 ≤ thm2NkFun k t ^ 2 := by
        have h0q : 0 ≤ thm2QFun n t := by linarith [thm2QFun_one_le n t]
        nlinarith [thm2QFun_le_nkFun k n t]
      nlinarith
    have hle_tsum := hsum2.tsum_le_tsum hterm_le (hsum1.mul_left (thm2NkFun k t ^ 2))
    rw [tsum_mul_left, ← htsum1, ← htsum2] at hle_tsum
    have hDre : ((thm2Nk k * ⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) * thm2Nk k -
        ⟪thm2QOp x, thm2QOp x⟫_C(Set.Icc (0 : ℝ) 1, ℂ)) t).re =
        thm2NkFun k t ^ 2 * (⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re -
          (⟪thm2QOp x, thm2QOp x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re := by
      change ((thm2NkFun k t : ℂ) * ⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t *
        (thm2NkFun k t : ℂ) - ⟪thm2QOp x, thm2QOp x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re = _
      simp [Complex.mul_re, him_xx]
      ring
    linarith
  · have him_xx := (thm2_eval_nonneg ⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).2
    have him_Qx := (thm2_eval_nonneg ⟪thm2QOp x, thm2QOp x⟫_C(Set.Icc (0 : ℝ) 1, ℂ)
      inner_self_nonneg t).2
    change ((thm2NkFun k t : ℂ) * ⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t * (thm2NkFun k t : ℂ) -
      ⟪thm2QOp x, thm2QOp x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).im = 0
    simp [Complex.mul_im, him_xx, him_Qx]

private lemma thm2QOp_lower_le
    (x : L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ)) :
    ⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) ≤ ⟪thm2QOp x, thm2QOp x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) := by
  refine sub_nonneg.mp (thm2_nonneg_of_re _ (fun t ↦ ?_) (fun t ↦ ?_))
  · obtain ⟨hsum1, htsum1⟩ := thm2_l2_inner_re_tsum x t
    obtain ⟨hsum2, htsum2⟩ := thm2_l2_inner_re_tsum (thm2QOp x) t
    have hterm_le : ∀ n : ℕ, (⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re ≤
        (⟪(thm2QOp x) n, (thm2QOp x) n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re := by
      intro n
      have hre_n := (thm2_eval_nonneg ⟪x n, x n⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).1
      rw [thm2QOp_inner_coord_re]
      have hsq : 1 ≤ thm2QFun n t ^ 2 := by nlinarith [thm2QFun_one_le n t]
      nlinarith
    have hle_tsum := hsum1.tsum_le_tsum hterm_le hsum2
    change (⟪thm2QOp x, thm2QOp x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t -
      ⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).re ≥ 0
    simp only [Complex.sub_re]
    linarith
  · have him_xx := (thm2_eval_nonneg ⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) inner_self_nonneg t).2
    have him_Qx := (thm2_eval_nonneg ⟪thm2QOp x, thm2QOp x⟫_C(Set.Icc (0 : ℝ) 1, ℂ)
      inner_self_nonneg t).2
    change (⟪thm2QOp x, thm2QOp x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t -
      ⟪x, x⟫_C(Set.Icc (0 : ℝ) 1, ℂ) t).im = 0
    simp [him_xx, him_Qx]

private lemma thm2Nk_frame (k : ℕ) :
    IsControlledStarKOperatorFrameWith
      (1 : AdjointableEnd C(Set.Icc (0 : ℝ) 1, ℂ)
        (L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ)))
      1 1 (fun _ : Unit ↦ (1 : AdjointableEnd C(Set.Icc (0 : ℝ) 1, ℂ)
        (L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ))) * thm2QOp)
      (1 : C(Set.Icc (0 : ℝ) 1, ℂ)) (thm2Nk k) := by
  have h1pos : IsPosInvertible (1 : AdjointableEnd C(Set.Icc (0 : ℝ) 1, ℂ)
      (L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ))) := isPosInvertible_one
  have hNk_ne : thm2Nk k ≠ 0 := by
    intro h0
    have ht0 := congrArg (fun u : C(Set.Icc (0 : ℝ) 1, ℂ) ↦ (u ⟨1 / 2, by norm_num⟩).re) h0
    change (thm2NkFun k ⟨1 / 2, by norm_num⟩ : ℂ).re = (0 : ℂ).re at ht0
    simp only [Complex.ofReal_re, Complex.zero_re] at ht0
    linarith [thm2NkFun_one_le k ⟨1 / 2, by norm_num⟩]
  refine ⟨⟨h1pos, h1pos, hNk_ne, fun _ ↦ (hasSum_fintype _).summable, fun x ↦ ?_⟩,
    one_ne_zero, fun x ↦ ?_⟩
  · rw [(hasSum_fintype _).tsum_eq, Fintype.sum_unique]
    simp only [AdjointableMap.mul_apply, AdjointableMap.one_apply]
    exact thm2Nk_upper_le k x
  · rw [(hasSum_fintype _).tsum_eq, Fintype.sum_unique]
    rw [show (1 : AdjointableEnd C(Set.Icc (0 : ℝ) 1, ℂ)
      (L2 ℕ C(Set.Icc (0 : ℝ) 1, ℂ) C(Set.Icc (0 : ℝ) 1, ℂ))).adjoint x = x by simp]
    simp only [AdjointableMap.mul_apply, AdjointableMap.one_apply, one_mul, star_one, mul_one]
    exact thm2QOp_lower_le x

/-- **Counterexample to Section 2, Theorem 2.7 (`main.tex` lines 366–399)**: over the
`C*`-algebra `A = C(Set.Icc (0 : ℝ) 1, ℂ)` and `H = L2 ℕ A A`, the family `T _ = 1` with
`C = C' = K = 1` has best positive frame bounds `(1, 1)`, and the diagonal multiplication
operator `(Q x)_n = q_n • x_n` (`1 ≤ q_n ≤ 2`, converging pointwise to `1` on `[0, 1/2]` and `2`
on `(1/2, 1]`) satisfies every hypothesis of Theorem 2.7, yet `{T i * Q}` admits no best
positive frame bounds `(M_bd, N_bd)` in `A`. -/
theorem counterexample_thm2_best_bounds_not_guaranteed :
    (
    let A := C(Set.Icc (0 : ℝ) 1, ℂ)
    let H := L2 ℕ A A
    let C : AdjointableEnd A H := 1
    let C' : AdjointableEnd A H := 1
    let K : AdjointableEnd A H := 1
    let T : Unit → AdjointableEnd A H := fun _ ↦ 1
    ∃ Q : AdjointableEnd A H, ∃ (hQ : IsUnit Q),
      IsBestPosFrameBounds C C' K T (1 : A) (1 : A) ∧
      Q * C = C * Q ∧ Q * C' = C' * Q ∧
      (↑hQ.unit⁻¹ : AdjointableEnd A H) * K.symm =
        K.symm * (↑hQ.unit⁻¹ : AdjointableEnd A H) ∧
      ¬ ∃ M_bd N_bd : A,
        IsBestPosFrameBounds C C' K (fun i : Unit ↦ T i * Q) M_bd N_bd
    ) := by
  intro A H C C' K T
  have hQ : IsUnit thm2QOp := ⟨⟨thm2QOp, thm2QInvOp, thm2QOp_mul_inv, thm2QInvOp_mul_self⟩, rfl⟩
  have h1pos : IsPosInvertible (1 : AdjointableEnd A H) := isPosInvertible_one
  have hbest_T : IsBestPosFrameBounds C C' K T (1 : A) (1 : A) := by
    have hwith : IsControlledStarKOperatorFrameWith C C' K T (1 : A) (1 : A) := by
      refine ⟨⟨h1pos, h1pos, one_ne_zero, fun _ ↦ (hasSum_fintype _).summable, fun x ↦ ?_⟩,
        one_ne_zero, fun x ↦ ?_⟩
      · simp [T, C, C']
      · simp [T, C, C', K]
    refine ⟨zero_le_one, zero_le_one, hwith, fun A' B' hA' hB' hAB' ↦ ?_⟩
    let x₀ : H := L2.single 0 (1 : A)
    have hx₀ : ⟪x₀, x₀⟫_A = 1 := by
      dsimp [x₀]
      rw [L2.inner_single_left, L2.single_apply_self, WithCStarModule.inner_def, star_one, mul_one]
    have hlow := hAB'.lower_le x₀
    have hup := hAB'.upper_le x₀
    rw [(hasSum_fintype _).tsum_eq, Fintype.sum_unique] at hlow hup
    rw [show K.adjoint x₀ = x₀ by simp [K]] at hlow
    dsimp only [T, C, C'] at hlow hup
    simp only [AdjointableMap.one_apply, hx₀, mul_one] at hlow hup
    have hA'_sa : star A' = A' := (IsSelfAdjoint.of_nonneg hA').star_eq
    have hB'_sa : star B' = B' := (IsSelfAdjoint.of_nonneg hB').star_eq
    rw [hA'_sa] at hlow
    rw [hB'_sa] at hup
    refine ⟨sub_nonneg.mp (thm2_nonneg_of_re ((1 : A) - A') (fun t ↦ ?_) (fun t ↦ ?_)),
      sub_nonneg.mp (thm2_nonneg_of_re (B' - (1 : A)) (fun t ↦ ?_) (fun t ↦ ?_))⟩
    · have hle := (thm2_eval_le (A' * A') 1 hlow t).1
      have hre := (thm2_eval_nonneg A' hA' t).1
      have him := (thm2_eval_nonneg A' hA' t).2
      change (A' t * A' t).re ≤ (1 : ℂ).re at hle
      simp only [Complex.mul_re, him, mul_zero, sub_zero, Complex.one_re] at hle
      change 0 ≤ (1 - A' t).re
      simp only [Complex.sub_re, Complex.one_re]
      nlinarith [sq_nonneg ((A' t).re - 1)]
    · change (1 - A' t).im = 0
      simp [(thm2_eval_nonneg A' hA' t).2]
    · have hle := (thm2_eval_le 1 (B' * B') hup t).1
      have hre := (thm2_eval_nonneg B' hB' t).1
      have him := (thm2_eval_nonneg B' hB' t).2
      change (1 : ℂ).re ≤ (B' t * B' t).re at hle
      simp only [Complex.mul_re, him, mul_zero, sub_zero, Complex.one_re] at hle
      change 0 ≤ (B' t - 1).re
      simp only [Complex.sub_re, Complex.one_re]
      nlinarith [sq_nonneg ((B' t).re - 1)]
    · change (B' t - 1).im = 0
      simp [(thm2_eval_nonneg B' hB' t).2]
  have hK_symm : K.symm = K := h1pos.symm_eq
  refine ⟨thm2QOp, hQ, hbest_T,
    AdjointableMap.ext fun x ↦ by dsimp only [C]; rfl,
    AdjointableMap.ext fun x ↦ by dsimp only [C']; rfl,
    AdjointableMap.ext fun x ↦ by
      rw [hK_symm]
      dsimp only [K]
      simp only [AdjointableMap.mul_apply, AdjointableMap.one_apply],
    fun ⟨M_bd, N_bd, hTQ_best⟩ ↦ ?_⟩
  have hN_nn := hTQ_best.2.1
  have hTQ_with := hTQ_best.2.2.1
  have hN_sa : star N_bd = N_bd := (IsSelfAdjoint.of_nonneg hN_nn).star_eq
  have hq_le_N : ∀ (n : ℕ) (t : Set.Icc (0 : ℝ) 1), thm2QFun n t ≤ (N_bd t).re := by
    intro n t
    let xn : H := L2.single n (1 : A)
    have hup := hTQ_with.upper_le xn
    rw [(hasSum_fintype _).tsum_eq, Fintype.sum_unique] at hup
    dsimp only [T, C, C'] at hup
    simp only [AdjointableMap.mul_apply, AdjointableMap.one_apply] at hup
    have hQx : thm2QOp xn = L2.single n (thm2QMap n) := by
      refine L2.ext fun m ↦ ?_
      change thm2QMap m * (L2.single n (1 : A) m) = L2.single n (thm2QMap n) m
      by_cases hmn : m = n
      · subst hmn; simp
      · simp [hmn]
    have hL : ⟪thm2QOp xn, thm2QOp xn⟫_A = thm2QMap n * thm2QMap n := by
      rw [hQx, L2.inner_single_left, L2.single_apply_self, WithCStarModule.inner_def,
        thm2QMap_star n]
    have hR : ⟪xn, xn⟫_A = 1 := by
      dsimp [xn]
      rw [L2.inner_single_left, L2.single_apply_self, WithCStarModule.inner_def, star_one, mul_one]
    rw [hL, hR, mul_one, hN_sa] at hup
    have hle := (thm2_eval_le (thm2QMap n * thm2QMap n) (N_bd * N_bd) hup t).1
    have hre := (thm2_eval_nonneg N_bd hN_nn t).1
    have him := (thm2_eval_nonneg N_bd hN_nn t).2
    change ((thm2QFun n t : ℂ) * (thm2QFun n t : ℂ)).re ≤ (N_bd t * N_bd t).re at hle
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him] at hle
    have h0 : 0 ≤ thm2QFun n t := by linarith [thm2QFun_one_le n t]
    nlinarith [sq_nonneg ((N_bd t).re - thm2QFun n t)]
  have hmem_plus : ∀ k : ℕ, 1 / 2 + 1 / ((k : ℝ) + 3) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h13 : (1 : ℝ) / ((k : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hmem_minus : ∀ k : ℕ, 1 / 2 - 1 / ((k : ℝ) + 3) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h13 : (1 : ℝ) / ((k : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
    exact ⟨by linarith, by linarith⟩
  let t_half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hN_half_ge2 : 2 ≤ (N_bd t_half).re := by
    have ht_gt : ∀ k : ℕ, 2 ≤ (N_bd ⟨1 / 2 + 1 / ((k : ℝ) + 3), hmem_plus k⟩).re := by
      intro k
      have hle := hq_le_N (k + 1) ⟨1 / 2 + 1 / ((k : ℝ) + 3), hmem_plus k⟩
      have hq2 : thm2QFun (k + 1) ⟨1 / 2 + 1 / ((k : ℝ) + 3), hmem_plus k⟩ = 2 := by
        dsimp [thm2QFun]
        have hk0 : (k : ℝ) + 3 ≠ 0 := by positivity
        have hmul : (((k + 1 : ℕ) : ℝ) + 2) * (1 / 2 + 1 / ((k : ℝ) + 3) - 1 / 2) = 1 := by
          push_cast; field_simp; ring
        rw [hmul]
        norm_num
      linarith
    have htend : Tendsto (fun k : ℕ ↦ (⟨1 / 2 + 1 / ((k : ℝ) + 3), hmem_plus k⟩ :
        Set.Icc (0 : ℝ) 1)) atTop (𝓝 t_half) := by
      rw [tendsto_subtype_rng]
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [t_half] using tendsto_const_nhds.add h0
    have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ (N_bd t).re) :=
      Complex.continuous_re.comp N_bd.continuous
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp htend) (Eventually.of_forall ht_gt)
  have hN_half_le1 : (N_bd t_half).re ≤ 1 := by
    have hk_le : ∀ k : ℕ, (N_bd ⟨1 / 2 - 1 / ((k : ℝ) + 3), hmem_minus k⟩).re ≤ 1 := by
      intro k
      have hN_le_Nk := (hTQ_best.2.2.2 (1 : A) (thm2Nk k) zero_le_one
        (thm2Nk_nonneg k) (thm2Nk_frame k)).2
      have hpt := (thm2_eval_le N_bd (thm2Nk k) hN_le_Nk
        ⟨1 / 2 - 1 / ((k : ℝ) + 3), hmem_minus k⟩).1
      have hNk1 : (thm2Nk k ⟨1 / 2 - 1 / ((k : ℝ) + 3), hmem_minus k⟩).re = 1 := by
        change max 1 (min 2 (2 + ((k : ℝ) + 3) * (1 / 2 - 1 / ((k : ℝ) + 3) - 1 / 2))) = 1
        have hk0 : (k : ℝ) + 3 ≠ 0 := by positivity
        have hmul : 2 + ((k : ℝ) + 3) * (1 / 2 - 1 / ((k : ℝ) + 3) - 1 / 2) = 1 := by
          field_simp; ring
        rw [hmul]
        norm_num
      linarith
    have htend : Tendsto (fun k : ℕ ↦ (⟨1 / 2 - 1 / ((k : ℝ) + 3), hmem_minus k⟩ :
        Set.Icc (0 : ℝ) 1)) atTop (𝓝 t_half) := by
      rw [tendsto_subtype_rng]
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [t_half] using tendsto_const_nhds.sub h0
    have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ (N_bd t).re) :=
      Complex.continuous_re.comp N_bd.continuous
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp htend) (Eventually.of_forall hk_le)
  linarith

/-- **Counterexample to Section 2, Proposition 3 (`main.tex` line 297)**: over `A = ℂ` and
`H = EuclideanSpace ℂ (Fin 2)`, non-commuting positive invertible operators
`C = [[2, 1], [1, 1]]` and `C' = [[1, 0], [0, 4]]` commute with `T _ = 1` and `K = 1`, yet
`T` is not a `(C, C')`-controlled `*-K`-operator frame because `⟪C x, C' x⟫_ℂ` is non-real at
`x = (I, 1)`. -/
theorem counterexample_prop3_noncommuting_controls :
    (
    let H := EuclideanSpace ℂ (Fin 2)
    let Cfun : H → H := fun x ↦ !₂[(2 : ℂ) * x 0 + x 1, x 0 + x 1]
    let C'fun : H → H := fun x ↦ !₂[x 0, (4 : ℂ) * x 1]
    let C : AdjointableEnd ℂ H := AdjointableMap.ofIsAdjointPair Cfun Cfun fun x y ↦ by
      simp only [H, Cfun, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply, star_add, star_mul]
      norm_num
      ring
    let C' : AdjointableEnd ℂ H := AdjointableMap.ofIsAdjointPair C'fun C'fun fun x y ↦ by
      simp only [H, C'fun, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply, star_mul]
      norm_num
      ring
    let T : Unit → AdjointableEnd ℂ H := fun _ ↦ 1
    let K : AdjointableEnd ℂ H := 1
    IsPosInvertible C ∧ IsPosInvertible C' ∧
    (∀ i : Unit, C * T i = T i * C) ∧ (∀ i : Unit, C' * T i = T i * C') ∧
    C * K = K * C ∧ C' * K = K * C' ∧
    IsStarKOperatorFrame K T ∧
    ¬ IsControlledStarKOperatorFrame C C' K T
    ) := by
  intro H Cfun C'fun C C' T K
  let CinvFun : H → H := fun x ↦ !₂[x 0 - x 1, -x 0 + (2 : ℂ) * x 1]
  let Cinv : AdjointableEnd ℂ H := AdjointableMap.ofIsAdjointPair CinvFun CinvFun fun x y ↦ by
    simp only [H, CinvFun, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply, star_sub]
    norm_num
    ring
  let C'invFun : H → H := fun x ↦ !₂[x 0, (1 / 4 : ℂ) * x 1]
  let C'inv : AdjointableEnd ℂ H := AdjointableMap.ofIsAdjointPair C'invFun C'invFun fun x y ↦ by
    simp only [H, C'invFun, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, starRingEnd_apply, star_mul]
    norm_num
    ring
  have hC_apply : ∀ x : H, C x = Cfun x := fun _ ↦ rfl
  have hC'_apply : ∀ x : H, C' x = C'fun x := fun _ ↦ rfl
  have hCinv_apply : ∀ x : H, Cinv x = CinvFun x := fun _ ↦ rfl
  have hC'inv_apply : ∀ x : H, C'inv x = C'invFun x := fun _ ↦ rfl
  have hC_pos : IsPosInvertible C := by
    refine ⟨?_, ⟨⟨C, Cinv, ?_, ?_⟩, rfl⟩⟩
    · rw [AdjointableEnd.nonneg_iff_forall_inner_self_nonneg]
      intro x
      have hid : ⟪x, C x⟫_ℂ =
          ((Complex.normSq (x 0 + x 1) + Complex.normSq (x 0) : ℝ) : ℂ) := by
        rw [hC_apply]
        dsimp only [H, Cfun]
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, Complex.normSq_apply]
        apply Complex.ext
        · simp; ring
        · simp; ring
      rw [hid, Complex.nonneg_iff]
      exact ⟨add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _), rfl⟩
    · ext x i
      change (C (Cinv x)) i = x i
      rw [hCinv_apply, hC_apply]
      dsimp only [H] at x
      fin_cases i <;> simp [Cfun, CinvFun] <;> ring
    · ext x i
      change (Cinv (C x)) i = x i
      rw [hC_apply, hCinv_apply]
      dsimp only [H] at x
      fin_cases i <;> simp [Cfun, CinvFun] <;> ring
  have hC'_pos : IsPosInvertible C' := by
    refine ⟨?_, ⟨⟨C', C'inv, ?_, ?_⟩, rfl⟩⟩
    · rw [AdjointableEnd.nonneg_iff_forall_inner_self_nonneg]
      intro x
      have hid : ⟪x, C' x⟫_ℂ =
          ((Complex.normSq (x 0) + 4 * Complex.normSq (x 1) : ℝ) : ℂ) := by
        rw [hC'_apply]
        dsimp only [H, C'fun]
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, Complex.normSq_apply]
        apply Complex.ext
        · simp; ring
        · simp; ring
      rw [hid, Complex.nonneg_iff]
      exact ⟨add_nonneg (Complex.normSq_nonneg _)
        (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)), rfl⟩
    · ext x i
      change (C' (C'inv x)) i = x i
      rw [hC'inv_apply, hC'_apply]
      dsimp only [H] at x
      fin_cases i <;> simp [C'fun, C'invFun]
    · ext x i
      change (C'inv (C' x)) i = x i
      rw [hC'_apply, hC'inv_apply]
      dsimp only [H] at x
      fin_cases i <;> simp [C'fun, C'invFun]
  have hStarK : IsStarKOperatorFrame K T := by
    rw [isStarKOperatorFrame_iff, isControlledStarKOperatorFrame_iff]
    refine ⟨1, 1, ⟨⟨isPosInvertible_one, isPosInvertible_one, one_ne_zero,
      fun _ ↦ (hasSum_fintype _).summable,
      fun x ↦ by simp [T]⟩, one_ne_zero,
      fun x ↦ by simp [T, K]⟩⟩
  refine ⟨hC_pos, hC'_pos, fun _ ↦ by simp [T], fun _ ↦ by simp [T],
    by simp [K], by simp [K], hStarK, fun hfr ↦ ?_⟩
  rw [isControlledStarKOperatorFrame_iff] at hfr
  obtain ⟨A_bd, B_bd, hwith⟩ := hfr
  let x₀ : H := !₂[Complex.I, 1]
  have hlow := hwith.lower_le x₀
  have hsum_val : ∑' i : Unit, ⟪T i (C x₀), T i (C' x₀)⟫_ℂ = 6 - 3 * Complex.I := by
    rw [(hasSum_fintype _).tsum_eq, Fintype.sum_unique, hC_apply, hC'_apply]
    dsimp only [H, T, Cfun, C'fun, x₀]
    simp only [AdjointableMap.one_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, starRingEnd_apply]
    apply Complex.ext
    · simp; norm_num
    · simp; norm_num
  rw [hsum_val] at hlow
  have him_low := (Complex.le_def.mp hlow).2
  have h1 : (A_bd * ⟪K.adjoint x₀, K.adjoint x₀⟫_ℂ * star A_bd).im = 0 :=
    (Complex.nonneg_iff.mp
      (CStarAlgebra.conjugate_nonneg_of_nonneg' A_bd inner_self_nonneg)).2.symm
  rw [h1] at him_low
  simp at him_low

end Section2Counterexamples

section Section3Counterexample

/-- **Counterexample to Section 3, Theorem 4 (`main.tex` line 471)**: over `A = ℂ × ℂ` and
`H = ℂ × ℂ`, taking `C = C' = K = 1`, `T _ = 1`, and
`U (z₁, z₂) = (z₁, 0)` satisfies every hypothesis of Theorem 4 with nonzero lower bounds
`A₁ = A₂ = (1, 0) ≠ 0`, yet `U` is not invertible. -/
theorem counterexample_thm4_zero_divisors :
    (
    let A := ℂ × ℂ
    let H := A
    let p : A := (1, 0)
    let U : AdjointableEnd A H :=
      AdjointableMap.ofIsAdjointPair (fun x : H ↦ p * x) (fun x : H ↦ p * x) fun x y ↦ by
        rcases x with ⟨x₁, x₂⟩
        rcases y with ⟨y₁, y₂⟩
        simp only [WithCStarModule.inner_def, p, H, A]
        ext
        · simp [Prod.mk_mul_mk, Prod.fst_star]
        · simp [Prod.mk_mul_mk, Prod.snd_star]
    let T : Unit → AdjointableEnd A H := fun _ ↦ 1
    DenseRange (1 : AdjointableEnd A H) ∧
    IsClosed (Set.range U) ∧
    U * (1 : AdjointableEnd A H) = (1 : AdjointableEnd A H) * U ∧
    IsControlledStarKOperatorFrameWith (1 : AdjointableEnd A H) 1 1
      (fun i : Unit ↦ T i * U) p (1 : A) ∧
    IsControlledStarKOperatorFrameWith (1 : AdjointableEnd A H) 1 1
      (fun i : Unit ↦ T i * U.symm) p (1 : A) ∧
    ¬ IsUnit U
    ) := by
  intro A H p U T
  have hU_apply : ∀ x : H, U x = p * x := fun _ ↦ rfl
  have hp_ne : p ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp [p] at h1
  have hU_closed : IsClosed (Set.range U) := by
    have hrng : Set.range U = {w : H | (1 - U) w = 0} := by
      ext w
      refine ⟨?_, fun hw ↦ ⟨w, ?_⟩⟩
      · rintro ⟨⟨x₁, x₂⟩, rfl⟩
        change U (x₁, x₂) - U (U (x₁, x₂)) = 0
        rw [hU_apply, hU_apply]
        dsimp only [p, H, A]
        ext
        · simp [Prod.mk_mul_mk]
        · simp [Prod.mk_mul_mk]
      · change w - U w = 0 at hw
        exact (sub_eq_zero.mp hw).symm
    rw [hrng]
    exact isClosed_eq (1 - U).toContinuousLinearMap.continuous continuous_const
  have hU_symm : U.symm = U := rfl
  have h1 : IsPosInvertible (1 : AdjointableEnd A H) := isPosInvertible_one
  have hTU_with : IsControlledStarKOperatorFrameWith (1 : AdjointableEnd A H) 1 1
      (fun i : Unit ↦ T i * U) p (1 : A) := by
    refine ⟨⟨h1, h1, one_ne_zero, fun _ ↦ (hasSum_fintype _).summable, fun ⟨x₁, x₂⟩ ↦ ?_⟩,
      hp_ne, fun ⟨x₁, x₂⟩ ↦ ?_⟩
    · rw [(hasSum_fintype _).tsum_eq, Fintype.sum_unique]
      dsimp only [T]
      simp only [one_mul, AdjointableMap.one_apply, hU_apply, WithCStarModule.inner_def,
        star_one, mul_one]
      dsimp only [p, H, A]
      rw [Prod.le_def, Complex.le_def, Complex.le_def]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [Prod.mk_mul_mk, Prod.fst_star]
      · simp [Prod.mk_mul_mk, Prod.fst_star]
      · simp [Prod.mk_mul_mk, Prod.snd_star]
        nlinarith
      · simp [Prod.mk_mul_mk, Prod.snd_star]
        ring
    · rw [(hasSum_fintype _).tsum_eq, Fintype.sum_unique]
      dsimp only [T]
      simp only [one_mul, AdjointableMap.one_apply, AdjointableMap.adjoint_one, hU_apply,
        WithCStarModule.inner_def]
      dsimp only [p, H, A]
      rw [Prod.le_def, Complex.le_def, Complex.le_def]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [Prod.mk_mul_mk, Prod.fst_star]
      · simp [Prod.mk_mul_mk, Prod.fst_star]
      · simp [Prod.mk_mul_mk, Prod.snd_star]
      · simp [Prod.mk_mul_mk, Prod.snd_star]
  refine ⟨Function.Surjective.denseRange fun y ↦ ⟨y, rfl⟩, hU_closed,
    by rw [mul_one, one_mul], hTU_with, by rwa [hU_symm], fun hU ↦ ?_⟩
  let x₀ : H := ((0 : ℂ), (1 : ℂ))
  have hUx₀ : U x₀ = 0 := by
    rw [hU_apply]
    dsimp only [p, x₀, H, A]
    ext
    · simp [Prod.mk_mul_mk]
    · simp [Prod.mk_mul_mk]
  have hx₀1 : x₀ = 0 := by
    have hu : (hU.unit : AdjointableEnd A H) = U := hU.unit_spec
    calc x₀ = ((↑hU.unit⁻¹ : AdjointableEnd A H) * (hU.unit : AdjointableEnd A H)) x₀ := by
          rw [hU.unit.inv_mul, AdjointableMap.one_apply]
      _ = (↑hU.unit⁻¹ : AdjointableEnd A H) (U x₀) := by rw [hu]; rfl
      _ = 0 := by rw [hUx₀, map_zero]
  have h10 := congrArg Prod.snd hx₀1
  simp [x₀] at h10

end Section3Counterexample

end Papers.arxiv_2302_07847
