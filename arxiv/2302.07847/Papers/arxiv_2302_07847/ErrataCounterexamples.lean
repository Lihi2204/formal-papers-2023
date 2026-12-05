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
public import Papers.arxiv_2302_07847.Transformations
public import Papers.arxiv_2302_07847.RangeAndInvertibility
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Counterexamples for Source Discrepancies (`arXiv:2302.07847`)

This module provides compiling Lean 4 counterexamples on genuine Hilbert `C*`-modules demonstrating
why the extra hypotheses in `README.md#formalization-notes` are necessary:

1. `counterexample_douglas_nonclosed_range`: Section 1, Theorem `\ref{3}` (Douglas factorization)
   without closed range of `T` on `A = ℕ →ᵇ ℂ`, `E = F = L2 ℕ A A`, `G = L2 Unit A A`.
2. `counterexample_example2_shift_not_module_linear`: Section 2, Example 2.2 (index-shifting map
   fails `ℓ^∞(ℕ)`-module linearity).
3. `counterexample_prop3_noncommuting_controls`: Section 2, Proposition 3 without mutual
   commutativity `C * C' = C' * C` on `A = ℂ`, `H = EuclideanSpace ℂ (Fin 2)`.
4. `counterexample_thm2_lower_bound_of_N`: Section 2, Theorem 2 showing
   `‖Q⁻¹‖⁻¹ • A ≤ N` fails when `A > B`, while the sharp bound `‖Q⁻¹‖⁻¹ • B ≤ N` holds.
5. `counterexample_thm3_zero_homomorphism`: Section 2, Theorem 3 when `φ = 0` sends nonzero frame
   bounds to `0`.
6. `counterexample_thm4_zero_divisors`: Section 3, Theorem 4 over `A = ℂ × ℂ` showing nonzero
   lower bounds `A₁, A₂ ≠ 0` with zero divisors allow non-invertible closed-range `U`.

## Main declarations

* `Papers.arxiv_2302_07847.counterexample_douglas_nonclosed_range`.
* `Papers.arxiv_2302_07847.counterexample_example2_shift_not_module_linear`.
* `Papers.arxiv_2302_07847.counterexample_prop3_noncommuting_controls`.
* `Papers.arxiv_2302_07847.counterexample_thm2_lower_bound_of_N`.
* `Papers.arxiv_2302_07847.counterexample_thm3_zero_homomorphism`.
* `Papers.arxiv_2302_07847.counterexample_thm4_zero_divisors`.

## Source correspondence

Corresponds to the formalization notes in `README.md#formalization-notes` for
`main.tex` (`arXiv:2302.07847`).

## Formalization Notes

Each theorem in this file proves an explicit counterexample to the unamended statement cited in
`README.md#formalization-notes`.
-/

@[expose] public section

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

/-- **Counterexample to Section 1, Theorem `\ref{3}` (`main.tex` lines 160–171)**: over
`A = ℕ →ᵇ ℂ`, `E = F = L2 ℕ A A`, and `G = L2 Unit A A`, the diagonal operator
`(T x)_n = (n + 1)^{-1/2} x_n` has dense range (so `closure (range T^*) = E` is orthogonally
complemented) and satisfies `(1)` and `(2)` against `(T' g)_n = (n + 1)^{-1/2} g(())_n e_n`,
yet `T' 1 ∉ range T` because `T` does not have closed range. -/
theorem counterexample_douglas_nonclosed_range :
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
    ¬ (Set.range T' ⊆ Set.range T) := by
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
    let Kshift : (ℕ →ᵇ ℂ) → (ℕ →ᵇ ℂ) := fun a ↦
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun k : ℕ ↦ a (2 * k + 1)) ‖a‖ fun _ ↦ BoundedContinuousFunction.norm_coe_le_norm a _
    ∃ c a : ℕ →ᵇ ℂ, Kshift (c * a) ≠ c * Kshift a := by
  intro Kshift
  let c : ℕ →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n : ℕ ↦ if n % 2 = 1 then (1 : ℂ) else 0) 1 fun n ↦ by
        split_ifs <;> norm_num
  let a : ℕ →ᵇ ℂ := 1
  refine ⟨c, a, fun h ↦ ?_⟩
  have h0 := congrArg (fun f : ℕ →ᵇ ℂ ↦ f 0) h
  simp [Kshift, c, a] at h0

/-- **Counterexample to Section 2, Theorem 2 (`\label{eq10}`, `main.tex` line 371)**: over
`A = ℂ` and `H = ℂ`, taking `K = (1 / 4 : ℂ) • 1`, `T _ = 1`, `C = C' = 1`,
and `Q = (2 : ℂ) • 1` yields best positive frame bounds `(A, B) = (4, 1)` for `{T}` and
`(M, N) = (8, 2)` for `{T Q}`. The corrected inequality `‖Q⁻¹‖⁻¹ • B ≤ N` holds (`2 ≤ 2`),
whereas the printed inequality `‖Q⁻¹‖⁻¹ • A ≤ N` (`8 ≤ 2`) is false. -/
theorem counterexample_thm2_lower_bound_of_N :
    let H := ℂ
    let K : AdjointableEnd ℂ H := ((1 / 4 : ℝ) : ℂ) • (1 : AdjointableEnd ℂ H)
    let Q : AdjointableEnd ℂ H := ((2 : ℝ) : ℂ) • (1 : AdjointableEnd ℂ H)
    let T : Unit → AdjointableEnd ℂ H := fun _ ↦ 1
    ∃ (hQ : IsUnit Q),
      IsBestPosFrameBounds 1 1 K T (4 : ℂ) (1 : ℂ) ∧
      IsBestPosFrameBounds 1 1 K (fun i : Unit ↦ T i * Q) (8 : ℂ) (2 : ℂ) ∧
      ¬ ((‖(↑hQ.unit⁻¹ : AdjointableEnd ℂ H)‖⁻¹ • (4 : ℂ)) ≤ (2 : ℂ)) := by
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

/-- **Counterexample to Section 2, Theorem 3 (`main.tex` line 426)**: when `φ = 0`, the image
`φ A_bd = 0` violates the strictly nonzero lower-bound condition of Definition 2.1. -/
theorem counterexample_thm3_zero_homomorphism :
    let H := ℂ
    let φ : ℂ →⋆ₙₐ[ℂ] ℂ := 0
    let θ : H → H := fun _ ↦ 0
    IsControlledStarKOperatorFrameWith (1 : AdjointableEnd ℂ H) 1 1 (fun _ : Unit ↦ 1)
      (1 : ℂ) (1 : ℂ) ∧
    (∀ x y : H, ⟪θ x, θ y⟫_ℂ = φ ⟪x, y⟫_ℂ) ∧
    φ (1 : ℂ) = 0 := by
  intro H φ θ
  have h1 : IsPosInvertible (1 : AdjointableEnd ℂ H) := isPosInvertible_one
  refine ⟨⟨⟨h1, h1, one_ne_zero, fun _ ↦ (hasSum_fintype _).summable,
    fun x ↦ by simp⟩,
    one_ne_zero, fun x ↦ by simp⟩,
    fun x y ↦ by simp [θ, φ], rfl⟩

/-- **Counterexample to Section 2, Proposition 3 (`main.tex` line 297)**: over `A = ℂ` and
`H = EuclideanSpace ℂ (Fin 2)`, non-commuting positive invertible operators
`C = [[2, 1], [1, 1]]` and `C' = [[1, 0], [0, 4]]` commute with `T _ = 1` and `K = 1`, yet
`T` is not a `(C, C')`-controlled `*-K`-operator frame because `⟪C x, C' x⟫_ℂ` is non-real at
`x = (I, 1)`. -/
theorem counterexample_prop3_noncommuting_controls :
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
    ¬ IsControlledStarKOperatorFrame C C' K T := by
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
    ¬ IsUnit U := by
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
