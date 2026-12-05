module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Ramadan, Robert R. Bitmead, Ke
   Huang, "State estimation for control: an approach for output-feedback stochastic MPC",
   arXiv:2303.00873 (v1), https://arxiv.org/abs/2303.00873. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00873.ChanceConstraints
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Counterexamples to Source Statement Discrepancies

This module constructs concrete, non-degenerate counterexamples verifying the mathematical
discrepancies in `SE4MPC.tex` documented in
`README.md#formalization-notes`:

1. **Reversed inequality direction in `\eqref{lemma2Ineq}` (SE4MPC.tex:498)**: Lemma 3
   (`\label{lemmaSets}`) prints $\mathbb{P}(T(j) x''_k \le \bar{x}(j)) \le 1 - \epsilon / t$
   instead of $\ge 1 - \epsilon / t$.
2. **Missing transpose in `\eqref{covx'}` (SE4MPC.tex:463)**: the closed-loop state covariance
   recursion prints $\Sigma'_{k+1} = (F + GK)\Sigma'_k(F + GK) + \Sigma_w$ instead of
   $(F + GK)\Sigma'_k(F + GK)^T + \Sigma_w$.
3. **Omitted cross-covariance term in `\eqref{covx''}` (SE4MPC.tex:467)**: the open-loop state
   covariance recursion prints $\Sigma''_{k+1} = F \Sigma''_k F^T + G K \Sigma'_k K^T G^T +
   \Sigma_w$, omitting $F C_k K^T G^T + G K C_k^T F^T$ where
   $C_k = \mathbb{E}[\tilde{x}''_k (\tilde{x}'_k)^T]$.
   While $C_0 = C_1 = 0$ (so $\Sigma''_1$ and $\Sigma''_2$ match), $C_2 \ne 0$ in general and
   the printed recursion underpredicts $\mathrm{Var}(x''_3)$.

## Main declarations

- `Papers.«arxiv-2303.00873».errata_lemmaSets_direction_counterexample`: infinite-product
  i.i.d. Rademacher counterexample on `(Fin 3 × ℕ) → Bool` at $k = 1$ with full-row-rank $T$,
  $\Sigma_0 = [1] \succ 0$, $\Sigma_w = [1] \succ 0$, and $\Sigma''_1 = [2] \succ 0$, satisfying
  the tightened linear bound while violating $\mathbb{P}(T x''_1 \le \bar{x}) \le 1 - \epsilon / t$.
- `Papers.«arxiv-2303.00873».errata_covX'_transpose_counterexample`: infinite-product i.i.d.
  Rademacher counterexample on `(Fin 2 × ℕ) → Bool` with $2 \times 2$ non-symmetric dynamics and
  $\Sigma_w = I_2 \succ 0$ showing both matrix inequality and
  $\mathrm{Var}(c^T x'_2) = 2 \ne 1 = c^T ((F + GK)\Sigma'_1(F + GK) + \Sigma_w) c$.
- `Papers.«arxiv-2303.00873».errata_covX''_crossTerm_counterexample`: infinite-product i.i.d.
  Rademacher stochastic process on `(Fin 3 × ℕ) → Bool` with $F = G = K = [1]$, $\Sigma_0 = [1]
  \succ 0$, and $\Sigma_w = [1] \succ 0$ showing
  $\mathrm{Var}(x''_3) = 14 \ne 10 = \Sigma''_3$ (matching `covOpenLoopStateExact` $= 14$).

## Source correspondence

- `SE4MPC.tex`, Lemma 3 (`\label{lemmaSets}`,
  `\eqref{lemma2Ineq}`, line 498): `errata_lemmaSets_direction_counterexample`.
- `SE4MPC.tex`, `\eqref{covx'}` (line 463):
  `errata_covX'_transpose_counterexample`.
- `SE4MPC.tex`, `\eqref{covx''}` (line 467):
  `errata_covX''_crossTerm_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2303_00873

section PrivateRademacher

private noncomputable def radMeasure (ι : Type*) : Measure (ι → Bool) :=
  Measure.infinitePi fun _ : ι ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private lemma radMeasure_isProb (ι : Type*) : IsProbabilityMeasure (radMeasure ι) := by
  unfold radMeasure
  infer_instance

private def radVal (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma radVal_measurable : Measurable radVal :=
  Measurable.of_discrete

private def rad {ι : Type*} (ω : ι → Bool) (r : ι) : ℝ :=
  radVal (ω r)

private lemma rad_measurable {ι : Type*} (r : ι) :
    Measurable (fun ω : ι → Bool ↦ rad ω r) :=
  radVal_measurable.comp (measurable_pi_apply r)

private lemma rad_memLp {ι : Type*} (r : ι) :
    MemLp (fun ω : ι → Bool ↦ rad ω r) 2 (radMeasure ι) := by
  have := radMeasure_isProb ι
  refine MemLp.of_bound (rad_measurable r).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  dsimp only [rad, radVal]
  cases ω r <;> norm_num

private lemma rad_mean {ι : Type*} (r : ι) :
    ∫ ω : ι → Bool, rad ω r ∂(radMeasure ι) = 0 := by
  have hmap : Measure.map (fun ω : ι → Bool ↦ ω r) (radMeasure ι) =
      bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ :=
    Measure.infinitePi_map_eval _ r
  have heq : (fun ω : ι → Bool ↦ rad ω r) = fun ω ↦ radVal (ω r) := rfl
  rw [heq, ← integral_map (measurable_pi_apply r).aemeasurable
    radVal_measurable.aestronglyMeasurable, hmap, integral_bernoulliMeasure]
  simp [radVal]
  norm_num

private lemma rad_sq_eq_one {ι : Type*} (r : ι) (ω : ι → Bool) : (rad ω r) ^ 2 = 1 := by
  dsimp only [rad, radVal]
  cases ω r <;> norm_num

private lemma rad_iIndepFun (ι : Type*) :
    iIndepFun (fun r (ω : ι → Bool) ↦ rad ω r) (radMeasure ι) :=
  iIndepFun_infinitePi fun _ : ι ↦ radVal_measurable

private lemma rad_prod_mean {ι : Type*} {r₁ r₂ : ι} (hne : r₁ ≠ r₂) :
    ∫ ω : ι → Bool, rad ω r₁ * rad ω r₂ ∂(radMeasure ι) = 0 := by
  have hind : IndepFun (fun ω : ι → Bool ↦ rad ω r₁) (fun ω ↦ rad ω r₂) (radMeasure ι) :=
    (rad_iIndepFun ι).indepFun hne
  rw [hind.integral_fun_mul_eq_mul_integral (rad_measurable r₁).aestronglyMeasurable
    (rad_measurable r₂).aestronglyMeasurable]
  simp [rad_mean]

private lemma radVec1_memLp {ι : Type*} (r : ι) :
    MemLp (fun (ω : ι → Bool) (_ : Fin 1) ↦ rad ω r) 2 (radMeasure ι) := by
  have := radMeasure_isProb ι
  refine MemLp.of_bound
    (Measurable.of_eval fun _ ↦ rad_measurable r).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro _
  dsimp only [rad, radVal]
  cases ω r <;> norm_num

private lemma radVec1_integral {ι : Type*} (r : ι) :
    ∫ ω : ι → Bool, (fun _ : Fin 1 ↦ rad ω r) ∂(radMeasure ι) = 0 := by
  have := radMeasure_isProb ι
  ext i
  change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i)
    (∫ ω : ι → Bool, (fun _ : Fin 1 ↦ rad ω r) ∂(radMeasure ι)) = 0
  rw [← (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i).integral_comp_comm
    ((radVec1_memLp r).integrable one_le_two)]
  exact rad_mean r

private lemma radVec1_dot_memLp {ι : Type*} (r : ι) (c : Fin 1 → ℝ) :
    MemLp (fun ω : ι → Bool ↦ c ⬝ᵥ fun _ : Fin 1 ↦ rad ω r) 2 (radMeasure ι) := by
  have hrew : (fun ω : ι → Bool ↦ c ⬝ᵥ fun _ : Fin 1 ↦ rad ω r) =
      fun ω ↦ c 0 * rad ω r := by
    funext ω; simp [dotProduct]
  rw [hrew]
  exact (rad_memLp r).const_mul (c 0)

private lemma radVec1_dot_sq_integral {ι : Type*} (r : ι) (c : Fin 1 → ℝ) :
    ∫ ω : ι → Bool, (c ⬝ᵥ fun _ : Fin 1 ↦ rad ω r) ^ 2 ∂(radMeasure ι) =
      c ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ c) := by
  have := radMeasure_isProb ι
  have hrew : (fun ω : ι → Bool ↦ (c ⬝ᵥ fun _ : Fin 1 ↦ rad ω r) ^ 2) =
      fun _ ↦ c 0 * c 0 := by
    funext ω
    calc
      (c ⬝ᵥ fun _ : Fin 1 ↦ rad ω r) ^ 2 = (c 0 * rad ω r) ^ 2 := by simp [dotProduct]
      _ = c 0 * c 0 * (rad ω r) ^ 2 := by ring
      _ = c 0 * c 0 := by rw [rad_sq_eq_one r ω, mul_one]
  rw [hrew, integral_const, probReal_univ, one_smul]
  simp [dotProduct, Matrix.mulVec]

private def rad3Slice (i : Fin 3) (ω : (Fin 3 × ℕ) → Bool) : ℕ → Bool :=
  fun s ↦ ω (i, s)

private lemma rad3Slice_measurable (i : Fin 3) : Measurable (rad3Slice i) :=
  Measurable.of_eval fun s ↦ measurable_pi_apply (i, s)

private lemma rad3Slice_law (i : Fin 3) :
    Measure.map (rad3Slice i) (radMeasure (Fin 3 × ℕ)) = radMeasure ℕ :=
  Measure.map_infinitePi_infinitePi_of_inj (f := fun s : ℕ ↦ (i, s))
    fun _ _ h ↦ by simpa using h

private lemma rad3Slice_iIndepFun :
    iIndepFun rad3Slice (radMeasure (Fin 3 × ℕ)) := by
  have := radMeasure_isProb (Fin 3 × ℕ)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map rad3Slice_measurable]
  simp_rw [rad3Slice_law]
  have hcurry : (fun (ω : (Fin 3 × ℕ) → Bool) (i : Fin 3) ↦ rad3Slice i ω) =
      ⇑(MeasurableEquiv.curry (Fin 3) ℕ Bool) := rfl
  have hpi := Measure.infinitePi_map_curry (ι := Fin 3) (κ := ℕ) (X := Bool)
    fun _ _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  rw [hcurry]
  dsimp only [radMeasure]
  rw [hpi]

private lemma rad3_x0_w_indep :
    IndepFun (fun ω : (Fin 3 × ℕ) → Bool ↦ fun _ : Fin 1 ↦ rad ω (0, 0))
      (fun ω ↦ (fun s (_ : Fin 1) ↦ rad ω (1, s), fun s (_ : Fin 1) ↦ rad ω (2, s)))
      (radMeasure (Fin 3 × ℕ)) := by
  have h12 : IndepFun (fun ω ↦ (rad3Slice 1 ω, rad3Slice 2 ω)) (rad3Slice 0)
      (radMeasure (Fin 3 × ℕ)) :=
    rad3Slice_iIndepFun.indepFun_prodMk rad3Slice_measurable 1 2 0 (by decide) (by decide)
  have hf : Measurable (fun g : ℕ → Bool ↦ fun _ : Fin 1 ↦ radVal (g 0)) :=
    Measurable.of_eval fun _ ↦ radVal_measurable.comp (measurable_pi_apply 0)
  have hg : Measurable (fun g : ℕ → Bool ↦ fun s (_ : Fin 1) ↦ radVal (g s)) :=
    Measurable.of_eval fun s ↦ Measurable.of_eval fun _ ↦
      radVal_measurable.comp (measurable_pi_apply s)
  exact h12.symm.comp hf (hg.prodMap hg)

private lemma rad3_w_indep :
    IndepFun (fun (ω : (Fin 3 × ℕ) → Bool) (s : ℕ) (_ : Fin 1) ↦ rad ω (1, s))
      (fun ω s (_ : Fin 1) ↦ rad ω (2, s)) (radMeasure (Fin 3 × ℕ)) := by
  have h12 : IndepFun (rad3Slice 1) (rad3Slice 2) (radMeasure (Fin 3 × ℕ)) :=
    rad3Slice_iIndepFun.indepFun (by decide)
  have hg : Measurable (fun g : ℕ → Bool ↦ fun s (_ : Fin 1) ↦ radVal (g s)) :=
    Measurable.of_eval fun s ↦ Measurable.of_eval fun _ ↦
      radVal_measurable.comp (measurable_pi_apply s)
  exact h12.comp hg hg

private lemma rad3_w_iIndepFun (i : Fin 3) :
    iIndepFun (fun (s : ℕ) (ω : (Fin 3 × ℕ) → Bool) (_ : Fin 1) ↦ rad ω (i, s))
      (radMeasure (Fin 3 × ℕ)) :=
  ((rad_iIndepFun (Fin 3 × ℕ)).precomp (g := fun s : ℕ ↦ (i, s))
    fun _ _ h ↦ by simpa using h).comp (fun _ r _ ↦ r)
    (fun _ ↦ Measurable.of_eval fun _ ↦ measurable_id)

private lemma rad3_w_map_eq (i : Fin 3) (s₁ s₂ : ℕ) :
    Measure.map (fun (ω : (Fin 3 × ℕ) → Bool) (_ : Fin 1) ↦ rad ω (i, s₁))
        (radMeasure (Fin 3 × ℕ)) =
      Measure.map (fun (ω : (Fin 3 × ℕ) → Bool) (_ : Fin 1) ↦ rad ω (i, s₂))
        (radMeasure (Fin 3 × ℕ)) := by
  let f : Bool → Fin 1 → ℝ := fun b _ ↦ radVal b
  have hf : Measurable f := Measurable.of_eval fun _ ↦ radVal_measurable
  have h1 : (fun (ω : (Fin 3 × ℕ) → Bool) (_ : Fin 1) ↦ rad ω (i, s₁)) =
      f ∘ fun ω ↦ ω (i, s₁) := rfl
  have h2 : (fun (ω : (Fin 3 × ℕ) → Bool) (_ : Fin 1) ↦ rad ω (i, s₂)) =
      f ∘ fun ω ↦ ω (i, s₂) := rfl
  rw [h1, h2, ← Measure.map_map hf (measurable_pi_apply _),
    ← Measure.map_map hf (measurable_pi_apply _), radMeasure,
    Measure.infinitePi_map_eval _ (i, s₁), Measure.infinitePi_map_eval _ (i, s₂)]

private lemma rad3_w_process_map_eq :
    Measure.map (fun (ω : (Fin 3 × ℕ) → Bool) (s : ℕ) (_ : Fin 1) ↦ rad ω (1, s))
        (radMeasure (Fin 3 × ℕ)) =
      Measure.map (fun (ω : (Fin 3 × ℕ) → Bool) (s : ℕ) (_ : Fin 1) ↦ rad ω (2, s))
        (radMeasure (Fin 3 × ℕ)) := by
  let f : (ℕ → Bool) → ℕ → Fin 1 → ℝ := fun g s _ ↦ radVal (g s)
  have hf : Measurable f := Measurable.of_eval fun s ↦
    Measurable.of_eval fun _ ↦ radVal_measurable.comp (measurable_pi_apply s)
  have h1 : (fun (ω : (Fin 3 × ℕ) → Bool) (s : ℕ) (_ : Fin 1) ↦ rad ω (1, s)) =
      f ∘ rad3Slice 1 := rfl
  have h2 : (fun (ω : (Fin 3 × ℕ) → Bool) (s : ℕ) (_ : Fin 1) ↦ rad ω (2, s)) =
      f ∘ rad3Slice 2 := rfl
  rw [h1, h2, ← Measure.map_map hf (rad3Slice_measurable 1),
    ← Measure.map_map hf (rad3Slice_measurable 2), rad3Slice_law 1, rad3Slice_law 2]

private lemma rad3_errClosed_mul_rad_integral (F G K : Matrix (Fin 1) (Fin 1) ℝ)
    (x₀' : Fin 1 → ℝ) (k : ℕ) (a b : Fin 1 → ℝ) {i_rhs : Fin 3}
    (hdisj : ∀ p ∈ Finset.range k, (1, k - 1 - p) ≠ (i_rhs, k)) :
    ∫ ω : (Fin 3 × ℕ) → Bool,
      (a ⬝ᵥ errClosedLoopState F G K x₀' (fun s _ ↦ rad ω (1, s)) k) *
        (b ⬝ᵥ fun _ : Fin 1 ↦ rad ω (i_rhs, k)) ∂(radMeasure (Fin 3 × ℕ)) = 0 := by
  have := radMeasure_isProb (Fin 3 × ℕ)
  let c : ℕ → ℝ := fun p ↦ a 0 * ((closedLoopMatrix F G K) ^ p) 0 0 * b 0
  have hrew :
      (fun ω : (Fin 3 × ℕ) → Bool ↦
        (a ⬝ᵥ errClosedLoopState F G K x₀' (fun s _ ↦ rad ω (1, s)) k) *
          (b ⬝ᵥ fun _ : Fin 1 ↦ rad ω (i_rhs, k))) =
      fun ω ↦ ∑ p ∈ Finset.range k, c p * (rad ω (1, k - 1 - p) * rad ω (i_rhs, k)) := by
    funext ω
    rw [errClosedLoopState_eq]
    simp only [c, dotProduct, Fin.sum_univ_one, Finset.sum_apply, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hrew, integral_finsetSum (Finset.range k)
    (f := fun p ω ↦ c p * (rad ω (1, k - 1 - p) * rad ω (i_rhs, k)))
    fun p _ ↦ ((rad_memLp (1, k - 1 - p)).integrable_mul
      (rad_memLp (i_rhs, k))).const_mul (c p)]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [integral_const_mul, rad_prod_mean (hdisj p hp), mul_zero]

private lemma rad3_errOpen_mul_rad_integral (F G K : Matrix (Fin 1) (Fin 1) ℝ)
    (xHat₀ x₀' : Fin 1 → ℝ) (k : ℕ) (a b : Fin 1 → ℝ) {i_rhs : Fin 3}
    (h0 : ((0 : Fin 3), 0) ≠ (i_rhs, k))
    (h1 : ∀ h ∈ Finset.range k, ∀ p ∈ Finset.range (k - 1 - h),
      ((1 : Fin 3), k - 2 - h - p) ≠ (i_rhs, k))
    (h2 : ∀ j ∈ Finset.range k, ((2 : Fin 3), k - 1 - j) ≠ (i_rhs, k)) :
    ∫ ω : (Fin 3 × ℕ) → Bool,
      (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (fun _ ↦ rad ω (0, 0))
        (fun s _ ↦ rad ω (1, s)) (fun s _ ↦ rad ω (2, s)) k) *
        (b ⬝ᵥ fun _ : Fin 1 ↦ rad ω (i_rhs, k)) ∂(radMeasure (Fin 3 × ℕ)) = 0 := by
  have := radMeasure_isProb (Fin 3 × ℕ)
  let c0 : ℝ := a 0 * (F ^ k) 0 0 * b 0
  let d0 : ℝ := a 0 * (F ^ k) 0 0 * xHat₀ 0 * b 0
  let c2 : ℕ → ℝ := fun j ↦ a 0 * (F ^ j) 0 0 * b 0
  let c1 : ℕ → ℕ → ℝ := fun h p ↦
    a 0 * (F ^ h) 0 0 * G 0 0 * K 0 0 * ((closedLoopMatrix F G K) ^ p) 0 0 * b 0
  let t0 : ((Fin 3 × ℕ) → Bool) → ℝ := fun ω ↦
    c0 * (rad ω (0, 0) * rad ω (i_rhs, k)) - d0 * rad ω (i_rhs, k)
  let t2 : ((Fin 3 × ℕ) → Bool) → ℝ := fun ω ↦
    ∑ j ∈ Finset.range k, c2 j * (rad ω (2, k - 1 - j) * rad ω (i_rhs, k))
  let t1 : ((Fin 3 × ℕ) → Bool) → ℝ := fun ω ↦
    ∑ h ∈ Finset.range k, ∑ p ∈ Finset.range (k - 1 - h),
      c1 h p * (rad ω (1, k - 2 - h - p) * rad ω (i_rhs, k))
  have hrew :
      (fun ω : (Fin 3 × ℕ) → Bool ↦
        (a ⬝ᵥ errOpenLoopState F G K xHat₀ x₀' (fun _ ↦ rad ω (0, 0))
          (fun s _ ↦ rad ω (1, s)) (fun s _ ↦ rad ω (2, s)) k) *
          (b ⬝ᵥ fun _ : Fin 1 ↦ rad ω (i_rhs, k))) =
      fun ω ↦ (t0 ω + t2 ω) + t1 ω := by
    funext ω
    rw [errOpenLoopState_eq]
    simp only [t0, t2, t1, c0, d0, c2, c1, dotProduct, Fin.sum_univ_one, Pi.add_apply,
      Pi.sub_apply, Finset.sum_apply, Matrix.mulVec, mul_add, add_mul, Finset.mul_sum,
      Finset.sum_mul]
    have hs2 :
        (∑ x ∈ Finset.range k,
          a 0 * ((F ^ x) 0 0 * rad ω (2, k - 1 - x)) * (b 0 * rad ω (i_rhs, k))) =
          ∑ j ∈ Finset.range k,
            a 0 * (F ^ j) 0 0 * b 0 * (rad ω (2, k - 1 - j) * rad ω (i_rhs, k)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hs1 :
        (∑ x ∈ Finset.range k, ∑ x_1 ∈ Finset.range (k - 1 - x),
          a 0 * ((F ^ x) 0 0 * (G 0 0 * (K 0 0 *
            (((closedLoopMatrix F G K) ^ x_1) 0 0 * rad ω (1, k - 2 - x - x_1))))) *
            (b 0 * rad ω (i_rhs, k))) =
          ∑ h ∈ Finset.range k, ∑ p ∈ Finset.range (k - 1 - h),
            a 0 * (F ^ h) 0 0 * G 0 0 * K 0 0 * ((closedLoopMatrix F G K) ^ p) 0 0 * b 0 *
              (rad ω (1, k - 2 - h - p) * rad ω (i_rhs, k)) :=
      Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hs2, hs1]
    ring
  have hi0 : Integrable t0 (radMeasure (Fin 3 × ℕ)) :=
    (((rad_memLp (0, 0)).integrable_mul (rad_memLp (i_rhs, k))).const_mul c0).sub
      (((rad_memLp (i_rhs, k)).integrable one_le_two).const_mul d0)
  have hi2 : Integrable t2 (radMeasure (Fin 3 × ℕ)) :=
    integrable_finsetSum _ fun j _ ↦
      ((rad_memLp (2, k - 1 - j)).integrable_mul (rad_memLp (i_rhs, k))).const_mul (c2 j)
  have hi1 : Integrable t1 (radMeasure (Fin 3 × ℕ)) :=
    integrable_finsetSum _ fun h _ ↦ integrable_finsetSum _ fun p _ ↦
      ((rad_memLp (1, k - 2 - h - p)).integrable_mul (rad_memLp (i_rhs, k))).const_mul (c1 h p)
  have ht0 : ∫ ω, t0 ω ∂(radMeasure (Fin 3 × ℕ)) = 0 := by
    rw [integral_sub
        (f := fun ω ↦ c0 * (rad ω (0, 0) * rad ω (i_rhs, k)))
        (g := fun ω ↦ d0 * rad ω (i_rhs, k))
        (((rad_memLp (0, 0)).integrable_mul (rad_memLp (i_rhs, k))).const_mul c0)
        (((rad_memLp (i_rhs, k)).integrable one_le_two).const_mul d0),
      integral_const_mul, integral_const_mul, rad_prod_mean h0, rad_mean (i_rhs, k),
      mul_zero, mul_zero, sub_zero]
  have ht2 : ∫ ω, t2 ω ∂(radMeasure (Fin 3 × ℕ)) = 0 := by
    rw [integral_finsetSum (Finset.range k)
      (f := fun j ω ↦ c2 j * (rad ω (2, k - 1 - j) * rad ω (i_rhs, k)))
      fun j _ ↦ ((rad_memLp (2, k - 1 - j)).integrable_mul
        (rad_memLp (i_rhs, k))).const_mul (c2 j)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [integral_const_mul, rad_prod_mean (h2 j hj), mul_zero]
  have ht1 : ∫ ω, t1 ω ∂(radMeasure (Fin 3 × ℕ)) = 0 := by
    rw [integral_finsetSum (Finset.range k)
      (f := fun h ω ↦ ∑ p ∈ Finset.range (k - 1 - h),
        c1 h p * (rad ω (1, k - 2 - h - p) * rad ω (i_rhs, k)))
      fun h _ ↦ integrable_finsetSum _ fun p _ ↦
        ((rad_memLp (1, k - 2 - h - p)).integrable_mul (rad_memLp (i_rhs, k))).const_mul _]
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    rw [integral_finsetSum (Finset.range (k - 1 - h))
      (f := fun p ω ↦ c1 h p * (rad ω (1, k - 2 - h - p) * rad ω (i_rhs, k)))
      fun p _ ↦ ((rad_memLp (1, k - 2 - h - p)).integrable_mul
        (rad_memLp (i_rhs, k))).const_mul (c1 h p)]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [integral_const_mul, rad_prod_mean (h1 h hh p hp), mul_zero]
  rw [hrew, integral_add (f := fun ω ↦ t0 ω + t2 ω) (g := t1) (hi0.add hi2) hi1,
    integral_add (f := t0) (g := t2) hi0 hi2, ht0, ht2, ht1, add_zero, add_zero]

private lemma rad3_w_uncorr (s : ℕ) (a b : Fin 1 → ℝ) :
    ∫ ω : (Fin 3 × ℕ) → Bool,
      (a ⬝ᵥ fun _ : Fin 1 ↦ rad ω (1, s)) * (b ⬝ᵥ fun _ : Fin 1 ↦ rad ω (2, s))
        ∂(radMeasure (Fin 3 × ℕ)) = 0 := by
  have hrew :
      (fun ω : (Fin 3 × ℕ) → Bool ↦
        (a ⬝ᵥ fun _ : Fin 1 ↦ rad ω (1, s)) * (b ⬝ᵥ fun _ : Fin 1 ↦ rad ω (2, s))) =
      fun ω ↦ (a 0 * b 0) * (rad ω (1, s) * rad ω (2, s)) := by
    funext ω; simp only [dotProduct, Fin.sum_univ_one]; ring
  rw [hrew, integral_const_mul, rad_prod_mean (fun h ↦ by cases h), mul_zero]

private lemma rad2_w_iIndepFun :
    iIndepFun (fun (s : ℕ) (ω : (Fin 2 × ℕ) → Bool) (i : Fin 2) ↦ rad ω (i, s))
      (radMeasure (Fin 2 × ℕ)) := by
  have := radMeasure_isProb (Fin 2 × ℕ)
  let m : ((Fin 2 × ℕ) → Bool) → ℕ → Fin 2 → Bool := fun ω s i ↦ ω (i, s)
  have hm_meas : ∀ s : ℕ, Measurable (fun ω : (Fin 2 × ℕ) → Bool ↦ m ω s) := fun s ↦
    Measurable.of_eval fun i ↦ measurable_pi_apply (i, s)
  have hlaw : ∀ s : ℕ, Measure.map (fun ω ↦ m ω s) (radMeasure (Fin 2 × ℕ)) =
      radMeasure (Fin 2) := fun s ↦
    Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin 2 ↦ (i, s))
      fun _ _ h ↦ by simpa using h
  have hind_bool : iIndepFun (fun s ω ↦ m ω s) (radMeasure (Fin 2 × ℕ)) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm_meas]
    simp_rw [hlaw]
    let e : (Fin 2 × ℕ) ≃ (ℕ × Fin 2) := Equiv.prodComm (Fin 2) ℕ
    let eqv : ((Fin 2 × ℕ) → Bool) ≃ᵐ (ℕ → Fin 2 → Bool) :=
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e).trans
        (MeasurableEquiv.curry ℕ (Fin 2) Bool)
    have hm_eq : (fun ω s ↦ m ω s) = ⇑eqv := by
      ext ω s i
      simp [eqv, m, e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hpi1 := Measure.infinitePi_map_piCongrLeft
      (fun _ : ℕ × Fin 2 ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) e
    have hpi2 := Measure.infinitePi_map_curry (ι := ℕ) (κ := Fin 2) (X := Bool)
      fun _ _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    rw [hm_eq, MeasurableEquiv.coe_trans, ← Measure.map_map (by fun_prop) (by fun_prop)]
    dsimp only [radMeasure]
    change Measure.map (⇑(MeasurableEquiv.curry ℕ (Fin 2) Bool))
        (Measure.map (⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e))
          (Measure.infinitePi fun p : Fin 2 × ℕ ↦
            bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)) = _
    rw [hpi1, hpi2]
  exact hind_bool.comp (fun _ g i ↦ radVal (g i))
    fun _ ↦ Measurable.of_eval fun i ↦ radVal_measurable.comp (measurable_pi_apply i)

private lemma rad2_w_map_eq (s₁ s₂ : ℕ) :
    Measure.map (fun (ω : (Fin 2 × ℕ) → Bool) (i : Fin 2) ↦ rad ω (i, s₁))
        (radMeasure (Fin 2 × ℕ)) =
      Measure.map (fun (ω : (Fin 2 × ℕ) → Bool) (i : Fin 2) ↦ rad ω (i, s₂))
        (radMeasure (Fin 2 × ℕ)) := by
  let f : (Fin 2 → Bool) → Fin 2 → ℝ := fun g i ↦ radVal (g i)
  have hf : Measurable f :=
    Measurable.of_eval fun i ↦ radVal_measurable.comp (measurable_pi_apply i)
  have h1 : (fun (ω : (Fin 2 × ℕ) → Bool) (i : Fin 2) ↦ rad ω (i, s₁)) =
      f ∘ fun ω i ↦ ω (i, s₁) := rfl
  have h2 : (fun (ω : (Fin 2 × ℕ) → Bool) (i : Fin 2) ↦ rad ω (i, s₂)) =
      f ∘ fun ω i ↦ ω (i, s₂) := rfl
  rw [h1, h2, ← Measure.map_map hf (Measurable.of_eval fun i ↦ measurable_pi_apply _),
    ← Measure.map_map hf (Measurable.of_eval fun i ↦ measurable_pi_apply _), radMeasure,
    Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin 2 ↦ (i, s₁))
      (fun _ _ h ↦ by simpa using h),
    Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin 2 ↦ (i, s₂))
      (fun _ _ h ↦ by simpa using h)]

private lemma rad2_w_memLp (s : ℕ) :
    MemLp (fun (ω : (Fin 2 × ℕ) → Bool) (i : Fin 2) ↦ rad ω (i, s)) 2
      (radMeasure (Fin 2 × ℕ)) := by
  have := radMeasure_isProb (Fin 2 × ℕ)
  refine MemLp.of_bound
    (Measurable.of_eval fun i ↦ rad_measurable (i, s)).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  dsimp only [rad, radVal]
  cases ω (i, s) <;> norm_num

private lemma rad2_w_integral (s : ℕ) :
    ∫ ω : (Fin 2 × ℕ) → Bool, (fun i : Fin 2 ↦ rad ω (i, s)) ∂(radMeasure (Fin 2 × ℕ)) = 0 := by
  have := radMeasure_isProb (Fin 2 × ℕ)
  ext i
  change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)
    (∫ ω : (Fin 2 × ℕ) → Bool, (fun i : Fin 2 ↦ rad ω (i, s)) ∂(radMeasure (Fin 2 × ℕ))) = 0
  rw [← (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).integral_comp_comm
    ((rad2_w_memLp s).integrable one_le_two)]
  exact rad_mean (i, s)

private lemma rad2_w_dot_memLp (s : ℕ) (c : Fin 2 → ℝ) :
    MemLp (fun ω : (Fin 2 × ℕ) → Bool ↦ c ⬝ᵥ fun i : Fin 2 ↦ rad ω (i, s)) 2
      (radMeasure (Fin 2 × ℕ)) := by
  have hrew : (fun ω : (Fin 2 × ℕ) → Bool ↦ c ⬝ᵥ fun i : Fin 2 ↦ rad ω (i, s)) =
      fun ω ↦ c 0 * rad ω (0, s) + c 1 * rad ω (1, s) := by
    funext ω; simp [dotProduct, Fin.sum_univ_two]
  rw [hrew]
  exact ((rad_memLp (0, s)).const_mul (c 0)).add ((rad_memLp (1, s)).const_mul (c 1))

private lemma rad2_w_dot_sq_integral (s : ℕ) (c : Fin 2 → ℝ) :
    ∫ ω : (Fin 2 × ℕ) → Bool, (c ⬝ᵥ fun i : Fin 2 ↦ rad ω (i, s)) ^ 2
        ∂(radMeasure (Fin 2 × ℕ)) =
      c ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ c) := by
  have := radMeasure_isProb (Fin 2 × ℕ)
  have hrew : (fun ω : (Fin 2 × ℕ) → Bool ↦ (c ⬝ᵥ fun i : Fin 2 ↦ rad ω (i, s)) ^ 2) =
      fun ω ↦ (c 0 * c 0 + c 1 * c 1) + 2 * c 0 * c 1 * (rad ω (0, s) * rad ω (1, s)) := by
    funext ω
    calc
      (c ⬝ᵥ fun i : Fin 2 ↦ rad ω (i, s)) ^ 2
        = (c 0 * rad ω (0, s) + c 1 * rad ω (1, s)) ^ 2 := by
          simp [dotProduct, Fin.sum_univ_two]
      _ = c 0 * c 0 * (rad ω (0, s)) ^ 2 + c 1 * c 1 * (rad ω (1, s)) ^ 2 +
            2 * c 0 * c 1 * (rad ω (0, s) * rad ω (1, s)) := by ring
      _ = (c 0 * c 0 + c 1 * c 1) + 2 * c 0 * c 1 * (rad ω (0, s) * rad ω (1, s)) := by
          rw [rad_sq_eq_one (0, s) ω, rad_sq_eq_one (1, s) ω]
          ring
  have hint2 : Integrable
      (fun ω : (Fin 2 × ℕ) → Bool ↦ 2 * c 0 * c 1 * (rad ω (0, s) * rad ω (1, s)))
      (radMeasure (Fin 2 × ℕ)) :=
    ((rad_memLp (0, s)).integrable_mul (rad_memLp (1, s))).const_mul _
  rw [hrew, integral_add (integrable_const _) hint2, integral_const, probReal_univ, one_smul,
    integral_const_mul, rad_prod_mean (fun h ↦ by cases h), mul_zero, add_zero]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private lemma rad2_errClosed_uncorr (F : Matrix (Fin 2) (Fin 2) ℝ) (G : Matrix (Fin 2) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin 2) ℝ) (x₀' : Fin 2 → ℝ) (k : ℕ) (a b : Fin 2 → ℝ) :
    ∫ ω : (Fin 2 × ℕ) → Bool,
      (a ⬝ᵥ errClosedLoopState F G K x₀' (fun s i ↦ rad ω (i, s)) k) *
        (b ⬝ᵥ fun i : Fin 2 ↦ rad ω (i, k)) ∂(radMeasure (Fin 2 × ℕ)) = 0 := by
  have := radMeasure_isProb (Fin 2 × ℕ)
  let c00 : ℕ → ℝ := fun p ↦ (a 0 * ((closedLoopMatrix F G K) ^ p) 0 0 +
    a 1 * ((closedLoopMatrix F G K) ^ p) 1 0) * b 0
  let c01 : ℕ → ℝ := fun p ↦ (a 0 * ((closedLoopMatrix F G K) ^ p) 0 0 +
    a 1 * ((closedLoopMatrix F G K) ^ p) 1 0) * b 1
  let c10 : ℕ → ℝ := fun p ↦ (a 0 * ((closedLoopMatrix F G K) ^ p) 0 1 +
    a 1 * ((closedLoopMatrix F G K) ^ p) 1 1) * b 0
  let c11 : ℕ → ℝ := fun p ↦ (a 0 * ((closedLoopMatrix F G K) ^ p) 0 1 +
    a 1 * ((closedLoopMatrix F G K) ^ p) 1 1) * b 1
  let term : ℕ → ((Fin 2 × ℕ) → Bool) → ℝ := fun p ω ↦
    ((c00 p * (rad ω (0, k - 1 - p) * rad ω (0, k)) +
      c01 p * (rad ω (0, k - 1 - p) * rad ω (1, k))) +
      c10 p * (rad ω (1, k - 1 - p) * rad ω (0, k))) +
      c11 p * (rad ω (1, k - 1 - p) * rad ω (1, k))
  have hrew :
      (fun ω : (Fin 2 × ℕ) → Bool ↦
        (a ⬝ᵥ errClosedLoopState F G K x₀' (fun s i ↦ rad ω (i, s)) k) *
          (b ⬝ᵥ fun i : Fin 2 ↦ rad ω (i, k))) =
      fun ω ↦ ∑ p ∈ Finset.range k, term p ω := by
    funext ω
    rw [errClosedLoopState_eq]
    simp only [dotProduct, Fin.sum_univ_two, Finset.sum_apply, Matrix.mulVec]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [term, c00, c01, c10, c11]
    ring
  have hint : ∀ p ∈ Finset.range k, Integrable (term p) (radMeasure (Fin 2 × ℕ)) := fun p _ ↦
    ((((((rad_memLp (0, k - 1 - p)).integrable_mul (rad_memLp (0, k))).const_mul _).add
      (((rad_memLp (0, k - 1 - p)).integrable_mul (rad_memLp (1, k))).const_mul _)).add
      (((rad_memLp (1, k - 1 - p)).integrable_mul (rad_memLp (0, k))).const_mul _)).add
      (((rad_memLp (1, k - 1 - p)).integrable_mul (rad_memLp (1, k))).const_mul _))
  rw [hrew, integral_finsetSum (Finset.range k) hint]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hne : ∀ j l : Fin 2, (j, k - 1 - p) ≠ (l, k) := fun j l h ↦ by
    have hs := congr_arg Prod.snd h
    simp only [Finset.mem_range] at hp
    omega
  have hi00 : Integrable (fun ω ↦ c00 p * (rad ω (0, k - 1 - p) * rad ω (0, k)))
      (radMeasure (Fin 2 × ℕ)) :=
    ((rad_memLp (0, k - 1 - p)).integrable_mul (rad_memLp (0, k))).const_mul _
  have hi01 : Integrable (fun ω ↦ c01 p * (rad ω (0, k - 1 - p) * rad ω (1, k)))
      (radMeasure (Fin 2 × ℕ)) :=
    ((rad_memLp (0, k - 1 - p)).integrable_mul (rad_memLp (1, k))).const_mul _
  have hi10 : Integrable (fun ω ↦ c10 p * (rad ω (1, k - 1 - p) * rad ω (0, k)))
      (radMeasure (Fin 2 × ℕ)) :=
    ((rad_memLp (1, k - 1 - p)).integrable_mul (rad_memLp (0, k))).const_mul _
  have hi11 : Integrable (fun ω ↦ c11 p * (rad ω (1, k - 1 - p) * rad ω (1, k)))
      (radMeasure (Fin 2 × ℕ)) :=
    ((rad_memLp (1, k - 1 - p)).integrable_mul (rad_memLp (1, k))).const_mul _
  dsimp only [term]
  rw [integral_add
      (f := fun ω ↦ (c00 p * (rad ω (0, k - 1 - p) * rad ω (0, k)) +
          c01 p * (rad ω (0, k - 1 - p) * rad ω (1, k))) +
        c10 p * (rad ω (1, k - 1 - p) * rad ω (0, k)))
      (g := fun ω ↦ c11 p * (rad ω (1, k - 1 - p) * rad ω (1, k)))
      ((hi00.add hi01).add hi10) hi11,
    integral_add
      (f := fun ω ↦ c00 p * (rad ω (0, k - 1 - p) * rad ω (0, k)) +
        c01 p * (rad ω (0, k - 1 - p) * rad ω (1, k)))
      (g := fun ω ↦ c10 p * (rad ω (1, k - 1 - p) * rad ω (0, k)))
      (hi00.add hi01) hi10,
    integral_add
      (f := fun ω ↦ c00 p * (rad ω (0, k - 1 - p) * rad ω (0, k)))
      (g := fun ω ↦ c01 p * (rad ω (0, k - 1 - p) * rad ω (1, k)))
      hi00 hi01,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    rad_prod_mean (hne 0 0), rad_prod_mean (hne 0 1), rad_prod_mean (hne 1 0),
    rad_prod_mean (hne 1 1)]
  ring

end PrivateRademacher

/-- **Counterexample to the reversed inequality direction in `lemmaSets`**: on the infinite
product probability space $\Omega = (\mathrm{Fin}\, 3 \times \mathbb{N}) \to \{0, 1\}$ with i.i.d.
uniform Rademacher coordinates driving $x''_0$, $\{w'_s\}$, and $\{w''_s\}$, taking $k = 1$,
$t = 1$, $\epsilon = 1/4$, $F = G = K = [1]$, $T = [1]$ ($\mathrm{rank}(T) = 1$), $\bar{x} = [10]$,
$\hat{x}''_0 = x'_0 = [0]$, $\Sigma_0 = [1] \succ 0$, and $\Sigma_w = [1] \succ 0$, all structural,
independence, positivity, rank, and tightened linear constraints hold
($T \hat{x}''_1 = 0 \le 10 - \sqrt{6}$ with $\Sigma''_1 = [2] \succ 0$), whereas
$x''_1 = x''_0 + w''_0 \in \{-2, 0, 2\}$ everywhere and thus
$\mathbb{P}(T x''_1 \le \bar{x}) = 1 > 3/4 = 1 - \epsilon / t$. -/
theorem errata_lemmaSets_direction_counterexample :
    let Ω := (Fin 3 × ℕ) → Bool
    let μ : Measure Ω := Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let k : ℕ := 1
    let t : ℕ := 1
    let ε : ℝ := (1 / 4 : ℝ)
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let cov0 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covW : Matrix (Fin 1) (Fin 1) ℝ := 1
    let xHat₀ : Fin 1 → ℝ := 0
    let x₀' : Fin 1 → ℝ := 0
    let T : Matrix (Fin t) (Fin 1) ℝ := 1
    let xBar : Fin t → ℝ := ![10]
    let radc : Ω → Fin 3 × ℕ → ℝ := fun ω r ↦ if ω r then 1 else -1
    let x₀'' : Ω → Fin 1 → ℝ := fun ω _ ↦ radc ω (0, 0)
    let w' : Ω → ℕ → Fin 1 → ℝ := fun ω s _ ↦ radc ω (1, s)
    let w'' : Ω → ℕ → Fin 1 → ℝ := fun ω s _ ↦ radc ω (2, s)
    IsProbabilityMeasure μ ∧
      0 < t ∧ 0 < ε ∧ ε < 1 ∧ ε < (t : ℝ) ∧ T.rank = t ∧
      cov0.PosDef ∧ covW.PosDef ∧ (covOpenLoopState F G K cov0 covW k).PosDef ∧
      iIndepFun (fun r ω ↦ radc ω r) μ ∧
      IndepFun x₀'' (fun ω ↦ (w' ω, w'' ω)) μ ∧ IndepFun w' w'' μ ∧
      iIndepFun (fun s ω ↦ w' ω s) μ ∧
      (∀ s₁ s₂ : ℕ, Measure.map (fun ω ↦ w' ω s₁) μ = Measure.map (fun ω ↦ w' ω s₂) μ) ∧
      iIndepFun (fun s ω ↦ w'' ω s) μ ∧
      (∀ s₁ s₂ : ℕ, Measure.map (fun ω ↦ w'' ω s₁) μ = Measure.map (fun ω ↦ w'' ω s₂) μ) ∧
      Measure.map w' μ = Measure.map w'' μ ∧
      ∫ ω, x₀'' ω ∂μ = xHat₀ ∧
      (∀ c : Fin 1 → ℝ, ∫ ω, (c ⬝ᵥ (x₀'' ω - xHat₀)) ^ 2 ∂μ = c ⬝ᵥ (cov0 *ᵥ c)) ∧
      (∀ s, ∫ ω, w' ω s ∂μ = 0) ∧
      (∀ s, ∫ ω, w'' ω s ∂μ = 0) ∧
      (∀ (s : ℕ) (c : Fin 1 → ℝ), ∫ ω, (c ⬝ᵥ w' ω s) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c)) ∧
      (∀ (s : ℕ) (c : Fin 1 → ℝ), ∫ ω, (c ⬝ᵥ w'' ω s) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c)) ∧
      ∫ ω, openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k ∂μ = meanOpenLoopState F G K xHat₀ x₀' k ∧
      (∀ j : Fin t,
        variance (fun ω ↦ (T *ᵥ openLoopState (linearDynamics F G)
          (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
          (x₀'' ω) (w'' ω) k) j) μ =
        (T * covOpenLoopState F G K cov0 covW k * Tᵀ) j j) ∧
      polyhedralStateTightened T xBar ε (meanOpenLoopState F G K xHat₀ x₀' k)
        (covOpenLoopState F G K cov0 covW k) ∧
      ¬ (∀ j : Fin t,
        μ.real {ω | (T *ᵥ openLoopState (linearDynamics F G)
          (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
          (x₀'' ω) (w'' ω) k) j ≤ xBar j} ≤ 1 - ε / (t : ℝ)) := by
  intro Ω μ k t ε F G K cov0 covW xHat₀ x₀' T xBar radc x₀'' w' w''
  change IsProbabilityMeasure (radMeasure (Fin 3 × ℕ)) ∧ _
  have := radMeasure_isProb (Fin 3 × ℕ)
  have hcov1_pd : (covOpenLoopState F G K cov0 covW k).PosDef := by
    have hcov1_eq :
        covOpenLoopState F G K cov0 covW k = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [k, F, cov0, covW]
      norm_num
    rw [hcov1_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hmean1 :
      ∫ ω, openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k ∂(radMeasure (Fin 3 × ℕ)) = meanOpenLoopState F G K xHat₀ x₀' k :=
    integral_openLoopState_eq_mean (radMeasure (Fin 3 × ℕ)) F G K xHat₀ x₀' x₀'' w' w''
      ((radVec1_memLp ((0 : Fin 3), 0)).integrable one_le_two)
      (fun s ↦ (radVec1_memLp ((1 : Fin 3), s)).integrable one_le_two)
      (fun s ↦ (radVec1_memLp ((2 : Fin 3), s)).integrable one_le_two)
      (radVec1_integral ((0 : Fin 3), 0)) (fun s ↦ radVec1_integral ((1 : Fin 3), s))
      (fun s ↦ radVec1_integral ((2 : Fin 3), s)) k
  have hvar1 : ∀ j : Fin t,
      variance (fun ω ↦ (T *ᵥ openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k) j) (radMeasure (Fin 3 × ℕ)) =
        (T * covOpenLoopState F G K cov0 covW k * Tᵀ) j j := by
    intro j
    have hrow : (fun ω ↦ (T *ᵥ openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k) j) =
        fun ω ↦ T j ⬝ᵥ openLoopState (linearDynamics F G)
          (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
          (x₀'' ω) (w'' ω) k := by
      funext ω; rfl
    have hdiag : (T * covOpenLoopState F G K cov0 covW k * Tᵀ) j j =
        T j ⬝ᵥ (covOpenLoopState F G K cov0 covW k *ᵥ T j) := by
      have hj : j = 0 := Fin.ext (by dsimp only [t] at *; omega)
      rw [hj]
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, mul_assoc]
    rw [hrow, hdiag]
    refine variance_dotProduct_openLoopState_eq (radMeasure (Fin 3 × ℕ)) F G K cov0
      Matrix.isSymm_one xHat₀ x₀' x₀'' w' w''
      ((radVec1_memLp ((0 : Fin 3), 0)).integrable one_le_two)
      (fun s ↦ (radVec1_memLp ((1 : Fin 3), s)).integrable one_le_two)
      (fun s ↦ (radVec1_memLp ((2 : Fin 3), s)).integrable one_le_two)
      (radVec1_integral ((0 : Fin 3), 0)) (fun s ↦ radVec1_integral ((1 : Fin 3), s))
      (fun s ↦ radVec1_integral ((2 : Fin 3), s))
      (fun c ↦ by simpa [xHat₀, x₀'', radc, rad, radVal] using radVec1_dot_memLp ((0 : Fin 3), 0) c)
      (fun c ↦ by
        simpa [cov0, xHat₀, x₀'', radc, rad, radVal] using
          radVec1_dot_sq_integral ((0 : Fin 3), 0) c)
      (fun s c ↦ radVec1_dot_memLp ((1 : Fin 3), s) c)
      (fun s c ↦ radVec1_dot_sq_integral ((1 : Fin 3), s) c)
      (fun s c ↦ radVec1_dot_memLp ((2 : Fin 3), s) c)
      (fun s c ↦ radVec1_dot_sq_integral ((2 : Fin 3), s) c)
      (fun s a b ↦ rad3_errClosed_mul_rad_integral F G K x₀' s a b fun p hp h ↦ by
        have hs := congr_arg Prod.snd h; simp only [Finset.mem_range] at hp; omega)
      (fun s a b ↦ rad3_errOpen_mul_rad_integral F G K xHat₀ x₀' s a b
        (fun h ↦ by cases h)
        (fun h hh p hp heq ↦ by
          have hs := congr_arg Prod.snd heq; simp only [Finset.mem_range] at hh hp; omega)
        (fun j _ h ↦ by cases h))
      (fun s a b ↦ rad3_errOpen_mul_rad_integral F G K xHat₀ x₀' s a b
        (fun h ↦ by cases h)
        (fun _ _ _ _ h ↦ by cases h)
        (fun j hj h ↦ by
          have hs := congr_arg Prod.snd h; simp only [Finset.mem_range] at hj; omega))
      (fun s a b ↦ rad3_errClosed_mul_rad_integral F G K x₀' s a b fun _ _ h ↦ by cases h)
      (fun s a b ↦ rad3_w_uncorr s a b) (by norm_num [k]) (T j)
  have htight : polyhedralStateTightened T xBar ε (meanOpenLoopState F G K xHat₀ x₀' k)
      (covOpenLoopState F G K cov0 covW k) := by
    rw [polyhedralStateTightened_def]
    intro j
    have hj : j = 0 := Fin.ext (by dsimp only [t] at *; omega)
    rw [hj]
    have hm : (T *ᵥ meanOpenLoopState F G K xHat₀ x₀' k) 0 = 0 := by
      simp [k, T, meanOpenLoopState_def, xHat₀, x₀']
    have hcov_diag : (T * covOpenLoopState F G K cov0 covW k * Tᵀ) 0 0 = 2 := by
      simp [k, T, F, cov0, covW]
      norm_num
    have hsqrt : Real.sqrt (((1 : ℝ) - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) * Real.sqrt 2 ≤ 3 := by
      rw [← Real.sqrt_mul (by norm_num), Real.sqrt_le_left (by norm_num)]
      norm_num
    rw [hm, hcov_diag]
    dsimp only [t, ε, xBar]
    rw [Nat.cast_one, Matrix.cons_val_zero]
    linarith
  have hviol : ¬ (∀ j : Fin t,
      (radMeasure (Fin 3 × ℕ)).real {ω | (T *ᵥ openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k) j ≤ xBar j} ≤ 1 - ε / (t : ℝ)) := by
    intro h
    have h0 := h 0
    have hset : {ω : Ω | (T *ᵥ openLoopState (linearDynamics F G)
        (fun s ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) s)
        (x₀'' ω) (w'' ω) k) 0 ≤ xBar 0} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, k, T, F, G, K, x₀', xBar,
        openLoopState_succ, openLoopState_zero, closedLoopState_zero, linearDynamics_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.one_apply_eq, Matrix.cons_val_zero,
        Pi.add_apply, Pi.zero_apply, x₀'', w'']
      have h1 : radc ω (0, 0) ≤ 1 := by dsimp [radc]; cases ω (0, 0) <;> norm_num
      have h2 : radc ω (2, 0) ≤ 1 := by dsimp [radc]; cases ω (2, 0) <;> norm_num
      linarith
    rw [hset, probReal_univ] at h0
    dsimp only [t, ε] at h0
    norm_num at h0
  have hvar0 : ∀ c : Fin 1 → ℝ, ∫ ω, (c ⬝ᵥ (x₀'' ω - xHat₀)) ^ 2 ∂μ = c ⬝ᵥ (cov0 *ᵥ c) := by
    intro c
    change ∫ ω, (c ⬝ᵥ (x₀'' ω - xHat₀)) ^ 2 ∂(radMeasure (Fin 3 × ℕ)) = c ⬝ᵥ (cov0 *ᵥ c)
    simpa [cov0, xHat₀, x₀'', radc, rad, radVal] using radVec1_dot_sq_integral ((0 : Fin 3), 0) c
  refine ⟨radMeasure_isProb _, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [T, Matrix.rank_one, t], Matrix.PosDef.one, Matrix.PosDef.one, hcov1_pd,
    rad_iIndepFun _, rad3_x0_w_indep, rad3_w_indep, rad3_w_iIndepFun 1, rad3_w_map_eq 1,
    rad3_w_iIndepFun 2, rad3_w_map_eq 2, rad3_w_process_map_eq, radVec1_integral ((0 : Fin 3), 0),
    hvar0, fun s ↦ radVec1_integral ((1 : Fin 3), s), fun s ↦ radVec1_integral ((2 : Fin 3), s),
    fun s c ↦ radVec1_dot_sq_integral ((1 : Fin 3), s) c,
    fun s c ↦ radVec1_dot_sq_integral ((2 : Fin 3), s) c, hmean1, hvar1, htight, hviol⟩

/-- **Counterexample to the missing transpose in the closed-loop covariance recursion**:
on $\Omega = (\mathrm{Fin}\, 2 \times \mathbb{N}) \to \{0, 1\}$ with i.i.d. uniform Rademacher noise
$\{w'_t\}$ of covariance $\Sigma_w = I_2 \succ 0$ and non-symmetric dynamics
$F = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, $G = 0$, $K = 0$, $x'_0 = 0$,
the printed formula $(F + G K)\Sigma'_1(F + G K) + \Sigma_w = I_2$ disagrees with
$\Sigma'_2 = (F + G K)\Sigma'_1(F + G K)^T + \Sigma_w = \mathrm{diag}(2, 1)$, and at
$c = (1, 0)^T$ we have $\mathrm{Var}(c^T x'_2) = 2 = c^T \Sigma'_2 c$ whereas
$c^T ((F + G K)\Sigma'_1(F + G K) + \Sigma_w) c = 1$. -/
theorem errata_covX'_transpose_counterexample :
    let Ω := (Fin 2 × ℕ) → Bool
    let μ : Measure Ω := Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let G : Matrix (Fin 2) (Fin 1) ℝ := 0
    let K : Matrix (Fin 1) (Fin 2) ℝ := 0
    let covW : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x₀' : Fin 2 → ℝ := 0
    let w' : Ω → ℕ → Fin 2 → ℝ := fun ω s i ↦ if ω (i, s) then 1 else -1
    let printed : Matrix (Fin 2) (Fin 2) ℝ :=
      (F + G * K) * covClosedLoopState F G K covW 1 * (F + G * K) + covW
    let x2 : Ω → Fin 2 → ℝ :=
      fun ω ↦ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) 2
    IsProbabilityMeasure μ ∧
      covW.PosDef ∧
      iIndepFun (fun s ω ↦ w' ω s) μ ∧
      (∀ s₁ s₂ : ℕ, Measure.map (fun ω ↦ w' ω s₁) μ = Measure.map (fun ω ↦ w' ω s₂) μ) ∧
      (∀ s, ∫ ω, w' ω s ∂μ = 0) ∧
      (∀ (s : ℕ) (c : Fin 2 → ℝ), ∫ ω, (c ⬝ᵥ w' ω s) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c)) ∧
      printed ≠ covClosedLoopState F G K covW 2 ∧
      ∃ c : Fin 2 → ℝ,
        variance (fun ω ↦ c ⬝ᵥ x2 ω) μ ≠ c ⬝ᵥ (printed *ᵥ c) ∧
        variance (fun ω ↦ c ⬝ᵥ x2 ω) μ = c ⬝ᵥ (covClosedLoopState F G K covW 2 *ᵥ c) := by
  intro Ω μ F G K covW x₀' w' printed x2
  change IsProbabilityMeasure (radMeasure (Fin 2 × ℕ)) ∧ _
  have := radMeasure_isProb (Fin 2 × ℕ)
  have hmat_neq : printed ≠ covClosedLoopState F G K covW 2 := by
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp [printed, F, G, K, covW, covClosedLoopState_succ, Matrix.mul_apply,
      Fin.sum_univ_two] at h00
  let c : Fin 2 → ℝ := ![1, 0]
  have hvar : variance (fun ω ↦ c ⬝ᵥ x2 ω) (radMeasure (Fin 2 × ℕ)) =
      c ⬝ᵥ (covClosedLoopState F G K covW 2 *ᵥ c) :=
    variance_dotProduct_closedLoopState_eq (radMeasure (Fin 2 × ℕ)) F G K covW x₀' w'
      (fun s ↦ (rad2_w_memLp s).integrable one_le_two)
      rad2_w_integral rad2_w_dot_memLp rad2_w_dot_sq_integral
      (rad2_errClosed_uncorr F G K x₀') 2 c
  have htrue2 : c ⬝ᵥ (covClosedLoopState F G K covW 2 *ᵥ c) = 2 := by
    simp [c, F, G, K, covW, covClosedLoopState_succ, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hprinted1 : c ⬝ᵥ (printed *ᵥ c) = 1 := by
    simp [printed, c, F, G, K, covW, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  refine ⟨radMeasure_isProb _, Matrix.PosDef.one, rad2_w_iIndepFun, rad2_w_map_eq,
    rad2_w_integral, rad2_w_dot_sq_integral, hmat_neq, c, ?_, hvar⟩
  change variance (fun ω ↦ c ⬝ᵥ x2 ω) (radMeasure (Fin 2 × ℕ)) ≠ c ⬝ᵥ (printed *ᵥ c)
  rw [hvar, htrue2, hprinted1]
  norm_num

/-- **Counterexample to the omitted cross-covariance term in the open-loop covariance
recursion**: on the infinite product probability space
$\Omega = (\mathrm{Fin}\, 3 \times \mathbb{N}) \to \{0, 1\}$ with i.i.d. uniform Rademacher
coordinates driving $x''_0$, $\{w'_t\}$, and $\{w''_t\}$ for the 1D system $F = [1], G = [1],
K = [1]$ with $\hat{x}''_0 = x'_0 = [0]$, $\Sigma_0 = [1] \succ 0$, and $\Sigma_w = [1] \succ 0$,
the open-loop state satisfies $x''_3 = x''_0 + w''_2 + w''_1 + w''_0 + 3 w'_0 + w'_1$, so
$\mathrm{Var}(x''_3) = 1^2 + 1^2 + 1^2 + 1^2 + 3^2 + 1^2 = 14$, matching
`covOpenLoopStateExact` $= 14$, whereas the printed recursion gives $\Sigma''_3 = 10 \ne 14$. -/
theorem errata_covX''_crossTerm_counterexample :
    let Ω := (Fin 3 × ℕ) → Bool
    let μ : Measure Ω := Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let cov0 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covW : Matrix (Fin 1) (Fin 1) ℝ := 1
    let xHat₀ : Fin 1 → ℝ := 0
    let x₀' : Fin 1 → ℝ := 0
    let radc : Ω → Fin 3 × ℕ → ℝ := fun ω r ↦ if ω r then 1 else -1
    let x₀'' : Ω → Fin 1 → ℝ := fun ω _ ↦ radc ω (0, 0)
    let w' : Ω → ℕ → Fin 1 → ℝ := fun ω t _ ↦ radc ω (1, t)
    let w'' : Ω → ℕ → Fin 1 → ℝ := fun ω t _ ↦ radc ω (2, t)
    IsProbabilityMeasure μ ∧
      cov0.PosDef ∧ covW.PosDef ∧
      iIndepFun (fun r ω ↦ radc ω r) μ ∧
      IndepFun x₀'' (fun ω ↦ (w' ω, w'' ω)) μ ∧ IndepFun w' w'' μ ∧
      iIndepFun (fun t ω ↦ w' ω t) μ ∧
      (∀ t₁ t₂ : ℕ, Measure.map (fun ω ↦ w' ω t₁) μ = Measure.map (fun ω ↦ w' ω t₂) μ) ∧
      iIndepFun (fun t ω ↦ w'' ω t) μ ∧
      (∀ t₁ t₂ : ℕ, Measure.map (fun ω ↦ w'' ω t₁) μ = Measure.map (fun ω ↦ w'' ω t₂) μ) ∧
      Measure.map w' μ = Measure.map w'' μ ∧
      ∫ ω, x₀'' ω ∂μ = xHat₀ ∧
      (∀ c : Fin 1 → ℝ, ∫ ω, (c ⬝ᵥ (x₀'' ω - xHat₀)) ^ 2 ∂μ = c ⬝ᵥ (cov0 *ᵥ c)) ∧
      (∀ t, ∫ ω, w' ω t ∂μ = 0) ∧
      (∀ t, ∫ ω, w'' ω t ∂μ = 0) ∧
      (∀ (t : ℕ) (c : Fin 1 → ℝ), ∫ ω, (c ⬝ᵥ w' ω t) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c)) ∧
      (∀ (t : ℕ) (c : Fin 1 → ℝ), ∫ ω, (c ⬝ᵥ w'' ω t) ^ 2 ∂μ = c ⬝ᵥ (covW *ᵥ c)) ∧
      (∀ (t₁ t₂ : ℕ), t₁ ≠ t₂ → ∫ ω, (w' ω t₁ 0) * (w' ω t₂ 0) ∂μ = 0) ∧
      (∀ (t₁ t₂ : ℕ), t₁ ≠ t₂ → ∫ ω, (w'' ω t₁ 0) * (w'' ω t₂ 0) ∂μ = 0) ∧
      (∀ (t₁ t₂ : ℕ), ∫ ω, (w' ω t₁ 0) * (w'' ω t₂ 0) ∂μ = 0) ∧
      (∀ (t : ℕ), ∫ ω, (x₀'' ω 0) * (w' ω t 0) ∂μ = 0) ∧
      (∀ (t : ℕ), ∫ ω, (x₀'' ω 0) * (w'' ω t 0) ∂μ = 0) ∧
      variance
          (fun ω ↦ openLoopState (linearDynamics F G)
            (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
            (x₀'' ω) (w'' ω) 3 0) μ = 14 ∧
      (covOpenLoopState F G K cov0 covW 3) 0 0 = 10 ∧
      (covOpenLoopStateExact F G K cov0 covW 3) 0 0 = 14 := by
  intro Ω μ F G K cov0 covW xHat₀ x₀' radc x₀'' w' w''
  change IsProbabilityMeasure (radMeasure (Fin 3 × ℕ)) ∧ _
  have := radMeasure_isProb (Fin 3 × ℕ)
  have hvar_exact := variance_dotProduct_openLoopState_eq_exact (radMeasure (Fin 3 × ℕ))
    F G K cov0 Matrix.isSymm_one xHat₀ x₀' x₀'' w' w''
    ((radVec1_memLp ((0 : Fin 3), 0)).integrable one_le_two)
    (fun s ↦ (radVec1_memLp ((1 : Fin 3), s)).integrable one_le_two)
    (fun s ↦ (radVec1_memLp ((2 : Fin 3), s)).integrable one_le_two)
    (radVec1_integral ((0 : Fin 3), 0)) (fun s ↦ radVec1_integral ((1 : Fin 3), s))
    (fun s ↦ radVec1_integral ((2 : Fin 3), s))
    (fun c ↦ by simpa [xHat₀, x₀'', radc, rad, radVal] using radVec1_dot_memLp ((0 : Fin 3), 0) c)
    (fun c ↦ by
      simpa [cov0, xHat₀, x₀'', radc, rad, radVal] using radVec1_dot_sq_integral ((0 : Fin 3), 0) c)
    (fun s c ↦ radVec1_dot_memLp ((1 : Fin 3), s) c)
    (fun s c ↦ radVec1_dot_sq_integral ((1 : Fin 3), s) c)
    (fun s c ↦ radVec1_dot_memLp ((2 : Fin 3), s) c)
    (fun s c ↦ radVec1_dot_sq_integral ((2 : Fin 3), s) c)
    (fun s a b ↦ rad3_errClosed_mul_rad_integral F G K x₀' s a b fun p hp h ↦ by
      have hs := congr_arg Prod.snd h; simp only [Finset.mem_range] at hp; omega)
    (fun s a b ↦ rad3_errOpen_mul_rad_integral F G K xHat₀ x₀' s a b
      (fun h ↦ by cases h)
      (fun h hh p hp heq ↦ by
        have hs := congr_arg Prod.snd heq; simp only [Finset.mem_range] at hh hp; omega)
      (fun j _ h ↦ by cases h))
    (fun s a b ↦ rad3_errOpen_mul_rad_integral F G K xHat₀ x₀' s a b
      (fun h ↦ by cases h)
      (fun _ _ _ _ h ↦ by cases h)
      (fun j hj h ↦ by
        have hs := congr_arg Prod.snd h; simp only [Finset.mem_range] at hj; omega))
    (fun s a b ↦ rad3_errClosed_mul_rad_integral F G K x₀' s a b fun _ _ h ↦ by cases h)
    (fun s a b ↦ rad3_w_uncorr s a b) 3 ![1]
  have hcov_printed : (covOpenLoopState F G K cov0 covW 3) 0 0 = 10 := by
    simp only [covOpenLoopState_succ, covOpenLoopState_zero, covClosedLoopState_succ,
      covClosedLoopState_zero, closedLoopMatrix_def, Matrix.mul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Fin.sum_univ_one, F, G, K, cov0, covW, Matrix.one_apply_eq]
    norm_num
  have hcov_exact : (covOpenLoopStateExact F G K cov0 covW 3) 0 0 = 14 := by
    simp only [covOpenLoopStateExact_succ, covOpenLoopStateExact_zero, crossCovOpenClosed_succ,
      crossCovOpenClosed_zero, covClosedLoopState_succ, covClosedLoopState_zero,
      closedLoopMatrix_def, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, F, G, K, cov0, covW, Matrix.one_apply_eq]
    norm_num
  have hx3_var :
      variance
          (fun ω ↦ openLoopState (linearDynamics F G)
            (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
            (x₀'' ω) (w'' ω) 3 0) (radMeasure (Fin 3 × ℕ)) = 14 := by
    have hrew_dot :
        (fun ω : Ω ↦ ![1] ⬝ᵥ openLoopState (linearDynamics F G)
          (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
          (x₀'' ω) (w'' ω) 3) =
        fun ω ↦ openLoopState (linearDynamics F G)
          (fun t ↦ K *ᵥ closedLoopState (linearDynamics F G) (fun x ↦ K *ᵥ x) x₀' (w' ω) t)
          (x₀'' ω) (w'' ω) 3 0 := by
      funext ω; simp [dotProduct]
    rw [hrew_dot] at hvar_exact
    rw [hvar_exact]
    dsimp only [covW] at hcov_exact
    rw [show ![1] ⬝ᵥ (covOpenLoopStateExact F G K cov0 1 3 *ᵥ ![1]) =
        (covOpenLoopStateExact F G K cov0 1 3) 0 0 by simp [dotProduct, Matrix.mulVec]]
    exact hcov_exact
  have hvar0 : ∀ c : Fin 1 → ℝ, ∫ ω, (c ⬝ᵥ (x₀'' ω - xHat₀)) ^ 2 ∂μ = c ⬝ᵥ (cov0 *ᵥ c) := by
    intro c
    change ∫ ω, (c ⬝ᵥ (x₀'' ω - xHat₀)) ^ 2 ∂(radMeasure (Fin 3 × ℕ)) = c ⬝ᵥ (cov0 *ᵥ c)
    simpa [cov0, xHat₀, x₀'', radc, rad, radVal] using radVec1_dot_sq_integral ((0 : Fin 3), 0) c
  refine ⟨radMeasure_isProb _, Matrix.PosDef.one, Matrix.PosDef.one, rad_iIndepFun _,
    rad3_x0_w_indep, rad3_w_indep, rad3_w_iIndepFun 1, rad3_w_map_eq 1,
    rad3_w_iIndepFun 2, rad3_w_map_eq 2, rad3_w_process_map_eq, radVec1_integral ((0 : Fin 3), 0),
    hvar0, fun t ↦ radVec1_integral ((1 : Fin 3), t), fun t ↦ radVec1_integral ((2 : Fin 3), t),
    fun t c ↦ radVec1_dot_sq_integral ((1 : Fin 3), t) c,
    fun t c ↦ radVec1_dot_sq_integral ((2 : Fin 3), t) c,
    fun t₁ t₂ hne ↦ rad_prod_mean (fun h ↦ hne (congr_arg Prod.snd h)),
    fun t₁ t₂ hne ↦ rad_prod_mean (fun h ↦ hne (congr_arg Prod.snd h)),
    fun t₁ t₂ ↦ rad_prod_mean (fun h ↦ by cases h),
    fun t ↦ rad_prod_mean (fun h ↦ by cases h),
    fun t ↦ rad_prod_mean (fun h ↦ by cases h),
    hx3_var, hcov_printed, hcov_exact⟩

end Papers.arxiv_2303_00873
