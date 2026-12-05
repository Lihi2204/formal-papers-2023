module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalibor Volny, "Martingale approximation of
   non-stationary stochastic processes", arXiv:2311.03134, https://arxiv.org/abs/2311.03134,
   DOI: https://doi.org/10.1142/S0219493706001694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03134/README.md.
-/

public import Papers.arxiv_2311_03134.FunctionSpace

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Non-Stationary Martingale-Coboundary Decomposition (Theorem 1 and Corollary 3)

This module formalizes Theorem 1 (Parts A and B) and Corollary 3 of Dalibor Volný, *Martingale
approximation of non-stationary stochastic processes* (`arXiv:2311.03134`, Section 1):

1. **Operator API on `DistInvariantSpace`**: linearity, tower property, and `L¹`-continuity
   of `DistInvariantSpace.condExpOp` (`DistInvariantSpace.condExpOp_zero`,
   `DistInvariantSpace.condExpOp_add`, `DistInvariantSpace.condExpOp_sub`,
   `DistInvariantSpace.condExpOp_condExpOp_of_le`, `DistInvariantSpace.condExpOp_sum`,
   `DistInvariantSpace.tendsto_eLpNorm_one_toLp1`).
2. **Theorem 1, Part A (`theorem_1_equiv`)**: equivalence between the existence of a
   martingale-coboundary decomposition `X_i = Y_i + U_i - U_{i+1}` in a distribution-invariant
   Banach space `L` with vanishing forward and backward `L¹` conditional tails, and the `L¹`
   convergence of the one-sided series `V_k = ∑_{i=0}^∞ E(X_{k+i} | ℱ_{k-1})` and
   `W_k = ∑_{i=1}^∞ (X_{k-i} - E(X_{k-i} | ℱ_{k-1}))` to limits in `L`.
3. **Theorem 1, Part B (`theorem_1_unique` and `theorem_1_martingaleDiff_series`)**: uniqueness
   `U_k = V_k - W_k` and `Y_k = X_k - (V_k - W_k) + (V_{k+1} - W_{k+1})` in `L`, together with
   the `L¹` convergence of the symmetric martingale-difference projection series
   `∑_{i=-N}^N P_k X_{k+i} → Y_k`.

## Main declarations

* `Papers.arxiv_2311_03134.theorem_1_equiv`
* `Papers.arxiv_2311_03134.theorem_1_unique`
* `Papers.arxiv_2311_03134.theorem_1_martingaleDiff_series`

## Source correspondence

* `main.tex`, Section 1: Theorem 1 (lines 116–155, proof lines
  308–487). Note that Theorem 1 holds even without explicitly assuming `ℱ_∞`-measurability or
  `E(X_i | ℱ_{-∞}) = 0` (which are used in the `L²` characterization of Corollary 2).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_03134

/-! ### Conditional expectation operator properties on `DistInvariantSpace` -/

section CondExpOpAPI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma lp1_integrable (x : MeasureTheory.Lp ℝ 1 μ) : Integrable (x : Ω → ℝ) μ :=
  (MeasureTheory.Lp.memLp x).integrable le_rfl

/-- `L.condExpOp hm 0 = 0`. -/
@[simp]
theorem DistInvariantSpace.condExpOp_zero (L : DistInvariantSpace μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    L.condExpOp hm 0 = 0 := by
  refine L.condExpOp_eq_of_ae_eq hm 0 0 ?_
  have h0 : (L.toLp1 (0 : L.Carrier) : Ω → ℝ) =ᵐ[μ] 0 := by
    rw [map_zero]
    exact MeasureTheory.Lp.coeFn_zero ℝ 1 μ
  exact h0.trans ((condExp_congr_ae h0).trans (EventuallyEq.of_eq condExp_zero)).symm

/-- `L.condExpOp hm` is additive. -/
theorem DistInvariantSpace.condExpOp_add (L : DistInvariantSpace μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (x y : L.Carrier) :
    L.condExpOp hm (x + y) = L.condExpOp hm x + L.condExpOp hm y := by
  refine L.condExpOp_eq_of_ae_eq hm (x + y) (L.condExpOp hm x + L.condExpOp hm y) ?_
  have hxy : (L.toLp1 (x + y) : Ω → ℝ) =ᵐ[μ]
      (L.toLp1 x : Ω → ℝ) + (L.toLp1 y : Ω → ℝ) := by
    rw [map_add]
    exact MeasureTheory.Lp.coeFn_add (L.toLp1 x) (L.toLp1 y)
  have hrhs : (L.toLp1 (L.condExpOp hm x + L.condExpOp hm y) : Ω → ℝ) =ᵐ[μ]
      (L.toLp1 (L.condExpOp hm x) : Ω → ℝ) + (L.toLp1 (L.condExpOp hm y) : Ω → ℝ) := by
    rw [map_add]
    exact MeasureTheory.Lp.coeFn_add (L.toLp1 (L.condExpOp hm x)) (L.toLp1 (L.condExpOp hm y))
  exact hrhs.trans
    (((L.toLp1_condExpOp_ae_eq hm x).add (L.toLp1_condExpOp_ae_eq hm y)).trans
      ((condExp_add (lp1_integrable _) (lp1_integrable _) m).symm.trans
        (condExp_congr_ae hxy.symm)))

/-- `L.condExpOp hm` preserves subtraction. -/
theorem DistInvariantSpace.condExpOp_sub (L : DistInvariantSpace μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (x y : L.Carrier) :
    L.condExpOp hm (x - y) = L.condExpOp hm x - L.condExpOp hm y := by
  refine L.condExpOp_eq_of_ae_eq hm (x - y) (L.condExpOp hm x - L.condExpOp hm y) ?_
  have hxy : (L.toLp1 (x - y) : Ω → ℝ) =ᵐ[μ]
      (L.toLp1 x : Ω → ℝ) - (L.toLp1 y : Ω → ℝ) := by
    rw [map_sub]
    exact MeasureTheory.Lp.coeFn_sub (L.toLp1 x) (L.toLp1 y)
  have hrhs : (L.toLp1 (L.condExpOp hm x - L.condExpOp hm y) : Ω → ℝ) =ᵐ[μ]
      (L.toLp1 (L.condExpOp hm x) : Ω → ℝ) - (L.toLp1 (L.condExpOp hm y) : Ω → ℝ) := by
    rw [map_sub]
    exact MeasureTheory.Lp.coeFn_sub (L.toLp1 (L.condExpOp hm x)) (L.toLp1 (L.condExpOp hm y))
  exact hrhs.trans
    (((L.toLp1_condExpOp_ae_eq hm x).sub (L.toLp1_condExpOp_ae_eq hm y)).trans
      ((condExp_sub (lp1_integrable _) (lp1_integrable _) m).symm.trans
        (condExp_congr_ae hxy.symm)))

/-- Tower property for `L.condExpOp`. -/
theorem DistInvariantSpace.condExpOp_condExpOp_of_le (L : DistInvariantSpace μ)
    {m₁ m₂ : MeasurableSpace Ω} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ) (x : L.Carrier) :
    L.condExpOp (hm₁₂.trans hm₂) (L.condExpOp hm₂ x) = L.condExpOp (hm₁₂.trans hm₂) x := by
  refine L.condExpOp_eq_of_ae_eq (hm₁₂.trans hm₂) (L.condExpOp hm₂ x)
    (L.condExpOp (hm₁₂.trans hm₂) x) ?_
  exact (L.toLp1_condExpOp_ae_eq (hm₁₂.trans hm₂) x).trans
    ((condExp_condExp_of_le hm₁₂ hm₂).symm.trans
      (condExp_congr_ae (L.toLp1_condExpOp_ae_eq hm₂ x).symm))

/-- `L.condExpOp hm` commutes with finite sums. -/
theorem DistInvariantSpace.condExpOp_sum {ι : Type*} (L : DistInvariantSpace μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (s : Finset ι) (f : ι → L.Carrier) :
    L.condExpOp hm (∑ i ∈ s, f i) = ∑ i ∈ s, L.condExpOp hm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, L.condExpOp_add, ih, Finset.sum_insert ha]

/-- Convergence in `L.Carrier` implies `L¹(μ)` convergence under `L.toLp1`. -/
theorem DistInvariantSpace.tendsto_eLpNorm_one_toLp1 (L : DistInvariantSpace μ)
    {u : ℕ → L.Carrier} {x : L.Carrier} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦
      eLpNorm ((L.toLp1 (u n) : Ω → ℝ) - (L.toLp1 x : Ω → ℝ)) 1 μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ‖L.toLp1 (u n - x)‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ u n - x) atTop (𝓝 0) := sub_self x ▸ hu.sub_const x
    simpa [map_zero] using ((L.toLp1.continuous.tendsto 0).comp hsub).norm
  have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ‖L.toLp1 (u n - x)‖) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h1
  refine h2.congr fun n ↦ ?_
  rw [MeasureTheory.Lp.norm_def, ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top _)]
  refine eLpNorm_congr_ae ?_
  rw [map_sub]
  exact MeasureTheory.Lp.coeFn_sub (L.toLp1 (u n)) (L.toLp1 x)

end CondExpOpAPI

/-! ### Private `L¹` helper lemmas for Theorem 1 -/

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma coeFn_finset_sum_lp1 {ι : Type*} (s : Finset ι)
    (f : ι → MeasureTheory.Lp ℝ 1 μ) :
    ((∑ i ∈ s, f i : MeasureTheory.Lp ℝ 1 μ) : Ω → ℝ) =ᵐ[μ] ∑ i ∈ s, (f i : Ω → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact MeasureTheory.Lp.coeFn_zero ℝ 1 μ
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      filter_upwards [MeasureTheory.Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω h1 h2
      rw [h1, Pi.add_apply, h2, Pi.add_apply, Finset.sum_apply]

omit [IsProbabilityMeasure μ] in
private lemma eventuallyEq_finset_sum {ι : Type*} (s : Finset ι) {f g : ι → Ω → ℝ}
    (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

omit [IsProbabilityMeasure μ] in
private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (∑ i ∈ s, f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [IsProbabilityMeasure μ] in
private lemma condExp_finset_sum_ae {ι : Type*} (m : MeasurableSpace Ω) (s : Finset ι)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[∑ i ∈ s, f i | m] =ᵐ[μ] ∑ i ∈ s, μ[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condExp_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (condExp_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) m).trans ?_
      exact EventuallyEq.rfl.add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [IsProbabilityMeasure μ] in
private lemma eLpNorm_one_sub_eq_zero_iff {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f - g) 1 μ = 0 ↔ f =ᵐ[μ] g := by
  have _ := hf.sub hg
  rw [eLpNorm_eq_zero_iff one_ne_zero]
  exact sub_ae_eq_zero f g

omit [IsProbabilityMeasure μ] in
private lemma eLpNorm_one_sub_le_add {f g h : Ω → ℝ}
    (hfg : AEStronglyMeasurable (f - g) μ) (hgh : AEStronglyMeasurable (g - h) μ) :
    eLpNorm (f - h) 1 μ ≤ eLpNorm (f - g) 1 μ + eLpNorm (g - h) 1 μ := by
  have _ := hfg; have _ := hgh
  have heq : f - h = (f - g) + (g - h) := by funext ω; simp
  rw [heq]
  exact eLpNorm_add_le (f := f - g) (g := g - h) le_rfl

omit [IsProbabilityMeasure μ] in
private lemma tendsto_eLpNorm_one_condExp_of_tendsto {m : MeasurableSpace Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (ht : Tendsto (fun n ↦ eLpNorm (f n - g) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (μ[f n | m] - μ[g | m]) 1 μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) fun n ↦ ?_
  dsimp only
  rw [eLpNorm_congr_ae (condExp_sub (hf n) hg m).symm]
  exact eLpNorm_condExp_le_eLpNorm (f n - g) le_rfl

omit [IsProbabilityMeasure μ] in
private lemma ae_eq_of_tendsto_eLpNorm_one {f : ℕ → Ω → ℝ} {g₁ g₂ : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ)
    (ht₁ : Tendsto (fun n ↦ eLpNorm (f n - g₁) 1 μ) atTop (𝓝 0))
    (ht₂ : Tendsto (fun n ↦ eLpNorm (f n - g₂) 1 μ) atTop (𝓝 0)) :
    g₁ =ᵐ[μ] g₂ := by
  rw [← eLpNorm_one_sub_eq_zero_iff hg₁ hg₂]
  have hle : ∀ n : ℕ, eLpNorm (g₁ - g₂) 1 μ ≤ eLpNorm (f n - g₁) 1 μ + eLpNorm (f n - g₂) 1 μ := by
    intro n
    have h1 : eLpNorm (g₁ - f n) 1 μ = eLpNorm (f n - g₁) 1 μ := by
      rw [← eLpNorm_neg, neg_sub]
    exact (eLpNorm_one_sub_le_add (hg₁.sub (hf n)) ((hf n).sub hg₂)).trans_eq (by rw [h1])
  have hlim : Tendsto (fun n ↦ eLpNorm (f n - g₁) 1 μ + eLpNorm (f n - g₂) 1 μ) atTop (𝓝 0) := by
    simpa using ht₁.add ht₂
  exact le_antisymm (ge_of_tendsto' hlim hle) zero_le

private lemma sum_Icc_one_sub {E : Type*} [AddCommGroup E] (g : ℕ → E) (N : ℕ) :
    (∑ i ∈ Finset.Icc 1 N, (g i - g (i - 1))) = g N - g 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      abel

private lemma fwdPartialSum_ae_eq_of_decomp (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X Y U : ℤ → L.Carrier) (Y_fn : ℤ → Ω → ℝ)
    (hY : IsMartingaleDiffSeq ℱ μ Y_fn)
    (hY_ae : ∀ i : ℤ, (L.toLp1 (Y i) : Ω → ℝ) =ᵐ[μ] Y_fn i)
    (hX_decomp : ∀ i : ℤ, (L.toLp1 (X i) : Ω → ℝ) =ᵐ[μ]
      (L.toLp1 (Y i) : Ω → ℝ) + (L.toLp1 (U i) : Ω → ℝ) - (L.toLp1 (U (i + 1)) : Ω → ℝ))
    (k : ℤ) (N : ℕ) :
    (∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) =ᵐ[μ]
      μ[(L.toLp1 (U k) : Ω → ℝ) | ℱ (k - 1)] -
        μ[(L.toLp1 (U (k + (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)] := by
  have hterm : ∀ i : ℕ,
      μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)] =ᵐ[μ]
        μ[(L.toLp1 (U (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)] -
          μ[(L.toLp1 (U (k + ((i + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k - 1)] := by
    intro i
    have hi1 : (L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) =ᵐ[μ]
        Y_fn (k + (i : ℤ)) +
          ((L.toLp1 (U (k + (i : ℤ))) : Ω → ℝ) -
            (L.toLp1 (U (k + ((i + 1 : ℕ) : ℤ))) : Ω → ℝ)) := by
      filter_upwards [hX_decomp (k + (i : ℤ)), hY_ae (k + (i : ℤ))] with ω h1 h2
      have hidx : k + ((i + 1 : ℕ) : ℤ) = k + (i : ℤ) + 1 := by push_cast; ring
      simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢
      rw [h1, h2, hidx]; ring
    have hce1 := condExp_congr_ae (m := ℱ (k - 1)) (μ := μ) hi1
    have hce2 := condExp_add (hY.2.1 (k + (i : ℤ)))
      ((lp1_integrable (L.toLp1 (U (k + (i : ℤ))))).sub
        (lp1_integrable (L.toLp1 (U (k + ((i + 1 : ℕ) : ℤ)))))) (ℱ (k - 1))
    have hce3 := condExp_sub
      (lp1_integrable (L.toLp1 (U (k + (i : ℤ)))))
      (lp1_integrable (L.toLp1 (U (k + ((i + 1 : ℕ) : ℤ))))) (ℱ (k - 1))
    have hY0 := hY.condExp_ae_eq_zero_of_le (m := k - 1) (j := k + (i : ℤ)) (by omega)
    filter_upwards [hce1, hce2, hce3, hY0] with ω ha hb hc hd
    rw [ha, hb, Pi.add_apply, hd, Pi.zero_apply, zero_add, hc]
  have hsum := eventuallyEq_finset_sum (Finset.range N) fun i _ ↦ hterm i
  refine hsum.trans (EventuallyEq.of_eq ?_)
  rw [Finset.sum_range_sub']; simp

private lemma bwdPartialSum_ae_eq_of_decomp (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X Y U : ℤ → L.Carrier) (Y_fn : ℤ → Ω → ℝ)
    (hY : IsMartingaleDiffSeq ℱ μ Y_fn)
    (hY_ae : ∀ i : ℤ, (L.toLp1 (Y i) : Ω → ℝ) =ᵐ[μ] Y_fn i)
    (hX_decomp : ∀ i : ℤ, (L.toLp1 (X i) : Ω → ℝ) =ᵐ[μ]
      (L.toLp1 (Y i) : Ω → ℝ) + (L.toLp1 (U i) : Ω → ℝ) - (L.toLp1 (U (i + 1)) : Ω → ℝ))
    (k : ℤ) (N : ℕ) :
    (∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) =ᵐ[μ]
      ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
        ((L.toLp1 (U k) : Ω → ℝ) - μ[(L.toLp1 (U k) : Ω → ℝ) | ℱ (k - 1)]) := by
  let g : ℕ → Ω → ℝ := fun j ↦
    (L.toLp1 (U (k - (j : ℤ))) : Ω → ℝ) - μ[(L.toLp1 (U (k - (j : ℤ))) : Ω → ℝ) | ℱ (k - 1)]
  have hterm : ∀ i ∈ Finset.Icc 1 N,
      ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) =ᵐ[μ] g i - g (i - 1) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hidx : k - ((i - 1 : ℕ) : ℤ) = k - (i : ℤ) + 1 := by omega
    have hX : (L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) =ᵐ[μ]
        Y_fn (k - (i : ℤ)) +
          ((L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) -
            (L.toLp1 (U (k - ((i - 1 : ℕ) : ℤ))) : Ω → ℝ)) := by
      filter_upwards [hX_decomp (k - (i : ℤ)), hY_ae (k - (i : ℤ))] with ω h1 h2
      simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢
      rw [h1, h2, hidx]; ring
    have hce1 := condExp_congr_ae (m := ℱ (k - 1)) (μ := μ) hX
    have hce2 := condExp_add (hY.2.1 (k - (i : ℤ)))
      ((lp1_integrable (L.toLp1 (U (k - (i : ℤ))))).sub
        (lp1_integrable (L.toLp1 (U (k - ((i - 1 : ℕ) : ℤ)))))) (ℱ (k - 1))
    have hce3 := condExp_sub
      (lp1_integrable (L.toLp1 (U (k - (i : ℤ)))))
      (lp1_integrable (L.toLp1 (U (k - ((i - 1 : ℕ) : ℤ))))) (ℱ (k - 1))
    have hYsub := hY.sub_condExp_ae_eq_zero_of_le (m := k - 1) (j := k - (i : ℤ)) (by omega)
    filter_upwards [hX, hce1, hce2, hce3, hYsub] with ω ha hb hc hd he
    have he0 : Y_fn (k - (i : ℤ)) ω - μ[Y_fn (k - (i : ℤ)) | ℱ (k - 1)] ω = 0 := he
    dsimp only [g, Pi.sub_apply]
    rw [ha, hb, hc]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hd]
    simp only [Pi.sub_apply]
    linarith
  have hsum := eventuallyEq_finset_sum (Finset.Icc 1 N) hterm
  refine hsum.trans (EventuallyEq.of_eq ?_)
  rw [sum_Icc_one_sub]; simp [g]

private lemma fwdPartialSum_tendsto_condExp_U (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X Y U : ℤ → L.Carrier) (Y_fn : ℤ → Ω → ℝ)
    (hY : IsMartingaleDiffSeq ℱ μ Y_fn)
    (hY_ae : ∀ i : ℤ, (L.toLp1 (Y i) : Ω → ℝ) =ᵐ[μ] Y_fn i)
    (hX_decomp : ∀ i : ℤ, (L.toLp1 (X i) : Ω → ℝ) =ᵐ[μ]
      (L.toLp1 (Y i) : Ω → ℝ) + (L.toLp1 (U i) : Ω → ℝ) - (L.toLp1 (U (i + 1)) : Ω → ℝ))
    (hU_fwd : ∀ k : ℤ, Tendsto (fun i : ℕ ↦
      eLpNorm (μ[(L.toLp1 (U (k + (i : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0))
    (k : ℤ) :
    Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
        μ[(L.toLp1 (U k) : Ω → ℝ) | ℱ (k - 1)]) 1 μ) atTop (𝓝 0) := by
  have hshift : Tendsto (fun N : ℕ ↦
      eLpNorm (μ[(L.toLp1 (U (k + (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) 1 μ) atTop (𝓝 0) := by
    refine ((hU_fwd (k - 1)).comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    simp only [Function.comp_apply]
    have hidx : k - 1 + ((N + 1 : ℕ) : ℤ) = k + (N : ℤ) := by push_cast; ring
    rw [hidx]
  refine hshift.congr fun N ↦ ?_
  rw [← eLpNorm_neg]
  refine eLpNorm_congr_ae ?_
  have hfwd := fwdPartialSum_ae_eq_of_decomp L ℱ X Y U Y_fn hY hY_ae hX_decomp k N
  filter_upwards [hfwd] with ω ha
  simp only [Pi.neg_apply, Pi.sub_apply] at ha ⊢
  linarith

private lemma bwdPartialSum_tendsto_sub_condExp_U (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X Y U : ℤ → L.Carrier) (Y_fn : ℤ → Ω → ℝ)
    (hY : IsMartingaleDiffSeq ℱ μ Y_fn)
    (hY_ae : ∀ i : ℤ, (L.toLp1 (Y i) : Ω → ℝ) =ᵐ[μ] Y_fn i)
    (hX_decomp : ∀ i : ℤ, (L.toLp1 (X i) : Ω → ℝ) =ᵐ[μ]
      (L.toLp1 (Y i) : Ω → ℝ) + (L.toLp1 (U i) : Ω → ℝ) - (L.toLp1 (U (i + 1)) : Ω → ℝ))
    (hU_bwd : ∀ k : ℤ, Tendsto (fun i : ℕ ↦
      eLpNorm ((L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0))
    (k : ℤ) :
    Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) -
        (μ[(L.toLp1 (U k) : Ω → ℝ) | ℱ (k - 1)] - (L.toLp1 (U k) : Ω → ℝ))) 1 μ)
      atTop (𝓝 0) := by
  have hshift : Tendsto (fun N : ℕ ↦
      eLpNorm ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) 1 μ) atTop (𝓝 0) := by
    have h1 := (hU_bwd (k - 1)).comp (tendsto_sub_atTop_nat 1)
    rw [tendsto_atTop'] at h1 ⊢
    intro s hs
    obtain ⟨N₀, hN₀⟩ := h1 s hs
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hidx : k - 1 - ((N - 1 : ℕ) : ℤ) = k - (N : ℤ) := by omega
    have hN0 := hN₀ N (le_trans (le_max_left _ _) hN)
    simp only [Function.comp_apply, hidx] at hN0
    exact hN0
  refine hshift.congr fun N ↦ eLpNorm_congr_ae ?_
  have hbwd := bwdPartialSum_ae_eq_of_decomp L ℱ X Y U Y_fn hY hY_ae hX_decomp k N
  filter_upwards [hbwd] with ω ha
  simp only [Pi.sub_apply] at ha ⊢
  linarith

private lemma condExp_limit_fwd_ae_eq (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X : ℤ → L.Carrier) (V : ℤ → L.Carrier)
    (hV : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
        (L.toLp1 (V k) : Ω → ℝ)) 1 μ) atTop (𝓝 0))
    (k : ℤ) :
    μ[(L.toLp1 (V k) : Ω → ℝ) | ℱ (k - 1)] =ᵐ[μ] (L.toLp1 (V k) : Ω → ℝ) := by
  let S : ℕ → Ω → ℝ := fun N ↦
    ∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]
  have hS_int : ∀ N, Integrable (S N) μ := fun _ ↦
    integrable_finset_sum' _ fun _ _ ↦ integrable_condExp
  have hS_sm : ∀ N, StronglyMeasurable[ℱ (k - 1)] (S N) := fun _ ↦
    Finset.stronglyMeasurable_sum _ fun _ _ ↦ stronglyMeasurable_condExp
  have hce_S : ∀ N, μ[S N | ℱ (k - 1)] = S N := fun N ↦
    condExp_of_stronglyMeasurable (ℱ.le (k - 1)) (hS_sm N) (hS_int N)
  have hlim_ce := tendsto_eLpNorm_one_condExp_of_tendsto (m := ℱ (k - 1)) hS_int
    (lp1_integrable (L.toLp1 (V k))) (hV k)
  simp_rw [hce_S] at hlim_ce
  exact ae_eq_of_tendsto_eLpNorm_one (fun N ↦ (hS_int N).aestronglyMeasurable)
    ((stronglyMeasurable_condExp (m := ℱ (k - 1)) (μ := μ)
      (f := (L.toLp1 (V k) : Ω → ℝ))).mono (ℱ.le (k - 1))).aestronglyMeasurable
    (MeasureTheory.Lp.aestronglyMeasurable _) hlim_ce (hV k)

private lemma condExp_limit_bwd_ae_eq_zero (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X : ℤ → L.Carrier) (W : ℤ → L.Carrier)
    (hW : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) -
        (L.toLp1 (W k) : Ω → ℝ)) 1 μ) atTop (𝓝 0))
    (k : ℤ) :
    μ[(L.toLp1 (W k) : Ω → ℝ) | ℱ (k - 1)] =ᵐ[μ] 0 := by
  let S : ℕ → Ω → ℝ := fun N ↦
    ∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
      μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])
  have hS_int : ∀ N, Integrable (S N) μ := fun _ ↦
    integrable_finset_sum' _ fun _ _ ↦ (lp1_integrable _).sub integrable_condExp
  have hce_S : ∀ N, μ[S N | ℱ (k - 1)] =ᵐ[μ] 0 := by
    intro N
    have h1 := condExp_finset_sum_ae (ℱ (k - 1)) (Finset.Icc 1 N)
      (fun i ↦ (L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])
      (fun i _ ↦ (lp1_integrable (L.toLp1 (X (k - (i : ℤ))))).sub integrable_condExp)
    refine h1.trans ?_
    have hterm : ∀ i ∈ Finset.Icc 1 N,
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)] | ℱ (k - 1)] =ᵐ[μ] 0 := by
      intro i _
      have hsub := condExp_sub
        (lp1_integrable (L.toLp1 (X (k - (i : ℤ)))))
        (integrable_condExp (m := ℱ (k - 1)) (μ := μ)
          (f := (L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ))) (ℱ (k - 1))
      have hidem := condExp_condExp_of_le (m₁ := ℱ (k - 1)) (m₂ := ℱ (k - 1)) (μ := μ)
        le_rfl (ℱ.le (k - 1)) (f := (L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ))
      filter_upwards [hsub, hidem] with ω ha hb
      simp [ha, hb]
    exact (eventuallyEq_finset_sum (Finset.Icc 1 N) hterm).trans (EventuallyEq.of_eq (by simp))
  have hlim_ce := tendsto_eLpNorm_one_condExp_of_tendsto (m := ℱ (k - 1)) hS_int
    (lp1_integrable (L.toLp1 (W k))) (hW k)
  have hlim0 : Tendsto (fun _ : ℕ ↦ eLpNorm ((0 : Ω → ℝ) - μ[(L.toLp1 (W k) : Ω → ℝ) | ℱ (k - 1)])
      1 μ) atTop (𝓝 0) :=
    hlim_ce.congr fun N ↦ eLpNorm_congr_ae ((hce_S N).sub EventuallyEq.rfl)
  rw [tendsto_const_nhds_iff, zero_sub, eLpNorm_neg, eLpNorm_eq_zero_iff one_ne_zero] at hlim0
  exact hlim0

private lemma fwd_recurrence_ae_eq (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X : ℤ → L.Carrier) (V : ℤ → L.Carrier)
    (hV : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
        (L.toLp1 (V k) : Ω → ℝ)) 1 μ) atTop (𝓝 0))
    (k : ℤ) :
    (L.toLp1 (V k) : Ω → ℝ) =ᵐ[μ]
      μ[(L.toLp1 (X k) : Ω → ℝ) | ℱ (k - 1)] +
        μ[(L.toLp1 (V (k + 1)) : Ω → ℝ) | ℱ (k - 1)] := by
  let S : ℤ → ℕ → Ω → ℝ := fun m N ↦
    ∑ i ∈ Finset.range N, μ[(L.toLp1 (X (m + (i : ℤ))) : Ω → ℝ) | ℱ (m - 1)]
  have hS_int : ∀ m N, Integrable (S m N) μ := fun _ _ ↦
    integrable_finset_sum' _ fun _ _ ↦ integrable_condExp
  have hsplit : ∀ N : ℕ, S k (N + 1) =ᵐ[μ]
      μ[(L.toLp1 (X k) : Ω → ℝ) | ℱ (k - 1)] + μ[S (k + 1) N | ℱ (k - 1)] := by
    intro N
    have hr : S k (N + 1) = μ[(L.toLp1 (X k) : Ω → ℝ) | ℱ (k - 1)] +
        ∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + 1 + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)] := by
      dsimp only [S]
      rw [Finset.sum_range_succ']
      simp [add_comm, add_left_comm]
    have hce := condExp_finset_sum_ae (ℱ (k - 1)) (Finset.range N) _
      (fun i _ ↦ (integrable_condExp :
        Integrable (μ[(L.toLp1 (X (k + 1 + (i : ℤ))) : Ω → ℝ) | ℱ (k + 1 - 1)]) μ))
    have hterm : ∀ i ∈ Finset.range N,
        μ[μ[(L.toLp1 (X (k + 1 + (i : ℤ))) : Ω → ℝ) | ℱ (k + 1 - 1)] | ℱ (k - 1)] =ᵐ[μ]
          μ[(L.toLp1 (X (k + 1 + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)] := fun i _ ↦
      condExp_condExp_of_le (ℱ.mono (by omega)) (ℱ.le (k + 1 - 1))
    rw [hr]
    exact EventuallyEq.rfl.add
      ((eventuallyEq_finset_sum (Finset.range N) hterm).symm.trans hce.symm)
  have hlim1 : Tendsto (fun N ↦ eLpNorm (S k (N + 1) - (L.toLp1 (V k) : Ω → ℝ)) 1 μ) atTop (𝓝 0) :=
    (hV k).comp (tendsto_add_atTop_nat 1)
  have hlim2 : Tendsto (fun N ↦
      eLpNorm ((μ[(L.toLp1 (X k) : Ω → ℝ) | ℱ (k - 1)] + μ[S (k + 1) N | ℱ (k - 1)]) -
        (μ[(L.toLp1 (X k) : Ω → ℝ) | ℱ (k - 1)] +
          μ[(L.toLp1 (V (k + 1)) : Ω → ℝ) | ℱ (k - 1)])) 1 μ) atTop (𝓝 0) := by
    have hce := tendsto_eLpNorm_one_condExp_of_tendsto (m := ℱ (k - 1)) (hS_int (k + 1))
      (lp1_integrable (L.toLp1 (V (k + 1)))) (hV (k + 1))
    exact hce.congr fun N ↦ eLpNorm_congr_ae (EventuallyEq.of_eq <| by funext ω; simp)
  have hlim1' : Tendsto (fun N ↦
      eLpNorm ((μ[(L.toLp1 (X k) : Ω → ℝ) | ℱ (k - 1)] + μ[S (k + 1) N | ℱ (k - 1)]) -
        (L.toLp1 (V k) : Ω → ℝ)) 1 μ) atTop (𝓝 0) :=
    hlim1.congr fun N ↦ eLpNorm_congr_ae ((hsplit N).sub EventuallyEq.rfl)
  exact ae_eq_of_tendsto_eLpNorm_one
    (fun N ↦ (integrable_condExp.add integrable_condExp).aestronglyMeasurable)
    (MeasureTheory.Lp.aestronglyMeasurable _)
    (integrable_condExp.add integrable_condExp).aestronglyMeasurable
    hlim1' hlim2

private lemma fwd_tail_condExp_ae_eq (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X : ℤ → L.Carrier) (V : ℤ → L.Carrier)
    (hV : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
        (L.toLp1 (V k) : Ω → ℝ)) 1 μ) atTop (𝓝 0))
    (k : ℤ) (j : ℕ) :
    μ[(L.toLp1 (V (k + (j + 1 : ℕ))) : Ω → ℝ) | ℱ k] =ᵐ[μ]
      (L.toLp1 (V (k + 1)) : Ω → ℝ) -
        ∑ i ∈ Finset.range j, μ[(L.toLp1 (X (k + 1 + (i : ℤ))) : Ω → ℝ) | ℱ k] := by
  let S : ℤ → ℕ → Ω → ℝ := fun m N ↦
    ∑ i ∈ Finset.range N, μ[(L.toLp1 (X (m + (i : ℤ))) : Ω → ℝ) | ℱ (m - 1)]
  have hS_int : ∀ m N, Integrable (S m N) μ := fun _ _ ↦
    integrable_finset_sum' _ fun _ _ ↦ integrable_condExp
  have hce_S : ∀ N : ℕ, μ[S (k + (j + 1 : ℕ)) N | ℱ k] =ᵐ[μ]
      S (k + 1) (j + N) - S (k + 1) j := by
    intro N
    have hce := condExp_finset_sum_ae (ℱ k) (Finset.range N) _
      (fun i _ ↦ (integrable_condExp :
        Integrable (μ[(L.toLp1 (X (k + (j + 1 : ℕ) + (i : ℤ))) : Ω → ℝ) |
          ℱ (k + (j + 1 : ℕ) - 1)]) μ))
    have hterm : ∀ i ∈ Finset.range N,
        μ[μ[(L.toLp1 (X (k + (j + 1 : ℕ) + (i : ℤ))) : Ω → ℝ) |
          ℱ (k + (j + 1 : ℕ) - 1)] | ℱ k] =ᵐ[μ]
          μ[(L.toLp1 (X (k + 1 + ((j + i : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k + 1 - 1)] := by
      intro i _
      have hidx : k + (j + 1 : ℕ) + (i : ℤ) = k + 1 + ((j + i : ℕ) : ℤ) := by
        push_cast; ring
      have hk1 : k + 1 - 1 = k := by omega
      rw [hidx, hk1]
      exact condExp_condExp_of_le (ℱ.mono (by omega)) (ℱ.le (k + (j + 1 : ℕ) - 1))
    have hsum_ae := eventuallyEq_finset_sum (Finset.range N) hterm
    refine hce.trans (hsum_ae.trans (EventuallyEq.of_eq ?_))
    dsimp only [S]
    rw [Finset.sum_range_add]
    funext ω; simp
  have hlim1 : Tendsto (fun N ↦
      eLpNorm ((S (k + 1) (j + N) - S (k + 1) j) -
        μ[(L.toLp1 (V (k + (j + 1 : ℕ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0) := by
    have hce := tendsto_eLpNorm_one_condExp_of_tendsto (m := ℱ k) (hS_int (k + (j + 1 : ℕ)))
      (lp1_integrable (L.toLp1 (V (k + (j + 1 : ℕ))))) (hV (k + (j + 1 : ℕ)))
    exact hce.congr fun N ↦ eLpNorm_congr_ae ((hce_S N).sub EventuallyEq.rfl)
  have hlim2 : Tendsto (fun N ↦
      eLpNorm ((S (k + 1) (j + N) - S (k + 1) j) -
        ((L.toLp1 (V (k + 1)) : Ω → ℝ) - S (k + 1) j)) 1 μ) atTop (𝓝 0) := by
    have hshift := (hV (k + 1)).comp (tendsto_add_atTop_nat j)
    refine hshift.congr fun N ↦ eLpNorm_congr_ae (EventuallyEq.of_eq ?_)
    dsimp only [S]; funext ω; simp [add_comm]
  have hae := ae_eq_of_tendsto_eLpNorm_one
    (fun N ↦ ((hS_int (k + 1) (j + N)).sub (hS_int (k + 1) j)).aestronglyMeasurable)
    ((stronglyMeasurable_condExp (m := ℱ k) (μ := μ)
      (f := (L.toLp1 (V (k + (j + 1 : ℕ))) : Ω → ℝ))).mono (ℱ.le k)).aestronglyMeasurable
    ((MeasureTheory.Lp.aestronglyMeasurable _).sub (hS_int (k + 1) j).aestronglyMeasurable)
    hlim1 hlim2
  refine hae.trans (EventuallyEq.of_eq ?_)
  dsimp only [S]
  have hk1 : k + 1 - 1 = k := by omega
  rw [hk1]

private lemma bwd_tail_sub_condExp_ae_eq (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X : ℤ → L.Carrier) (W : ℤ → L.Carrier)
    (hW : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) -
        (L.toLp1 (W k) : Ω → ℝ)) 1 μ) atTop (𝓝 0))
    (k : ℤ) (j : ℕ) :
    ((L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) | ℱ k]) =ᵐ[μ]
      (L.toLp1 (W (k + 1)) : Ω → ℝ) -
        ∑ r ∈ Finset.Icc 1 (j + 1), ((L.toLp1 (X (k + 1 - (r : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (X (k + 1 - (r : ℤ))) : Ω → ℝ) | ℱ k]) := by
  let S : ℤ → ℕ → Ω → ℝ := fun m N ↦
    ∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (m - (i : ℤ))) : Ω → ℝ) -
      μ[(L.toLp1 (X (m - (i : ℤ))) : Ω → ℝ) | ℱ (m - 1)])
  have hS_int : ∀ m N, Integrable (S m N) μ := fun _ _ ↦
    integrable_finset_sum' _ fun _ _ ↦ (lp1_integrable _).sub integrable_condExp
  have hsub_S : ∀ N : ℕ, S (k - (j : ℤ)) N - μ[S (k - (j : ℤ)) N | ℱ k] =ᵐ[μ]
      S (k + 1) (j + 1 + N) - S (k + 1) (j + 1) := by
    intro N
    have hce := condExp_finset_sum_ae (ℱ k) (Finset.Icc 1 N)
      (fun i ↦ (L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ) | ℱ (k - (j : ℤ) - 1)])
      (fun i _ ↦ (lp1_integrable (L.toLp1 (X (k - (j : ℤ) - (i : ℤ))))).sub
        integrable_condExp)
    have hterm : ∀ i ∈ Finset.Icc 1 N,
        ((L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ) -
            μ[(L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ) | ℱ (k - (j : ℤ) - 1)]) -
          μ[(L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ) -
            μ[(L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ) | ℱ (k - (j : ℤ) - 1)] | ℱ k] =ᵐ[μ]
          (L.toLp1 (X (k + 1 - ((j + 1 + i : ℕ) : ℤ))) : Ω → ℝ) -
            μ[(L.toLp1 (X (k + 1 - ((j + 1 + i : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k + 1 - 1)] := by
      intro i _
      have hsub := condExp_sub
        (lp1_integrable (L.toLp1 (X (k - (j : ℤ) - (i : ℤ)))))
        (integrable_condExp (m := ℱ (k - (j : ℤ) - 1)) (μ := μ)
          (f := (L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ))) (ℱ k)
      have hsm_inner : StronglyMeasurable[ℱ k]
          (μ[(L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ) | ℱ (k - (j : ℤ) - 1)]) :=
        stronglyMeasurable_condExp.mono (ℱ.mono (by omega : k - (j : ℤ) - 1 ≤ k))
      have hidem := condExp_of_stronglyMeasurable (ℱ.le k) hsm_inner
        (integrable_condExp (m := ℱ (k - (j : ℤ) - 1)) (μ := μ)
          (f := (L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ)))
      have hidx : k + 1 - ((j + 1 + i : ℕ) : ℤ) = k - (j : ℤ) - (i : ℤ) := by
        push_cast; ring
      have hk1 : k + 1 - 1 = k := by omega
      rw [hidx, hk1]
      filter_upwards [hsub] with ω ha
      simp only [ha, hidem, Pi.sub_apply]
      ring
    have hsum_ae := eventuallyEq_finset_sum (Finset.Icc 1 N) hterm
    have hIcc : Finset.Icc 1 (j + 1 + N) =
        Finset.Icc 1 (j + 1) ∪
          (Finset.Icc 1 N).map ⟨fun x : ℕ ↦ x + (j + 1), add_left_injective _⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        by_cases hx1 : x ≤ j + 1
        · exact Or.inl ⟨hx.1, hx1⟩
        · exact Or.inr ⟨x - (j + 1), ⟨by omega, by omega⟩, by omega⟩
      · rintro (hx | ⟨a, ha1, ha2, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.Icc 1 (j + 1))
        ((Finset.Icc 1 N).map ⟨fun x : ℕ ↦ x + (j + 1), add_left_injective _⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx2 with ⟨a, ha, rfl⟩
      omega
    filter_upwards [hce, hsum_ae] with ω ha hb
    simp only [Pi.sub_apply, S, Finset.sum_apply] at ha hb ⊢
    rw [ha, ← Finset.sum_sub_distrib, hb, hIcc,
      Finset.sum_union hdisj, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, add_comm]
    ring
  have hlim1 : Tendsto (fun N ↦
      eLpNorm ((S (k + 1) (j + 1 + N) - S (k + 1) (j + 1)) -
        ((L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) | ℱ k])) 1 μ) atTop (𝓝 0) := by
    have hce := tendsto_eLpNorm_one_condExp_of_tendsto (m := ℱ k) (hS_int (k - (j : ℤ)))
      (lp1_integrable (L.toLp1 (W (k - (j : ℤ))))) (hW (k - (j : ℤ)))
    have hsum : Tendsto (fun N ↦
        eLpNorm (S (k - (j : ℤ)) N - (L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ)) 1 μ +
          eLpNorm (μ[S (k - (j : ℤ)) N | ℱ k] -
            μ[(L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0) := by
      have hW' : Tendsto (fun N ↦ eLpNorm (S (k - (j : ℤ)) N -
          (L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ)) 1 μ) atTop (𝓝 0) := hW (k - (j : ℤ))
      simpa using hW'.add hce
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun N ↦ ?_
    refine (eLpNorm_congr_ae ((hsub_S N).symm.sub EventuallyEq.rfl)).le.trans ?_
    have heq : (S (k - (j : ℤ)) N - μ[S (k - (j : ℤ)) N | ℱ k]) -
        ((L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) | ℱ k]) =
        (S (k - (j : ℤ)) N - (L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ)) +
          (-(μ[S (k - (j : ℤ)) N | ℱ k] -
            μ[(L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) | ℱ k])) := by
      funext ω; simp; ring
    rw [heq]
    refine (eLpNorm_add_le le_rfl).trans_eq ?_
    rw [eLpNorm_neg]
  have hlim2 : Tendsto (fun N ↦
      eLpNorm ((S (k + 1) (j + 1 + N) - S (k + 1) (j + 1)) -
        ((L.toLp1 (W (k + 1)) : Ω → ℝ) - S (k + 1) (j + 1))) 1 μ) atTop (𝓝 0) := by
    have hshift := (hW (k + 1)).comp (tendsto_add_atTop_nat (j + 1))
    refine hshift.congr fun N ↦ eLpNorm_congr_ae (EventuallyEq.of_eq ?_)
    dsimp only [S]; funext ω; simp [add_comm]
  have hae := ae_eq_of_tendsto_eLpNorm_one
    (fun N ↦ ((hS_int (k + 1) (j + 1 + N)).sub (hS_int (k + 1) (j + 1))).aestronglyMeasurable)
    ((MeasureTheory.Lp.aestronglyMeasurable _).sub
      ((stronglyMeasurable_condExp (m := ℱ k) (μ := μ)
        (f := (L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ))).mono (ℱ.le k)).aestronglyMeasurable)
    ((MeasureTheory.Lp.aestronglyMeasurable _).sub (hS_int (k + 1) (j + 1)).aestronglyMeasurable)
    hlim1 hlim2
  refine hae.trans (EventuallyEq.of_eq ?_)
  dsimp only [S]
  have hk1 : k + 1 - 1 = k := by omega
  rw [hk1]

private lemma bwd_recurrence_ae_eq (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X : ℤ → L.Carrier) (W : ℤ → L.Carrier)
    (hW : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) -
        (L.toLp1 (W k) : Ω → ℝ)) 1 μ) atTop (𝓝 0))
    (k : ℤ) :
    (L.toLp1 (W (k + 1)) : Ω → ℝ) =ᵐ[μ]
      ((L.toLp1 (X k) : Ω → ℝ) - μ[(L.toLp1 (X k) : Ω → ℝ) | ℱ k]) +
        (L.toLp1 (W k) : Ω → ℝ) - μ[(L.toLp1 (W k) : Ω → ℝ) | ℱ k] := by
  filter_upwards [bwd_tail_sub_condExp_ae_eq L ℱ X W hW k 0] with ω ha
  simp only [Nat.cast_zero, sub_zero, zero_add, Finset.Icc_self, Finset.sum_singleton,
    Nat.cast_one, add_sub_cancel_right, Pi.sub_apply, Pi.add_apply] at ha ⊢
  linarith

end Helpers

/-! ### Theorem 1 -/

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem 1, Part A** (`arXiv:2311.03134`, Section 1): equivalence between the existence of
a martingale-coboundary decomposition `X_i = Y_i + U_i - U_{i+1}` with vanishing forward and
backward `L¹` conditional tails, and the `L¹` convergence of the forward and backward conditional
series `V_k` and `W_k` to elements of `L.Carrier`. -/
theorem theorem_1_equiv (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X : ℤ → L.Carrier) :
    (∃ (Y U : ℤ → L.Carrier) (Y_fn : ℤ → Ω → ℝ),
      IsMartingaleDiffSeq ℱ μ Y_fn ∧
      (∀ i : ℤ, (L.toLp1 (Y i) : Ω → ℝ) =ᵐ[μ] Y_fn i) ∧
      (∀ i : ℤ, (L.toLp1 (X i) : Ω → ℝ) =ᵐ[μ]
        (L.toLp1 (Y i) : Ω → ℝ) + (L.toLp1 (U i) : Ω → ℝ) - (L.toLp1 (U (i + 1)) : Ω → ℝ)) ∧
      (∀ k : ℤ, Tendsto (fun i : ℕ ↦
        eLpNorm (μ[(L.toLp1 (U (k + (i : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0)) ∧
      (∀ k : ℤ, Tendsto (fun i : ℕ ↦
        eLpNorm ((L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0))) ↔
    (∀ k : ℤ, ∃ V_k W_k : L.Carrier,
      Tendsto (fun N : ℕ ↦
        eLpNorm ((∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
          (L.toLp1 V_k : Ω → ℝ)) 1 μ) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦
        eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) -
          (L.toLp1 W_k : Ω → ℝ)) 1 μ) atTop (𝓝 0)) := by
  constructor
  · rintro ⟨Y, U, Y_fn, hY, hY_ae, hX_decomp, hU_fwd, hU_bwd⟩ k
    refine ⟨L.condExpOp (ℱ.le (k - 1)) (U k),
      L.condExpOp (ℱ.le (k - 1)) (U k) - U k, ?_, ?_⟩
    · refine (fwdPartialSum_tendsto_condExp_U L ℱ X Y U Y_fn hY hY_ae hX_decomp hU_fwd k).congr
        fun N ↦ eLpNorm_congr_ae ?_
      filter_upwards [L.toLp1_condExpOp_ae_eq (ℱ.le (k - 1)) (U k)] with ω hb
      simp only [Pi.sub_apply]; rw [hb]
    · refine (bwdPartialSum_tendsto_sub_condExp_U L ℱ X Y U Y_fn hY hY_ae hX_decomp hU_bwd k).congr
        fun N ↦ eLpNorm_congr_ae ?_
      have hWk : (L.toLp1 (L.condExpOp (ℱ.le (k - 1)) (U k) - U k) : Ω → ℝ) =ᵐ[μ]
          μ[(L.toLp1 (U k) : Ω → ℝ) | ℱ (k - 1)] - (L.toLp1 (U k) : Ω → ℝ) := by
        rw [map_sub]
        exact (MeasureTheory.Lp.coeFn_sub _ _).trans
          ((L.toLp1_condExpOp_ae_eq (ℱ.le (k - 1)) (U k)).sub EventuallyEq.rfl)
      filter_upwards [hWk] with ω hb
      simp only [Pi.sub_apply] at hb ⊢; rw [hb]
  · intro hVW
    choose V W hV hW using hVW
    let U : ℤ → L.Carrier := fun k ↦ V k - W k
    let Y : ℤ → L.Carrier := fun k ↦ X k - U k + U (k + 1)
    let Y_fn : ℤ → Ω → ℝ := fun k ↦
      projDiff ℱ μ k (L.toLp1 (X k) : Ω → ℝ) +
        (μ[(L.toLp1 (V (k + 1)) : Ω → ℝ) | ℱ k] -
          μ[(L.toLp1 (V (k + 1)) : Ω → ℝ) | ℱ (k - 1)]) +
        μ[(L.toLp1 (W k) : Ω → ℝ) | ℱ k]
    refine ⟨Y, U, Y_fn, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
      · exact ((stronglyMeasurable_condExp.sub
            (stronglyMeasurable_condExp.mono (ℱ.mono (by omega : k - 1 ≤ k)))).add
          (stronglyMeasurable_condExp.sub
            (stronglyMeasurable_condExp.mono (ℱ.mono (by omega : k - 1 ≤ k))))).add
          stronglyMeasurable_condExp
      · exact ((integrable_condExp.sub integrable_condExp).add
          (integrable_condExp.sub integrable_condExp)).add integrable_condExp
      · have h1 := condExp_add
          ((integrable_condExp (m := ℱ k) (μ := μ)
              (f := (L.toLp1 (X k) : Ω → ℝ))).sub
            (integrable_condExp (m := ℱ (k - 1)) (μ := μ)
              (f := (L.toLp1 (X k) : Ω → ℝ))) |>.add
            ((integrable_condExp (m := ℱ k) (μ := μ)
              (f := (L.toLp1 (V (k + 1)) : Ω → ℝ))).sub
              (integrable_condExp (m := ℱ (k - 1)) (μ := μ)
                (f := (L.toLp1 (V (k + 1)) : Ω → ℝ)))))
          (integrable_condExp (m := ℱ k) (μ := μ) (f := (L.toLp1 (W k) : Ω → ℝ))) (ℱ (k - 1))
        have h2 := condExp_add
          ((integrable_condExp (m := ℱ k) (μ := μ)
              (f := (L.toLp1 (X k) : Ω → ℝ))).sub
            (integrable_condExp (m := ℱ (k - 1)) (μ := μ)
              (f := (L.toLp1 (X k) : Ω → ℝ))))
          ((integrable_condExp (m := ℱ k) (μ := μ)
              (f := (L.toLp1 (V (k + 1)) : Ω → ℝ))).sub
            (integrable_condExp (m := ℱ (k - 1)) (μ := μ)
              (f := (L.toLp1 (V (k + 1)) : Ω → ℝ)))) (ℱ (k - 1))
        have h3 := condExp_sub
          (integrable_condExp (m := ℱ k) (μ := μ) (f := (L.toLp1 (X k) : Ω → ℝ)))
          (integrable_condExp (m := ℱ (k - 1)) (μ := μ) (f := (L.toLp1 (X k) : Ω → ℝ)))
          (ℱ (k - 1))
        have h4 := condExp_sub
          (integrable_condExp (m := ℱ k) (μ := μ) (f := (L.toLp1 (V (k + 1)) : Ω → ℝ)))
          (integrable_condExp (m := ℱ (k - 1)) (μ := μ) (f := (L.toLp1 (V (k + 1)) : Ω → ℝ)))
          (ℱ (k - 1))
        have h5 := condExp_condExp_of_le (m₁ := ℱ (k - 1)) (m₂ := ℱ k) (μ := μ)
          (ℱ.mono (by omega : k - 1 ≤ k)) (ℱ.le k) (f := (L.toLp1 (X k) : Ω → ℝ))
        have h6 := condExp_condExp_of_le (m₁ := ℱ (k - 1)) (m₂ := ℱ k) (μ := μ)
          (ℱ.mono (by omega : k - 1 ≤ k)) (ℱ.le k) (f := (L.toLp1 (V (k + 1)) : Ω → ℝ))
        have h7 := condExp_condExp_of_le (m₁ := ℱ (k - 1)) (m₂ := ℱ k) (μ := μ)
          (ℱ.mono (by omega : k - 1 ≤ k)) (ℱ.le k) (f := (L.toLp1 (W k) : Ω → ℝ))
        have h8 := condExp_condExp_of_le (m₁ := ℱ (k - 1)) (m₂ := ℱ (k - 1)) (μ := μ)
          le_rfl (ℱ.le (k - 1)) (f := (L.toLp1 (X k) : Ω → ℝ))
        have h9 := condExp_condExp_of_le (m₁ := ℱ (k - 1)) (m₂ := ℱ (k - 1)) (μ := μ)
          le_rfl (ℱ.le (k - 1)) (f := (L.toLp1 (V (k + 1)) : Ω → ℝ))
        have hW0 := condExp_limit_bwd_ae_eq_zero L ℱ X W hW k
        filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, hW0] with
          ω ha hb hc hd he hf hg hi hj hh
        dsimp only [Y_fn] at ha hb ⊢
        rw [projDiff_def]
        rw [ha, Pi.add_apply, hb, Pi.add_apply, hc, Pi.sub_apply, he, hd, Pi.sub_apply,
          hf, hg, hi, hj, hh]
        simp
    · intro k
      have hY_coe : (L.toLp1 (Y k) : Ω → ℝ) =ᵐ[μ]
          (L.toLp1 (X k) : Ω → ℝ) - ((L.toLp1 (V k) : Ω → ℝ) - (L.toLp1 (W k) : Ω → ℝ)) +
            ((L.toLp1 (V (k + 1)) : Ω → ℝ) - (L.toLp1 (W (k + 1)) : Ω → ℝ)) := by
        dsimp only [Y, U]; rw [map_add, map_sub, map_sub, map_sub]
        filter_upwards [MeasureTheory.Lp.coeFn_add (L.toLp1 (X k) - (L.toLp1 (V k) - L.toLp1 (W k)))
            (L.toLp1 (V (k + 1)) - L.toLp1 (W (k + 1))),
          MeasureTheory.Lp.coeFn_sub (L.toLp1 (X k)) (L.toLp1 (V k) - L.toLp1 (W k)),
          MeasureTheory.Lp.coeFn_sub (L.toLp1 (V k)) (L.toLp1 (W k)),
          MeasureTheory.Lp.coeFn_sub (L.toLp1 (V (k + 1))) (L.toLp1 (W (k + 1)))] with ω h1 h2 h3 h4
        simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4]
      have hVfwd := fwd_recurrence_ae_eq L ℱ X V hV k
      have hWbwd := bwd_recurrence_ae_eq L ℱ X W hW k
      have hVk1 := condExp_limit_fwd_ae_eq L ℱ X V hV (k + 1)
      have hk1 : k + 1 - 1 = k := by omega
      rw [hk1] at hVk1
      filter_upwards [hY_coe, hVfwd, hWbwd, hVk1] with ω ha hb hc hd
      dsimp only [Y_fn]
      rw [projDiff_def]
      simp only [Pi.add_apply, Pi.sub_apply] at ha hb hc ⊢
      rw [ha, hb, hc, ← hd]; ring
    · intro k
      have hY_eq : Y k + U k - U (k + 1) = X k := by dsimp only [Y]; abel
      have hcoe : (L.toLp1 (Y k) : Ω → ℝ) + (L.toLp1 (U k) : Ω → ℝ) -
          (L.toLp1 (U (k + 1)) : Ω → ℝ) =ᵐ[μ] (L.toLp1 (Y k + U k - U (k + 1)) : Ω → ℝ) := by
        rw [map_sub L.toLp1 (Y k + U k) (U (k + 1)), map_add L.toLp1 (Y k) (U k)]
        filter_upwards [MeasureTheory.Lp.coeFn_sub (L.toLp1 (Y k) + L.toLp1 (U k))
            (L.toLp1 (U (k + 1))),
          MeasureTheory.Lp.coeFn_add (L.toLp1 (Y k)) (L.toLp1 (U k))] with ω h1 h2
        simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢; rw [h1, h2]
      exact (hcoe.trans (EventuallyEq.of_eq (by rw [hY_eq]))).symm
    · intro k
      have hlim : Tendsto (fun j : ℕ ↦
          eLpNorm ((L.toLp1 (V (k + 1)) : Ω → ℝ) -
            ∑ i ∈ Finset.range j, μ[(L.toLp1 (X (k + 1 + (i : ℤ))) : Ω → ℝ) | ℱ k])
            1 μ) atTop (𝓝 0) := by
        have hk1 : k + 1 - 1 = k := by omega
        have h1 := hV (k + 1); rw [hk1] at h1
        exact h1.congr fun j ↦ by rw [← eLpNorm_neg, neg_sub]
      refine (tendsto_add_atTop_iff_nat 1).mp (hlim.congr fun j ↦ eLpNorm_congr_ae ?_)
      have hU_coe : (L.toLp1 (U (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ) =ᵐ[μ]
          (L.toLp1 (V (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ) -
            (L.toLp1 (W (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ) := by
        dsimp only [U]; rw [map_sub]; exact MeasureTheory.Lp.coeFn_sub _ _
      have hce_U := condExp_congr_ae (m := ℱ k) (μ := μ) hU_coe
      have hce_sub := condExp_sub
        (lp1_integrable (L.toLp1 (V (k + ((j + 1 : ℕ) : ℤ)))))
        (lp1_integrable (L.toLp1 (W (k + ((j + 1 : ℕ) : ℤ))))) (ℱ k)
      have hW0 : μ[(L.toLp1 (W (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ k] =ᵐ[μ] 0 := by
        have hW_self := condExp_limit_bwd_ae_eq_zero L ℱ X W hW (k + ((j + 1 : ℕ) : ℤ))
        have htower := condExp_condExp_of_le (μ := μ)
          (ℱ.mono (by omega : k ≤ k + ((j + 1 : ℕ) : ℤ) - 1))
          (ℱ.le (k + ((j + 1 : ℕ) : ℤ) - 1))
          (f := (L.toLp1 (W (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ))
        have hce0 := condExp_congr_ae (m := ℱ k) (μ := μ) hW_self; rw [condExp_zero] at hce0
        exact htower.symm.trans hce0
      filter_upwards [hce_U, hce_sub, hW0, fwd_tail_condExp_ae_eq L ℱ X V hV k j] with ω ha hb hc hd
      simp only [Pi.sub_apply, Pi.zero_apply] at ha hb hc hd ⊢; rw [ha, hb, hc, sub_zero, hd]
    · intro k
      have hlim : Tendsto (fun j : ℕ ↦
          eLpNorm ((∑ r ∈ Finset.Icc 1 (j + 1), ((L.toLp1 (X (k + 1 - (r : ℤ))) : Ω → ℝ) -
              μ[(L.toLp1 (X (k + 1 - (r : ℤ))) : Ω → ℝ) | ℱ k])) -
            (L.toLp1 (W (k + 1)) : Ω → ℝ)) 1 μ) atTop (𝓝 0) := by
        have hk1 : k + 1 - 1 = k := by omega
        refine ((hW (k + 1)).comp (tendsto_add_atTop_nat 1)).congr fun j ↦ ?_
        simp only [Function.comp_apply, hk1]
      refine hlim.congr fun j ↦ eLpNorm_congr_ae ?_
      have hU_coe : (L.toLp1 (U (k - (j : ℤ))) : Ω → ℝ) =ᵐ[μ]
          (L.toLp1 (V (k - (j : ℤ))) : Ω → ℝ) - (L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) := by
        dsimp only [U]; rw [map_sub]; exact MeasureTheory.Lp.coeFn_sub _ _
      have hce_U := condExp_congr_ae (m := ℱ k) (μ := μ) hU_coe
      have hce_sub := condExp_sub
        (lp1_integrable (L.toLp1 (V (k - (j : ℤ)))))
        (lp1_integrable (L.toLp1 (W (k - (j : ℤ))))) (ℱ k)
      have hV0 : (L.toLp1 (V (k - (j : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (V (k - (j : ℤ))) : Ω → ℝ) | ℱ k] =ᵐ[μ] 0 := by
        have hV_self := condExp_limit_fwd_ae_eq L ℱ X V hV (k - (j : ℤ))
        have hsm : StronglyMeasurable[ℱ k]
            (μ[(L.toLp1 (V (k - (j : ℤ))) : Ω → ℝ) | ℱ (k - (j : ℤ) - 1)]) :=
          stronglyMeasurable_condExp.mono (ℱ.mono (by omega : k - (j : ℤ) - 1 ≤ k))
        have hce_V := condExp_congr_ae (m := ℱ k) (μ := μ) hV_self
        rw [condExp_of_stronglyMeasurable (ℱ.le k) hsm integrable_condExp] at hce_V
        filter_upwards [hV_self, hce_V] with ω ha hb
        simp only [Pi.sub_apply, Pi.zero_apply]; rw [← ha, hb, sub_self]
      have hW_tail := bwd_tail_sub_condExp_ae_eq L ℱ X W hW k j
      filter_upwards [hU_coe, hce_U, hce_sub, hV0, hW_tail] with ω ha hb hc hd he
      simp only [Pi.sub_apply, Pi.zero_apply] at ha hb hc hd he ⊢
      linarith [ha, hb, hc, hd, he]

/-- **Theorem 1, Part B (uniqueness)** (`arXiv:2311.03134`, Section 1): whenever both the
martingale-coboundary representation `(Y, U)` and the `L¹`-convergent series `(V_k, W_k)` hold,
we have `U_k = V_k - W_k` and `Y_k = X_k - (V_k - W_k) + (V_{k+1} - W_{k+1})` in `L.Carrier`. -/
theorem theorem_1_unique (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X Y U : ℤ → L.Carrier) (Y_fn : ℤ → Ω → ℝ)
    (hY : IsMartingaleDiffSeq ℱ μ Y_fn)
    (hY_ae : ∀ i : ℤ, (L.toLp1 (Y i) : Ω → ℝ) =ᵐ[μ] Y_fn i)
    (hX_decomp : ∀ i : ℤ, (L.toLp1 (X i) : Ω → ℝ) =ᵐ[μ]
      (L.toLp1 (Y i) : Ω → ℝ) + (L.toLp1 (U i) : Ω → ℝ) - (L.toLp1 (U (i + 1)) : Ω → ℝ))
    (hU_fwd : ∀ k : ℤ, Tendsto (fun i : ℕ ↦
      eLpNorm (μ[(L.toLp1 (U (k + (i : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0))
    (hU_bwd : ∀ k : ℤ, Tendsto (fun i : ℕ ↦
      eLpNorm ((L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0))
    (V W : ℤ → L.Carrier)
    (hV : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
        (L.toLp1 (V k) : Ω → ℝ)) 1 μ) atTop (𝓝 0))
    (hW : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) -
        (L.toLp1 (W k) : Ω → ℝ)) 1 μ) atTop (𝓝 0)) :
    (∀ k : ℤ, U k = V k - W k) ∧
      (∀ k : ℤ, Y k = X k - (V k - W k) + (V (k + 1) - W (k + 1))) := by
  have hU_eq : ∀ k : ℤ, U k = V k - W k := by
    intro k
    have hsm_Uk : StronglyMeasurable[mΩ]
        (μ[(L.toLp1 (U k) : Ω → ℝ) | ℱ (k - 1)]) :=
      (stronglyMeasurable_condExp (m := ℱ (k - 1)) (μ := μ)
        (f := (L.toLp1 (U k) : Ω → ℝ))).mono (ℱ.le (k - 1))
    have hV_ae := ae_eq_of_tendsto_eLpNorm_one
      (f := fun N ↦ ∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])
      (fun _ ↦ (integrable_finset_sum' _ fun _ _ ↦ integrable_condExp).aestronglyMeasurable)
      (MeasureTheory.Lp.aestronglyMeasurable _) hsm_Uk.aestronglyMeasurable (hV k)
      (fwdPartialSum_tendsto_condExp_U L ℱ X Y U Y_fn hY hY_ae hX_decomp hU_fwd k)
    have hW_ae := ae_eq_of_tendsto_eLpNorm_one
      (f := fun N ↦ ∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]))
      (fun _ ↦ (integrable_finset_sum' _ fun _ _ ↦
        (lp1_integrable _).sub integrable_condExp).aestronglyMeasurable)
      (MeasureTheory.Lp.aestronglyMeasurable _)
      (hsm_Uk.aestronglyMeasurable.sub (MeasureTheory.Lp.aestronglyMeasurable _)) (hW k)
      (bwdPartialSum_tendsto_sub_condExp_U L ℱ X Y U Y_fn hY hY_ae hX_decomp hU_bwd k)
    exact L.injective_toLp1 (MeasureTheory.Lp.ext_iff.mpr (by
      have hsub := MeasureTheory.Lp.coeFn_sub (L.toLp1 (V k)) (L.toLp1 (W k))
      rw [map_sub]
      filter_upwards [hsub, hV_ae, hW_ae] with ω h1 h2 h3
      simp only [Pi.sub_apply] at h1 h3 ⊢; rw [h1, h2, h3]; ring))
  refine ⟨hU_eq, fun k ↦ ?_⟩
  have hY_eq : Y k = X k - U k + U (k + 1) := by
    exact L.injective_toLp1 (MeasureTheory.Lp.ext_iff.mpr (by
      have hadd := MeasureTheory.Lp.coeFn_add (L.toLp1 (X k) - L.toLp1 (U k)) (L.toLp1 (U (k + 1)))
      have hsub := MeasureTheory.Lp.coeFn_sub (L.toLp1 (X k)) (L.toLp1 (U k))
      rw [map_add, map_sub]
      filter_upwards [hX_decomp k, hadd, hsub] with ω h1 h2 h3
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 ⊢; rw [h2, h3, h1]; ring))
  rw [hY_eq, hU_eq k, hU_eq (k + 1)]

/-- **Theorem 1, Part B (martingale difference series)** (`arXiv:2311.03134`, Section 1): the
symmetric partial sums `∑ i ∈ Finset.Icc (-N) N, P_k X_{k + i}` converge in `L¹(μ)` to `Y_k`. -/
theorem theorem_1_martingaleDiff_series (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X Y U : ℤ → L.Carrier) (Y_fn : ℤ → Ω → ℝ)
    (hY : IsMartingaleDiffSeq ℱ μ Y_fn)
    (hY_ae : ∀ i : ℤ, (L.toLp1 (Y i) : Ω → ℝ) =ᵐ[μ] Y_fn i)
    (hX_decomp : ∀ i : ℤ, (L.toLp1 (X i) : Ω → ℝ) =ᵐ[μ]
      (L.toLp1 (Y i) : Ω → ℝ) + (L.toLp1 (U i) : Ω → ℝ) - (L.toLp1 (U (i + 1)) : Ω → ℝ))
    (hU_fwd : ∀ k : ℤ, Tendsto (fun i : ℕ ↦
      eLpNorm (μ[(L.toLp1 (U (k + (i : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0))
    (hU_bwd : ∀ k : ℤ, Tendsto (fun i : ℕ ↦
      eLpNorm ((L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (U (k - (i : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0))
    (k : ℤ) :
    Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        projDiff ℱ μ k (L.toLp1 (X (k + i)) : Ω → ℝ)) -
        (L.toLp1 (Y k) : Ω → ℝ)) 1 μ) atTop (𝓝 0) := by
  have hsum_ae : ∀ N : ℕ,
      (∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        projDiff ℱ μ k (L.toLp1 (X (k + i)) : Ω → ℝ)) - (L.toLp1 (Y k) : Ω → ℝ) =ᵐ[μ]
      (μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k - 1)] -
        μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ k]) +
      ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
      ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ k]) := by
    intro N
    have hIcc : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        ((Finset.Icc 1 N).image (fun j : ℕ ↦ -(j : ℤ))) ∪
        ((Finset.range (N + 1)).image (fun j : ℕ ↦ (j : ℤ))) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hi; by_cases hneg : i < 0
        · left; set j := (-i).toNat
          have hj : (j : ℤ) = -i := Int.toNat_of_nonneg (by omega); exact ⟨j, by omega, by omega⟩
        · right; set j := i.toNat
          have hj : (j : ℤ) = i := Int.toNat_of_nonneg (by omega); exact ⟨j, by omega, hj⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
    have hdisj : Disjoint
        ((Finset.Icc 1 N).image (fun j : ℕ ↦ -(j : ℤ)))
        ((Finset.range (N + 1)).image (fun j : ℕ ↦ (j : ℤ))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range] at hx1 hx2
      rcases hx1 with ⟨j₁, hj₁, rfl⟩; rcases hx2 with ⟨j₂, hj₂, h12⟩; omega
    have hproj_step : ∀ m : ℤ,
        projDiff ℱ μ k (L.toLp1 (X m) : Ω → ℝ) =ᵐ[μ]
          projDiff ℱ μ k (L.toLp1 (Y m) : Ω → ℝ) +
          projDiff ℱ μ k (L.toLp1 (U m) : Ω → ℝ) -
          projDiff ℱ μ k (L.toLp1 (U (m + 1)) : Ω → ℝ) := by
      intro m
      have hce1 := condExp_congr_ae (m := ℱ k) (μ := μ) (hX_decomp m)
      have hce2 := condExp_congr_ae (m := ℱ (k - 1)) (μ := μ) (hX_decomp m)
      have hs1a := condExp_sub
        ((lp1_integrable (L.toLp1 (Y m))).add (lp1_integrable (L.toLp1 (U m))))
        (lp1_integrable (L.toLp1 (U (m + 1)))) (ℱ k)
      have hs1b := condExp_add
        (lp1_integrable (L.toLp1 (Y m))) (lp1_integrable (L.toLp1 (U m))) (ℱ k)
      have hs2a := condExp_sub
        ((lp1_integrable (L.toLp1 (Y m))).add (lp1_integrable (L.toLp1 (U m))))
        (lp1_integrable (L.toLp1 (U (m + 1)))) (ℱ (k - 1))
      have hs2b := condExp_add
        (lp1_integrable (L.toLp1 (Y m))) (lp1_integrable (L.toLp1 (U m))) (ℱ (k - 1))
      filter_upwards [hce1, hce2, hs1a, hs1b, hs2a, hs2b] with ω ha hb hc hd he hf
      simp only [projDiff_apply, Pi.add_apply, Pi.sub_apply] at ha hb hc hd he hf ⊢
      rw [ha, hb, hc, hd, he, hf]; ring
    have hproj_Y_zero : ∀ m : ℤ, m ≠ k →
        projDiff ℱ μ k (L.toLp1 (Y m) : Ω → ℝ) =ᵐ[μ] 0 := by
      intro m hmk
      by_cases hgt : k < m
      · have hm1 : k ≤ m - 1 := by omega
        have hm2 : k - 1 ≤ m - 1 := by omega
        have hY0 : μ[Y_fn m | ℱ (m - 1)] =ᵐ[μ] 0 := hY.2.2 m
        have hk_ae : μ[(L.toLp1 (Y m) : Ω → ℝ) | ℱ k] =ᵐ[μ] 0 := by
          have ht := condExp_condExp_of_le (m₁ := ℱ k) (m₂ := ℱ (m - 1)) (μ := μ)
            (ℱ.mono hm1) (ℱ.le (m - 1)) (f := (L.toLp1 (Y m) : Ω → ℝ))
          have hc1 := condExp_congr_ae (m := ℱ k) (μ := μ)
            ((condExp_congr_ae (m := ℱ (m - 1)) (μ := μ) (hY_ae m)).trans hY0)
          rw [condExp_zero] at hc1
          exact ht.symm.trans hc1
        have hk1_ae : μ[(L.toLp1 (Y m) : Ω → ℝ) | ℱ (k - 1)] =ᵐ[μ] 0 := by
          have ht := condExp_condExp_of_le (m₁ := ℱ (k - 1)) (m₂ := ℱ (m - 1)) (μ := μ)
            (ℱ.mono hm2) (ℱ.le (m - 1)) (f := (L.toLp1 (Y m) : Ω → ℝ))
          have hc1 := condExp_congr_ae (m := ℱ (k - 1)) (μ := μ)
            ((condExp_congr_ae (m := ℱ (m - 1)) (μ := μ) (hY_ae m)).trans hY0)
          rw [condExp_zero] at hc1
          exact ht.symm.trans hc1
        filter_upwards [hk_ae, hk1_ae] with ω ha hb
        simp only [projDiff_apply, Pi.zero_apply]; rw [ha, hb, sub_self]
      · have hlt : m ≤ k - 1 := by omega
        have hsm1 : StronglyMeasurable[ℱ (k - 1)] (Y_fn m) :=
          (hY.1 m).mono (ℱ.mono hlt)
        have hsm2 : StronglyMeasurable[ℱ k] (Y_fn m) :=
          (hY.1 m).mono (ℱ.mono (by omega : m ≤ k))
        have hk_ae : μ[(L.toLp1 (Y m) : Ω → ℝ) | ℱ k] =ᵐ[μ] Y_fn m :=
          (condExp_congr_ae (m := ℱ k) (μ := μ) (hY_ae m)).trans
            (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k) hsm2 (hY.2.1 m)))
        have hk1_ae : μ[(L.toLp1 (Y m) : Ω → ℝ) | ℱ (k - 1)] =ᵐ[μ] Y_fn m :=
          (condExp_congr_ae (m := ℱ (k - 1)) (μ := μ) (hY_ae m)).trans
            (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le (k - 1)) hsm1 (hY.2.1 m)))
        filter_upwards [hk_ae, hk1_ae] with ω ha hb
        simp only [projDiff_apply, Pi.zero_apply]; rw [ha, hb, sub_self]
    have hproj_Yk : projDiff ℱ μ k (L.toLp1 (Y k) : Ω → ℝ) =ᵐ[μ]
        (L.toLp1 (Y k) : Ω → ℝ) := by
      have hk_ae : μ[(L.toLp1 (Y k) : Ω → ℝ) | ℱ k] =ᵐ[μ] Y_fn k :=
        (condExp_congr_ae (m := ℱ k) (μ := μ) (hY_ae k)).trans
          (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k) (hY.1 k) (hY.2.1 k)))
      have hk1_ae : μ[(L.toLp1 (Y k) : Ω → ℝ) | ℱ (k - 1)] =ᵐ[μ] 0 :=
        (condExp_congr_ae (m := ℱ (k - 1)) (μ := μ) (hY_ae k)).trans (hY.2.2 k)
      filter_upwards [hk_ae, hk1_ae, hY_ae k] with ω ha hb hc
      simp only [projDiff_apply]; rw [ha, hb, hc]; simp
    have hpos_sum : (∑ j ∈ Finset.range (N + 1),
        projDiff ℱ μ k (L.toLp1 (X (k + (j : ℤ))) : Ω → ℝ)) =ᵐ[μ]
        (L.toLp1 (Y k) : Ω → ℝ) +
          projDiff ℱ μ k (L.toLp1 (U k) : Ω → ℝ) -
          projDiff ℱ μ k (L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) := by
      have htail := eventuallyEq_finset_sum
        (f := fun j : ℕ ↦ projDiff ℱ μ k (L.toLp1 (X (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ))
        (g := fun j : ℕ ↦
          projDiff ℱ μ k (L.toLp1 (U (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ) -
          projDiff ℱ μ k (L.toLp1 (U (k + ((j + 1 : ℕ) : ℤ) + 1)) : Ω → ℝ))
        (Finset.range N) fun j _ ↦ by
        filter_upwards [hproj_step (k + ((j + 1 : ℕ) : ℤ)),
          hproj_Y_zero (k + ((j + 1 : ℕ) : ℤ)) (by omega)] with ω ha hb
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at ha hb ⊢
        rw [ha, hb, zero_add]
      have hk0 : k + ((0 : ℕ) : ℤ) = k := by simp
      have htel : ∀ (M : ℕ) (ω : Ω), (∑ j ∈ Finset.range M,
          (projDiff ℱ μ k (L.toLp1 (U (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ) ω -
            projDiff ℱ μ k (L.toLp1 (U (k + ((j + 1 : ℕ) : ℤ) + 1)) : Ω → ℝ) ω)) =
          projDiff ℱ μ k (L.toLp1 (U (k + 1)) : Ω → ℝ) ω -
          projDiff ℱ μ k (L.toLp1 (U (k + ((M + 1 : ℕ) : ℤ))) : Ω → ℝ) ω := by
        intro M ω
        induction M with
        | zero => simp
        | succ M ih =>
            rw [Finset.sum_range_succ, ih]
            have hi1 : k + ((M + 1 : ℕ) : ℤ) + 1 = k + ((M + 1 + 1 : ℕ) : ℤ) := by
              push_cast; ring
            rw [hi1]; ring
      filter_upwards [hproj_step k, hproj_Yk, htail] with ω ha hb hc
      rw [Finset.sum_range_succ']
      simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply] at ha hb hc ⊢
      rw [hk0, ha, hb, hc, htel N ω]; ring
    have hneg_sum : (∑ j ∈ Finset.Icc 1 N,
        projDiff ℱ μ k (L.toLp1 (X (k - (j : ℤ))) : Ω → ℝ)) =ᵐ[μ]
        projDiff ℱ μ k (L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
          projDiff ℱ μ k (L.toLp1 (U k) : Ω → ℝ) := by
      have hterms := eventuallyEq_finset_sum
        (f := fun j : ℕ ↦ projDiff ℱ μ k (L.toLp1 (X (k - (j : ℤ))) : Ω → ℝ))
        (g := fun j : ℕ ↦
          projDiff ℱ μ k (L.toLp1 (U (k - (j : ℤ))) : Ω → ℝ) -
          projDiff ℱ μ k (L.toLp1 (U (k - (j : ℤ) + 1)) : Ω → ℝ))
        (Finset.Icc 1 N) fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        filter_upwards [hproj_step (k - (j : ℤ)),
          hproj_Y_zero (k - (j : ℤ)) (by omega)] with ω ha hb
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at ha hb ⊢
        rw [ha, hb, zero_add]
      filter_upwards [hterms] with ω ha
      simp only [Finset.sum_apply, Pi.sub_apply] at ha ⊢
      rw [ha]
      have htel := sum_Icc_one_sub
        (fun j : ℕ ↦ projDiff ℱ μ k (L.toLp1 (U (k - (j : ℤ))) : Ω → ℝ) ω) N
      have htel' : (∑ j ∈ Finset.Icc 1 N,
          (projDiff ℱ μ k (L.toLp1 (U (k - (j : ℤ))) : Ω → ℝ) ω -
            projDiff ℱ μ k (L.toLp1 (U (k - (j : ℤ) + 1)) : Ω → ℝ) ω)) =
          projDiff ℱ μ k (L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) ω -
          projDiff ℱ μ k (L.toLp1 (U (k - ((0 : ℕ) : ℤ))) : Ω → ℝ) ω := by
        rw [← htel]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hi : k - ((j - 1 : ℕ) : ℤ) = k - (j : ℤ) + 1 := by omega
        rw [hi]
      have h0' : k - ((0 : ℕ) : ℤ) = k := by simp
      rw [htel', h0']
    filter_upwards [hpos_sum, hneg_sum] with ω ha hb
    rw [hIcc, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat_inj.mp (neg_inj.mp h)),
      Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat_inj.mp h)]
    simp only [← sub_eq_add_neg, Pi.add_apply, Pi.sub_apply] at ha hb ⊢
    rw [ha, hb]
    simp only [projDiff_apply]
    ring
  have ht1 : Tendsto (fun N : ℕ ↦
      eLpNorm (μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) 1 μ) atTop (𝓝 0) := by
    refine ((hU_fwd (k - 1)).comp (tendsto_add_atTop_nat 2)).congr fun N ↦ ?_
    have hidx : k - 1 + ((N + 2 : ℕ) : ℤ) = k + ((N + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [Function.comp_apply, hidx]
  have ht2 : Tendsto (fun N : ℕ ↦
      eLpNorm (μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0) :=
    (hU_fwd k).comp (tendsto_add_atTop_nat 1)
  have ht3 : Tendsto (fun N : ℕ ↦
      eLpNorm ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) 1 μ) atTop (𝓝 0) := by
    have h1 := (hU_bwd (k - 1)).comp (tendsto_sub_atTop_nat 1)
    rw [tendsto_atTop'] at h1 ⊢
    intro s hs; obtain ⟨N₀, hN₀⟩ := h1 s hs
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hidx : k - 1 - ((N - 1 : ℕ) : ℤ) = k - (N : ℤ) := by omega
    have hN0 := hN₀ N (le_trans (le_max_left _ _) hN)
    simp only [Function.comp_apply, hidx] at hN0; exact hN0
  have hsum_tendsto : Tendsto (fun N : ℕ ↦
      eLpNorm (μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) 1 μ +
      eLpNorm (μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ +
      eLpNorm ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) 1 μ +
      eLpNorm ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0) := by
    simpa using ((ht1.add ht2).add ht3).add (hU_bwd k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
    (fun _ ↦ OrderBot.bot_le _) fun N ↦ ?_
  dsimp only
  refine (eLpNorm_congr_ae (hsum_ae N)).le.trans ?_
  have hs1 := eLpNorm_sub_le (p := 1) (μ := μ) le_rfl
    (f := (μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k - 1)] -
      μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ k]) +
      ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
      μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)]))
    (g := (L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
      μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ k])
  have hs2 := eLpNorm_add_le (p := 1) (μ := μ) le_rfl
    (f := μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k - 1)] -
      μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ k])
    (g := (L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
      μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)])
  have hs3 := eLpNorm_sub_le (p := 1) (μ := μ) le_rfl
    (f := μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k - 1)])
    (g := μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ k])
  calc eLpNorm ((μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k - 1)] -
        μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ k]) +
        ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
        ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ k])) 1 μ
    _ ≤ eLpNorm ((μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k - 1)] -
          μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ k]) +
          ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) 1 μ +
        eLpNorm ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ := hs1
    _ ≤ eLpNorm (μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k - 1)] -
          μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ +
        eLpNorm ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) 1 μ +
        eLpNorm ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ := by gcongr
    _ ≤ eLpNorm (μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) 1 μ +
        eLpNorm (μ[(L.toLp1 (U (k + ((N + 1 : ℕ) : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ +
        eLpNorm ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) 1 μ +
        eLpNorm ((L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (U (k - (N : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ := by gcongr

end MainTheorems

end Papers.arxiv_2311_03134
