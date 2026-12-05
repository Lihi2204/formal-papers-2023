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

import Papers.arxiv_2311_03134.MartingaleCoboundary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Martingale-Coboundary Decomposition in Banach Norm (Corollary 3)

This module formalizes Corollary 3 of Dalibor Volný, *Martingale approximation of non-stationary
stochastic processes* (`arXiv:2311.03134`, Section 1, lines 250–258):

1. `corollary_3_equiv`: if forward and backward martingale convergence hold in the Banach norm of
   `L.Carrier`, then the martingale-coboundary decomposition equivalence of Theorem 1 holds with
   convergence in `L.Carrier` replacing `L¹(μ)` convergence.
2. `corollary_3_Lp`: specialization of `corollary_3_equiv` to `L^p(μ)` for `1 ≤ p < ∞`.

## Main declarations

* `Papers.arxiv_2311_03134.corollary_3_equiv`
* `Papers.arxiv_2311_03134.corollary_3_Lp`

## Source correspondence

* `main.tex`, Section 1, Corollary 3 (lines 250–258).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_03134

section Corollary3

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma lp1_integrable' (x : MeasureTheory.Lp ℝ 1 μ) : Integrable (x : Ω → ℝ) μ :=
  (MeasureTheory.Lp.memLp x).integrable le_rfl

omit [IsProbabilityMeasure μ] in
private lemma coeFn_finset_sum_lp1' {ι : Type*} (s : Finset ι)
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
private lemma coeFn_finset_sum_lp' {p : ℝ≥0∞} {ι : Type*} (s : Finset ι)
    (f : ι → MeasureTheory.Lp ℝ p μ) :
    ((∑ i ∈ s, f i : MeasureTheory.Lp ℝ p μ) : Ω → ℝ) =ᵐ[μ] ∑ i ∈ s, (f i : Ω → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact MeasureTheory.Lp.coeFn_zero ℝ p μ
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      filter_upwards [MeasureTheory.Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω h1 h2
      rw [h1, Pi.add_apply, h2, Pi.add_apply, Finset.sum_apply]

omit [IsProbabilityMeasure μ] in
private lemma eventuallyEq_finset_sum' {ι : Type*} (s : Finset ι) {f g : ι → Ω → ℝ}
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
private lemma integrable_finset_sum'' {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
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
private lemma condExp_finset_sum_ae' {ι : Type*} (m : MeasurableSpace Ω) (s : Finset ι)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[∑ i ∈ s, f i | m] =ᵐ[μ] ∑ i ∈ s, μ[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condExp_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (condExp_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum'' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) m).trans ?_
      exact EventuallyEq.rfl.add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [IsProbabilityMeasure μ] in
private lemma eLpNorm_one_sub_eq_zero_iff' {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f - g) 1 μ = 0 ↔ f =ᵐ[μ] g := by
  have _ := hf.sub hg
  rw [eLpNorm_eq_zero_iff one_ne_zero]
  exact sub_ae_eq_zero (f := f) (g := g)

omit [IsProbabilityMeasure μ] in
private lemma eLpNorm_one_sub_le_add' {f g h : Ω → ℝ}
    (hfg : AEStronglyMeasurable (f - g) μ) (hgh : AEStronglyMeasurable (g - h) μ) :
    eLpNorm (f - h) 1 μ ≤ eLpNorm (f - g) 1 μ + eLpNorm (g - h) 1 μ := by
  have _ := hfg; have _ := hgh
  have heq : f - h = (f - g) + (g - h) := by funext ω; simp
  rw [heq]
  exact eLpNorm_add_le (f := f - g) (g := g - h) le_rfl

omit [IsProbabilityMeasure μ] in
private lemma tendsto_eLpNorm_one_condExp_of_tendsto' {m : MeasurableSpace Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (ht : Tendsto (fun n ↦ eLpNorm (f n - g) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (μ[f n | m] - μ[g | m]) 1 μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) fun n ↦ ?_
  dsimp only
  rw [eLpNorm_congr_ae (condExp_sub (hf n) hg m).symm]
  exact eLpNorm_condExp_le_eLpNorm (f n - g) le_rfl

omit [IsProbabilityMeasure μ] in
private lemma ae_eq_of_tendsto_eLpNorm_one' {f : ℕ → Ω → ℝ} {g₁ g₂ : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ)
    (ht₁ : Tendsto (fun n ↦ eLpNorm (f n - g₁) 1 μ) atTop (𝓝 0))
    (ht₂ : Tendsto (fun n ↦ eLpNorm (f n - g₂) 1 μ) atTop (𝓝 0)) :
    g₁ =ᵐ[μ] g₂ := by
  rw [← eLpNorm_one_sub_eq_zero_iff' hg₁ hg₂]
  have hle : ∀ n : ℕ, eLpNorm (g₁ - g₂) 1 μ ≤ eLpNorm (f n - g₁) 1 μ + eLpNorm (f n - g₂) 1 μ := by
    intro n
    have h1 : eLpNorm (g₁ - f n) 1 μ = eLpNorm (f n - g₁) 1 μ := by
      rw [← eLpNorm_neg, neg_sub]
    exact (eLpNorm_one_sub_le_add' (hg₁.sub (hf n)) ((hf n).sub hg₂)).trans_eq (by rw [h1])
  have hlim : Tendsto (fun n ↦ eLpNorm (f n - g₁) 1 μ + eLpNorm (f n - g₂) 1 μ) atTop (𝓝 0) := by
    simpa using ht₁.add ht₂
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

private lemma sum_Icc_one_sub' {E : Type*} [AddCommGroup E] (g : ℕ → E) (N : ℕ) :
    (∑ i ∈ Finset.Icc 1 N, (g i - g (i - 1))) = g N - g 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      abel

private lemma fwdPartialSum_ae_eq' (L : DistInvariantSpace μ)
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
      ((lp1_integrable' (L.toLp1 (U (k + (i : ℤ))))).sub
        (lp1_integrable' (L.toLp1 (U (k + ((i + 1 : ℕ) : ℤ)))))) (ℱ (k - 1))
    have hce3 := condExp_sub
      (lp1_integrable' (L.toLp1 (U (k + (i : ℤ)))))
      (lp1_integrable' (L.toLp1 (U (k + ((i + 1 : ℕ) : ℤ))))) (ℱ (k - 1))
    have hY0 := hY.condExp_ae_eq_zero_of_le (m := k - 1) (j := k + (i : ℤ)) (by omega)
    filter_upwards [hce1, hce2, hce3, hY0] with ω ha hb hc hd
    rw [ha, hb, Pi.add_apply, hd, Pi.zero_apply, zero_add, hc]
  have hsum := eventuallyEq_finset_sum' (Finset.range N) fun i _ ↦ hterm i
  refine hsum.trans (EventuallyEq.of_eq ?_)
  rw [Finset.sum_range_sub']; simp

private lemma bwdPartialSum_ae_eq' (L : DistInvariantSpace μ)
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
      ((lp1_integrable' (L.toLp1 (U (k - (i : ℤ))))).sub
        (lp1_integrable' (L.toLp1 (U (k - ((i - 1 : ℕ) : ℤ)))))) (ℱ (k - 1))
    have hce3 := condExp_sub
      (lp1_integrable' (L.toLp1 (U (k - (i : ℤ)))))
      (lp1_integrable' (L.toLp1 (U (k - ((i - 1 : ℕ) : ℤ))))) (ℱ (k - 1))
    have hYsub := hY.sub_condExp_ae_eq_zero_of_le (m := k - 1) (j := k - (i : ℤ)) (by omega)
    filter_upwards [hX, hce1, hce2, hce3, hYsub] with ω ha hb hc hd he
    have he0 : Y_fn (k - (i : ℤ)) ω - μ[Y_fn (k - (i : ℤ)) | ℱ (k - 1)] ω = 0 := he
    dsimp only [g, Pi.sub_apply]
    rw [ha, hb, hc]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hd]
    simp only [Pi.sub_apply]
    linarith
  have hsum := eventuallyEq_finset_sum' (Finset.Icc 1 N) hterm
  refine hsum.trans (EventuallyEq.of_eq ?_)
  rw [sum_Icc_one_sub']; simp [g]

private lemma condExp_limit_fwd_ae_eq' (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (X : ℤ → L.Carrier) (V : ℤ → L.Carrier)
    (hV : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
      eLpNorm ((∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
        (L.toLp1 (V k) : Ω → ℝ)) 1 μ) atTop (𝓝 0))
    (k : ℤ) :
    μ[(L.toLp1 (V k) : Ω → ℝ) | ℱ (k - 1)] =ᵐ[μ] (L.toLp1 (V k) : Ω → ℝ) := by
  let S : ℕ → Ω → ℝ := fun N ↦
    ∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]
  have hS_int : ∀ N, Integrable (S N) μ := fun _ ↦
    integrable_finset_sum'' _ fun _ _ ↦ integrable_condExp
  have hS_sm : ∀ N, StronglyMeasurable[ℱ (k - 1)] (S N) := fun _ ↦
    Finset.stronglyMeasurable_sum _ fun _ _ ↦ stronglyMeasurable_condExp
  have hce_S : ∀ N, μ[S N | ℱ (k - 1)] = S N := fun N ↦
    condExp_of_stronglyMeasurable (ℱ.le (k - 1)) (hS_sm N) (hS_int N)
  have hlim_ce := tendsto_eLpNorm_one_condExp_of_tendsto' (m := ℱ (k - 1)) hS_int
    (lp1_integrable' (L.toLp1 (V k))) (hV k)
  simp_rw [hce_S] at hlim_ce
  exact ae_eq_of_tendsto_eLpNorm_one' (fun N ↦ (hS_int N).aestronglyMeasurable)
    ((stronglyMeasurable_condExp (m := ℱ (k - 1)) (μ := μ)
      (f := (L.toLp1 (V k) : Ω → ℝ))).mono (ℱ.le (k - 1))).aestronglyMeasurable
    (MeasureTheory.Lp.aestronglyMeasurable _) hlim_ce (hV k)

private lemma condExp_limit_bwd_ae_eq_zero' (L : DistInvariantSpace μ)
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
    integrable_finset_sum'' _ fun _ _ ↦ (lp1_integrable' _).sub integrable_condExp
  have hce_S : ∀ N, μ[S N | ℱ (k - 1)] =ᵐ[μ] 0 := by
    intro N
    have h1 := condExp_finset_sum_ae' (ℱ (k - 1)) (Finset.Icc 1 N)
      (fun i ↦ (L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])
      (fun i _ ↦ (lp1_integrable' (L.toLp1 (X (k - (i : ℤ))))).sub integrable_condExp)
    refine h1.trans ?_
    have hterm : ∀ i ∈ Finset.Icc 1 N,
        μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)] | ℱ (k - 1)] =ᵐ[μ] 0 := by
      intro i _
      have hsub := condExp_sub
        (lp1_integrable' (L.toLp1 (X (k - (i : ℤ)))))
        (integrable_condExp (m := ℱ (k - 1)) (μ := μ)
          (f := (L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ))) (ℱ (k - 1))
      have hidem := condExp_condExp_of_le (μ := μ) (m₁ := ℱ (k - 1)) (m₂ := ℱ (k - 1))
        le_rfl (ℱ.le (k - 1)) (f := (L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ))
      filter_upwards [hsub, hidem] with ω ha hb
      simp [ha, hb]
    exact (eventuallyEq_finset_sum' (Finset.Icc 1 N) hterm).trans (EventuallyEq.of_eq (by simp))
  have hlim_ce := tendsto_eLpNorm_one_condExp_of_tendsto' (m := ℱ (k - 1)) hS_int
    (lp1_integrable' (L.toLp1 (W k))) (hW k)
  have hlim0 : Tendsto (fun _ : ℕ ↦ eLpNorm ((0 : Ω → ℝ) - μ[(L.toLp1 (W k) : Ω → ℝ) | ℱ (k - 1)])
      1 μ) atTop (𝓝 0) :=
    hlim_ce.congr fun N ↦ eLpNorm_congr_ae ((hce_S N).sub EventuallyEq.rfl)
  have _ := (integrable_condExp (m := ℱ (k - 1)) (μ := μ)
    (f := (L.toLp1 (W k) : Ω → ℝ))).aestronglyMeasurable
  have h0_eq : eLpNorm ((0 : Ω → ℝ) - μ[(L.toLp1 (W k) : Ω → ℝ) | ℱ (k - 1)]) 1 μ = 0 :=
    tendsto_const_nhds_iff.mp hlim0
  rw [zero_sub, eLpNorm_neg, eLpNorm_eq_zero_iff one_ne_zero] at h0_eq
  exact h0_eq

private lemma fwd_tail_condExp_ae_eq' (L : DistInvariantSpace μ)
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
    integrable_finset_sum'' _ fun _ _ ↦ integrable_condExp
  have hce_S : ∀ N : ℕ, μ[S (k + (j + 1 : ℕ)) N | ℱ k] =ᵐ[μ]
      S (k + 1) (j + N) - S (k + 1) j := by
    intro N
    have hce := condExp_finset_sum_ae' (ℱ k) (Finset.range N) _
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
    have hsum_ae := eventuallyEq_finset_sum' (Finset.range N) hterm
    refine hce.trans (hsum_ae.trans (EventuallyEq.of_eq ?_))
    dsimp only [S]
    rw [Finset.sum_range_add]
    funext ω; simp
  have hlim1 : Tendsto (fun N ↦
      eLpNorm ((S (k + 1) (j + N) - S (k + 1) j) -
        μ[(L.toLp1 (V (k + (j + 1 : ℕ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0) := by
    have hce := tendsto_eLpNorm_one_condExp_of_tendsto' (m := ℱ k) (hS_int (k + (j + 1 : ℕ)))
      (lp1_integrable' (L.toLp1 (V (k + (j + 1 : ℕ))))) (hV (k + (j + 1 : ℕ)))
    exact hce.congr fun N ↦ eLpNorm_congr_ae ((hce_S N).sub EventuallyEq.rfl)
  have hlim2 : Tendsto (fun N ↦
      eLpNorm ((S (k + 1) (j + N) - S (k + 1) j) -
        ((L.toLp1 (V (k + 1)) : Ω → ℝ) - S (k + 1) j)) 1 μ) atTop (𝓝 0) := by
    have hshift := (hV (k + 1)).comp (tendsto_add_atTop_nat j)
    refine hshift.congr fun N ↦ eLpNorm_congr_ae (EventuallyEq.of_eq ?_)
    dsimp only [S]; funext ω; simp [add_comm]
  have hae := ae_eq_of_tendsto_eLpNorm_one'
    (fun N ↦ ((hS_int (k + 1) (j + N)).sub (hS_int (k + 1) j)).aestronglyMeasurable)
    ((stronglyMeasurable_condExp (m := ℱ k) (μ := μ)
      (f := (L.toLp1 (V (k + (j + 1 : ℕ))) : Ω → ℝ))).mono (ℱ.le k)).aestronglyMeasurable
    ((MeasureTheory.Lp.aestronglyMeasurable _).sub (hS_int (k + 1) j).aestronglyMeasurable)
    hlim1 hlim2
  refine hae.trans (EventuallyEq.of_eq ?_)
  dsimp only [S]
  have hk1 : k + 1 - 1 = k := by omega
  rw [hk1]

private lemma bwd_tail_sub_condExp_ae_eq' (L : DistInvariantSpace μ)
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
    integrable_finset_sum'' _ fun _ _ ↦ (lp1_integrable' _).sub integrable_condExp
  have hsub_S : ∀ N : ℕ, S (k - (j : ℤ)) N - μ[S (k - (j : ℤ)) N | ℱ k] =ᵐ[μ]
      S (k + 1) (j + 1 + N) - S (k + 1) (j + 1) := by
    intro N
    have hce := condExp_finset_sum_ae' (ℱ k) (Finset.Icc 1 N)
      (fun i ↦ (L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ) -
        μ[(L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ) | ℱ (k - (j : ℤ) - 1)])
      (fun i _ ↦ (lp1_integrable' (L.toLp1 (X (k - (j : ℤ) - (i : ℤ))))).sub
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
        (lp1_integrable' (L.toLp1 (X (k - (j : ℤ) - (i : ℤ)))))
        (integrable_condExp (m := ℱ (k - (j : ℤ) - 1)) (μ := μ)
          (f := (L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ))) (ℱ k)
      have hidem := condExp_of_stronglyMeasurable (ℱ.le k)
        ((stronglyMeasurable_condExp (m := ℱ (k - (j : ℤ) - 1)) (μ := μ)
          (f := (L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ))).mono
          (ℱ.mono (by omega : k - (j : ℤ) - 1 ≤ k)))
        (integrable_condExp (m := ℱ (k - (j : ℤ) - 1)) (μ := μ)
          (f := (L.toLp1 (X (k - (j : ℤ) - (i : ℤ))) : Ω → ℝ)))
      have hidx : k + 1 - ((j + 1 + i : ℕ) : ℤ) = k - (j : ℤ) - (i : ℤ) := by
        push_cast; ring
      have hk1 : k + 1 - 1 = k := by omega
      rw [hidx, hk1]
      filter_upwards [hsub] with ω ha
      simp only [ha, hidem, Pi.sub_apply]
      ring
    have hsum_ae := eventuallyEq_finset_sum' (Finset.Icc 1 N) hterm
    have hIcc : Finset.Icc 1 (j + 1 + N) =
        Finset.Icc 1 (j + 1) ∪
          (Finset.Icc 1 N).map ⟨fun x : ℕ ↦ x + (j + 1), add_left_injective _⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hx1, hx2⟩
        by_cases hle : x ≤ j + 1
        · exact Or.inl ⟨hx1, hle⟩
        · exact Or.inr ⟨x - (j + 1), ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨hx1, hx2⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.Icc 1 (j + 1))
        ((Finset.Icc 1 N).map ⟨fun x : ℕ ↦ x + (j + 1), add_left_injective _⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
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
    have hce := tendsto_eLpNorm_one_condExp_of_tendsto' (m := ℱ k) (hS_int (k - (j : ℤ)))
      (lp1_integrable' (L.toLp1 (W (k - (j : ℤ))))) (hW (k - (j : ℤ)))
    have hsum : Tendsto (fun N ↦
        eLpNorm (S (k - (j : ℤ)) N - (L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ)) 1 μ +
          eLpNorm (μ[S (k - (j : ℤ)) N | ℱ k] -
            μ[(L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) | ℱ k]) 1 μ) atTop (𝓝 0) := by
      have hW' : Tendsto (fun N ↦ eLpNorm (S (k - (j : ℤ)) N -
          (L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ)) 1 μ) atTop (𝓝 0) := hW (k - (j : ℤ))
      simpa using hW'.add hce
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) fun N ↦ ?_
    refine (eLpNorm_congr_ae ((hsub_S N).symm.sub EventuallyEq.rfl)).le.trans ?_
    have heq : (S (k - (j : ℤ)) N - μ[S (k - (j : ℤ)) N | ℱ k]) -
        ((L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) | ℱ k]) =
        (S (k - (j : ℤ)) N - (L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ)) +
          (-(μ[S (k - (j : ℤ)) N | ℱ k] -
            μ[(L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) | ℱ k])) := by
      funext ω; simp; ring
    rw [heq]
    have h1_aesm : AEStronglyMeasurable
        (S (k - (j : ℤ)) N - (L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ)) μ :=
      (hS_int (k - (j : ℤ)) N).aestronglyMeasurable.sub (MeasureTheory.Lp.aestronglyMeasurable _)
    have h2_aesm : AEStronglyMeasurable
        (-(μ[S (k - (j : ℤ)) N | ℱ k] - μ[(L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) | ℱ k])) μ :=
      (integrable_condExp (m := ℱ k).sub (integrable_condExp (m := ℱ k))).aestronglyMeasurable.neg
    refine (eLpNorm_add_le le_rfl).trans_eq ?_
    rw [eLpNorm_neg]
  have hlim2 : Tendsto (fun N ↦
      eLpNorm ((S (k + 1) (j + 1 + N) - S (k + 1) (j + 1)) -
        ((L.toLp1 (W (k + 1)) : Ω → ℝ) - S (k + 1) (j + 1))) 1 μ) atTop (𝓝 0) := by
    have hshift := (hW (k + 1)).comp (tendsto_add_atTop_nat (j + 1))
    refine hshift.congr fun N ↦ eLpNorm_congr_ae (EventuallyEq.of_eq ?_)
    dsimp only [S]; funext ω; simp [add_comm]
  have hae := ae_eq_of_tendsto_eLpNorm_one'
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

private lemma toLp1_sum_condExpOp {ι : Type*} (L : DistInvariantSpace μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (s : Finset ι) (f : ι → L.Carrier) :
    (L.toLp1 (∑ i ∈ s, L.condExpOp hm (f i)) : Ω → ℝ) =ᵐ[μ]
      ∑ i ∈ s, μ[(L.toLp1 (f i) : Ω → ℝ) | m] := by
  rw [map_sum]
  exact (coeFn_finset_sum_lp1' s fun i ↦ L.toLp1 (L.condExpOp hm (f i))).trans
    (eventuallyEq_finset_sum' s fun i _ ↦ L.toLp1_condExpOp_ae_eq hm (f i))

private lemma toLp1_sum_sub_condExpOp {ι : Type*} (L : DistInvariantSpace μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (s : Finset ι) (f : ι → L.Carrier) :
    (L.toLp1 (∑ i ∈ s, (f i - L.condExpOp hm (f i))) : Ω → ℝ) =ᵐ[μ]
      ∑ i ∈ s, ((L.toLp1 (f i) : Ω → ℝ) - μ[(L.toLp1 (f i) : Ω → ℝ) | m]) := by
  rw [map_sum]
  refine (coeFn_finset_sum_lp1' s fun i ↦ L.toLp1 (f i - L.condExpOp hm (f i))).trans
    (eventuallyEq_finset_sum' s fun i _ ↦ ?_)
  rw [map_sub]
  exact (MeasureTheory.Lp.coeFn_sub _ _).trans
    (EventuallyEq.rfl.sub (L.toLp1_condExpOp_ae_eq hm (f i)))

/-- **Corollary 3** (`arXiv:2311.03134`, Section 1): if forward and backward martingale
convergence hold in the Banach norm of `L.Carrier`, then the martingale-coboundary equivalence of
Theorem 1 holds with convergence in `L.Carrier` replacing `L¹(μ)` convergence. -/
theorem corollary_3_equiv (L : DistInvariantSpace μ)
    (ℱ : MeasureTheory.Filtration ℤ mΩ)
    (hL_top : ∀ (k : ℤ) (x : L.Carrier),
      Tendsto (fun n : ℕ ↦ L.condExpOp (ℱ.le (k + (n : ℤ))) x) atTop
        (𝓝 (L.condExpOp (filtrationSup_le ℱ) x)))
    (hL_bot : ∀ (k : ℤ) (x : L.Carrier),
      Tendsto (fun n : ℕ ↦ L.condExpOp (ℱ.le (k - (n : ℤ))) x) atTop
        (𝓝 (L.condExpOp (filtrationInf_le_ambient ℱ) x)))
    (X : ℤ → L.Carrier) :
    (∃ (Y U : ℤ → L.Carrier) (Y_fn : ℤ → Ω → ℝ),
      IsMartingaleDiffSeq ℱ μ Y_fn ∧
      (∀ i : ℤ, (L.toLp1 (Y i) : Ω → ℝ) =ᵐ[μ] Y_fn i) ∧
      (∀ i : ℤ, (L.toLp1 (X i) : Ω → ℝ) =ᵐ[μ]
        (L.toLp1 (Y i) : Ω → ℝ) + (L.toLp1 (U i) : Ω → ℝ) - (L.toLp1 (U (i + 1)) : Ω → ℝ)) ∧
      (∀ k : ℤ, Tendsto (fun i : ℕ ↦ L.condExpOp (ℱ.le k) (U (k + (i : ℤ)))) atTop (𝓝 0)) ∧
      (∀ k : ℤ, Tendsto (fun i : ℕ ↦
        U (k - (i : ℤ)) - L.condExpOp (ℱ.le k) (U (k - (i : ℤ)))) atTop (𝓝 0))) ↔
    (∀ k : ℤ, ∃ V_k W_k : L.Carrier,
      Tendsto (fun N : ℕ ↦
        ∑ i ∈ Finset.range N, L.condExpOp (ℱ.le (k - 1)) (X (k + (i : ℤ)))) atTop (𝓝 V_k) ∧
      Tendsto (fun N : ℕ ↦
        ∑ i ∈ Finset.Icc 1 N,
          (X (k - (i : ℤ)) - L.condExpOp (ℱ.le (k - 1)) (X (k - (i : ℤ))))) atTop (𝓝 W_k)) := by
  have _ := hL_top 0 0; have _ := hL_bot 0 0
  have h0_ae : (L.toLp1 (0 : L.Carrier) : Ω → ℝ) =ᵐ[μ] 0 := by
    rw [map_zero]; exact MeasureTheory.Lp.coeFn_zero ℝ 1 μ
  constructor
  · rintro ⟨Y, U, Y_fn, hY, hY_ae, hX_decomp, hU_fwd, hU_bwd⟩ k
    have hU_fwd_L1 : ∀ m : ℤ, Tendsto (fun i : ℕ ↦
        eLpNorm (μ[(L.toLp1 (U (m + (i : ℤ))) : Ω → ℝ) | ℱ m]) 1 μ) atTop (𝓝 0) := fun m ↦
      (@DistInvariantSpace.tendsto_eLpNorm_one_toLp1 _ _ _ _ L _ 0 (hU_fwd m)).congr fun i ↦
        eLpNorm_congr_ae <| by
          filter_upwards [L.toLp1_condExpOp_ae_eq (ℱ.le m) (U (m + (i : ℤ))), h0_ae] with ω ha hb
          simp only [Pi.sub_apply, Pi.zero_apply] at ha hb ⊢; rw [ha, hb, sub_zero]
    have hU_bwd_L1 : ∀ m : ℤ, Tendsto (fun i : ℕ ↦
        eLpNorm ((L.toLp1 (U (m - (i : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (U (m - (i : ℤ))) : Ω → ℝ) | ℱ m]) 1 μ) atTop (𝓝 0) := fun m ↦
      (@DistInvariantSpace.tendsto_eLpNorm_one_toLp1 _ _ _ _ L _ 0 (hU_bwd m)).congr fun i ↦
        eLpNorm_congr_ae <| by
          rw [map_sub]
          filter_upwards [MeasureTheory.Lp.coeFn_sub (L.toLp1 (U (m - (i : ℤ))))
              (L.toLp1 (L.condExpOp (ℱ.le m) (U (m - (i : ℤ))))),
            L.toLp1_condExpOp_ae_eq (ℱ.le m) (U (m - (i : ℤ))), h0_ae] with ω ha hb hc
          simp only [Pi.sub_apply, Pi.zero_apply] at ha hb hc ⊢; rw [ha, hb, hc, sub_zero]
    refine ⟨L.condExpOp (ℱ.le (k - 1)) (U k), L.condExpOp (ℱ.le (k - 1)) (U k) - U k, ?_, ?_⟩
    · have hsum_eq : ∀ N : ℕ,
          (∑ i ∈ Finset.range N, L.condExpOp (ℱ.le (k - 1)) (X (k + (i : ℤ)))) =
            L.condExpOp (ℱ.le (k - 1)) (U k) -
              L.condExpOp (ℱ.le (k - 1)) (U (k + (N : ℤ))) := by
        intro N; refine L.injective_toLp1 (MeasureTheory.Lp.ext_iff.mpr ?_); rw [map_sub]
        filter_upwards [toLp1_sum_condExpOp L (ℱ.le (k - 1)) (Finset.range N)
            (fun i ↦ X (k + (i : ℤ))),
          fwdPartialSum_ae_eq' L ℱ X Y U Y_fn hY hY_ae hX_decomp k N,
          MeasureTheory.Lp.coeFn_sub (L.toLp1 (L.condExpOp (ℱ.le (k - 1)) (U k)))
            (L.toLp1 (L.condExpOp (ℱ.le (k - 1)) (U (k + (N : ℤ))))),
          L.toLp1_condExpOp_ae_eq (ℱ.le (k - 1)) (U k),
          L.toLp1_condExpOp_ae_eq (ℱ.le (k - 1)) (U (k + (N : ℤ)))] with ω ha hb hc hd he
        simp only [Pi.sub_apply] at ha hb hc hd he ⊢; linarith
      simp_rw [hsum_eq]
      have hshift : Tendsto (fun N : ℕ ↦
          L.condExpOp (ℱ.le (k - 1)) (U (k + (N : ℤ)))) atTop (𝓝 0) :=
        ((hU_fwd (k - 1)).comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
          have hidx : k - 1 + ((N + 1 : ℕ) : ℤ) = k + (N : ℤ) := by push_cast; ring
          simp only [Function.comp_apply, hidx]
      exact (Tendsto.sub tendsto_const_nhds hshift).trans_eq (congrArg 𝓝 (sub_zero _))
    · have hsum_eq : ∀ N : ℕ,
          (∑ i ∈ Finset.Icc 1 N,
            (X (k - (i : ℤ)) - L.condExpOp (ℱ.le (k - 1)) (X (k - (i : ℤ))))) =
            (U (k - (N : ℤ)) - L.condExpOp (ℱ.le (k - 1)) (U (k - (N : ℤ)))) -
              (U k - L.condExpOp (ℱ.le (k - 1)) (U k)) := by
        intro N; refine L.injective_toLp1 (MeasureTheory.Lp.ext_iff.mpr ?_)
        rw [map_sub, map_sub, map_sub]
        filter_upwards [toLp1_sum_sub_condExpOp L (ℱ.le (k - 1)) (Finset.Icc 1 N)
            (fun i ↦ X (k - (i : ℤ))),
          bwdPartialSum_ae_eq' L ℱ X Y U Y_fn hY hY_ae hX_decomp k N,
          MeasureTheory.Lp.coeFn_sub
            (L.toLp1 (U (k - (N : ℤ))) - L.toLp1 (L.condExpOp (ℱ.le (k - 1)) (U (k - (N : ℤ)))))
            (L.toLp1 (U k) - L.toLp1 (L.condExpOp (ℱ.le (k - 1)) (U k))),
          MeasureTheory.Lp.coeFn_sub (L.toLp1 (U (k - (N : ℤ))))
            (L.toLp1 (L.condExpOp (ℱ.le (k - 1)) (U (k - (N : ℤ))))),
          MeasureTheory.Lp.coeFn_sub (L.toLp1 (U k))
            (L.toLp1 (L.condExpOp (ℱ.le (k - 1)) (U k))),
          L.toLp1_condExpOp_ae_eq (ℱ.le (k - 1)) (U (k - (N : ℤ))),
          L.toLp1_condExpOp_ae_eq (ℱ.le (k - 1)) (U k)] with ω ha hb hc hd he hf hg
        simp only [Pi.sub_apply] at ha hb hc hd he hf hg ⊢; linarith
      simp_rw [hsum_eq]
      have hshift : Tendsto (fun N : ℕ ↦
          U (k - (N : ℤ)) - L.condExpOp (ℱ.le (k - 1)) (U (k - (N : ℤ)))) atTop (𝓝 0) := by
        have h1 := (hU_bwd (k - 1)).comp (tendsto_sub_atTop_nat 1)
        rw [tendsto_atTop'] at h1 ⊢
        intro s hs; obtain ⟨N₀, hN₀⟩ := h1 s hs
        refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
        have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
        have hidx : k - 1 - ((N - 1 : ℕ) : ℤ) = k - (N : ℤ) := by omega
        have hN0 := hN₀ N (le_trans (le_max_left _ _) hN)
        simp only [Function.comp_apply, hidx] at hN0; exact hN0
      exact (Tendsto.sub hshift tendsto_const_nhds).trans_eq
        (congrArg 𝓝 ((zero_sub _).trans (neg_sub _ _)))
  · intro hVW_L
    choose V W hV_L hW_L using hVW_L
    have hV_L1 : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
        eLpNorm ((∑ i ∈ Finset.range N, μ[(L.toLp1 (X (k + (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)]) -
          (L.toLp1 (V k) : Ω → ℝ)) 1 μ) atTop (𝓝 0) := fun k ↦
      (L.tendsto_eLpNorm_one_toLp1 (hV_L k)).congr fun N ↦ eLpNorm_congr_ae <| by
        filter_upwards [toLp1_sum_condExpOp L (ℱ.le (k - 1)) (Finset.range N)
          (fun i ↦ X (k + (i : ℤ)))] with ω h1
        simp only [Pi.sub_apply]; rw [h1]
    have hW_L1 : ∀ k : ℤ, Tendsto (fun N : ℕ ↦
        eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) -
          μ[(L.toLp1 (X (k - (i : ℤ))) : Ω → ℝ) | ℱ (k - 1)])) -
          (L.toLp1 (W k) : Ω → ℝ)) 1 μ) atTop (𝓝 0) := fun k ↦
      (L.tendsto_eLpNorm_one_toLp1 (hW_L k)).congr fun N ↦ eLpNorm_congr_ae <| by
        filter_upwards [toLp1_sum_sub_condExpOp L (ℱ.le (k - 1)) (Finset.Icc 1 N)
          (fun i ↦ X (k - (i : ℤ)))] with ω h1
        simp only [Pi.sub_apply]; rw [h1]
    obtain ⟨Y, U, Y_fn, hY, hY_ae, hX_decomp, hU_fwd_L1, hU_bwd_L1⟩ :=
      (theorem_1_equiv L ℱ X).mpr fun k ↦ ⟨V k, W k, hV_L1 k, hW_L1 k⟩
    obtain ⟨hU_eq, _⟩ := theorem_1_unique L ℱ X Y U Y_fn hY hY_ae hX_decomp hU_fwd_L1 hU_bwd_L1
      V W hV_L1 hW_L1
    refine ⟨Y, U, Y_fn, hY, hY_ae, hX_decomp, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hid : ∀ j : ℕ, L.condExpOp (ℱ.le k) (U (k + ((j + 1 : ℕ) : ℤ))) =
          V (k + 1) - ∑ i ∈ Finset.range j,
            L.condExpOp (ℱ.le k) (X (k + 1 + (i : ℤ))) := by
        intro j; refine L.injective_toLp1 (MeasureTheory.Lp.ext_iff.mpr ?_)
        have hW0 := condExp_limit_bwd_ae_eq_zero' L ℱ X W hW_L1 (k + ((j + 1 : ℕ) : ℤ))
        have hU_coe : (L.toLp1 (U (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ) =ᵐ[μ]
            (L.toLp1 (V (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ) -
              (L.toLp1 (W (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ) := by
          rw [hU_eq, map_sub]; exact MeasureTheory.Lp.coeFn_sub _ _
        have hce_U := condExp_congr_ae (m := ℱ k) (μ := μ) hU_coe
        have hce_sub := condExp_sub
          (lp1_integrable' (L.toLp1 (V (k + ((j + 1 : ℕ) : ℤ)))))
          (lp1_integrable' (L.toLp1 (W (k + ((j + 1 : ℕ) : ℤ))))) (ℱ k)
        have htower := condExp_condExp_of_le (μ := μ)
          (ℱ.mono (by omega : k ≤ k + ((j + 1 : ℕ) : ℤ) - 1))
          (ℱ.le (k + ((j + 1 : ℕ) : ℤ) - 1))
          (f := (L.toLp1 (W (k + ((j + 1 : ℕ) : ℤ))) : Ω → ℝ))
        have hce0 := condExp_congr_ae (m := ℱ k) (μ := μ) hW0
        rw [condExp_zero] at hce0; rw [map_sub]
        filter_upwards [L.toLp1_condExpOp_ae_eq (ℱ.le k) (U (k + ((j + 1 : ℕ) : ℤ))),
          hce_U, hce_sub, htower, hce0, fwd_tail_condExp_ae_eq' L ℱ X V hV_L1 k j,
          MeasureTheory.Lp.coeFn_sub (L.toLp1 (V (k + 1)))
            (L.toLp1 (∑ i ∈ Finset.range j, L.condExpOp (ℱ.le k) (X (k + 1 + (i : ℤ))))),
          toLp1_sum_condExpOp L (ℱ.le k) (Finset.range j)
            (fun i ↦ X (k + 1 + (i : ℤ)))] with ω h1 h2 h3 h4 h5 h6 h7 h8
        simp only [Pi.sub_apply, Pi.zero_apply, Finset.sum_apply] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
        linarith
      have hlim : Tendsto (fun j : ℕ ↦ L.condExpOp (ℱ.le k) (U (k + ((j + 1 : ℕ) : ℤ))))
          atTop (𝓝 0) := by
        simp_rw [hid]
        have hk1 : k + 1 - 1 = k := by omega
        have hV' := hV_L (k + 1); rw [hk1] at hV'
        exact (Tendsto.sub tendsto_const_nhds hV').trans_eq (congrArg 𝓝 (sub_self _))
      exact (tendsto_add_atTop_iff_nat 1).mp hlim
    · have hid : ∀ j : ℕ, U (k - (j : ℤ)) - L.condExpOp (ℱ.le k) (U (k - (j : ℤ))) =
          (∑ r ∈ Finset.Icc 1 (j + 1),
            (X (k + 1 - (r : ℤ)) - L.condExpOp (ℱ.le k) (X (k + 1 - (r : ℤ))))) - W (k + 1) := by
        intro j; refine L.injective_toLp1 (MeasureTheory.Lp.ext_iff.mpr ?_)
        have hV_self := condExp_limit_fwd_ae_eq' L ℱ X V hV_L1 (k - (j : ℤ))
        have hU_coe : (L.toLp1 (U (k - (j : ℤ))) : Ω → ℝ) =ᵐ[μ]
            (L.toLp1 (V (k - (j : ℤ))) : Ω → ℝ) - (L.toLp1 (W (k - (j : ℤ))) : Ω → ℝ) := by
          rw [hU_eq, map_sub]; exact MeasureTheory.Lp.coeFn_sub _ _
        have hce_U := condExp_congr_ae (m := ℱ k) (μ := μ) hU_coe
        have hce_sub := condExp_sub
          (lp1_integrable' (L.toLp1 (V (k - (j : ℤ)))))
          (lp1_integrable' (L.toLp1 (W (k - (j : ℤ))))) (ℱ k)
        have hsm : StronglyMeasurable[ℱ k]
            (μ[(L.toLp1 (V (k - (j : ℤ))) : Ω → ℝ) | ℱ (k - (j : ℤ) - 1)]) :=
          stronglyMeasurable_condExp.mono (ℱ.mono (by omega : k - (j : ℤ) - 1 ≤ k))
        have hce_V := condExp_congr_ae (m := ℱ k) (μ := μ) hV_self
        rw [condExp_of_stronglyMeasurable (ℱ.le k) hsm integrable_condExp] at hce_V
        rw [map_sub, map_sub]
        let sumX : L.Carrier :=
          ∑ r ∈ Finset.Icc 1 (j + 1),
            (X (k + 1 - (r : ℤ)) - L.condExpOp (ℱ.le k) (X (k + 1 - (r : ℤ))))
        filter_upwards [MeasureTheory.Lp.coeFn_sub (L.toLp1 (U (k - (j : ℤ))))
            (L.toLp1 (L.condExpOp (ℱ.le k) (U (k - (j : ℤ))))),
          L.toLp1_condExpOp_ae_eq (ℱ.le k) (U (k - (j : ℤ))),
          hU_coe, hce_U, hce_sub, hV_self, hce_V,
          bwd_tail_sub_condExp_ae_eq' L ℱ X W hW_L1 k j,
          MeasureTheory.Lp.coeFn_sub (L.toLp1 sumX) (L.toLp1 (W (k + 1))),
          toLp1_sum_sub_condExpOp L (ℱ.le k) (Finset.Icc 1 (j + 1))
            (fun r ↦ X (k + 1 - (r : ℤ)))] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        simp only [Pi.sub_apply, Finset.sum_apply, sumX] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
        rw [h9, h10, h1, h2, h3, h4, h5]; linarith [h6, h7, h8]
      simp_rw [hid]
      have hk1 : k + 1 - 1 = k := by omega
      have hW' := (hW_L (k + 1)).comp (tendsto_add_atTop_nat 1); rw [hk1] at hW'
      exact (Tendsto.sub hW' tendsto_const_nhds).trans_eq (congrArg 𝓝 (sub_self _))

omit [IsProbabilityMeasure μ] in
private lemma tendsto_Lp_zero_iff_eLpNorm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ℕ → MeasureTheory.Lp ℝ p μ) :
    Tendsto u atTop (𝓝 0) ↔ Tendsto (fun n ↦ eLpNorm (u n : Ω → ℝ) p μ) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [sub_zero, MeasureTheory.Lp.norm_def]
  exact ⟨fun h ↦ ((ENNReal.tendsto_ofReal h).congr fun n ↦
      ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top (u n))).trans (by simp),
    fun h ↦ by simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h⟩

omit [IsProbabilityMeasure μ] in
private lemma tendsto_Lp_iff_eLpNorm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : ℕ → MeasureTheory.Lp ℝ p μ) (x : MeasureTheory.Lp ℝ p μ) :
    Tendsto u atTop (𝓝 x) ↔
      Tendsto (fun n ↦ eLpNorm ((u n : Ω → ℝ) - (x : Ω → ℝ)) p μ) atTop (𝓝 0) := by
  have hshift : Tendsto u atTop (𝓝 x) ↔ Tendsto (fun n ↦ u n - x) atTop (𝓝 0) :=
    ⟨fun h ↦ sub_self x ▸ h.sub_const x, fun h ↦ by simpa using h.add_const x⟩
  rw [hshift, tendsto_Lp_zero_iff_eLpNorm]
  exact ⟨fun h ↦ h.congr fun n ↦ eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_sub (u n) x),
    fun h ↦ h.congr fun n ↦ eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_sub (u n) x).symm⟩

/-- **Corollary 3 (`L^p` specialization)** (`arXiv:2311.03134`, Section 1): for `1 ≤ p < ∞`,
Theorem 1 holds with `L^p(μ)` norm convergence in `MeasureTheory.Lp ℝ p μ`. -/
theorem corollary_3_Lp (ℱ : MeasureTheory.Filtration ℤ mΩ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (X : ℤ → MeasureTheory.Lp ℝ p μ) :
    (∃ (Y U : ℤ → MeasureTheory.Lp ℝ p μ) (Y_fn : ℤ → Ω → ℝ),
      IsMartingaleDiffSeq ℱ μ Y_fn ∧ (∀ i : ℤ, (Y i : Ω → ℝ) =ᵐ[μ] Y_fn i) ∧
      (∀ i : ℤ, (X i : Ω → ℝ) =ᵐ[μ] (Y i : Ω → ℝ) + (U i : Ω → ℝ) - (U (i + 1) : Ω → ℝ)) ∧
      (∀ k : ℤ, Tendsto (fun i : ℕ ↦
        eLpNorm (μ[(U (k + (i : ℤ)) : Ω → ℝ) | ℱ k]) p μ) atTop (𝓝 0)) ∧
      (∀ k : ℤ, Tendsto (fun i : ℕ ↦
        eLpNorm ((U (k - (i : ℤ)) : Ω → ℝ) -
          μ[(U (k - (i : ℤ)) : Ω → ℝ) | ℱ k]) p μ) atTop (𝓝 0))) ↔
    (∀ k : ℤ, ∃ V_k W_k : MeasureTheory.Lp ℝ p μ,
      Tendsto (fun N : ℕ ↦ eLpNorm ((∑ i ∈ Finset.range N,
        μ[(X (k + (i : ℤ)) : Ω → ℝ) | ℱ (k - 1)]) - (V_k : Ω → ℝ)) p μ) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((X (k - (i : ℤ)) : Ω → ℝ) -
        μ[(X (k - (i : ℤ)) : Ω → ℝ) | ℱ (k - 1)])) - (W_k : Ω → ℝ)) p μ) atTop (𝓝 0)) := by
  set L : DistInvariantSpace μ := DistInvariantSpace.ofLp μ p
  let e : MeasureTheory.Lp ℝ p μ ≃ₗᵢ[ℝ] L.Carrier := DistInvariantSpace.ofLpEquiv μ p
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have htoLp1 : ∀ x : MeasureTheory.Lp ℝ p μ, (L.toLp1 (e x) : Ω → ℝ) =ᵐ[μ] (x : Ω → ℝ) := fun x ↦
    DistInvariantSpace.ofLp_toLp1_ofLpEquiv_ae_eq μ p x
  have hLp_condExp : ∀ {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (x : MeasureTheory.Lp ℝ p μ),
      (e.symm (L.condExpOp hm (e x)) : Ω → ℝ) =ᵐ[μ] μ[(x : Ω → ℝ) | m] :=
    fun hm x ↦ (htoLp1 _).symm.trans <| by
      rw [e.apply_symm_apply]
      exact (L.toLp1_condExpOp_ae_eq hm (e x)).trans (condExp_congr_ae (htoLp1 x))
  have hcor := corollary_3_equiv L ℱ
    (fun k y ↦ by
      have h1 := (tendsto_Lp_iff_eLpNorm (p := p)
        (fun n ↦ e.symm (L.condExpOp (ℱ.le (k + (n : ℤ))) y))
        (e.symm (L.condExpOp (filtrationSup_le ℱ) y))).mpr <|
        (tendsto_eLpNorm_condExp_atTop ℱ k hp_top (MeasureTheory.Lp.memLp (e.symm y))).congr
          fun n ↦ eLpNorm_congr_ae <| by
            have hA := hLp_condExp (ℱ.le (k + (n : ℤ))) (e.symm y)
            have hB := hLp_condExp (filtrationSup_le ℱ) (e.symm y)
            rw [e.apply_symm_apply] at hA hB
            filter_upwards [hA, hB] with ω ha hb; simp [ha, hb]
      simpa [Function.comp_def, e.apply_symm_apply] using (e.continuous.tendsto _).comp h1)
    (fun k y ↦ by
      have h1 := (tendsto_Lp_iff_eLpNorm (p := p)
        (fun n ↦ e.symm (L.condExpOp (ℱ.le (k - (n : ℤ))) y))
        (e.symm (L.condExpOp (filtrationInf_le_ambient ℱ) y))).mpr <|
        (tendsto_eLpNorm_condExp_atBot ℱ k hp1 hp_top (MeasureTheory.Lp.memLp (e.symm y))).congr
          fun n ↦ eLpNorm_congr_ae <| by
            have hA := hLp_condExp (ℱ.le (k - (n : ℤ))) (e.symm y)
            have hB := hLp_condExp (filtrationInf_le_ambient ℱ) (e.symm y)
            rw [e.apply_symm_apply] at hA hB
            filter_upwards [hA, hB] with ω ha hb; simp [ha, hb]
      simpa [Function.comp_def, e.apply_symm_apply] using (e.continuous.tendsto _).comp h1)
    (fun i ↦ e (X i))
  have hdecomp_iff : ∀ (Y U : ℤ → MeasureTheory.Lp ℝ p μ) (i : ℤ),
      ((X i : Ω → ℝ) =ᵐ[μ] (Y i : Ω → ℝ) + (U i : Ω → ℝ) - (U (i + 1) : Ω → ℝ)) ↔
      ((L.toLp1 (e (X i)) : Ω → ℝ) =ᵐ[μ] (L.toLp1 (e (Y i)) : Ω → ℝ) +
        (L.toLp1 (e (U i)) : Ω → ℝ) - (L.toLp1 (e (U (i + 1))) : Ω → ℝ)) := by
    intro Y U i
    have h4 : (L.toLp1 (e (X i)) : Ω → ℝ) =ᵐ[μ] (X i : Ω → ℝ) ∧
        (L.toLp1 (e (Y i)) : Ω → ℝ) + (L.toLp1 (e (U i)) : Ω → ℝ) -
          (L.toLp1 (e (U (i + 1))) : Ω → ℝ) =ᵐ[μ]
        (Y i : Ω → ℝ) + (U i : Ω → ℝ) - (U (i + 1) : Ω → ℝ) :=
      ⟨htoLp1 (X i), ((htoLp1 (Y i)).add (htoLp1 (U i))).sub (htoLp1 (U (i + 1)))⟩
    exact ⟨fun h ↦ h4.1.trans (h.trans h4.2.symm), fun h ↦ h4.1.symm.trans (h.trans h4.2)⟩
  have hbwd_ae : ∀ (U : ℤ → MeasureTheory.Lp ℝ p μ) (k : ℤ) (i : ℕ),
      ((U (k - (i : ℤ)) : Ω → ℝ) - μ[(U (k - (i : ℤ)) : Ω → ℝ) | ℱ k]) =ᵐ[μ]
        (((U (k - (i : ℤ)) - e.symm (L.condExpOp (ℱ.le k) (e (U (k - (i : ℤ)))))) :
          MeasureTheory.Lp ℝ p μ) : Ω → ℝ) := by
    intro U k i
    filter_upwards [hLp_condExp (ℱ.le k) (U (k - (i : ℤ))),
      MeasureTheory.Lp.coeFn_sub (U (k - (i : ℤ)))
        (e.symm (L.condExpOp (ℱ.le k) (e (U (k - (i : ℤ))))))] with ω h1 h2
    simp only [Pi.sub_apply] at h2 ⊢
    rw [h2, h1]
  have hLHS : (∃ (Y U : ℤ → MeasureTheory.Lp ℝ p μ) (Y_fn : ℤ → Ω → ℝ),
      IsMartingaleDiffSeq ℱ μ Y_fn ∧ (∀ i : ℤ, (Y i : Ω → ℝ) =ᵐ[μ] Y_fn i) ∧
      (∀ i : ℤ, (X i : Ω → ℝ) =ᵐ[μ] (Y i : Ω → ℝ) + (U i : Ω → ℝ) - (U (i + 1) : Ω → ℝ)) ∧
      (∀ k : ℤ, Tendsto (fun i : ℕ ↦
        eLpNorm (μ[(U (k + (i : ℤ)) : Ω → ℝ) | ℱ k]) p μ) atTop (𝓝 0)) ∧
      (∀ k : ℤ, Tendsto (fun i : ℕ ↦
        eLpNorm ((U (k - (i : ℤ)) : Ω → ℝ) -
          μ[(U (k - (i : ℤ)) : Ω → ℝ) | ℱ k]) p μ) atTop (𝓝 0))) ↔
      (∃ (Y U : ℤ → L.Carrier) (Y_fn : ℤ → Ω → ℝ),
        IsMartingaleDiffSeq ℱ μ Y_fn ∧
        (∀ i : ℤ, (L.toLp1 (Y i) : Ω → ℝ) =ᵐ[μ] Y_fn i) ∧
        (∀ i : ℤ, (L.toLp1 (e (X i)) : Ω → ℝ) =ᵐ[μ]
          (L.toLp1 (Y i) : Ω → ℝ) + (L.toLp1 (U i) : Ω → ℝ) - (L.toLp1 (U (i + 1)) : Ω → ℝ)) ∧
        (∀ k : ℤ, Tendsto (fun i : ℕ ↦ L.condExpOp (ℱ.le k) (U (k + (i : ℤ)))) atTop (𝓝 0)) ∧
        (∀ k : ℤ, Tendsto (fun i : ℕ ↦
          U (k - (i : ℤ)) - L.condExpOp (ℱ.le k) (U (k - (i : ℤ)))) atTop (𝓝 0))) := by
    constructor
    · rintro ⟨Y, U, Y_fn, h1, h2, h3, h4, h5⟩
      refine ⟨fun i ↦ e (Y i), fun i ↦ e (U i), Y_fn, h1,
        fun i ↦ (htoLp1 (Y i)).trans (h2 i), fun i ↦ (hdecomp_iff Y U i).mp (h3 i),
        fun k ↦ ?_, fun k ↦ ?_⟩
      · have hlim := (tendsto_Lp_zero_iff_eLpNorm (p := p)
          (fun i ↦ e.symm (L.condExpOp (ℱ.le k) (e (U (k + (i : ℤ))))))).mpr <|
          (h4 k).congr fun i ↦ eLpNorm_congr_ae (hLp_condExp (ℱ.le k) (U (k + (i : ℤ)))).symm
        simpa [Function.comp_def, e.apply_symm_apply] using (e.continuous.tendsto 0).comp hlim
      · have hlim := (tendsto_Lp_zero_iff_eLpNorm (p := p)
          (fun i ↦ U (k - (i : ℤ)) - e.symm (L.condExpOp (ℱ.le k) (e (U (k - (i : ℤ))))))).mpr <|
          (h5 k).congr fun i ↦ eLpNorm_congr_ae (hbwd_ae U k i)
        simpa [Function.comp_def, map_sub, e.apply_symm_apply] using
          (e.continuous.tendsto 0).comp hlim
    · rintro ⟨Y, U, Y_fn, h1, h2, h3, h4, h5⟩
      refine ⟨fun i ↦ e.symm (Y i), fun i ↦ e.symm (U i), Y_fn, h1,
        fun i ↦ by
          dsimp only
          have h2' : (L.toLp1 (e (e.symm (Y i))) : Ω → ℝ) =ᵐ[μ] Y_fn i := by
            rw [e.apply_symm_apply]; exact h2 i
          exact (htoLp1 (e.symm (Y i))).symm.trans h2',
        fun i ↦ (hdecomp_iff (fun j ↦ e.symm (Y j)) (fun j ↦ e.symm (U j)) i).mpr <| by
          simpa [e.apply_symm_apply] using h3 i,
        fun k ↦ ?_, fun k ↦ ?_⟩
      · have hlim := (tendsto_Lp_zero_iff_eLpNorm (p := p)
          (fun i ↦ e.symm (L.condExpOp (ℱ.le k) (U (k + (i : ℤ)))))).mp <| by
          simpa [Function.comp_def] using (e.symm.continuous.tendsto 0).comp (h4 k)
        refine hlim.congr fun i ↦ eLpNorm_congr_ae ?_
        have hA := hLp_condExp (ℱ.le k) (e.symm (U (k + (i : ℤ))))
        rw [e.apply_symm_apply] at hA; exact hA
      · have hlim := (tendsto_Lp_zero_iff_eLpNorm (p := p)
          (fun i ↦ e.symm (U (k - (i : ℤ)) - L.condExpOp (ℱ.le k) (U (k - (i : ℤ)))))).mp <| by
          simpa [Function.comp_def] using (e.symm.continuous.tendsto 0).comp (h5 k)
        refine hlim.congr fun i ↦ eLpNorm_congr_ae ?_
        have hB := hbwd_ae (fun j ↦ e.symm (U j)) k i
        simp only [e.apply_symm_apply] at hB
        rw [map_sub]; exact hB.symm
  have hRHS : (∀ k : ℤ, ∃ V_k W_k : L.Carrier,
      Tendsto (fun N : ℕ ↦
        ∑ i ∈ Finset.range N, L.condExpOp (ℱ.le (k - 1)) (e (X (k + (i : ℤ))))) atTop (𝓝 V_k) ∧
      Tendsto (fun N : ℕ ↦
        ∑ i ∈ Finset.Icc 1 N,
          (e (X (k - (i : ℤ))) - L.condExpOp (ℱ.le (k - 1)) (e (X (k - (i : ℤ)))))) atTop
        (𝓝 W_k)) ↔
      (∀ k : ℤ, ∃ V_k W_k : MeasureTheory.Lp ℝ p μ,
        Tendsto (fun N : ℕ ↦ eLpNorm ((∑ i ∈ Finset.range N,
          μ[(X (k + (i : ℤ)) : Ω → ℝ) | ℱ (k - 1)]) - (V_k : Ω → ℝ)) p μ) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ ↦ eLpNorm ((∑ i ∈ Finset.Icc 1 N, ((X (k - (i : ℤ)) : Ω → ℝ) -
          μ[(X (k - (i : ℤ)) : Ω → ℝ) | ℱ (k - 1)])) - (W_k : Ω → ℝ)) p μ) atTop (𝓝 0)) := by
    refine forall_congr' fun k ↦ ?_
    constructor
    · rintro ⟨V_k, W_k, hV, hW⟩
      refine ⟨e.symm V_k, e.symm W_k, ?_, ?_⟩
      · have h1 := (tendsto_Lp_iff_eLpNorm (p := p)
          (fun N ↦ e.symm (∑ i ∈ Finset.range N, L.condExpOp (ℱ.le (k - 1)) (e (X (k + (i : ℤ))))))
          (e.symm V_k)).mp <| by
          simpa [Function.comp_def] using (e.symm.continuous.tendsto V_k).comp hV
        refine h1.congr fun N ↦ eLpNorm_congr_ae ?_
        rw [map_sum]
        filter_upwards [coeFn_finset_sum_lp' (Finset.range N)
            (fun i ↦ e.symm (L.condExpOp (ℱ.le (k - 1)) (e (X (k + (i : ℤ)))))),
          eventuallyEq_finset_sum' (Finset.range N) fun i _ ↦
            hLp_condExp (ℱ.le (k - 1)) (X (k + (i : ℤ)))] with ω ha hb
        simp only [Pi.sub_apply, Finset.sum_apply] at ha hb ⊢; rw [ha, hb]
      · have h1 := (tendsto_Lp_iff_eLpNorm (p := p)
          (fun N ↦ e.symm (∑ i ∈ Finset.Icc 1 N,
            (e (X (k - (i : ℤ))) - L.condExpOp (ℱ.le (k - 1)) (e (X (k - (i : ℤ)))))))
          (e.symm W_k)).mp <| by
          simpa [Function.comp_def] using (e.symm.continuous.tendsto W_k).comp hW
        refine h1.congr fun N ↦ eLpNorm_congr_ae ?_
        rw [map_sum]
        filter_upwards [coeFn_finset_sum_lp' (Finset.Icc 1 N)
            (fun i ↦ e.symm (e (X (k - (i : ℤ))) -
              L.condExpOp (ℱ.le (k - 1)) (e (X (k - (i : ℤ)))))),
          eventuallyEq_finset_sum' (Finset.Icc 1 N)
            (f := fun i ↦ (e.symm (e (X (k - (i : ℤ))) -
              L.condExpOp (ℱ.le (k - 1)) (e (X (k - (i : ℤ))))) : Ω → ℝ))
            (g := fun i ↦ (X (k - (i : ℤ)) : Ω → ℝ) -
              μ[(X (k - (i : ℤ)) : Ω → ℝ) | ℱ (k - 1)])
            fun i _ ↦ by
              rw [map_sub, e.symm_apply_apply]
              exact (MeasureTheory.Lp.coeFn_sub (X (k - (i : ℤ)))
                (e.symm (L.condExpOp (ℱ.le (k - 1)) (e (X (k - (i : ℤ))))))).trans
                (EventuallyEq.rfl.sub (hLp_condExp (ℱ.le (k - 1)) (X (k - (i : ℤ)))))] with
          ω ha hb
        simp only [Pi.sub_apply, Finset.sum_apply] at ha hb ⊢; rw [ha, hb]
    · rintro ⟨V_k, W_k, hV, hW⟩
      refine ⟨e V_k, e W_k, ?_, ?_⟩
      · have h1 := (tendsto_Lp_iff_eLpNorm (p := p)
          (fun N ↦ ∑ i ∈ Finset.range N, e.symm (L.condExpOp (ℱ.le (k - 1)) (e (X (k + (i : ℤ))))))
          V_k).mpr <| hV.congr fun N ↦ eLpNorm_congr_ae <| by
            filter_upwards [coeFn_finset_sum_lp' (Finset.range N)
                (fun i ↦ e.symm (L.condExpOp (ℱ.le (k - 1)) (e (X (k + (i : ℤ)))))),
              eventuallyEq_finset_sum' (Finset.range N) fun i _ ↦
                hLp_condExp (ℱ.le (k - 1)) (X (k + (i : ℤ)))] with ω ha hb
            simp only [Pi.sub_apply, Finset.sum_apply] at ha hb ⊢; rw [ha, hb]
        simpa [Function.comp_def, map_sum, e.apply_symm_apply] using
          (e.continuous.tendsto V_k).comp h1
      · have h1 := (tendsto_Lp_iff_eLpNorm (p := p)
          (fun N ↦ ∑ i ∈ Finset.Icc 1 N,
            (X (k - (i : ℤ)) - e.symm (L.condExpOp (ℱ.le (k - 1)) (e (X (k - (i : ℤ)))))))
          W_k).mpr <| hW.congr fun N ↦ eLpNorm_congr_ae <| by
            filter_upwards [coeFn_finset_sum_lp' (Finset.Icc 1 N)
                (fun i ↦ X (k - (i : ℤ)) -
                  e.symm (L.condExpOp (ℱ.le (k - 1)) (e (X (k - (i : ℤ)))))),
              eventuallyEq_finset_sum' (Finset.Icc 1 N) fun i _ ↦
                (MeasureTheory.Lp.coeFn_sub (X (k - (i : ℤ)))
                  (e.symm (L.condExpOp (ℱ.le (k - 1)) (e (X (k - (i : ℤ))))))).trans
                  (EventuallyEq.rfl.sub (hLp_condExp (ℱ.le (k - 1)) (X (k - (i : ℤ)))))] with
              ω ha hb
            simp only [Pi.sub_apply, Finset.sum_apply] at ha hb ⊢; rw [ha, hb]
        simpa [Function.comp_def, map_sum, map_sub, e.apply_symm_apply] using
          (e.continuous.tendsto W_k).comp h1
  exact hLHS.trans (hcor.trans hRHS)

end Corollary3

end Papers.arxiv_2311_03134
