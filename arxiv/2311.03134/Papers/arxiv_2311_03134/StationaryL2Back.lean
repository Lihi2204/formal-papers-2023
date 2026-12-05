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

public import Papers.arxiv_2311_03134.StationaryL2Proj

import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Backward Direction of the `L²` Stationary Coboundary Criterion (Corollary 2)

This module proves the backward implication (`stationaryL2_backward`) of the `L²` criterion in
Corollary 2 of Dalibor Volný, *Martingale approximation of non-stationary stochastic processes*
(`arXiv:2311.03134`, Section 1, lines 233–240): square-summability of the forward and backward
tail projection norms `∑_{n=1}^∞ (‖∑_{j=n}^∞ P_0(f ∘ T^j)‖₂² + ‖∑_{j=n}^∞ P_0(f ∘ T^{-j})‖₂²) < ∞`
implies `L²(μ)` convergence of the partial sums `∑_{k=0}^{N-1} E(f ∘ T^k | ℱ_{-1})` and
`∑_{k=0}^{N-1} (f ∘ T^{-k} - E(f ∘ T^{-k} | ℱ_{-1}))`.

## Main declarations

* `Papers.arxiv_2311_03134.stationaryL2_backward`

## Source correspondence

* `main.tex`, Section 1, Corollary 2 (lines 233–240).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2311_03134

section Corollary2L2Back

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private structure SubSigma' (Ω : Type*) where
  sub : MeasurableSpace Ω

private lemma condExp_comp_zpow' (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    {ℳ : SubSigma' Ω} (hm : ℳ.sub ≤ mΩ) (k : ℤ)
    {h : Ω → ℝ} (hh : AEStronglyMeasurable h μ) :
    μ[fun ω ↦ h (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k) ω) |
        MeasurableSpace.comap (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k)) ℳ.sub] =ᵐ[μ]
      fun ω ↦ μ[h | ℳ.sub] (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k) ω) :=
  (measurePreserving_equivPerm_zpow T hT k).condExp_comap hm hh

private noncomputable def condExpL2Proj {m : SubSigma' Ω} (hm : m.sub ≤ mΩ)
    (h : MeasureTheory.Lp ℝ 2 μ) : MeasureTheory.Lp ℝ 2 μ :=
  (condExpL2 ℝ ℝ hm h : MeasureTheory.Lp ℝ 2 μ)

private lemma condExpL2Proj_ae_eq_condExp {m : SubSigma' Ω} (hm : m.sub ≤ mΩ)
    (h : MeasureTheory.Lp ℝ 2 μ) :
    (condExpL2Proj hm h : Ω → ℝ) =ᵐ[μ] μ[(h : Ω → ℝ) | m.sub] := by
  have hmem := MeasureTheory.Lp.memLp h
  have h2 : (condExpL2 ℝ ℝ hm hmem.toLp : Ω → ℝ) =ᵐ[μ] (condExpL2Proj hm h : Ω → ℝ) := by
    rw [MeasureTheory.Lp.toLp_coeFn h hmem]; rfl
  exact h2.symm.trans (hmem.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm)

private lemma condExpL2Proj_of_le {m₁ m₂ : SubSigma' Ω} (hle : m₁.sub ≤ m₂.sub)
    (hm₂ : m₂.sub ≤ mΩ) (h : MeasureTheory.Lp ℝ 2 μ) :
    condExpL2Proj (hle.trans hm₂) (condExpL2Proj hm₂ h) = condExpL2Proj (hle.trans hm₂) h := by
  rw [MeasureTheory.Lp.ext_iff]
  refine (condExpL2Proj_ae_eq_condExp (hle.trans hm₂) _).trans
    ((condExp_congr_ae (m := m₁.sub) (μ := μ) (condExpL2Proj_ae_eq_condExp hm₂ h)).trans ?_)
  exact (condExp_condExp_of_le (m₁ := m₁.sub) (m₂ := m₂.sub) (m₀ := mΩ) hle hm₂).trans
    (condExpL2Proj_ae_eq_condExp (hle.trans hm₂) h).symm

private lemma condExpL2Proj_of_ge {m₁ m₂ : SubSigma' Ω} (hle : m₂.sub ≤ m₁.sub)
    (hm₁ : m₁.sub ≤ mΩ) (h : MeasureTheory.Lp ℝ 2 μ) :
    condExpL2Proj hm₁ (condExpL2Proj (hle.trans hm₁) h) = condExpL2Proj (hle.trans hm₁) h := by
  rw [MeasureTheory.Lp.ext_iff]
  have hae := condExpL2Proj_ae_eq_condExp (hle.trans hm₁) h
  have hsm : StronglyMeasurable[m₁.sub] (μ[(h : Ω → ℝ) | m₂.sub]) :=
    stronglyMeasurable_condExp.mono hle
  exact (condExpL2Proj_ae_eq_condExp hm₁ _).trans ((condExp_congr_ae hae).trans
    ((EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm₁ hsm integrable_condExp)).trans
      hae.symm))

omit [IsProbabilityMeasure μ] in
private lemma inner_condExpL2Proj_sub_eq_zero {m₁ m₂ : SubSigma' Ω} (hle : m₁.sub ≤ m₂.sub)
    (hm₂ : m₂.sub ≤ mΩ) (x y : MeasureTheory.Lp ℝ 2 μ) :
    ⟪condExpL2Proj (hle.trans hm₂) x, y - condExpL2Proj hm₂ y⟫_ℝ = 0 := by
  have hx_meas : AEStronglyMeasurable[m₂.sub] (condExpL2Proj (hle.trans hm₂) x : Ω → ℝ) μ :=
    (aestronglyMeasurable_condExpL2 (hle.trans hm₂) x).mono hle
  have h1 : ⟪condExpL2Proj hm₂ y, condExpL2Proj (hle.trans hm₂) x⟫_ℝ =
      ⟪y, condExpL2Proj (hle.trans hm₂) x⟫_ℝ :=
    inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ) hm₂ y (condExpL2Proj (hle.trans hm₂) x) hx_meas
  rw [inner_sub_right,
    real_inner_comm (condExpL2Proj hm₂ y) (condExpL2Proj (hle.trans hm₂) x),
    h1, real_inner_comm y (condExpL2Proj (hle.trans hm₂) x), sub_self]

omit [IsProbabilityMeasure μ] in
private lemma inner_condExpL2Proj_diff_orthogonal {m₁ m₂ m₃ m₄ : SubSigma' Ω}
    (h12 : m₁.sub ≤ m₂.sub) (h23 : m₂.sub ≤ m₃.sub) (h34 : m₃.sub ≤ m₄.sub) (hm₄ : m₄.sub ≤ mΩ)
    (x y : MeasureTheory.Lp ℝ 2 μ) :
    ⟪condExpL2Proj (h12.trans (h23.trans (h34.trans hm₄))) x -
        condExpL2Proj (h23.trans (h34.trans hm₄)) x,
      condExpL2Proj (h34.trans hm₄) y - condExpL2Proj hm₄ y⟫_ℝ = 0 := by
  set u := condExpL2Proj (h12.trans (h23.trans (h34.trans hm₄))) x -
    condExpL2Proj (h23.trans (h34.trans hm₄)) x
  have hu3 : AEStronglyMeasurable[m₃.sub] (u : Ω → ℝ) μ := by
    have h1 : AEStronglyMeasurable[m₃.sub]
        ((condExpL2Proj (h12.trans (h23.trans (h34.trans hm₄))) x : Ω → ℝ) -
          (condExpL2Proj (h23.trans (h34.trans hm₄)) x : Ω → ℝ)) μ :=
      ((aestronglyMeasurable_condExpL2 (h12.trans (h23.trans (h34.trans hm₄))) x).mono
        (h12.trans h23)).sub
        ((aestronglyMeasurable_condExpL2 (h23.trans (h34.trans hm₄)) x).mono h23)
    exact h1.congr (MeasureTheory.Lp.coeFn_sub _ _).symm
  have hu4 : AEStronglyMeasurable[m₄.sub] (u : Ω → ℝ) μ := hu3.mono h34
  have hA : ⟪condExpL2Proj (h34.trans hm₄) y, u⟫_ℝ = ⟪y, u⟫_ℝ :=
    inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ) (h34.trans hm₄) y u hu3
  have hB : ⟪condExpL2Proj hm₄ y, u⟫_ℝ = ⟪y, u⟫_ℝ :=
    inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ) hm₄ y u hu4
  rw [inner_sub_right, real_inner_comm (condExpL2Proj (h34.trans hm₄) y) u, hA,
    real_inner_comm (condExpL2Proj hm₄ y) u, hB, sub_self]

omit [IsProbabilityMeasure μ] in
private lemma inner_filtration_proj_diff_orthogonal (ℱ : Filtration ℤ mΩ)
    {i₁ i₂ i₃ i₄ : ℤ} (h12 : i₁ ≤ i₂) (h23 : i₂ ≤ i₃) (h34 : i₃ ≤ i₄)
    (x y : MeasureTheory.Lp ℝ 2 μ) :
    ⟪condExpL2Proj (m := ⟨ℱ i₂⟩) (ℱ.le i₂) x - condExpL2Proj (m := ⟨ℱ i₁⟩) (ℱ.le i₁) x,
      condExpL2Proj (m := ⟨ℱ i₄⟩) (ℱ.le i₄) y - condExpL2Proj (m := ⟨ℱ i₃⟩) (ℱ.le i₃) y⟫_ℝ = 0 := by
  have h := inner_condExpL2Proj_diff_orthogonal (m₁ := ⟨ℱ i₁⟩) (m₂ := ⟨ℱ i₂⟩) (m₃ := ⟨ℱ i₃⟩)
    (m₄ := ⟨ℱ i₄⟩) (ℱ.mono h12) (ℱ.mono h23) (ℱ.mono h34) (ℱ.le i₄) x y
  rw [← neg_sub (condExpL2Proj (m := ⟨ℱ i₁⟩) (ℱ.le i₁) x),
    ← neg_sub (condExpL2Proj (m := ⟨ℱ i₃⟩) (ℱ.le i₃) y),
    inner_neg_left, inner_neg_right, neg_neg]
  exact h

private lemma summable_of_pairwise_orthogonal_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : ℕ → H)
    (horth : ∀ i j : ℕ, i ≠ j → ⟪u i, u j⟫_ℝ = 0)
    (hsq : Summable (fun n : ℕ ↦ ‖u n‖ ^ 2)) :
    Summable u := by
  have hnorm_sum : ∀ s : Finset ℕ, ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, inner_sum,
          Finset.sum_eq_zero fun i hi ↦ horth a i (ne_of_mem_of_not_mem hi ha).symm, ih]
        ring
  have hcauchy_finset : CauchySeq (fun s : Finset ℕ ↦ ∑ i ∈ s, u i) := by
    rw [cauchySeq_finset_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ :=
      cauchySeq_finset_iff_vanishing_norm.mp hsq.hasSum.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s, fun t ht ↦ ?_⟩
    have hlt := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← hnorm_sum] at hlt
    nlinarith [norm_nonneg (∑ i ∈ t, u i)]
  exact cauchySeq_tendsto_of_complete hcauchy_finset

private noncomputable def condExpL2CLM {m : SubSigma' Ω} (hm : m.sub ≤ mΩ) :
    MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
  (Submodule.subtypeL _).comp (condExpL2 ℝ ℝ hm)

omit [IsProbabilityMeasure μ] in
private lemma condExpL2CLM_apply {m : SubSigma' Ω} (hm : m.sub ≤ mΩ) (h : MeasureTheory.Lp ℝ 2 μ) :
    condExpL2CLM hm h = condExpL2Proj hm h := rfl

omit [IsProbabilityMeasure μ] in
private lemma tendsto_Lp2_iff_eLpNorm {ι : Type*} {l : Filter ι}
    (u : ι → MeasureTheory.Lp ℝ 2 μ) (v : MeasureTheory.Lp ℝ 2 μ) :
    Tendsto u l (𝓝 v) ↔ Tendsto (fun i ↦ eLpNorm ((u i : Ω → ℝ) - (v : Ω → ℝ)) 2 μ) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : Tendsto (fun i ↦ ENNReal.ofReal ‖u i - v‖) l (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal h
    refine h1.congr fun i ↦ ?_
    rw [MeasureTheory.Lp.norm_def, ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_sub _ _)
  · refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr fun i ↦ ?_
    dsimp only [Function.comp_apply]
    rw [MeasureTheory.Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_sub _ _).symm)

/-- Backward implication of the `L²` criterion in Corollary 2 (`arXiv:2311.03134`, Section 1,
lines 233–240): if the tail projection series `∑_{j=n}^∞ P_0(f ∘ T^j)` and
`∑_{j=n}^∞ P_0(f ∘ T^{-j})` converge in `L²(μ)` with square-summable `L²` norms, then the
partial sums `∑_{k=0}^{N-1} E(f ∘ T^k | ℱ_{-1})` and
`∑_{k=0}^{N-1} (f ∘ T^{-k} - E(f ∘ T^{-k} | ℱ_{-1}))` converge in `L²(μ)`. -/
theorem stationaryL2_backward
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (ℳ : MeasurableSpace Ω) (hm : ℳ ≤ mΩ) (hℳ_inv : ℳ ≤ MeasurableSpace.comap T ℳ)
    (f : MeasureTheory.Lp ℝ 2 μ)
    (hf_meas : μ[(f : Ω → ℝ) |
        filtrationSup (@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv)] =ᵐ[μ]
      (f : Ω → ℝ))
    (hf_inf : μ[(f : Ω → ℝ) | filtrationInf (@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv)]
      =ᵐ[μ] 0)
    (huv :
      let ℱ := @stationaryFiltration Ω mΩ T ℳ hm hℳ_inv
      let shiftL2 : ℤ → MeasureTheory.Lp ℝ 2 μ →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 μ :=
        fun k ↦ @MeasureTheory.Lp.compMeasurePreservingₗᵢ Ω ℝ mΩ 2 μ _ Ω mΩ μ ℝ _ _ _ _
          (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ k))
          (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT k)
      let P0 : MeasureTheory.Lp ℝ 2 μ → MeasureTheory.Lp ℝ 2 μ :=
        fun h ↦ Subtype.val (condExpL2 ℝ ℝ (m0 := mΩ) (ℱ.le' (-1)) h) -
          Subtype.val (condExpL2 ℝ ℝ (m0 := mΩ) (ℱ.le' (-2)) h)
      ∃ (u v : ℕ → MeasureTheory.Lp ℝ 2 μ),
        (∀ n : ℕ, 1 ≤ n →
          Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, P0 (shiftL2 ((n + j : ℕ) : ℤ) f))
            atTop (𝓝 (u n)) ∧
          Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, P0 (shiftL2 (-((n + j : ℕ) : ℤ)) f))
            atTop (𝓝 (v n))) ∧
        Summable (fun n : ℕ ↦ ‖u (n + 1)‖ ^ 2 + ‖v (n + 1)‖ ^ 2)) :
    ∃ V₀ W₀ : MeasureTheory.Lp ℝ 2 μ,
      Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N,
          Subtype.val
            (condExpL2 ℝ ℝ (m0 := mΩ) ((@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv).le' (-1))
              ((@MeasureTheory.Lp.compMeasurePreservingₗᵢ Ω ℝ mΩ 2 μ _ Ω mΩ μ ℝ _ _ _ _
                (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (k : ℤ)))
                (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT (k : ℤ))) f))) atTop (𝓝 V₀) ∧
      Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N,
          ((@MeasureTheory.Lp.compMeasurePreservingₗᵢ Ω ℝ mΩ 2 μ _ Ω mΩ μ ℝ _ _ _ _
              (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (-(k : ℤ))))
              (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT (-(k : ℤ)))) f -
            Subtype.val
              (condExpL2 ℝ ℝ (m0 := mΩ) ((@stationaryFiltration Ω mΩ T ℳ hm hℳ_inv).le' (-1))
                ((@MeasureTheory.Lp.compMeasurePreservingₗᵢ Ω ℝ mΩ 2 μ _ Ω mΩ μ ℝ _ _ _ _
                  (⇑((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ (-(k : ℤ))))
                  (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT (-(k : ℤ)))) f))))
        atTop (𝓝 W₀) := by
  obtain ⟨ℳ_box, hℳ_eq⟩ : ∃ m : SubSigma' Ω, m.sub = ℳ := ⟨⟨ℳ⟩, rfl⟩
  subst ℳ
  dsimp only at huv ⊢
  let e : Equiv.Perm Ω := @MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T
  generalize hℱ_eq : stationaryFiltration T ℳ_box.sub hm hℳ_inv = ℱ
  rw [hℱ_eq] at hf_meas hf_inf huv
  let shiftL2 : ℤ → MeasureTheory.Lp ℝ 2 μ →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    fun k ↦ @MeasureTheory.Lp.compMeasurePreservingₗᵢ Ω ℝ mΩ 2 μ _ Ω mΩ μ ℝ _ _ _ _
      (⇑(e ^ k)) (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT k)
  let P0CLM : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    condExpL2CLM (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) - condExpL2CLM (m := ⟨ℱ (-2)⟩) (ℱ.le (-2))
  let P0 : MeasureTheory.Lp ℝ 2 μ → MeasureTheory.Lp ℝ 2 μ := fun h ↦ P0CLM h
  have hP0_apply : ∀ x : MeasureTheory.Lp ℝ 2 μ,
      P0 x = condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) x -
        condExpL2Proj (m := ⟨ℱ (-2)⟩) (ℱ.le (-2)) x := fun _ ↦ rfl
  have hP0_cont : Continuous P0 := P0CLM.continuous
  have hP0_map_sum : ∀ (s : Finset ℕ) (g : ℕ → MeasureTheory.Lp ℝ 2 μ),
      P0 (∑ j ∈ s, g j) = ∑ j ∈ s, P0 (g j) := fun s g ↦ map_sum P0CLM g s
  have hshift_ae : ∀ (k : ℤ) (x : MeasureTheory.Lp ℝ 2 μ),
      (shiftL2 k x : Ω → ℝ) =ᵐ[μ] fun ω ↦ (x : Ω → ℝ) ((e ^ k) ω) := fun k x ↦
    MeasureTheory.Lp.coeFn_compMeasurePreserving x (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT k)
  have hshift_add : ∀ (a b : ℤ) (x : MeasureTheory.Lp ℝ 2 μ),
      shiftL2 a (shiftL2 b x) = shiftL2 (b + a) x := by
    intro a b x
    rw [MeasureTheory.Lp.ext_iff]
    have hpull :=
      (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT a).quasiMeasurePreserving.ae_eq_comp
        (hshift_ae b x)
    filter_upwards [hshift_ae a (shiftL2 b x), hpull, hshift_ae (b + a) x] with ω h1 h2 h3
    have hz : ((e ^ b) (((@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) ^ a) ω)) = (e ^ (b + a)) ω := by
      have he : (@MeasurableEquiv.toEquiv Ω Ω mΩ mΩ T) = e := rfl
      rw [he, zpow_add]; rfl
    simp only [Function.comp_apply] at h2
    rw [h1, h2, h3, hz]
  have hshift_zero : ∀ x : MeasureTheory.Lp ℝ 2 μ, shiftL2 0 x = x := by
    intro x
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [hshift_ae 0 x] with ω h1
    simpa using h1
  have hshift_condExpL2 : ∀ (i k : ℤ) (x : MeasureTheory.Lp ℝ 2 μ),
      shiftL2 k (condExpL2Proj (m := ⟨ℱ i⟩) (ℱ.le i) x) =
        condExpL2Proj (m := ⟨ℱ (i + k)⟩) (ℱ.le (i + k)) (shiftL2 k x) := by
    intro i k x
    rw [MeasureTheory.Lp.ext_iff]
    have hpull :=
      (@measurePreserving_equivPerm_zpow Ω mΩ μ T hT k).quasiMeasurePreserving.ae_eq_comp
        (condExpL2Proj_ae_eq_condExp (m := ⟨ℱ i⟩) (ℱ.le i) x)
    have h2 := condExpL2Proj_ae_eq_condExp (m := ⟨ℱ (i + k)⟩) (ℱ.le (i + k)) (shiftL2 k x)
    have hcomap : ℱ (i + k) = MeasurableSpace.comap (⇑(e ^ k)) (ℱ i) := by
      rw [← hℱ_eq]
      exact (@comap_zpow_stationaryFiltration Ω mΩ T ℳ_box.sub hm hℳ_inv i k).symm
    have hce1 := condExp_comp_zpow' T hT (ℳ := ⟨ℱ i⟩) (ℱ.le i) k
      (MeasureTheory.Lp.aestronglyMeasurable (μ := μ) x)
    have hce2 := condExp_congr_ae (m := ℱ (i + k)) (μ := μ) (hshift_ae k x)
    filter_upwards [hshift_ae k (condExpL2Proj (m := ⟨ℱ i⟩) (ℱ.le i) x), hpull, h2, hce1, hce2]
      with ω ha hb hc hd he
    simp only [Function.comp_apply] at hb
    rw [ha, hb, hc, he, hcomap, hd]
  have hP0_shift_pos : ∀ (k : ℕ) (x : MeasureTheory.Lp ℝ 2 μ),
      P0 (shiftL2 (k : ℤ) x) =
        shiftL2 (k : ℤ) (condExpL2Proj (m := ⟨ℱ (-1 - (k : ℤ))⟩) (ℱ.le (-1 - (k : ℤ))) x -
          condExpL2Proj (m := ⟨ℱ (-2 - (k : ℤ))⟩) (ℱ.le (-2 - (k : ℤ))) x) := by
    intro k x
    rw [hP0_apply, map_sub, hshift_condExpL2, hshift_condExpL2]
    have h1 : (-1 - (k : ℤ)) + (k : ℤ) = -1 := by ring
    have h2 : (-2 - (k : ℤ)) + (k : ℤ) = -2 := by ring
    rw [h1, h2]
  have hP0_shift_neg : ∀ (k : ℕ) (x : MeasureTheory.Lp ℝ 2 μ),
      P0 (shiftL2 (-(k : ℤ)) x) =
        shiftL2 (-(k : ℤ)) (condExpL2Proj (m := ⟨ℱ ((k : ℤ) - 1)⟩) (ℱ.le ((k : ℤ) - 1)) x -
          condExpL2Proj (m := ⟨ℱ ((k : ℤ) - 2)⟩) (ℱ.le ((k : ℤ) - 2)) x) := by
    intro k x
    rw [hP0_apply, map_sub, hshift_condExpL2, hshift_condExpL2]
    have h1 : ((k : ℤ) - 1) + -(k : ℤ) = -1 := by ring
    have h2 : ((k : ℤ) - 2) + -(k : ℤ) = -2 := by ring
    rw [h1, h2]
  have hP0_idem : ∀ x : MeasureTheory.Lp ℝ 2 μ, P0 (P0 x) = P0 x := by
    intro x
    dsimp only [P0, P0CLM]
    rw [sub_apply, sub_apply, map_sub, map_sub,
      condExpL2CLM_apply, condExpL2CLM_apply, condExpL2CLM_apply, condExpL2CLM_apply,
      condExpL2CLM_apply, condExpL2CLM_apply,
      condExpL2Proj_of_le (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-1)⟩) le_rfl (ℱ.le (-1)) x,
      condExpL2Proj_of_ge (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-2)⟩)
        (ℱ.mono (by omega : (-2 : ℤ) ≤ -1)) (ℱ.le (-1)) x,
      condExpL2Proj_of_le (m₁ := ⟨ℱ (-2)⟩) (m₂ := ⟨ℱ (-1)⟩)
        (ℱ.mono (by omega : (-2 : ℤ) ≤ -1)) (ℱ.le (-1)) x,
      condExpL2Proj_of_le (m₁ := ⟨ℱ (-2)⟩) (m₂ := ⟨ℱ (-2)⟩) le_rfl (ℱ.le (-2)) x]
    abel
  let S : ℕ → MeasureTheory.Lp ℝ 2 μ := fun N ↦
    ∑ k ∈ Finset.range N, condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (k : ℤ) f)
  let B : ℕ → MeasureTheory.Lp ℝ 2 μ := fun N ↦
    ∑ k ∈ Finset.range N,
      (shiftL2 (-(k : ℤ)) f - condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(k : ℤ)) f))
  rcases huv with ⟨u, v, huv_lim, huv_sq⟩
  have hu_sq : Summable (fun n : ℕ ↦ ‖u (n + 1)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun _ ↦ le_add_of_nonneg_right (sq_nonneg _))
      huv_sq
  have hv_sq : Summable (fun n : ℕ ↦ ‖v (n + 1)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun _ ↦ le_add_of_nonneg_left (sq_nonneg _))
      huv_sq
  have hu_P0 : ∀ n : ℕ, 1 ≤ n → P0 (u n) = u n := by
    intro n hn
    have h1 : Tendsto (fun N : ℕ ↦ P0 (∑ j ∈ Finset.range N, P0 (shiftL2 ((n + j : ℕ) : ℤ) f)))
        atTop (𝓝 (P0 (u n))) :=
      (hP0_cont.tendsto (u n)).comp (huv_lim n hn).1
    have h2 : Tendsto (fun N : ℕ ↦ P0 (∑ j ∈ Finset.range N, P0 (shiftL2 ((n + j : ℕ) : ℤ) f)))
        atTop (𝓝 (u n)) := by
      refine (huv_lim n hn).1.congr fun N ↦ ?_
      change ∑ j ∈ Finset.range N, P0 (shiftL2 ((n + j : ℕ) : ℤ) f) = _
      rw [hP0_map_sum]; simp_rw [hP0_idem]
    exact tendsto_nhds_unique h1 h2
  have hv_P0 : ∀ n : ℕ, 1 ≤ n → P0 (v n) = v n := by
    intro n hn
    have h1 : Tendsto (fun N : ℕ ↦ P0 (∑ j ∈ Finset.range N, P0 (shiftL2 (-((n + j : ℕ) : ℤ)) f)))
        atTop (𝓝 (P0 (v n))) :=
      (hP0_cont.tendsto (v n)).comp (huv_lim n hn).2
    have h2 : Tendsto (fun N : ℕ ↦ P0 (∑ j ∈ Finset.range N, P0 (shiftL2 (-((n + j : ℕ) : ℤ)) f)))
        atTop (𝓝 (v n)) := by
      refine (huv_lim n hn).2.congr fun N ↦ ?_
      change ∑ j ∈ Finset.range N, P0 (shiftL2 (-((n + j : ℕ) : ℤ)) f) = _
      rw [hP0_map_sum]; simp_rw [hP0_idem]
    exact tendsto_nhds_unique h1 h2
  have hu_diff : ∀ n : ℕ, 1 ≤ n → u n - u (n + 1) = P0 (shiftL2 (n : ℤ) f) := by
    intro n hn
    have hsucc : Tendsto (fun N : ℕ ↦
        P0 (shiftL2 (n : ℤ) f) +
          ∑ j ∈ Finset.range N, P0 (shiftL2 ((n + 1 + j : ℕ) : ℤ) f))
        atTop (𝓝 (P0 (shiftL2 (n : ℤ) f) + u (n + 1))) :=
      tendsto_const_nhds.add (huv_lim (n + 1) (by omega)).1
    have hshift_N : Tendsto (fun N : ℕ ↦
        ∑ j ∈ Finset.range (N + 1), P0 (shiftL2 ((n + j : ℕ) : ℤ) f))
        atTop (𝓝 (u n)) :=
      (huv_lim n hn).1.comp (tendsto_add_atTop_nat 1)
    have heq_idx : ∀ j : ℕ, ((n + (j + 1) : ℕ) : ℤ) = ((n + 1 + j : ℕ) : ℤ) := by
      intro j; push_cast; ring
    have heq_seq : ∀ N : ℕ,
        ∑ j ∈ Finset.range (N + 1), P0 (shiftL2 ((n + j : ℕ) : ℤ) f) =
        P0 (shiftL2 (n : ℤ) f) +
          ∑ j ∈ Finset.range N, P0 (shiftL2 ((n + 1 + j : ℕ) : ℤ) f) := by
      intro N
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.add_zero]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [heq_idx j]
    simp_rw [heq_seq] at hshift_N
    exact sub_eq_of_eq_add (tendsto_nhds_unique hshift_N hsucc)
  have hv_diff : ∀ n : ℕ, 1 ≤ n → v n - v (n + 1) = P0 (shiftL2 (-(n : ℤ)) f) := by
    intro n hn
    have hsucc : Tendsto (fun N : ℕ ↦
        P0 (shiftL2 (-(n : ℤ)) f) +
          ∑ j ∈ Finset.range N, P0 (shiftL2 (-((n + 1 + j : ℕ) : ℤ)) f))
        atTop (𝓝 (P0 (shiftL2 (-(n : ℤ)) f) + v (n + 1))) :=
      tendsto_const_nhds.add (huv_lim (n + 1) (by omega)).2
    have hshift_N : Tendsto (fun N : ℕ ↦
        ∑ j ∈ Finset.range (N + 1), P0 (shiftL2 (-((n + j : ℕ) : ℤ)) f))
        atTop (𝓝 (v n)) :=
      (huv_lim n hn).2.comp (tendsto_add_atTop_nat 1)
    have heq_idx : ∀ j : ℕ, ((n + (j + 1) : ℕ) : ℤ) = ((n + 1 + j : ℕ) : ℤ) := by
      intro j; push_cast; ring
    have heq_seq : ∀ N : ℕ,
        ∑ j ∈ Finset.range (N + 1), P0 (shiftL2 (-((n + j : ℕ) : ℤ)) f) =
        P0 (shiftL2 (-(n : ℤ)) f) +
          ∑ j ∈ Finset.range N, P0 (shiftL2 (-((n + 1 + j : ℕ) : ℤ)) f) := by
      intro N
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.add_zero]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [heq_idx j]
    simp_rw [heq_seq] at hshift_N
    exact sub_eq_of_eq_add (tendsto_nhds_unique hshift_N hsucc)
  let a : ℕ → MeasureTheory.Lp ℝ 2 μ := fun n ↦
    shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 1))
  let b : ℕ → MeasureTheory.Lp ℝ 2 μ := fun n ↦
    shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 1))
  have ha_proj : ∀ n : ℕ,
      a n = condExpL2Proj (m := ⟨ℱ (-2 - (n : ℤ))⟩) (ℱ.le (-2 - (n : ℤ))) (a n) -
        condExpL2Proj (m := ⟨ℱ (-3 - (n : ℤ))⟩) (ℱ.le (-3 - (n : ℤ))) (a n) := by
    intro n
    dsimp only [a]
    have hP : P0 (u (n + 1)) = u (n + 1) := hu_P0 (n + 1) (by omega)
    conv_lhs => rw [← hP]
    rw [hP0_apply, map_sub, hshift_condExpL2, hshift_condExpL2]
    have h1 : (-1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -2 - (n : ℤ) := by push_cast; ring
    have h2 : (-2 : ℤ) + -((n + 1 : ℕ) : ℤ) = -3 - (n : ℤ) := by push_cast; ring
    simp_rw [h1, h2]
  have hb_proj : ∀ n : ℕ,
      b n = condExpL2Proj (m := ⟨ℱ (n : ℤ)⟩) (ℱ.le (n : ℤ)) (b n) -
        condExpL2Proj (m := ⟨ℱ ((n : ℤ) - 1)⟩) (ℱ.le ((n : ℤ) - 1)) (b n) := by
    intro n
    dsimp only [b]
    have hP : P0 (v (n + 1)) = v (n + 1) := hv_P0 (n + 1) (by omega)
    conv_lhs => rw [← hP]
    rw [hP0_apply, map_sub, hshift_condExpL2, hshift_condExpL2]
    have h1 : (-1 : ℤ) + ((n + 1 : ℕ) : ℤ) = (n : ℤ) := by push_cast; ring
    have h2 : (-2 : ℤ) + ((n + 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by push_cast; ring
    simp_rw [h1, h2]
  have ha_summ : Summable a := by
    refine summable_of_pairwise_orthogonal_norm_sq a (fun i j hij ↦ ?_) ?_
    · wlog hlt : i < j generalizing i j
      · rw [real_inner_comm]; exact this j i hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
      have h12 : -3 - (j : ℤ) ≤ -2 - (j : ℤ) := by omega
      have h23 : -2 - (j : ℤ) ≤ -3 - (i : ℤ) := by omega
      have h34 : -3 - (i : ℤ) ≤ -2 - (i : ℤ) := by omega
      rw [ha_proj i, ha_proj j, real_inner_comm]
      exact inner_filtration_proj_diff_orthogonal ℱ h12 h23 h34 (a j) (a i)
    · refine hu_sq.congr fun n ↦ ?_
      dsimp only [a]; rw [LinearIsometry.norm_map]
  have hb_summ : Summable b := by
    refine summable_of_pairwise_orthogonal_norm_sq b (fun i j hij ↦ ?_) ?_
    · wlog hlt : i < j generalizing i j
      · rw [real_inner_comm]; exact this j i hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
      have h12 : (i : ℤ) - 1 ≤ (i : ℤ) := by omega
      have h23 : (i : ℤ) ≤ (j : ℤ) - 1 := by omega
      have h34 : (j : ℤ) - 1 ≤ (j : ℤ) := by omega
      rw [hb_proj i, hb_proj j]
      exact inner_filtration_proj_diff_orthogonal ℱ h12 h23 h34 (b i) (b j)
    · refine hv_sq.congr fun n ↦ ?_
      dsimp only [b]; rw [LinearIsometry.norm_map]
  let V₀ : MeasureTheory.Lp ℝ 2 μ := (P0 f + u 1) + ∑' n : ℕ, a n
  let W₀ : MeasureTheory.Lp ℝ 2 μ := ∑' n : ℕ, b n
  have hP0_ce : ∀ x : MeasureTheory.Lp ℝ 2 μ,
      condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (P0 x) = P0 x := by
    intro x
    rw [hP0_apply, ← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_sub,
      condExpL2CLM_apply, condExpL2CLM_apply,
      condExpL2Proj_of_le (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-1)⟩) le_rfl (ℱ.le (-1)) x,
      condExpL2Proj_of_ge (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-2)⟩)
        (ℱ.mono (by omega : (-2 : ℤ) ≤ -1)) (ℱ.le (-1)) x]
  refine ⟨V₀, W₀, ?_, ?_⟩
  · have hV₀_step : V₀ = condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f +
        condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 1 V₀) := by
      have hshift_P0 : ∀ x : MeasureTheory.Lp ℝ 2 μ,
          condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 1 (P0 x)) = 0 := by
        intro x
        rw [hP0_apply, map_sub, hshift_condExpL2, hshift_condExpL2,
          ← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_sub, condExpL2CLM_apply, condExpL2CLM_apply,
          condExpL2Proj_of_le (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-1 + 1)⟩)
            (ℱ.mono (by omega : (-1 : ℤ) ≤ -1 + 1)) (ℱ.le (-1 + 1)) (shiftL2 1 x),
          condExpL2Proj_of_le (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-2 + 1)⟩)
            (ℱ.mono (by omega : (-1 : ℤ) ≤ -2 + 1)) (ℱ.le (-2 + 1)) (shiftL2 1 x),
          sub_self]
      have hshift_a : ∀ n : ℕ, shiftL2 1 (a n) = shiftL2 (-(n : ℤ)) (u (n + 1)) := by
        intro n; dsimp only [a]; rw [hshift_add]; congr 1; push_cast; ring
      have hsumm_sa : Summable (fun n : ℕ ↦ shiftL2 (-(n : ℤ)) (u (n + 1))) :=
        (ha_summ.map (shiftL2 1).toLinearMap (shiftL2 1).continuous).congr hshift_a
      have ha_shift1 : Summable (fun n : ℕ ↦ shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2))) :=
        (summable_nat_add_iff 1).mpr hsumm_sa
      have hV1 : shiftL2 1 V₀ = shiftL2 1 (P0 f + u 1) +
          (u 1 + ∑' n : ℕ, shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2))) := by
        change (shiftL2 1).toContinuousLinearMap V₀ = _
        dsimp only [V₀]
        rw [map_add, (shiftL2 1).toContinuousLinearMap.map_tsum ha_summ]
        congr 1
        exact (tsum_congr hshift_a).trans (hsumm_sa.tsum_eq_zero_add.trans (by simp [hshift_zero]))
      have hceV1 : condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 1 V₀) =
          u 1 + ∑' n : ℕ, shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2)) := by
        rw [hV1, ← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_add,
          condExpL2CLM_apply, condExpL2CLM_apply]
        have h0 : condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 1 (P0 f + u 1)) = 0 := by
          rw [← hu_P0 1 le_rfl, ← map_add, hshift_P0]
        have h1 : condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (u 1) = u 1 := by
          rw [← hu_P0 1 le_rfl, hP0_ce]
        have h2 : condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))
            (∑' n : ℕ, shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2))) =
            ∑' n : ℕ, shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2)) := by
          rw [← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩),
            (condExpL2CLM (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))).map_tsum ha_shift1]
          refine tsum_congr fun n ↦ ?_
          have hterm : shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2)) =
              condExpL2Proj (m := ⟨ℱ (-2 - (n : ℤ))⟩) (ℱ.le (-2 - (n : ℤ)))
                (shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2))) -
              condExpL2Proj (m := ⟨ℱ (-3 - (n : ℤ))⟩) (ℱ.le (-3 - (n : ℤ)))
                (shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2))) := by
            have hP := hu_P0 (n + 2) (by omega)
            conv_lhs => rw [← hP]
            rw [hP0_apply, map_sub, hshift_condExpL2, hshift_condExpL2]
            have h1'' : (-1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -2 - (n : ℤ) := by push_cast; ring
            have h2'' : (-2 : ℤ) + -((n + 1 : ℕ) : ℤ) = -3 - (n : ℤ) := by push_cast; ring
            simp_rw [h1'', h2'']
          rw [condExpL2CLM_apply, hterm, ← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_sub,
            condExpL2CLM_apply, condExpL2CLM_apply,
            condExpL2Proj_of_ge (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-2 - (n : ℤ))⟩)
              (ℱ.mono (by omega : -2 - (n : ℤ) ≤ -1)) (ℱ.le (-1)),
            condExpL2Proj_of_ge (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-3 - (n : ℤ))⟩)
              (ℱ.mono (by omega : -3 - (n : ℤ) ≤ -1)) (ℱ.le (-1))]
        rw [h0, zero_add, ← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_add,
          condExpL2CLM_apply, condExpL2CLM_apply, h1, h2]
      have hsumm_diff : Summable (fun n : ℕ ↦
          shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 1) - u (n + 2))) := by
        refine (ha_summ.sub ha_shift1).congr fun n ↦ ?_
        dsimp only [a, Function.comp_apply]; rw [map_sub]
      have htel : ∑' n : ℕ, shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 1) - u (n + 2)) =
          condExpL2Proj (m := ⟨ℱ (-2)⟩) (ℱ.le (-2)) f := by
        have hterm : ∀ n : ℕ, shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 1) - u (n + 2)) =
            condExpL2Proj (m := ⟨ℱ (-2 - (n : ℤ))⟩) (ℱ.le (-2 - (n : ℤ))) f -
              condExpL2Proj (m := ⟨ℱ (-3 - (n : ℤ))⟩) (ℱ.le (-3 - (n : ℤ))) f := by
          intro n
          rw [hu_diff (n + 1) (by omega), hP0_shift_pos (n + 1) f, hshift_add]
          have hidx : ((n + 1 : ℕ) : ℤ) + -((n + 1 : ℕ) : ℤ) = 0 := by ring
          rw [hidx, hshift_zero]
          have h1'' : -1 - ((n + 1 : ℕ) : ℤ) = -2 - (n : ℤ) := by push_cast; ring
          have h2'' : -2 - ((n + 1 : ℕ) : ℤ) = -3 - (n : ℤ) := by push_cast; ring
          simp_rw [h1'', h2'']
        simp_rw [hterm] at hsumm_diff ⊢
        have hlim_part : Tendsto (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (condExpL2Proj (m := ⟨ℱ (-2 - (n : ℤ))⟩) (ℱ.le (-2 - (n : ℤ))) f -
                condExpL2Proj (m := ⟨ℱ (-3 - (n : ℤ))⟩) (ℱ.le (-3 - (n : ℤ))) f))
            atTop (𝓝 (condExpL2Proj (m := ⟨ℱ (-2)⟩) (ℱ.le (-2)) f)) := by
          have hpart : ∀ N : ℕ,
              ∑ n ∈ Finset.range N,
                (condExpL2Proj (m := ⟨ℱ (-2 - (n : ℤ))⟩) (ℱ.le (-2 - (n : ℤ))) f -
                  condExpL2Proj (m := ⟨ℱ (-3 - (n : ℤ))⟩) (ℱ.le (-3 - (n : ℤ))) f) =
              condExpL2Proj (m := ⟨ℱ (-2)⟩) (ℱ.le (-2)) f -
                condExpL2Proj (m := ⟨ℱ (-2 - (N : ℤ))⟩) (ℱ.le (-2 - (N : ℤ))) f := by
            intro N
            induction N with
            | zero => simp
            | succ N ih =>
                rw [Finset.sum_range_succ, ih]
                have hidx : -2 - ((N + 1 : ℕ) : ℤ) = -3 - (N : ℤ) := by push_cast; ring
                simp_rw [hidx]; abel
          simp_rw [hpart]
          have hbot : Tendsto (fun N : ℕ ↦
              condExpL2Proj (m := ⟨ℱ (-2 - (N : ℤ))⟩) (ℱ.le (-2 - (N : ℤ))) f)
              atTop (𝓝 0) := by
            rw [tendsto_Lp2_iff_eLpNorm]
            have hb := tendsto_eLpNorm_condExp_atBot ℱ (-2) one_le_two (by norm_num)
              (MeasureTheory.Lp.memLp f)
            refine hb.congr fun N ↦ eLpNorm_congr_ae ?_
            have h1 := condExpL2Proj_ae_eq_condExp (m := ⟨ℱ (-2 - (N : ℤ))⟩)
              (ℱ.le (-2 - (N : ℤ))) f
            filter_upwards [h1, MeasureTheory.Lp.coeFn_zero ℝ 2 μ, hf_inf] with ω ha _ hc
            simp [ha, hc]
          simpa using tendsto_const_nhds.sub hbot
        exact tendsto_nhds_unique hsumm_diff.tendsto_sum_tsum_nat hlim_part
      rw [hceV1]
      have hdiff_V : (∑' n : ℕ, a n) -
          ∑' n : ℕ, shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2)) =
          condExpL2Proj (m := ⟨ℱ (-2)⟩) (ℱ.le (-2)) f := by
        rw [← ha_summ.tsum_sub ha_shift1]
        have hfn : (fun n : ℕ ↦ a n - shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2))) =
            fun n : ℕ ↦ shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 1) - u (n + 2)) :=
          funext fun n ↦ (map_sub (shiftL2 (-((n + 1 : ℕ) : ℤ))) (u (n + 1)) (u (n + 2))).symm
        rw [hfn]; exact htel
      have hadd_sub : ∑' n : ℕ, a n = condExpL2Proj (m := ⟨ℱ (-2)⟩) (ℱ.le (-2)) f +
          ∑' n : ℕ, shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2)) :=
        sub_eq_iff_eq_add.mp hdiff_V
      calc V₀ = (P0 f + u 1) + ∑' n : ℕ, a n := rfl
        _ = P0 f + condExpL2Proj (m := ⟨ℱ (-2)⟩) (ℱ.le (-2)) f +
              (u 1 + ∑' n : ℕ, shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2))) := by
            rw [hadd_sub]; abel
        _ = condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f +
              (u 1 + ∑' n : ℕ, shiftL2 (-((n + 1 : ℕ) : ℤ)) (u (n + 2))) := by
            rw [hP0_apply, sub_add_cancel]
    have hV₀_iter : ∀ N : ℕ, V₀ = S N +
        condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (N : ℤ) V₀) := by
      intro N
      induction N with
      | zero =>
          simp only [S, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, hshift_zero]
          have hce_V : condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) V₀ = V₀ := by
            dsimp only [V₀]
            rw [← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_add, map_add,
              condExpL2CLM_apply, condExpL2CLM_apply,
              hP0_ce f, ← hu_P0 1 le_rfl, hP0_ce (u 1),
              (condExpL2CLM (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))).map_tsum ha_summ]
            congr 1
            refine tsum_congr fun n ↦ ?_
            rw [condExpL2CLM_apply, ha_proj n,
              ← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_sub,
              condExpL2CLM_apply, condExpL2CLM_apply,
              condExpL2Proj_of_ge (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-2 - (n : ℤ))⟩)
                (ℱ.mono (by omega : -2 - (n : ℤ) ≤ -1)) (ℱ.le (-1)),
              condExpL2Proj_of_ge (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-3 - (n : ℤ))⟩)
                (ℱ.mono (by omega : -3 - (n : ℤ) ≤ -1)) (ℱ.le (-1))]
          exact hce_V.symm
      | succ N ih =>
          have hshift_step : shiftL2 ((N + 1 : ℕ) : ℤ) V₀ =
              shiftL2 (N : ℤ) (shiftL2 1 V₀) := by
            rw [hshift_add]; congr 1; push_cast; ring
          have hproj_shift : ∀ x : MeasureTheory.Lp ℝ 2 μ,
              condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))
                (shiftL2 (N : ℤ) (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) x)) =
              condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (N : ℤ) x) := by
            intro x
            rw [hshift_condExpL2,
              condExpL2Proj_of_le (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-1 + (N : ℤ))⟩)
                (ℱ.mono (by omega : (-1 : ℤ) ≤ -1 + (N : ℤ))) (ℱ.le (-1 + (N : ℤ))) _]
          have hce_step : condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (N : ℤ) V₀) =
              condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (N : ℤ) f) +
                condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))
                  (shiftL2 ((N + 1 : ℕ) : ℤ) V₀) := by
            conv_lhs => rw [hV₀_step]
            rw [map_add, ← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_add,
              condExpL2CLM_apply, condExpL2CLM_apply,
              hproj_shift f, hproj_shift (shiftL2 1 V₀), ← hshift_step]
          calc V₀ = S N + condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (N : ℤ) V₀) := ih
            _ = S N + (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (N : ℤ) f) +
                  condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))
                    (shiftL2 ((N + 1 : ℕ) : ℤ) V₀)) := by
                rw [hce_step]
            _ = S (N + 1) + condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))
                  (shiftL2 ((N + 1 : ℕ) : ℤ) V₀) := by
                dsimp only [S]; rw [Finset.sum_range_succ, add_assoc]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_V_norm : ∀ N : ℕ, ‖S N - V₀‖ =
        ‖condExpL2Proj (m := ⟨ℱ (-1 - (N : ℤ))⟩) (ℱ.le (-1 - (N : ℤ))) V₀‖ := by
      intro N
      have hsub : S N - V₀ =
          -condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (N : ℤ) V₀) := by
        conv_lhs => rw [hV₀_iter N]
        abel
      conv_lhs =>
        rw [hsub, norm_neg, ← (shiftL2 (-(N : ℤ))).norm_map, hshift_condExpL2, hshift_add]
      have hidx : (N : ℤ) + -(N : ℤ) = 0 := by ring
      have hidx2 : -1 + -(N : ℤ) = -1 - (N : ℤ) := by ring
      rw [hidx, hshift_zero, hidx2]
    refine Tendsto.congr (fun N ↦ (hdiff_V_norm N).symm) ?_
    have htail_V : ∀ N : ℕ, 1 ≤ N →
        condExpL2Proj (m := ⟨ℱ (-1 - (N : ℤ))⟩) (ℱ.le (-1 - (N : ℤ))) V₀ =
          (∑' n : ℕ, a n) - ∑ n ∈ Finset.range (N - 1), a n := by
      intro N hN1
      have hP0_zero : ∀ x : MeasureTheory.Lp ℝ 2 μ,
          condExpL2Proj (m := ⟨ℱ (-1 - (N : ℤ))⟩) (ℱ.le (-1 - (N : ℤ))) (P0 x) = 0 := by
        intro x
        rw [hP0_apply, ← condExpL2CLM_apply (m := ⟨ℱ (-1 - (N : ℤ))⟩), map_sub,
          condExpL2CLM_apply, condExpL2CLM_apply,
          condExpL2Proj_of_le (m₁ := ⟨ℱ (-1 - (N : ℤ))⟩) (m₂ := ⟨ℱ (-1)⟩)
            (ℱ.mono (by omega : -1 - (N : ℤ) ≤ -1)) (ℱ.le (-1)) x,
          condExpL2Proj_of_le (m₁ := ⟨ℱ (-1 - (N : ℤ))⟩) (m₂ := ⟨ℱ (-2)⟩)
            (ℱ.mono (by omega : -1 - (N : ℤ) ≤ -2)) (ℱ.le (-2)) x,
          sub_self]
      dsimp only [V₀]
      rw [← condExpL2CLM_apply (m := ⟨ℱ (-1 - (N : ℤ))⟩), map_add, map_add,
        condExpL2CLM_apply, condExpL2CLM_apply,
        hP0_zero f, ← hu_P0 1 le_rfl, hP0_zero (u 1), zero_add, zero_add,
        ← ha_summ.sum_add_tsum_nat_add (N - 1), map_add, map_sum,
        (condExpL2CLM (m := ⟨ℱ (-1 - (N : ℤ))⟩) (ℱ.le (-1 - (N : ℤ)))).map_tsum
          ((summable_nat_add_iff (N - 1)).mpr ha_summ)]
      have hhead : ∑ x ∈ Finset.range (N - 1),
          condExpL2CLM (m := ⟨ℱ (-1 - (N : ℤ))⟩) (ℱ.le (-1 - (N : ℤ))) (a x) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hnN : n < N - 1 := Finset.mem_range.mp hn
        rw [condExpL2CLM_apply, ha_proj n, ← condExpL2CLM_apply (m := ⟨ℱ (-1 - (N : ℤ))⟩),
          map_sub, condExpL2CLM_apply, condExpL2CLM_apply,
          condExpL2Proj_of_le (m₁ := ⟨ℱ (-1 - (N : ℤ))⟩) (m₂ := ⟨ℱ (-2 - (n : ℤ))⟩)
            (ℱ.mono (by omega : -1 - (N : ℤ) ≤ -2 - (n : ℤ))) (ℱ.le (-2 - (n : ℤ))) (a n),
          condExpL2Proj_of_le (m₁ := ⟨ℱ (-1 - (N : ℤ))⟩) (m₂ := ⟨ℱ (-3 - (n : ℤ))⟩)
            (ℱ.mono (by omega : -1 - (N : ℤ) ≤ -3 - (n : ℤ))) (ℱ.le (-3 - (n : ℤ))) (a n),
          sub_self]
      have htail : ∑' k : ℕ,
          condExpL2CLM (m := ⟨ℱ (-1 - (N : ℤ))⟩) (ℱ.le (-1 - (N : ℤ))) (a (k + (N - 1))) =
          ∑' k : ℕ, a (k + (N - 1)) := by
        refine tsum_congr fun k ↦ ?_
        rw [condExpL2CLM_apply, ha_proj (k + (N - 1)),
          ← condExpL2CLM_apply (m := ⟨ℱ (-1 - (N : ℤ))⟩),
          map_sub, condExpL2CLM_apply, condExpL2CLM_apply,
          condExpL2Proj_of_ge (m₁ := ⟨ℱ (-1 - (N : ℤ))⟩) (m₂ := ⟨ℱ (-2 - ((k + (N - 1) : ℕ) : ℤ))⟩)
            (ℱ.mono (by omega : -2 - ((k + (N - 1) : ℕ) : ℤ) ≤ -1 - (N : ℤ)))
            (ℱ.le (-1 - (N : ℤ))),
          condExpL2Proj_of_ge (m₁ := ⟨ℱ (-1 - (N : ℤ))⟩) (m₂ := ⟨ℱ (-3 - ((k + (N - 1) : ℕ) : ℤ))⟩)
            (ℱ.mono (by omega : -3 - ((k + (N - 1) : ℕ) : ℤ) ≤ -1 - (N : ℤ)))
            (ℱ.le (-1 - (N : ℤ)))]
      rw [hhead, htail, zero_add, add_sub_cancel_left]
    have hlim_a : Tendsto (fun N : ℕ ↦ ‖(∑' n : ℕ, a n) - ∑ n ∈ Finset.range (N - 1), a n‖)
        atTop (𝓝 0) :=
      ((tendsto_iff_norm_sub_tendsto_zero.mp ha_summ.tendsto_sum_tsum_nat).comp
        (tendsto_sub_atTop_nat 1)).congr fun N ↦ norm_sub_rev _ _
    refine hlim_a.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    rw [htail_V N hN1]
  · have hW₀_step : W₀ = (f - condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f) +
        (shiftL2 (-1) W₀ -
          condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-1) W₀)) := by
      have hW1 : shiftL2 (-1) W₀ =
          v 1 + ∑' n : ℕ, shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 2)) := by
        change (shiftL2 (-1)).toContinuousLinearMap W₀ = _
        dsimp only [W₀]
        rw [(shiftL2 (-1)).toContinuousLinearMap.map_tsum hb_summ]
        have hshift_b : ∀ n : ℕ, (shiftL2 (-1)).toContinuousLinearMap (b n) =
            shiftL2 (n : ℤ) (v (n + 1)) := by
          intro n; dsimp only [b]; change shiftL2 (-1) (shiftL2 _ _) = _; rw [hshift_add]; congr 1
          push_cast; ring
        simp_rw [hshift_b]
        have hsumm_sb : Summable (fun n : ℕ ↦ shiftL2 (n : ℤ) (v (n + 1))) :=
          (hb_summ.map (shiftL2 (-1)).toLinearMap (shiftL2 (-1)).continuous).congr hshift_b
        rw [hsumm_sb.tsum_eq_zero_add]
        simp [hshift_zero]
      have hb_shift1 : Summable (fun n : ℕ ↦ shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 2))) := by
        have hshift_b : ∀ n : ℕ, shiftL2 (-1) (b n) = shiftL2 (n : ℤ) (v (n + 1)) := by
          intro n; dsimp only [b]; rw [hshift_add]; congr 1; push_cast; ring
        have hsumm_sb : Summable (fun n : ℕ ↦ shiftL2 (n : ℤ) (v (n + 1))) :=
          (hb_summ.map (shiftL2 (-1)).toLinearMap (shiftL2 (-1)).continuous).congr hshift_b
        exact (summable_nat_add_iff 1).mpr hsumm_sb
      have hceW1 : condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-1) W₀) = v 1 := by
        rw [hW1, ← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_add,
          condExpL2CLM_apply, condExpL2CLM_apply]
        have h1 : condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (v 1) = v 1 := by
          rw [← hv_P0 1 le_rfl, hP0_ce]
        have h2 : condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))
            (∑' n : ℕ, shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 2))) = 0 := by
          rw [← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩),
            (condExpL2CLM (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))).map_tsum hb_shift1,
            tsum_congr fun n ↦ ?_, tsum_zero]
          have hterm : shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 2)) =
              condExpL2Proj (m := ⟨ℱ (n : ℤ)⟩) (ℱ.le (n : ℤ))
                (shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 2))) -
              condExpL2Proj (m := ⟨ℱ ((n : ℤ) - 1)⟩) (ℱ.le ((n : ℤ) - 1))
                (shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 2))) := by
            have hP := hv_P0 (n + 2) (by omega)
            conv_lhs => rw [← hP]
            rw [hP0_apply, map_sub, hshift_condExpL2, hshift_condExpL2]
            have h1'' : (-1 : ℤ) + ((n + 1 : ℕ) : ℤ) = (n : ℤ) := by push_cast; ring
            have h2'' : (-2 : ℤ) + ((n + 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by push_cast; ring
            simp_rw [h1'', h2'']
          rw [condExpL2CLM_apply, hterm, ← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_sub,
            condExpL2CLM_apply, condExpL2CLM_apply,
            condExpL2Proj_of_le (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (n : ℤ)⟩)
              (ℱ.mono (by omega : (-1 : ℤ) ≤ (n : ℤ))) (ℱ.le (n : ℤ)) _,
            condExpL2Proj_of_le (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ ((n : ℤ) - 1)⟩)
              (ℱ.mono (by omega : (-1 : ℤ) ≤ (n : ℤ) - 1)) (ℱ.le ((n : ℤ) - 1)) _,
            sub_self]
        rw [h1, h2, add_zero]
      have hsumm_diff : Summable (fun n : ℕ ↦
          shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 1) - v (n + 2))) := by
        refine (hb_summ.sub hb_shift1).congr fun n ↦ ?_
        dsimp only [b, Function.comp_apply]; rw [map_sub]
      have htel : ∑' n : ℕ, shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 1) - v (n + 2)) =
          f - condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f := by
        have hterm : ∀ n : ℕ, shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 1) - v (n + 2)) =
            condExpL2Proj (m := ⟨ℱ (n : ℤ)⟩) (ℱ.le (n : ℤ)) f -
              condExpL2Proj (m := ⟨ℱ ((n : ℤ) - 1)⟩) (ℱ.le ((n : ℤ) - 1)) f := by
          intro n
          rw [hv_diff (n + 1) (by omega), hP0_shift_neg (n + 1) f, hshift_add]
          have hidx : -((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) = 0 := by ring
          rw [hidx, hshift_zero]
          have h1'' : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
          have h2'' : ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 := by push_cast; ring
          simp_rw [h1'', h2'']
        simp_rw [hterm] at hsumm_diff ⊢
        have hlim_part : Tendsto (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (condExpL2Proj (m := ⟨ℱ (n : ℤ)⟩) (ℱ.le (n : ℤ)) f -
                condExpL2Proj (m := ⟨ℱ ((n : ℤ) - 1)⟩) (ℱ.le ((n : ℤ) - 1)) f))
            atTop (𝓝 (f - condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f)) := by
          have hpart : ∀ N : ℕ,
              ∑ n ∈ Finset.range N,
                (condExpL2Proj (m := ⟨ℱ (n : ℤ)⟩) (ℱ.le (n : ℤ)) f -
                  condExpL2Proj (m := ⟨ℱ ((n : ℤ) - 1)⟩) (ℱ.le ((n : ℤ) - 1)) f) =
              condExpL2Proj (m := ⟨ℱ ((N : ℤ) - 1)⟩) (ℱ.le ((N : ℤ) - 1)) f -
                condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f := by
            intro N
            induction N with
            | zero => simp
            | succ N ih =>
                rw [Finset.sum_range_succ, ih]
                have hidx : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by push_cast; ring
                simp_rw [hidx]; abel
          simp_rw [hpart]
          have htop : Tendsto (fun N : ℕ ↦
              condExpL2Proj (m := ⟨ℱ ((N : ℤ) - 1)⟩) (ℱ.le ((N : ℤ) - 1)) f)
              atTop (𝓝 f) := by
            rw [tendsto_Lp2_iff_eLpNorm]
            have ht := tendsto_eLpNorm_condExp_atTop ℱ (-1) (p := 2) (by norm_num)
              (MeasureTheory.Lp.memLp f)
            refine ht.congr fun N ↦ eLpNorm_congr_ae ?_
            have hidx : (-1 : ℤ) + (N : ℤ) = (N : ℤ) - 1 := by ring
            have h1 := condExpL2Proj_ae_eq_condExp (m := ⟨ℱ ((N : ℤ) - 1)⟩)
              (ℱ.le ((N : ℤ) - 1)) f
            filter_upwards [h1, hf_meas] with ω ha hb
            simp only [hidx, Pi.sub_apply] at ha hb ⊢
            rw [ha, hb]
          exact htop.sub tendsto_const_nhds
        exact tendsto_nhds_unique hsumm_diff.tendsto_sum_tsum_nat hlim_part
      have hdiff_W : W₀ - ∑' n : ℕ, shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 2)) =
          f - condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f := by
        dsimp only [W₀]
        rw [← hb_summ.tsum_sub hb_shift1]
        have hfn : (fun n : ℕ ↦ b n - shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 2))) =
            fun n : ℕ ↦ shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 1) - v (n + 2)) :=
          funext fun n ↦ (map_sub (shiftL2 (((n + 1 : ℕ) : ℤ))) (v (n + 1)) (v (n + 2))).symm
        rw [hfn]
        exact htel
      calc W₀ = (W₀ - ∑' n : ℕ, shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 2))) +
            ((v 1 + ∑' n : ℕ, shiftL2 (((n + 1 : ℕ) : ℤ)) (v (n + 2))) - v 1) := by abel
        _ = (f - condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) f) +
            (shiftL2 (-1) W₀ -
              condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-1) W₀)) := by
            rw [hdiff_W, hceW1, hW1]
    have hW₀_iter : ∀ N : ℕ, W₀ = B N +
        (shiftL2 (-(N : ℤ)) W₀ -
          condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(N : ℤ)) W₀)) := by
      intro N
      induction N with
      | zero =>
          simp only [B, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, neg_zero,
            hshift_zero]
          have hce_W : condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) W₀ = 0 := by
            dsimp only [W₀]
            rw [← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩),
              (condExpL2CLM (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))).map_tsum hb_summ,
              tsum_congr fun n ↦ ?_, tsum_zero]
            rw [condExpL2CLM_apply, hb_proj n, ← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_sub,
              condExpL2CLM_apply, condExpL2CLM_apply,
              condExpL2Proj_of_le (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (n : ℤ)⟩)
                (ℱ.mono (by omega : (-1 : ℤ) ≤ (n : ℤ))) (ℱ.le (n : ℤ)) (b n),
              condExpL2Proj_of_le (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ ((n : ℤ) - 1)⟩)
                (ℱ.mono (by omega : (-1 : ℤ) ≤ (n : ℤ) - 1)) (ℱ.le ((n : ℤ) - 1)) (b n),
              sub_self]
          rw [hce_W, sub_zero]
      | succ N ih =>
          have hshift_step : shiftL2 (-((N + 1 : ℕ) : ℤ)) W₀ =
              shiftL2 (-(N : ℤ)) (shiftL2 (-1) W₀) := by
            rw [hshift_add]; congr 1; push_cast; ring
          have hproj_shift : ∀ x : MeasureTheory.Lp ℝ 2 μ,
              condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))
                (shiftL2 (-(N : ℤ)) (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) x)) =
              shiftL2 (-(N : ℤ)) (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) x) := by
            intro x
            rw [hshift_condExpL2,
              condExpL2Proj_of_ge (m₁ := ⟨ℱ (-1)⟩) (m₂ := ⟨ℱ (-1 + -(N : ℤ))⟩)
                (ℱ.mono (by omega : -1 + -(N : ℤ) ≤ -1)) (ℱ.le (-1)) _]
          have hlin : ∀ a b c d : MeasureTheory.Lp ℝ 2 μ,
              condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) ((a - b) + (c - d)) =
              (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) a -
                condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) b) +
              (condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) c -
                condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) d) := fun a b c d ↦ by
            simp only [← condExpL2CLM_apply (m := ⟨ℱ (-1)⟩), map_add, map_sub]
          have hce_step :
              shiftL2 (-(N : ℤ)) W₀ -
                condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(N : ℤ)) W₀) =
              (shiftL2 (-(N : ℤ)) f -
                condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(N : ℤ)) f)) +
              (shiftL2 (-((N + 1 : ℕ) : ℤ)) W₀ -
                condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))
                  (shiftL2 (-((N + 1 : ℕ) : ℤ)) W₀)) := by
            conv_lhs => rw [hW₀_step]
            rw [map_add, map_sub, map_sub, hlin, hproj_shift f,
              hproj_shift (shiftL2 (-1) W₀), ← hshift_step]
            abel
          calc W₀ = B N + (shiftL2 (-(N : ℤ)) W₀ -
                condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(N : ℤ)) W₀)) := ih
            _ = B N + ((shiftL2 (-(N : ℤ)) f -
                  condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(N : ℤ)) f)) +
                (shiftL2 (-((N + 1 : ℕ) : ℤ)) W₀ -
                  condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))
                    (shiftL2 (-((N + 1 : ℕ) : ℤ)) W₀))) := by
                rw [hce_step]
            _ = B (N + 1) + (shiftL2 (-((N + 1 : ℕ) : ℤ)) W₀ -
                  condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1))
                    (shiftL2 (-((N + 1 : ℕ) : ℤ)) W₀)) := by
                dsimp only [B]; rw [Finset.sum_range_succ, add_assoc]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_W_norm : ∀ N : ℕ, ‖B N - W₀‖ =
        ‖W₀ - condExpL2Proj (m := ⟨ℱ ((N : ℤ) - 1)⟩) (ℱ.le ((N : ℤ) - 1)) W₀‖ := by
      intro N
      have hsub : B N - W₀ =
          -(shiftL2 (-(N : ℤ)) W₀ -
            condExpL2Proj (m := ⟨ℱ (-1)⟩) (ℱ.le (-1)) (shiftL2 (-(N : ℤ)) W₀)) := by
        conv_lhs => rw [hW₀_iter N]
        abel
      rw [hsub, norm_neg, ← (shiftL2 (N : ℤ)).norm_map, map_sub, hshift_add, hshift_condExpL2,
        hshift_add]
      have hidx1 : -(N : ℤ) + (N : ℤ) = 0 := by ring
      rw [hidx1, hshift_zero]
    refine Tendsto.congr (fun N ↦ (hdiff_W_norm N).symm) ?_
    have htail_W : ∀ N : ℕ, 1 ≤ N →
        W₀ - condExpL2Proj (m := ⟨ℱ ((N : ℤ) - 1)⟩) (ℱ.le ((N : ℤ) - 1)) W₀ =
          (∑' n : ℕ, b n) - ∑ n ∈ Finset.range N, b n := by
      intro N hN1
      dsimp only [W₀]
      congr 1
      rw [← condExpL2CLM_apply (m := ⟨ℱ ((N : ℤ) - 1)⟩),
        ← hb_summ.sum_add_tsum_nat_add N, map_add, map_sum,
        (condExpL2CLM (m := ⟨ℱ ((N : ℤ) - 1)⟩) (ℱ.le ((N : ℤ) - 1))).map_tsum
          ((summable_nat_add_iff N).mpr hb_summ)]
      have hhead : ∑ x ∈ Finset.range N,
          condExpL2CLM (m := ⟨ℱ ((N : ℤ) - 1)⟩) (ℱ.le ((N : ℤ) - 1)) (b x) =
          ∑ x ∈ Finset.range N, b x := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnN : n < N := Finset.mem_range.mp hn
        rw [condExpL2CLM_apply, hb_proj n, ← condExpL2CLM_apply (m := ⟨ℱ ((N : ℤ) - 1)⟩), map_sub,
          condExpL2CLM_apply, condExpL2CLM_apply,
          condExpL2Proj_of_ge (m₁ := ⟨ℱ ((N : ℤ) - 1)⟩) (m₂ := ⟨ℱ (n : ℤ)⟩)
            (ℱ.mono (by omega : (n : ℤ) ≤ (N : ℤ) - 1)) (ℱ.le ((N : ℤ) - 1)),
          condExpL2Proj_of_ge (m₁ := ⟨ℱ ((N : ℤ) - 1)⟩) (m₂ := ⟨ℱ ((n : ℤ) - 1)⟩)
            (ℱ.mono (by omega : (n : ℤ) - 1 ≤ (N : ℤ) - 1)) (ℱ.le ((N : ℤ) - 1))]
      have htail : ∑' k : ℕ,
          condExpL2CLM (m := ⟨ℱ ((N : ℤ) - 1)⟩) (ℱ.le ((N : ℤ) - 1)) (b (k + N)) = 0 := by
        rw [tsum_congr fun k ↦ ?_, tsum_zero]
        rw [condExpL2CLM_apply, hb_proj (k + N), ← condExpL2CLM_apply (m := ⟨ℱ ((N : ℤ) - 1)⟩),
          map_sub, condExpL2CLM_apply, condExpL2CLM_apply,
          condExpL2Proj_of_le (m₁ := ⟨ℱ ((N : ℤ) - 1)⟩) (m₂ := ⟨ℱ ((k + N : ℕ) : ℤ)⟩)
            (ℱ.mono (by omega : (N : ℤ) - 1 ≤ ((k + N : ℕ) : ℤ)))
            (ℱ.le ((k + N : ℕ) : ℤ)) (b (k + N)),
          condExpL2Proj_of_le (m₁ := ⟨ℱ ((N : ℤ) - 1)⟩) (m₂ := ⟨ℱ (((k + N : ℕ) : ℤ) - 1)⟩)
            (ℱ.mono (by omega : (N : ℤ) - 1 ≤ ((k + N : ℕ) : ℤ) - 1))
            (ℱ.le (((k + N : ℕ) : ℤ) - 1)) (b (k + N)),
          sub_self]
      rw [hhead, htail, add_zero]
    have hlim_b : Tendsto (fun N : ℕ ↦ ‖(∑' n : ℕ, b n) - ∑ n ∈ Finset.range N, b n‖)
        atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hb_summ.tendsto_sum_tsum_nat).congr
        fun N ↦ norm_sub_rev _ _
    refine hlim_b.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    rw [htail_W N hN1]


end Corollary2L2Back

end Papers.arxiv_2311_03134
