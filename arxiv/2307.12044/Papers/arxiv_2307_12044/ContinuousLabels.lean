module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_12044.LeaderTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous-Label Master Operator, Riemann Limit, and Kramers–Moyal Expansion (`arXiv:2307.12044`)

Formalization of Remark 2 (`remark_continuos`) and the continuous-label microscopic jump rule
(`eq:micro_lambda`) from Giacomo Albi and Federica Ferrarese, *Kinetic description of swarming
dynamics with topological interaction and transient leaders* (`arXiv:2307.12044`,
`AF_arxiv.tex`):

- Continuous-label master operator (`contLabelMasterOp`) and Fubini mass conservation.
- Discrete-to-continuous Riemann-sum convergence (`discreteMasterSum`,
  `discreteMasterSum_eq_mul_multiLabelMasterRHS`, `tendsto_discreteMasterSum`,
  `tendsto_discreteMasterSum_seq`).
- Kramers–Moyal moment functions (`kramersMoyalMoment`), iterated integration by parts on `[0, 1]`,
  and weak-to-strong adjoint passage (`integral_kramersMoyalMoment_mul_iteratedDeriv`,
  `integral_scaledKernelMoment_mul_iteratedDeriv`).
- Microscopic continuous-label jump rule (`contLabelPostJump`), `[0, 1]` bound preservation, and
  endpoint sharpness.

## Source correspondence
- `AF_arxiv.tex`, lines 531–566 (`remark_continuos`): Eqs. `(3.21)`–`(3.24)`.
- `AF_arxiv.tex`, lines 711–739 (`remark_kincont`): Eq. `(3.38)` and Eq. `(3.40)`.
-/

public section

namespace Papers.arxiv_2307_12044

open MeasureTheory Filter
open scoped Topology Interval

section MasterOperator

/-- Continuous-label master collision operator on `[0, 1]`. -/
noncomputable def contLabelMasterOp (ω : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ lamStar in (0 : ℝ)..1, (ω lam lamStar * f lamStar - ω lamStar lam * f lam)

/-- Unfolding lemma for `contLabelMasterOp`. -/
theorem contLabelMasterOp_def (ω : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (lam : ℝ) :
    contLabelMasterOp ω f lam =
      ∫ lamStar in (0 : ℝ)..1, (ω lam lamStar * f lamStar - ω lamStar lam * f lam) := by rfl

@[simp, grind =] theorem contLabelMasterOp_zero_kernel (f : ℝ → ℝ) (lam : ℝ) :
    contLabelMasterOp (fun _ _ ↦ 0) f lam = 0 := by simp [contLabelMasterOp_def]

@[simp, grind =] theorem contLabelMasterOp_zero_density (ω : ℝ → ℝ → ℝ) (lam : ℝ) :
    contLabelMasterOp ω 0 lam = 0 := by simp [contLabelMasterOp_def]

/-- **Mass conservation for the continuous-label master operator** on `[0, 1]` by Fubini. -/
theorem integral_contLabelMasterOp_eq_zero {ω : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hInt : IntegrableOn (fun p : ℝ × ℝ ↦ ω p.1 p.2 * f p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∫ lam in (0 : ℝ)..1, contLabelMasterOp ω f lam = 0 := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hProd : Integrable (fun p : ℝ × ℝ ↦ ω p.1 p.2 * f p.2) (μI.prod μI) := by
    have h1 := hInt.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  have hSwap : Integrable (fun p : ℝ × ℝ ↦ ω p.2 p.1 * f p.1) (μI.prod μI) := hProd.swap
  have hAe : (fun lam ↦ contLabelMasterOp ω f lam) =ᵐ[μI] fun lam ↦
      (∫ lamStar, ω lam lamStar * f lamStar ∂μI) - (∫ lamStar, ω lamStar lam * f lam ∂μI) := by
    filter_upwards [hProd.prod_right_ae, hSwap.prod_right_ae] with lam hR hL
    have hRi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hR
    have hLi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hL
    rw [contLabelMasterOp_def, intervalIntegral.integral_sub hRi hLi,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hAe,
    integral_sub hProd.integral_prod_left hSwap.integral_prod_left,
    integral_integral_swap hProd, sub_self]

end MasterOperator

section RiemannLimit

/-- Scaled discrete label density `f_k = f(λ_k) / N`. -/
noncomputable def discreteLabelDensity (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ := f x / N

/-- Unfolding lemma for `discreteLabelDensity`. -/
theorem discreteLabelDensity_def (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    discreteLabelDensity f N x = f x / N := by rfl

@[simp, grind =] theorem discreteLabelDensity_zero (N : ℕ) (x : ℝ) :
    discreteLabelDensity 0 N x = 0 := by simp [discreteLabelDensity_def]

/-- Scaled discrete transition rate `π_{kj} = ω(λ_j, λ_k) / N`. -/
noncomputable def discreteTransitionRate (ω : ℝ × ℝ → ℝ) (N : ℕ) (x y : ℝ) : ℝ := ω (y, x) / N

/-- Unfolding lemma for `discreteTransitionRate`. -/
theorem discreteTransitionRate_def (ω : ℝ × ℝ → ℝ) (N : ℕ) (x y : ℝ) :
    discreteTransitionRate ω N x y = ω (y, x) / N := by rfl

@[simp, grind =] theorem discreteTransitionRate_zero (N : ℕ) (x y : ℝ) :
    discreteTransitionRate (fun _ ↦ 0) N x y = 0 := by simp [discreteTransitionRate_def]

/-- Rescaled discrete master sum
`N ∑_{j = 0}^{N - 1} (π_{j,k} f_j - π_{k,j} f_k)` at `λ_k = λ`, `λ_j = j / N`. -/
noncomputable def discreteMasterSum (ω : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (N : ℕ) (lam : ℝ) : ℝ :=
  (N : ℝ) * ∑ j : Fin N,
    (discreteTransitionRate ω N ((j : ℝ) / N) lam * discreteLabelDensity f N ((j : ℝ) / N) -
      discreteTransitionRate ω N lam ((j : ℝ) / N) * discreteLabelDensity f N lam)

/-- Unfolding lemma for `discreteMasterSum`. -/
theorem discreteMasterSum_def (ω : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (N : ℕ) (lam : ℝ) :
    discreteMasterSum ω f N lam = (N : ℝ) * ∑ j : Fin N,
      (discreteTransitionRate ω N ((j : ℝ) / N) lam * discreteLabelDensity f N ((j : ℝ) / N) -
        discreteTransitionRate ω N lam ((j : ℝ) / N) * discreteLabelDensity f N lam) := by rfl

/-- Exact bridge between `discreteMasterSum` at grid point `lam = (k : ℝ) / N` and
`multiLabelMasterRHS` from `LeaderTransition` (`eq:master_multiple` -> `eq:master_continuos`). -/
theorem discreteMasterSum_eq_mul_multiLabelMasterRHS (ω : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (N : ℕ)
    (k : Fin N) :
    discreteMasterSum ω f N ((k : ℝ) / N) =
      (N : ℝ) * multiLabelMasterRHS
        (fun i j ↦ discreteTransitionRate ω N ((i : ℝ) / N) ((j : ℝ) / N))
        (fun i ↦ discreteLabelDensity f N ((i : ℝ) / N)) k := by
  rw [discreteMasterSum_def, multiLabelMasterRHS_eq_sum_univ]

/-- Left-endpoint Riemann-sum convergence on `[0, 1]` for continuous functions on `[0, 1]`. -/
theorem tendsto_riemannSum_unitInterval {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, g ((j : ℝ) / N))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hNR : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN))
  have hinv_lt : (N : ℝ)⁻¹ < δ := by
    have h1 : 1 / δ < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN))
    rw [inv_eq_one_div, div_lt_iff₀ hNR]; linarith [(div_lt_iff₀ hδpos).mp h1]
  let pts : ℕ → ℝ := fun k ↦ (k : ℝ) / N
  have h0 : pts 0 = 0 := by simp [pts]
  have hN1 : pts N = 1 := by simp [pts, hNR.ne']
  have hlen : ∀ k : ℕ, pts (k + 1) - pts k = (N : ℝ)⁻¹ := fun k ↦ by
    dsimp [pts]; push_cast; field_simp [hNR.ne']; ring
  have hle : ∀ k : ℕ, pts k ≤ pts (k + 1) := fun k ↦
    div_le_div_of_nonneg_right (by norm_cast; omega) hNR.le
  have hsub : ∀ k < N, ∀ x ∈ Set.uIcc (pts k) (pts (k + 1)), x ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk x hx; rw [Set.uIcc_of_le (hle k)] at hx
    exact ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hNR.le) hx.1,
      hx.2.trans ((div_le_one hNR).mpr (by exact_mod_cast hk))⟩
  have hint_g : ∀ k < N, IntervalIntegrable g volume (pts k) (pts (k + 1)) :=
    fun k hk ↦ (hg.mono (hsub k hk)).intervalIntegrable
  have hint_split : ∫ x in (0 : ℝ)..1, g x =
      ∑ k ∈ Finset.range N, ∫ x in pts k..pts (k + 1), g x := by
    rw [← h0, ← hN1]; exact (intervalIntegral.sum_integral_adjacent_intervals hint_g).symm
  have hsum_split : (N : ℝ)⁻¹ * ∑ j : Fin N, g ((j : ℝ) / N) =
      ∑ k ∈ Finset.range N, ∫ _x in pts k..pts (k + 1), g (pts k) := by
    rw [← Fin.sum_univ_eq_sum_range (f := fun k ↦ ∫ _x in pts k..pts (k + 1), g (pts k)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [intervalIntegral.integral_const, hlen j, smul_eq_mul, mul_comm]
  rw [Real.dist_eq, hsum_split, hint_split, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range N,
      |(∫ _x in pts k..pts (k + 1), g (pts k)) - ∫ x in pts k..pts (k + 1), g x| ≤
        (ε / 2) * (N : ℝ)⁻¹ := fun k hk ↦ by
    have hk_lt : k < N := Finset.mem_range.mp hk
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_g k hk_lt)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts k) (b := pts (k + 1))
      (C := ε / 2) fun x hx ↦ by
        rw [Set.uIoc_of_le (hle k)] at hx
        have hxk : pts k ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by dsimp [pts]; positivity, (div_le_one hNR).mpr (by exact_mod_cast hk_lt.le)⟩
        have hx1 := hsub k hk_lt x (Set.uIcc_of_le (hle k) ▸ Set.Ioc_subset_Icc_self hx)
        have hdist : dist (pts k) x < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1.le), neg_sub]
          linarith [hx.2, hlen k]
        rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hδ (pts k) hxk x hx1 hdist).le
    rw [hlen k, abs_of_pos (inv_pos.mpr hNR)] at hnorm
    simpa [Real.norm_eq_abs, mul_comm] using hnorm
  calc |∑ k ∈ Finset.range N,
        ((∫ _x in pts k..pts (k + 1), g (pts k)) - ∫ x in pts k..pts (k + 1), g x)|
      ≤ ∑ k ∈ Finset.range N,
          |(∫ _x in pts k..pts (k + 1), g (pts k)) - ∫ x in pts k..pts (k + 1), g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (ε / 2) * (N : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = ε / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hNR.ne']
    _ < ε := half_lt_self hε

/-- **Discrete-to-continuous Riemann-sum limit**: for continuous `ω` and `f`,
`discreteMasterSum ω f N lam` converges to `contLabelMasterOp (fun a b ↦ ω (a, b)) f lam`. -/
theorem tendsto_discreteMasterSum {ω : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hω : Continuous ω) (hf : Continuous f) (lam : ℝ) :
    Tendsto (fun N : ℕ ↦ discreteMasterSum ω f N lam)
      atTop (𝓝 (contLabelMasterOp (fun a b ↦ ω (a, b)) f lam)) := by
  let g : ℝ → ℝ := fun lamStar ↦ ω (lam, lamStar) * f lamStar - ω (lamStar, lam) * f lam
  have hg : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (((hω.comp (continuous_const.prodMk continuous_id)).mul hf).sub
      ((hω.comp (continuous_id.prodMk continuous_const)).mul continuous_const)).continuousOn
  have heq : ∀ᶠ N in atTop,
      discreteMasterSum ω f N lam = (N : ℝ)⁻¹ * ∑ j : Fin N, g ((j : ℝ) / N) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [discreteMasterSum_def, discreteTransitionRate_def, discreteLabelDensity_def, g]
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hNR]
  exact (tendsto_riemannSum_unitInterval hg).congr' (EventuallyEq.symm heq)

/-- **Discrete-to-continuous master limit along approximating grid labels**. -/
theorem tendsto_discreteMasterSum_seq {ω : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hω : Continuous ω) (hf : Continuous f) {lamSeq : ℕ → ℝ} {lam : ℝ}
    (hlam : Tendsto lamSeq atTop (𝓝 lam)) :
    Tendsto (fun N : ℕ ↦ discreteMasterSum ω f N (lamSeq N))
      atTop (𝓝 (contLabelMasterOp (fun a b ↦ ω (a, b)) f lam)) := by
  suffices hdiff : Tendsto (fun N : ℕ ↦
      discreteMasterSum ω f N (lamSeq N) - discreteMasterSum ω f N lam) atTop (𝓝 0) by
    simpa using (tendsto_discreteMasterSum hω hf lam).add hdiff
  let G : ℝ × ℝ → ℝ := fun p ↦ ω (p.1, p.2) * f p.2 - ω (p.2, p.1) * f p.1
  have hG : Continuous G :=
    (hω.mul (hf.comp continuous_snd)).sub ((hω.comp continuous_swap).mul (hf.comp continuous_fst))
  rw [Metric.tendsto_atTop]; intro ε hε
  let K : Set ℝ := Set.Icc (lam - 1) (lam + 1)
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc : IsCompact (K ×ˢ I)).uniformContinuousOn_of_continuous
      hG.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlam (min 1 δ) (lt_min one_pos hδ_pos)
  refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
  have hNR : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₁ 1).trans hN))
  have hdist := hN₁ N ((le_max_left N₁ 1).trans hN)
  have h1 := abs_lt.mp ((Real.dist_eq _ _ ▸ hdist).trans_le (min_le_left _ _))
  have heq : discreteMasterSum ω f N (lamSeq N) - discreteMasterSum ω f N lam =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (G (lamSeq N, (j : ℝ) / N) - G (lam, (j : ℝ) / N)) := by
    simp only [discreteMasterSum_def, discreteTransitionRate_def, discreteLabelDensity_def, G]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hNR.ne']
  rw [Real.dist_eq, sub_zero, heq, abs_mul, abs_of_pos (inv_pos.mpr hNR)]
  have hterm : ∀ j : Fin N, |G (lamSeq N, (j : ℝ) / N) - G (lam, (j : ℝ) / N)| ≤ ε / 2 := fun j ↦ by
    have hy : (j : ℝ) / N ∈ I := ⟨by positivity, (div_le_one hNR).mpr (by exact_mod_cast j.isLt.le)⟩
    have hdp : dist (lamSeq N, (j : ℝ) / N) (lam, (j : ℝ) / N) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist.trans_le (min_le_right _ _)
    exact (hδ _ ⟨⟨by linarith, by linarith⟩, hy⟩ _ ⟨⟨by linarith, by linarith⟩, hy⟩ hdp).le
  calc (N : ℝ)⁻¹ * |∑ j : Fin N, (G (lamSeq N, (j : ℝ) / N) - G (lam, (j : ℝ) / N))|
      ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, |G (lamSeq N, (j : ℝ) / N) - G (lam, (j : ℝ) / N)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNR.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (ε / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (inv_nonneg.mpr hNR.le)
    _ = ε / 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hNR.ne']
    _ < ε := half_lt_self hε

end RiemannLimit

section KramersMoyalAndIBP

/-- The `m`-th Kramers–Moyal moment function
`W_m(λ) = ∫_0^1 (λ_* - λ)^m ω(λ_* | λ) dλ_*`. -/
noncomputable def kramersMoyalMoment (ω : ℝ → ℝ → ℝ) (m : ℕ) (lam : ℝ) : ℝ :=
  ∫ lamStar in (0 : ℝ)..1, (lamStar - lam) ^ m * ω lamStar lam

/-- Unfolding lemma for `kramersMoyalMoment`. -/
theorem kramersMoyalMoment_def (ω : ℝ → ℝ → ℝ) (m : ℕ) (lam : ℝ) :
    kramersMoyalMoment ω m lam =
      ∫ lamStar in (0 : ℝ)..1, (lamStar - lam) ^ m * ω lamStar lam := by rfl

@[simp, grind =] theorem kramersMoyalMoment_zero_kernel (m : ℕ) (lam : ℝ) :
    kramersMoyalMoment (fun _ _ ↦ 0) m lam = 0 := by simp [kramersMoyalMoment_def]

private lemma tsupport_iteratedDeriv_subset (φ : ℝ → ℝ) (m : ℕ) :
    tsupport (iteratedDeriv m φ) ⊆ tsupport φ := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

private lemma iteratedDeriv_eq_zero_of_tsupport_subset_Ioo {φ : ℝ → ℝ}
    (hsupp : tsupport φ ⊆ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    iteratedDeriv m φ 0 = 0 ∧ iteratedDeriv m φ 1 = 0 := by
  have hsub := tsupport_iteratedDeriv_subset φ m |>.trans hsupp
  exact ⟨image_eq_zero_of_notMem_tsupport (fun h ↦ (hsub h).1.ne' rfl),
    image_eq_zero_of_notMem_tsupport (fun h ↦ (hsub h).2.ne rfl)⟩

/-- **Iterated integration by parts on `[0, 1]`** for `C^m` test functions with
`supp φ ⊆ (0, 1)`. -/
theorem integral_mul_iteratedDeriv_eq_of_tsupport_subset :
    ∀ (m : ℕ) {g φ : ℝ → ℝ}, ContDiff ℝ m g → ContDiff ℝ m φ →
      tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 →
      ∫ lam in (0 : ℝ)..1, g lam * iteratedDeriv m φ lam =
        (-1 : ℝ) ^ m * ∫ lam in (0 : ℝ)..1, iteratedDeriv m g lam * φ lam
  | 0, _, _, _, _, _ => by simp
  | m + 1, g, φ, hg, hφ, hsupp => by
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_cast; omega)
    have hbd := iteratedDeriv_eq_zero_of_tsupport_subset_Ioo hsupp m
    have hibp : ∫ lam in (0 : ℝ)..1, g lam * deriv (iteratedDeriv m φ) lam =
        g 1 * iteratedDeriv m φ 1 - g 0 * iteratedDeriv m φ 0 -
          ∫ lam in (0 : ℝ)..1, deriv g lam * iteratedDeriv m φ lam := by
      refine intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ ↦ (hg1.differentiable (by norm_num) x).hasDerivAt)
        (fun x _ ↦ (hφ.differentiable_iteratedDeriv' m x).hasDerivAt)
        ((hg1.continuous_deriv (by norm_num)).intervalIntegrable 0 1) ?_
      have hc := hφ.continuous_iteratedDeriv (m + 1) le_rfl
      rw [iteratedDeriv_succ] at hc; exact hc.intervalIntegrable 0 1
    rw [iteratedDeriv_succ, hibp, hbd.1, hbd.2, mul_zero, mul_zero, sub_self, zero_sub,
      integral_mul_iteratedDeriv_eq_of_tsupport_subset m (contDiff_succ_iff_deriv.mp hg).2.2
        (hφ.of_le (by norm_cast; omega)) hsupp,
      ← iteratedDeriv_succ' (f := g) (n := m), pow_succ']
    ring

/-- **Weak-to-strong Kramers–Moyal adjoint identity** on `[0, 1]`. -/
theorem integral_kramersMoyalMoment_mul_iteratedDeriv (ω : ℝ → ℝ → ℝ) (f φ : ℝ → ℝ) (m : ℕ)
    (hg : ContDiff ℝ m (fun lam ↦ kramersMoyalMoment ω m lam * f lam))
    (hφ : ContDiff ℝ m φ) (hsupp : tsupport φ ⊆ Set.Ioo (0 : ℝ) 1) :
    (Nat.factorial m : ℝ)⁻¹ *
        ∫ lam in (0 : ℝ)..1, (kramersMoyalMoment ω m lam * f lam) * iteratedDeriv m φ lam =
      ((-1 : ℝ) ^ m / (Nat.factorial m : ℝ)) *
        ∫ lam in (0 : ℝ)..1,
          iteratedDeriv m (fun l ↦ kramersMoyalMoment ω m l * f l) lam * φ lam := by
  rw [integral_mul_iteratedDeriv_eq_of_tsupport_subset m hg hφ hsupp]; ring

/-- **Weak-to-strong adjoint passage for the jump-rescaled Kramers–Moyal series**. -/
theorem integral_scaledKernelMoment_mul_iteratedDeriv (ν β : ℝ) (p : ℝ → ℝ → ℝ) (f φ : ℝ → ℝ)
    (m : ℕ) (hg : ContDiff ℝ m (fun lam ↦ f lam *
      ∫ lamStar in (0 : ℝ)..1, ν * β ^ m * p lamStar lam * (lamStar - lam) ^ m))
    (hφ : ContDiff ℝ m φ) (hsupp : tsupport φ ⊆ Set.Ioo (0 : ℝ) 1) :
    (Nat.factorial m : ℝ)⁻¹ * ∫ lam in (0 : ℝ)..1, (f lam *
        ∫ lamStar in (0 : ℝ)..1, ν * β ^ m * p lamStar lam * (lamStar - lam) ^ m) *
          iteratedDeriv m φ lam =
      ((-1 : ℝ) ^ m / (Nat.factorial m : ℝ)) * ∫ lam in (0 : ℝ)..1, iteratedDeriv m
        (fun l ↦ f l * ∫ lamStar in (0 : ℝ)..1, ν * β ^ m * p lamStar l * (lamStar - l) ^ m)
          lam * φ lam := by
  rw [integral_mul_iteratedDeriv_eq_of_tsupport_subset m hg hφ hsupp]; ring

end KramersMoyalAndIBP

section MicroscopicJump

/-- Post-jump label `λ' = λ + β θ (λ_* - λ)(1 + χ)` (eq. 3.38). -/
def contLabelPostJump (β θ lam lamStar χ : ℝ) : ℝ :=
  lam + β * θ * (lamStar - lam) * (1 + χ)

/-- Unfolding lemma for `contLabelPostJump`. -/
theorem contLabelPostJump_def (β θ lam lamStar χ : ℝ) :
    contLabelPostJump β θ lam lamStar χ = lam + β * θ * (lamStar - lam) * (1 + χ) := by rfl

@[simp, grind =] theorem contLabelPostJump_zero_theta (β lam lamStar χ : ℝ) :
    contLabelPostJump β 0 lam lamStar χ = lam := by simp [contLabelPostJump_def]

@[simp, grind =] theorem contLabelPostJump_zero_beta (θ lam lamStar χ : ℝ) :
    contLabelPostJump 0 θ lam lamStar χ = lam := by simp [contLabelPostJump_def]

/-- At `β = 1`, `θ = 1`, `χ = 0`, the post-jump label equals the target label `λ_*`. -/
theorem contLabelPostJump_one_one_zero (lam lamStar : ℝ) :
    contLabelPostJump 1 1 lam lamStar 0 = lamStar := by simp [contLabelPostJump_def]

@[simp, grind =] theorem contLabelPostJump_one_zero_chi (θ lam lamStar : ℝ) :
    contLabelPostJump 1 θ lam lamStar 0 = lam + θ * (lamStar - lam) := by
  simp [contLabelPostJump_def]

/-- **Bound preservation on `[0, 1]`** for `contLabelPostJump`. -/
theorem contLabelPostJump_mem_Icc {β θ lam lamStar χ : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hlamStar : lamStar ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hχ : χ ∈ Set.Icc (-1 : ℝ) (1 / β - 1)) :
    contLabelPostJump β θ lam lamStar χ ∈ Set.Icc (0 : ℝ) 1 := by
  let t : ℝ := β * θ * (1 + χ)
  have ht_nn : 0 ≤ t := mul_nonneg (mul_nonneg hβ.1.le hθ.1) (by linarith [hχ.1])
  have ht_le : t ≤ 1 := by
    have h2 : β * (1 + χ) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith [hχ.2])
      hβ.1.le).trans_eq (mul_one_div_cancel hβ.1.ne')
    have h3 : θ * (β * (1 + χ)) ≤ 1 * 1 :=
      mul_le_mul hθ.2 h2 (mul_nonneg hβ.1.le (by linarith [hχ.1])) zero_le_one
    linarith [show t = θ * (β * (1 + χ)) by dsimp [t]; ring]
  rw [show contLabelPostJump β θ lam lamStar χ = (1 - t) * lam + t * lamStar by
    rw [contLabelPostJump_def]; dsimp [t]; ring]
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht_le) hlam.1) (mul_nonneg ht_nn hlamStar.1), ?_⟩
  calc (1 - t) * lam + t * lamStar ≤ (1 - t) * 1 + t * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hlam.2 (sub_nonneg.mpr ht_le))
        (mul_le_mul_of_nonneg_left hlamStar.2 ht_nn)
    _ = 1 := by ring

/-- **Upper endpoint sharpness** of `χ ≤ 1 / β - 1`. -/
theorem contLabelPostJump_notMem_Icc_of_gt {β χ : ℝ} (hβ : 0 < β) (hχ : 1 / β - 1 < χ) :
    contLabelPostJump β 1 0 1 χ ∉ Set.Icc (0 : ℝ) 1 := fun hmem ↦ by
  have h2 : 1 < β * (1 + χ) :=
    (mul_one_div_cancel hβ.ne').symm.trans_lt (mul_lt_mul_of_pos_left (by linarith) hβ)
  have hval : contLabelPostJump β 1 0 1 χ = β * (1 + χ) := by simp [contLabelPostJump_def]
  linarith [hmem.2]

/-- **Lower endpoint sharpness** of `χ ≥ -1`. -/
theorem contLabelPostJump_notMem_Icc_of_lt {β χ : ℝ} (hβ : 0 < β) (hχ : χ < -1) :
    contLabelPostJump β 1 0 1 χ ∉ Set.Icc (0 : ℝ) 1 := fun hmem ↦ by
  have h2 : β * (1 + χ) < 0 := mul_neg_of_pos_of_neg hβ (by linarith)
  have hval : contLabelPostJump β 1 0 1 χ = β * (1 + χ) := by simp [contLabelPostJump_def]
  linarith [hmem.1]

end MicroscopicJump

end Papers.arxiv_2307_12044
