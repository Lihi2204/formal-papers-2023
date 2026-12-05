module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuliya Mishura, Anton Yurchenko-Tytarenko,
   "Parameter estimation in rough Bessel model", arXiv:2305.15205,
   https://arxiv.org/abs/2305.15205v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.DyadicChaining

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sample-Path Hölder Regularity and Polynomial Growth Envelope of Fractional Brownian Motion

This module formalizes the sample-path Hölder regularity, almost-sure positivity and finite `L^p`
moments of the Hölder constant, and polynomial growth envelope of fractional Brownian motion `B^H`
used in `arXiv:2305.15205v1` (Remark 2.1 and Theorem 4.2):

1. **Hölder continuity, positivity, and finite moments of the Hölder constant**: defines the dyadic
   and interval `λ`-Hölder seminorms `dyadicHolderConst` and `holderConstOn` on `[0, T]`,
   establishes deterministic dyadic chaining `abs_sub_le_dyadicHolderConst`, constructs the
   explicit random Hölder constant `fbmHolderConst B T lam` for any
   `IsFractionalBrownianMotion H B P` with `0 < lam < H`, proves `0 < Λ` almost surely
   (`ae_pos_fbmHolderConst`), and proves `𝔼[Λ^p] < ∞` for all `p > 0`.
2. **Polynomial growth envelope**: proves `exists_aemeasurable_sup_abs_le_rpow` and
   `ae_eventually_sup_abs_le_rpow`, constructing measurable strictly positive random variables
   `τ_δ` and `ξ` such that almost surely `sup_{s ∈ [0, T]} |B^H(s)| ≤ ξ T^{H + δ}` for all
   `T > τ_δ`.

## Main declarations

* `Papers.arxiv_2305_15205.holderChainConst`,
  `Papers.arxiv_2305_15205.dyadicHolderConst`,
  `Papers.arxiv_2305_15205.abs_sub_le_dyadicHolderConst`,
  `Papers.arxiv_2305_15205.holderConstOn`,
  `Papers.arxiv_2305_15205.abs_sub_le_holderConstOn`,
  `Papers.arxiv_2305_15205.fbmHolderConst`,
  `Papers.arxiv_2305_15205.ae_holder_bound_of_isFractionalBrownianMotion`,
  `Papers.arxiv_2305_15205.ae_pos_fbmHolderConst`,
  `Papers.arxiv_2305_15205.memLp_holderConstOn_of_isFractionalBrownianMotion`:
  Hölder seminorms on `[0, T]`, chaining inequality, almost-sure positivity, and `L^p` moments of
  the fBM Hölder constant.
* `Papers.arxiv_2305_15205.exists_aemeasurable_sup_abs_le_rpow`,
  `Papers.arxiv_2305_15205.ae_eventually_sup_abs_le_rpow`:
  measurable and almost-sure eventual `T^{H + δ}` growth envelope of fractional Brownian motion.

## Source correspondence

* `main.tex` (`arXiv:2305.15205v1`):
  * `\label{eq: BH Holder continuity}`: `holderChainConst`, `dyadicHolderConst`,
    `abs_sub_le_dyadicHolderConst`, `holderConstOn`, `abs_sub_le_holderConstOn`,
    `fbmHolderConst`, `ae_holder_bound_of_isFractionalBrownianMotion`,
    `ae_pos_fbmHolderConst`, `memLp_holderConstOn_of_isFractionalBrownianMotion`.
  * `\label{th: growth of fBm}`, `\label{eq: growth of BH}`:
    `exists_aemeasurable_sup_abs_le_rpow`, `ae_eventually_sup_abs_le_rpow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace Papers.arxiv_2305_15205

/-! ### Section 1: Hölder continuity on `[0, T]` and finite moments of the Hölder constant -/

/-- Chaining amplification constant `2 * 2^λ / (1 - 2^{-λ})` upgrading adjacent dyadic `λ`-Hölder
bounds on `[0, T]` to all pairs in `[0, T]`. -/
def holderChainConst (lam : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ lam / (1 - (2 : ℝ) ^ (-lam))

/-- Definitional unfolding of `holderChainConst`. -/
theorem holderChainConst_def (lam : ℝ) :
    holderChainConst lam = 2 * (2 : ℝ) ^ lam / (1 - (2 : ℝ) ^ (-lam)) := by
  rfl

/-- Positivity of `holderChainConst lam` for `0 < lam`. -/
theorem holderChainConst_pos {lam : ℝ} (hlam : 0 < lam) : 0 < holderChainConst lam := by
  have hlt : (2 : ℝ) ^ (-lam) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hlam)
  rw [holderChainConst_def]
  exact div_pos (by positivity) (sub_pos.mpr hlt)

/-- Countable dyadic `λ`-Hölder supremum of `f : ℝ → ℝ` across all dyadic levels `m : ℕ` and
subintervals `k < 2 ^ m` of `[0, T]`. -/
def dyadicHolderConst (f : ℝ → ℝ) (T lam : ℝ) : ℝ :=
  ⨆ m : ℕ, ⨆ k : Fin (2 ^ m),
    |f (dyadicGridPt 0 T m (k.1 + 1)) - f (dyadicGridPt 0 T m k.1)| /
      (T * (2⁻¹ : ℝ) ^ m) ^ lam

/-- Definitional unfolding of `dyadicHolderConst`. -/
theorem dyadicHolderConst_def (f : ℝ → ℝ) (T lam : ℝ) :
    dyadicHolderConst f T lam =
      ⨆ m : ℕ, ⨆ k : Fin (2 ^ m),
        |f (dyadicGridPt 0 T m (k.1 + 1)) - f (dyadicGridPt 0 T m k.1)| /
          (T * (2⁻¹ : ℝ) ^ m) ^ lam := by
  rfl

/-- Nonnegativity of `dyadicHolderConst f T lam` for `0 ≤ T`. -/
theorem dyadicHolderConst_nonneg (f : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) :
    0 ≤ dyadicHolderConst f T lam := by
  rw [dyadicHolderConst_def]
  by_cases hbdd : BddAbove (range fun m : ℕ ↦ ⨆ k : Fin (2 ^ m),
      |f (dyadicGridPt 0 T m (k.1 + 1)) - f (dyadicGridPt 0 T m k.1)| /
        (T * (2⁻¹ : ℝ) ^ m) ^ lam)
  · refine le_trans ?_ (le_ciSup hbdd 0)
    have h0 : Nonempty (Fin (2 ^ 0)) := ⟨⟨0, by simp⟩⟩
    exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, by simp⟩
      (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) lam))
  · rw [Real.iSup_of_not_bddAbove hbdd]

/-- Interval `λ`-Hölder supremum `sup_{s, t ∈ [0, T]} |f(s) - f(t)| / |s - t|^λ`. -/
def holderConstOn (f : ℝ → ℝ) (T lam : ℝ) : ℝ :=
  ⨆ (s : Icc 0 T) (t : Icc 0 T), |f s - f t| / |(s : ℝ) - (t : ℝ)| ^ lam

/-- Definitional unfolding of `holderConstOn`. -/
theorem holderConstOn_def (f : ℝ → ℝ) (T lam : ℝ) :
    holderConstOn f T lam =
      ⨆ (s : Icc 0 T) (t : Icc 0 T), |f s - f t| / |(s : ℝ) - (t : ℝ)| ^ lam := by
  rfl

/-- Nonnegativity of `holderConstOn f T lam` for `0 ≤ T`. -/
theorem holderConstOn_nonneg (f : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) :
    0 ≤ holderConstOn f T lam := by
  rw [holderConstOn_def]
  let z : Icc 0 T := ⟨0, ⟨le_rfl, hT⟩⟩
  have : Nonempty (Icc 0 T) := ⟨z⟩
  by_cases hbdd : BddAbove (range fun s : Icc 0 T ↦
      ⨆ t : Icc 0 T, |f s - f t| / |(s : ℝ) - (t : ℝ)| ^ lam)
  · refine le_trans ?_ (le_ciSup hbdd z)
    by_cases hbdd2 : BddAbove (range fun t : Icc 0 T ↦ |f z - f t| / |(z : ℝ) - (t : ℝ)| ^ lam)
    · exact le_ciSup_of_le hbdd2 z (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
    · rw [Real.iSup_of_not_bddAbove hbdd2]
  · rw [Real.iSup_of_not_bddAbove hbdd]

/-- Pointwise `λ`-Hölder bound on `[0, T]` in terms of `holderConstOn` when the ratio set is
bounded above. -/
theorem abs_sub_le_holderConstOn {f : ℝ → ℝ} {T lam : ℝ} (hlam : 0 < lam)
    (hbdd : ∃ C : ℝ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |f s - f t| / |s - t| ^ lam ≤ C)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    |f t₁ - f t₂| ≤ holderConstOn f T lam * |t₁ - t₂| ^ lam := by
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · simp [Real.zero_rpow hlam.ne']
  · obtain ⟨C, hC⟩ := hbdd
    have hpos : 0 < |t₁ - t₂| ^ lam := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) lam
    have hbdd_inner (s : Icc 0 T) :
        BddAbove (range fun t : Icc 0 T ↦ |f s - f t| / |(s : ℝ) - (t : ℝ)| ^ lam) :=
      ⟨C, by rintro _ ⟨t, rfl⟩; exact hC s.1 s.2 t.1 t.2⟩
    have : Nonempty (Icc 0 T) := ⟨⟨t₁, ht₁⟩⟩
    have hbdd_outer : BddAbove (range fun s : Icc 0 T ↦
        ⨆ t : Icc 0 T, |f s - f t| / |(s : ℝ) - (t : ℝ)| ^ lam) :=
      ⟨C, by rintro _ ⟨s, rfl⟩; exact ciSup_le fun t ↦ hC s.1 s.2 t.1 t.2⟩
    have hle : |f t₁ - f t₂| / |t₁ - t₂| ^ lam ≤ holderConstOn f T lam :=
      le_ciSup_of_le hbdd_outer ⟨t₁, ht₁⟩ (le_ciSup (hbdd_inner ⟨t₁, ht₁⟩) ⟨t₂, ht₂⟩)
    exact (div_le_iff₀ hpos).mp hle

private lemma abs_sub_le_of_dyadic_bound {f : ℝ → ℝ} {T lam D : ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hD : 0 ≤ D) (hf : ContinuousOn f (Icc 0 T))
    (hadj : ∀ (m : ℕ) (k : Fin (2 ^ m)),
      |f (dyadicGridPt 0 T m (k.1 + 1)) - f (dyadicGridPt 0 T m k.1)| ≤
        D * (T * (2⁻¹ : ℝ) ^ m) ^ lam)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    |f t₁ - f t₂| ≤ holderChainConst lam * D * |t₁ - t₂| ^ lam := by
  let γ : ℝ≥0 := ⟨lam, hlam.le⟩
  let g : Icc 0 T → ℝ := fun t ↦ f t.1
  have hadj' : ∀ m, 0 ≤ m → ∀ (k : ℕ) (hk : k < 2 ^ m),
      dist (g (TauCeti.dyadicPoint hT.le m ⟨k + 1, Nat.succ_lt_succ hk⟩))
        (g (TauCeti.dyadicPoint hT.le m ⟨k, Nat.lt_succ_of_lt hk⟩)) ≤
        (D * T ^ lam) * (2⁻¹ : ℝ) ^ ((m : ℝ) * (γ : ℝ)) := by
    intro m _ k hk
    have hpt (j : ℕ) (hj : j ≤ 2 ^ m) :
        (TauCeti.dyadicPoint hT.le m ⟨j, Nat.lt_succ_of_le hj⟩ : ℝ) = dyadicGridPt 0 T m j := by
      rw [TauCeti.coe_dyadicPoint, dyadicGridPt_def, inv_pow]; ring
    change |f (TauCeti.dyadicPoint hT.le m ⟨k + 1, Nat.succ_lt_succ hk⟩ : ℝ) -
      f (TauCeti.dyadicPoint hT.le m ⟨k, Nat.lt_succ_of_lt hk⟩ : ℝ)| ≤ _
    rw [hpt (k + 1) (Nat.succ_le_of_lt hk), hpt k (Nat.le_of_lt hk)]
    refine (hadj m ⟨k, hk⟩).trans_eq ?_
    rw [Real.mul_rpow hT.le (by positivity), ← Real.rpow_natCast (2⁻¹ : ℝ) m,
      ← Real.rpow_mul (by norm_num)]
    dsimp only [γ]; ring; rfl
  have hgrid (s t : Icc 0 T) (hs : s ∈ dyadicGridSet 0 T) (ht : t ∈ dyadicGridSet 0 T) :
      |f s.1 - f t.1| ≤ holderChainConst lam * D * |s.1 - t.1| ^ lam := by
    have hdist : dist s t ≤ (2⁻¹ : ℝ) ^ 0 * (T - 0) := by
      rw [pow_zero, one_mul, sub_zero, Subtype.dist_eq, Real.dist_eq]
      exact abs_sub_le_iff.mpr ⟨by linarith [s.2.2, t.2.1], by linarith [t.2.2, s.2.1]⟩
    have hshort := dist_le_of_dyadicPoint_bound_short (n₀ := 0) (γ := γ) hT (by positivity)
      hlam hadj' hs ht hdist
    change |f s.1 - f t.1| ≤
      2 * (2 : ℝ) ^ lam / (1 - (2 : ℝ) ^ (-lam)) * (D * T ^ lam) *
        (T - 0) ^ (-lam) * |s.1 - t.1| ^ lam at hshort
    refine hshort.trans_eq ?_
    rw [sub_zero, holderChainConst_def]
    have hT_cancel : T ^ lam * T ^ (-lam) = 1 := by
      rw [← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero]
    calc 2 * (2 : ℝ) ^ lam / (1 - (2 : ℝ) ^ (-lam)) * (D * T ^ lam) *
          T ^ (-lam) * |s.1 - t.1| ^ lam
        = 2 * (2 : ℝ) ^ lam / (1 - (2 : ℝ) ^ (-lam)) * D *
            (T ^ lam * T ^ (-lam)) * |s.1 - t.1| ^ lam := by ring
      _ = 2 * (2 : ℝ) ^ lam / (1 - (2 : ℝ) ^ (-lam)) * D * |s.1 - t.1| ^ lam := by
          rw [hT_cancel, mul_one]
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
    ((dense_dyadicGridSet hT.le).closure_eq ▸ mem_univ (⟨t₁, ht₁⟩ : Icc 0 T))
  obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp
    ((dense_dyadicGridSet hT.le).closure_eq ▸ mem_univ (⟨t₂, ht₂⟩ : Icc 0 T))
  have hu_val : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 t₁) :=
    (continuous_subtype_val.tendsto _).comp hu_lim
  have hv_val : Tendsto (fun n ↦ (v n : ℝ)) atTop (𝓝 t₂) :=
    (continuous_subtype_val.tendsto _).comp hv_lim
  have hfu : Tendsto (fun n ↦ f (u n).1) atTop (𝓝 (f t₁)) :=
    (hf t₁ ht₁).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_val
        (Eventually.of_forall fun n ↦ (u n).2))
  have hfv : Tendsto (fun n ↦ f (v n).1) atTop (𝓝 (f t₂)) :=
    (hf t₂ ht₂).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_val
        (Eventually.of_forall fun n ↦ (v n).2))
  exact le_of_tendsto_of_tendsto (hfu.sub hfv).norm
    (tendsto_const_nhds.mul (((hu_val.sub hv_val).norm).rpow_const (Or.inr hlam.le)))
    (Eventually.of_forall fun n ↦ hgrid (u n) (v n) (hu_mem n) (hv_mem n))

/-- **Deterministic dyadic chaining bound on `[0, T]`**: if `f` is continuous on `[0, T]` and its
dyadic `λ`-Hölder ratios are bounded above, then `|f(t₁) - f(t₂)|` is controlled by
`holderChainConst lam * dyadicHolderConst f T lam * |t₁ - t₂|^λ`. -/
theorem abs_sub_le_dyadicHolderConst {f : ℝ → ℝ} {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam)
    (hf : ContinuousOn f (Icc 0 T))
    (hbdd : ∃ C : ℝ, ∀ (m : ℕ) (k : Fin (2 ^ m)),
      |f (dyadicGridPt 0 T m (k.1 + 1)) - f (dyadicGridPt 0 T m k.1)| /
        (T * (2⁻¹ : ℝ) ^ m) ^ lam ≤ C)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    |f t₁ - f t₂| ≤ holderChainConst lam * dyadicHolderConst f T lam * |t₁ - t₂| ^ lam := by
  obtain ⟨C, hC⟩ := hbdd
  have hbdd_inner (m : ℕ) : BddAbove (range fun k : Fin (2 ^ m) ↦
      |f (dyadicGridPt 0 T m (k.1 + 1)) - f (dyadicGridPt 0 T m k.1)| /
        (T * (2⁻¹ : ℝ) ^ m) ^ lam) :=
    ⟨C, by rintro _ ⟨k, rfl⟩; exact hC m k⟩
  have hbdd_outer : BddAbove (range fun m : ℕ ↦ ⨆ k : Fin (2 ^ m),
      |f (dyadicGridPt 0 T m (k.1 + 1)) - f (dyadicGridPt 0 T m k.1)| /
        (T * (2⁻¹ : ℝ) ^ m) ^ lam) :=
    ⟨C, by rintro _ ⟨m, rfl⟩; exact ciSup_le fun k ↦ hC m k⟩
  refine abs_sub_le_of_dyadic_bound hT hlam (dyadicHolderConst_nonneg f hT.le lam) hf
    (fun m k ↦ ?_) ht₁ ht₂
  exact (div_le_iff₀ (by positivity)).mp (le_ciSup_of_le hbdd_outer m (le_ciSup (hbdd_inner m) k))

/-- Explicit nonnegative `λ`-Hölder constant `Λ_{T, λ}(ω)` for a process `B` on `[0, T]`, defined
via the countable dyadic supremum `dyadicHolderConst`. -/
def fbmHolderConst {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T lam : ℝ) (ω : Ω) : ℝ :=
  holderChainConst lam * dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam

/-- Definitional unfolding of `fbmHolderConst`. -/
theorem fbmHolderConst_def {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T lam : ℝ) (ω : Ω) :
    fbmHolderConst B T lam ω =
      holderChainConst lam * dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam := by
  rfl

/-- Nonnegativity of `fbmHolderConst B T lam ω` for `0 ≤ T` and `0 < lam`. -/
theorem fbmHolderConst_nonneg {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {T lam : ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lam) (ω : Ω) : 0 ≤ fbmHolderConst B T lam ω :=
  mul_nonneg (holderChainConst_pos hlam).le (dyadicHolderConst_nonneg _ hT lam)

private def dyadicIncrementRatio {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (T lam : ℝ)
    (m : ℕ) (k : Fin (2 ^ m)) (ω : Ω) : ℝ :=
  |B (dyadicGridPt 0 T m (k.1 + 1)).toNNReal ω - B (dyadicGridPt 0 T m k.1).toNNReal ω| /
    (T * (2⁻¹ : ℝ) ^ m) ^ lam

private lemma aemeasurable_dyadicHolderConst {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H T lam : ℝ} {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P) :
    AEMeasurable (fun ω ↦ dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam) P := by
  have hterm (m : ℕ) (k : Fin (2 ^ m)) : AEMeasurable (dyadicIncrementRatio B T lam m k) P :=
    (((hB.aemeasurable _).sub (hB.aemeasurable _)).norm).div_const _
  simpa only [dyadicHolderConst_def, dyadicIncrementRatio] using
    AEMeasurable.iSup fun m ↦ AEMeasurable.iSup fun k ↦ hterm m k

private lemma integral_dyadicIncrementRatio_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H T lam : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H) (hT : 0 < T)
    (m N : ℕ) (k : Fin (2 ^ m)) :
    (∫ ω, dyadicIncrementRatio B T lam m k ω ^ (2 * N) ∂P) =
      (2 * N - 1 : ℕ)‼ * T ^ (2 * (N : ℝ) * (H - lam)) *
        ((2⁻¹ : ℝ) ^ (2 * (N : ℝ) * (H - lam))) ^ m := by
  have hstep_pos : 0 < T * (2⁻¹ : ℝ) ^ m := by positivity
  set t₁ : ℝ≥0 := (dyadicGridPt 0 T m (k.1 + 1)).toNNReal
  set t₀ : ℝ≥0 := (dyadicGridPt 0 T m k.1).toNNReal
  have ht₁_mem := dyadicGridPt_mem_Icc hT.le m (Nat.succ_le_of_lt k.2)
  have ht₀_mem := dyadicGridPt_mem_Icc hT.le m (Nat.le_of_lt k.2)
  have hdiff : |(t₁ : ℝ) - (t₀ : ℝ)| = T * (2⁻¹ : ℝ) ^ m := by
    rw [Real.coe_toNNReal _ ht₁_mem.1, Real.coe_toNNReal _ ht₀_mem.1,
      dyadicGridPt_sub_dyadicGridPt]
    push_cast; rw [add_sub_cancel_left, one_mul, sub_zero, mul_comm, abs_of_pos hstep_pos]
  set v : ℝ≥0 := (|(t₁ : ℝ) - (t₀ : ℝ)| ^ (2 * H)).toNNReal
  have hv_coe : (v : ℝ) = (T * (2⁻¹ : ℝ) ^ m) ^ (2 * H) := by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _), hdiff]
  have hcomp := (hB.hasLaw_sub hH.ne' t₀ t₁).integral_comp
    (f := fun z : ℝ ↦ z ^ (2 * N)) (by fun_prop)
  change (∫ ω, (B t₁ ω - B t₀ ω) ^ (2 * N) ∂P) = ∫ z : ℝ, z ^ (2 * N) ∂gaussianReal 0 v at hcomp
  have hsub0 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v N
  simp only [sub_zero] at hsub0
  have hmom : (∫ ω, (B t₁ ω - B t₀ ω) ^ (2 * N) ∂P) =
      (T * (2⁻¹ : ℝ) ^ m) ^ (2 * (N : ℝ) * H) * (2 * N - 1 : ℕ)‼ := by
    rw [hcomp, hsub0, hv_coe, ← Real.rpow_natCast ((T * (2⁻¹ : ℝ) ^ m) ^ (2 * H)) N,
      ← Real.rpow_mul hstep_pos.le, show 2 * H * (N : ℝ) = 2 * (N : ℝ) * H by ring]
  have hrew : (fun ω ↦ dyadicIncrementRatio B T lam m k ω ^ (2 * N)) =
      fun ω ↦ ((T * (2⁻¹ : ℝ) ^ m) ^ (2 * (N : ℝ) * lam))⁻¹ * (B t₁ ω - B t₀ ω) ^ (2 * N) := by
    ext ω
    rw [dyadicIncrementRatio, div_pow, pow_mul _ 2 N, sq_abs, ← pow_mul,
      ← Real.rpow_natCast ((T * (2⁻¹ : ℝ) ^ m) ^ lam) (2 * N), ← Real.rpow_mul hstep_pos.le,
      show lam * ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) * lam by push_cast; ring, div_eq_inv_mul]
  rw [hrew, integral_const_mul, hmom]
  have hdiv : ((T * (2⁻¹ : ℝ) ^ m) ^ (2 * (N : ℝ) * lam))⁻¹ *
      (T * (2⁻¹ : ℝ) ^ m) ^ (2 * (N : ℝ) * H) =
      T ^ (2 * (N : ℝ) * (H - lam)) * ((2⁻¹ : ℝ) ^ (2 * (N : ℝ) * (H - lam))) ^ m := by
    rw [← Real.rpow_neg hstep_pos.le, ← Real.rpow_add hstep_pos,
      show -(2 * (N : ℝ) * lam) + 2 * (N : ℝ) * H = 2 * (N : ℝ) * (H - lam) by ring,
      Real.mul_rpow hT.le (by positivity),
      ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (2 * (N : ℝ) * (H - lam))) m,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2⁻¹ : ℝ) m,
      ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  calc ((T * (2⁻¹ : ℝ) ^ m) ^ (2 * (N : ℝ) * lam))⁻¹ *
        ((T * (2⁻¹ : ℝ) ^ m) ^ (2 * (N : ℝ) * H) * (2 * N - 1 : ℕ)‼)
      = (2 * N - 1 : ℕ)‼ * (((T * (2⁻¹ : ℝ) ^ m) ^ (2 * (N : ℝ) * lam))⁻¹ *
          (T * (2⁻¹ : ℝ) ^ m) ^ (2 * (N : ℝ) * H)) := by ring
    _ = (2 * N - 1 : ℕ)‼ * (T ^ (2 * (N : ℝ) * (H - lam)) *
          ((2⁻¹ : ℝ) ^ (2 * (N : ℝ) * (H - lam))) ^ m) := by rw [hdiv]
    _ = _ := by ring

private lemma lintegral_dyadicHolderConst_two_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H T lam : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H) (hT : 0 < T)
    {N : ℕ} (hN : 1 < 2 * (N : ℝ) * (H - lam)) :
    (∫⁻ ω, ENNReal.ofReal (dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ^ (2 * N)) ∂P) ≤
      ENNReal.ofReal ((2 * N - 1 : ℕ)‼ * T ^ (2 * (N : ℝ) * (H - lam)) /
        (1 - (2 : ℝ) ^ (1 - 2 * (N : ℝ) * (H - lam)))) ∧
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ (m : ℕ) (k : Fin (2 ^ m)), dyadicIncrementRatio B T lam m k ω ≤ C := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let F : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
    ∑ k : Fin (2 ^ m), ENNReal.ofReal (dyadicIncrementRatio B T lam m k ω ^ (2 * N))
  have hmeas_ratio (m : ℕ) (k : Fin (2 ^ m)) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (dyadicIncrementRatio B T lam m k ω ^ (2 * N))) P :=
    ((((hB.aemeasurable _).sub (hB.aemeasurable _)).norm).div_const _).pow_const _ |>.ennreal_ofReal
  have hmeas_F (m : ℕ) : AEMeasurable (F m) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ hmeas_ratio m k
  have hN_pos : 0 < (N : ℝ) := by
    by_contra h0
    have hN0 : (N : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg N)
    rw [hN0] at hN; norm_num at hN
  have h2N_pos : 0 < 2 * N := Nat.mul_pos two_pos (Nat.cast_pos.mp hN_pos)
  have hratio_of_sum_lt {ω : Ω} (htop : (∑' m : ℕ, F m ω) ≠ ⊤) (m : ℕ) (k : Fin (2 ^ m)) :
      dyadicIncrementRatio B T lam m k ω ≤ (∑' m' : ℕ, F m' ω).toReal ^ ((2 * N : ℝ)⁻¹) := by
    have h1 : ENNReal.ofReal (dyadicIncrementRatio B T lam m k ω ^ (2 * N)) ≤ F m ω :=
      Finset.single_le_sum
        (f := fun j : Fin (2 ^ m) ↦ ENNReal.ofReal (dyadicIncrementRatio B T lam m j ω ^ (2 * N)))
        (fun _ _ ↦ bot_le) (Finset.mem_univ k)
    have hle_enn : ENNReal.ofReal (dyadicIncrementRatio B T lam m k ω ^ (2 * N)) ≤
        ∑' m' : ℕ, F m' ω :=
      h1.trans (le_tsum (fun m' ↦ F m' ω) m)
    have hterm_le := (ENNReal.ofReal_le_iff_le_toReal htop).mp hle_enn
    have hnonneg : 0 ≤ dyadicIncrementRatio B T lam m k ω :=
      div_nonneg (abs_nonneg _) (by positivity)
    calc dyadicIncrementRatio B T lam m k ω
        = (dyadicIncrementRatio B T lam m k ω ^ (2 * N)) ^ ((2 * N : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg, Nat.cast_mul, Nat.cast_ofNat,
              mul_inv_cancel₀ (by positivity), Real.rpow_one]
      _ ≤ (∑' m' : ℕ, F m' ω).toReal ^ ((2 * N : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hterm_le (by positivity)
  have hptwise (ω : Ω) :
      ENNReal.ofReal (dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ^ (2 * N)) ≤
        ∑' m : ℕ, F m ω := by
    by_cases htop : (∑' m : ℕ, F m ω) = ⊤
    · simp [htop]
    set S : ℝ := (∑' m : ℕ, F m ω).toReal
    have hD_le : dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ≤ S ^ ((2 * N : ℝ)⁻¹) := by
      rw [dyadicHolderConst_def]; exact ciSup_le fun m ↦ ciSup_le fun k ↦ hratio_of_sum_lt htop m k
    have hpow_le : dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ^ (2 * N) ≤ S := by
      calc dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ^ (2 * N)
          ≤ (S ^ ((2 * N : ℝ)⁻¹)) ^ (2 * N) :=
            pow_le_pow_left₀ (dyadicHolderConst_nonneg _ hT.le lam) hD_le (2 * N)
        _ = S := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg, Nat.cast_mul,
              Nat.cast_ofNat, inv_mul_cancel₀ (by positivity), Real.rpow_one]
    exact (ENNReal.ofReal_le_ofReal hpow_le).trans_eq (ENNReal.ofReal_toReal htop)
  have hint_ratio (m : ℕ) (k : Fin (2 ^ m)) :
      Integrable (fun ω ↦ dyadicIncrementRatio B T lam m k ω ^ (2 * N)) P := by
    have hrew : (fun ω ↦ dyadicIncrementRatio B T lam m k ω ^ (2 * N)) =
        fun ω ↦ ((T * (2⁻¹ : ℝ) ^ m) ^ (2 * (N : ℝ) * lam))⁻¹ *
          (B (dyadicGridPt 0 T m (k.1 + 1)).toNNReal ω -
            B (dyadicGridPt 0 T m k.1).toNNReal ω) ^ (2 * N) := by
      ext ω
      rw [dyadicIncrementRatio, div_pow, pow_mul _ 2 N, sq_abs, ← pow_mul,
        ← Real.rpow_natCast ((T * (2⁻¹ : ℝ) ^ m) ^ lam) (2 * N), ← Real.rpow_mul (by positivity),
        show lam * ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) * lam by push_cast; ring, div_eq_inv_mul]
    rw [hrew]
    have hmem := (hB.isGaussianProcess.hasGaussianLaw_sub
      (s := (dyadicGridPt 0 T m (k.1 + 1)).toNNReal)
      (t := (dyadicGridPt 0 T m k.1).toNNReal)).memLp (ENNReal.natCast_ne_top (2 * N))
    have hint_pow := hmem.integrable_norm_pow h2N_pos.ne'
    simp only [Pi.sub_apply, Real.norm_eq_abs] at hint_pow
    have hint_pow' : Integrable (fun ω ↦
        (B (dyadicGridPt 0 T m (k.1 + 1)).toNNReal ω -
          B (dyadicGridPt 0 T m k.1).toNNReal ω) ^ (2 * N)) P := by
      refine hint_pow.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [pow_mul _ 2 N, sq_abs, ← pow_mul]
    exact hint_pow'.const_mul _
  set r : ℝ := (2 : ℝ) ^ (1 - 2 * (N : ℝ) * (H - lam))
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C : ℝ := (2 * N - 1 : ℕ)‼ * T ^ (2 * (N : ℝ) * (H - lam))
  have hC_nonneg : 0 ≤ C := by positivity
  have hlevel (m : ℕ) : (∫⁻ ω, F m ω ∂P) = ENNReal.ofReal (C * r ^ m) := by
    have hsum_fin : ∀ s : Finset (Fin (2 ^ m)),
        (∫⁻ ω, ∑ k ∈ s, ENNReal.ofReal (dyadicIncrementRatio B T lam m k ω ^ (2 * N)) ∂P) =
          ∑ k ∈ s, ∫⁻ ω, ENNReal.ofReal (dyadicIncrementRatio B T lam m k ω ^ (2 * N)) ∂P := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left' (hmeas_ratio m a), ih]
    dsimp only [F]; rw [hsum_fin Finset.univ]
    have hterm_lint (k : Fin (2 ^ m)) :
        (∫⁻ ω, ENNReal.ofReal (dyadicIncrementRatio B T lam m k ω ^ (2 * N)) ∂P) =
          ENNReal.ofReal (C * ((2⁻¹ : ℝ) ^ (2 * (N : ℝ) * (H - lam))) ^ m) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_ratio m k)
        (Eventually.of_forall fun _ ↦
          pow_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (2 * N)),
        integral_dyadicIncrementRatio_two_mul hB hH hT m N k]
    simp_rw [hterm_lint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2m : ((2 ^ m : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ m) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    rw [h2m, ← ENNReal.ofReal_mul (pow_nonneg zero_le_two m)]
    congr 1
    have hr_split : r ^ m = (2 : ℝ) ^ m * ((2⁻¹ : ℝ) ^ (2 * (N : ℝ) * (H - lam))) ^ m := by
      rw [← mul_pow]; congr 1
      rw [show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      dsimp only [r]
      rw [show (1 : ℝ) - 2 * (N : ℝ) * (H - lam) = 1 + (-1 * (2 * (N : ℝ) * (H - lam))) by ring,
        Real.rpow_add two_pos, Real.rpow_one]
    rw [hr_split]; ring
  have hsum_lint : (∫⁻ ω, ∑' m : ℕ, F m ω ∂P) = ENNReal.ofReal (C / (1 - r)) := by
    calc (∫⁻ ω, ∑' m : ℕ, F m ω ∂P)
        = ∑' m : ℕ, ∫⁻ ω, F m ω ∂P := lintegral_tsum hmeas_F
      _ = ∑' m : ℕ, ENNReal.ofReal C * ENNReal.ofReal r ^ m := by
          refine tsum_congr fun m ↦ ?_
          rw [hlevel m, ENNReal.ofReal_mul hC_nonneg, ENNReal.ofReal_pow hr_nonneg]
      _ = ENNReal.ofReal C * (1 - ENNReal.ofReal r)⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ = ENNReal.ofReal (C / (1 - r)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr_nonneg,
            ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr_lt_one),
            ← ENNReal.ofReal_mul hC_nonneg, div_eq_mul_inv]
  refine ⟨(lintegral_mono hptwise).trans_eq hsum_lint, ?_⟩
  have hsum_lt_top : (∫⁻ ω, ∑' m : ℕ, F m ω ∂P) < ⊤ := hsum_lint ▸ ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_F) hsum_lt_top.ne] with ω hω
  exact ⟨(∑' m : ℕ, F m ω).toReal ^ ((2 * N : ℝ)⁻¹), hratio_of_sum_lt hω.ne⟩

/-- **Moment integrability of `fbmHolderConst`** (Remark 2.1): for any fractional Brownian motion
`B` with Hurst index `0 < H`, any horizon `0 < T`, any Hölder exponent `0 < lam < H`, and every
order `0 < p`, the `p`-th moment `𝔼[(fbmHolderConst B T lam)^p]` is finite. -/
theorem memLp_holderConstOn_of_isFractionalBrownianMotion
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H T lam : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (hT : 0 < T) (hlam₀ : 0 < lam) (hlamH : lam < H)
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ fbmHolderConst B T lam ω ^ p) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let N : ℕ := max (Nat.floor (p / 2) + 1) (Nat.floor (1 / (2 * (H - lam))) + 1)
  have hp_le : p ≤ 2 * (N : ℝ) := by
    have h1 : p / 2 < (Nat.floor (p / 2) : ℝ) + 1 := Nat.lt_floor_add_one (p / 2)
    have h2 : (Nat.floor (p / 2) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_max_left (Nat.floor (p / 2) + 1) (Nat.floor (1 / (2 * (H - lam))) + 1)
    linarith
  have hN_exp : 1 < 2 * (N : ℝ) * (H - lam) := by
    have hgap : 0 < H - lam := sub_pos.mpr hlamH
    have h1 : 1 / (2 * (H - lam)) < (Nat.floor (1 / (2 * (H - lam))) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (Nat.floor (1 / (2 * (H - lam))) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_max_right (Nat.floor (p / 2) + 1) (Nat.floor (1 / (2 * (H - lam))) + 1)
    have hlt := (div_lt_iff₀ (by positivity : 0 < 2 * (H - lam))).mp (h1.trans_le h2)
    linarith
  have hmeas_D : AEMeasurable (fun ω ↦ dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam) P :=
    aemeasurable_dyadicHolderConst hB
  have hint_2N :
      Integrable (fun ω ↦ dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ^ (2 * N)) P := by
    refine ⟨(hmeas_D.pow_const (2 * N)).aestronglyMeasurable, ?_⟩
    simp_rw [HasFiniteIntegral,
      Real.eNorm_eq_ofReal (pow_nonneg (dyadicHolderConst_nonneg _ hT.le lam) (2 * N))]
    exact (lintegral_dyadicHolderConst_two_mul_le hB hH hT hN_exp).1.trans_lt
      ENNReal.ofReal_lt_top
  have hint_D : Integrable (fun ω ↦ dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ^ p) P := by
    refine ((integrable_const (1 : ℝ)).add hint_2N).mono'
      (hmeas_D.pow_const p).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hD_nn : 0 ≤ dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam :=
      dyadicHolderConst_nonneg _ hT.le lam
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hD_nn p), Pi.add_apply]
    by_cases hle1 : dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ≤ 1
    · have : dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ^ p ≤ 1 :=
        Real.rpow_le_one hD_nn hle1 hp.le
      linarith [pow_nonneg hD_nn (2 * N)]
    · replace hle1 := lt_of_not_ge hle1
      have : dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ^ p ≤
          dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ^ (2 * N) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hle1.le (by exact_mod_cast hp_le)
      linarith
  have hrew : (fun ω ↦ fbmHolderConst B T lam ω ^ p) =
      fun ω ↦ holderChainConst lam ^ p *
        dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam ^ p := by
    ext ω
    rw [fbmHolderConst_def,
      Real.mul_rpow (holderChainConst_pos hlam₀).le (dyadicHolderConst_nonneg _ hT.le lam)]
  rw [hrew]
  exact hint_D.const_mul _

/-- **Almost-sure `λ`-Hölder continuity on `[0, T]`** (Remark 2.1): for any fractional Brownian
motion `B` with `0 < H`, any `0 < T`, and any `0 < lam < H`, almost every sample path satisfies
`|B(t₁) - B(t₂)| ≤ fbmHolderConst B T lam ω * |t₁ - t₂|^λ` for all `t₁, t₂ ∈ [0, T]`. -/
theorem ae_holder_bound_of_isFractionalBrownianMotion
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H T lam : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (hT : 0 < T) (hlam₀ : 0 < lam) (hlamH : lam < H) :
    ∀ᵐ ω ∂P, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      |B t₁.toNNReal ω - B t₂.toNNReal ω| ≤ fbmHolderConst B T lam ω * |t₁ - t₂| ^ lam := by
  let N : ℕ := Nat.floor (1 / (2 * (H - lam))) + 1
  have hN_exp : 1 < 2 * (N : ℝ) * (H - lam) := by
    have hgap : 0 < H - lam := sub_pos.mpr hlamH
    have h1 : 1 / (2 * (H - lam)) < (Nat.floor (1 / (2 * (H - lam))) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h1' : 1 / (2 * (H - lam)) < (N : ℝ) := by dsimp only [N]; push_cast; exact h1
    have hlt := (div_lt_iff₀ (by positivity : 0 < 2 * (H - lam))).mp h1'
    linarith
  have hbdd_ae := (lintegral_dyadicHolderConst_two_mul_le hB hH hT hN_exp).2
  filter_upwards [hB.ae_continuous, hbdd_ae] with ω hcont hbdd t₁ ht₁ t₂ ht₂
  exact abs_sub_le_dyadicHolderConst hT hlam₀
    (hcont.comp continuous_real_toNNReal).continuousOn hbdd ht₁ ht₂

/-- **Almost-sure positivity of `fbmHolderConst`**: for any fractional Brownian motion `B` with
Hurst index `0 < H`, any horizon `0 < T`, and any Hölder exponent `0 < lam < H`, the Hölder
constant `fbmHolderConst B T lam` is almost surely strictly positive. -/
theorem ae_pos_fbmHolderConst
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H T lam : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H)
    (hT : 0 < T) (hlam₀ : 0 < lam) (hlamH : lam < H) :
    ∀ᵐ ω ∂P, 0 < fbmHolderConst B T lam ω := by
  let N : ℕ := Nat.floor (1 / (2 * (H - lam))) + 1
  have hN_exp : 1 < 2 * (N : ℝ) * (H - lam) := by
    have hgap : 0 < H - lam := sub_pos.mpr hlamH
    have h1 : 1 / (2 * (H - lam)) < (Nat.floor (1 / (2 * (H - lam))) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h1' : 1 / (2 * (H - lam)) < (N : ℝ) := by dsimp only [N]; push_cast; exact h1
    have hlt := (div_lt_iff₀ (by positivity : 0 < 2 * (H - lam))).mp h1'
    linarith
  have hbdd_ae := (lintegral_dyadicHolderConst_two_mul_le hB hH hT hN_exp).2
  set v : ℝ≥0 := (|(T.toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)| ^ (2 * H)).toNNReal
  have hv_ne : v ≠ 0 := by
    have hpos : 0 < |(T.toNNReal : ℝ) - ((0 : ℝ≥0) : ℝ)| ^ (2 * H) := by
      rw [Real.coe_toNNReal T hT.le, NNReal.coe_zero, sub_zero, abs_of_pos hT]
      positivity
    exact (Real.toNNReal_pos.mpr hpos).ne'
  have hzero_meas : P {ω | B T.toNNReal ω - B 0 ω = 0} = 0 := by
    have hlaw := hB.hasLaw_sub hH.ne' 0 T.toNNReal
    have hmeas := hlaw.measure_eq (p := fun x : ℝ ↦ x = 0) (measurableSet_singleton 0)
    have hgauss : gaussianReal 0 v {0} = 0 :=
      gaussianReal_absolutelyContinuous 0 hv_ne Real.volume_singleton
    exact hmeas.trans hgauss
  have hne_ae : ∀ᵐ ω ∂P, B T.toNNReal ω - B 0 ω ≠ 0 := by
    rw [ae_iff]
    simpa only [Classical.not_not] using hzero_meas
  filter_upwards [hbdd_ae, hne_ae] with ω hbdd hne
  obtain ⟨C, hC⟩ := hbdd
  have hbdd_inner (m : ℕ) :
      BddAbove (range fun k : Fin (2 ^ m) ↦ dyadicIncrementRatio B T lam m k ω) :=
    ⟨C, by rintro _ ⟨k, rfl⟩; exact hC m k⟩
  have hbdd_outer : BddAbove (range fun m : ℕ ↦ ⨆ k : Fin (2 ^ m),
      dyadicIncrementRatio B T lam m k ω) :=
    ⟨C, by rintro _ ⟨m, rfl⟩; exact ciSup_le fun k ↦ hC m k⟩
  have hle_dyadic : dyadicIncrementRatio B T lam 0 ⟨0, by simp⟩ ω ≤
      dyadicHolderConst (fun t ↦ B t.toNNReal ω) T lam := by
    rw [dyadicHolderConst_def]
    exact le_ciSup_of_le hbdd_outer 0 (le_ciSup (hbdd_inner 0) ⟨0, by simp⟩)
  have hratio_pos : 0 < dyadicIncrementRatio B T lam 0 ⟨0, by simp⟩ ω := by
    rw [dyadicIncrementRatio]
    have hpt1 : dyadicGridPt 0 T 0 1 = T := by
      simpa only [pow_zero] using dyadicGridPt_two_pow 0 T 0
    have hpt0 : dyadicGridPt 0 T 0 0 = 0 := dyadicGridPt_zero_right 0 T 0
    rw [zero_add, hpt1, hpt0, Real.toNNReal_zero]
    exact div_pos (abs_pos.mpr hne) (by positivity)
  rw [fbmHolderConst_def]
  exact mul_pos (holderChainConst_pos hlam₀) (hratio_pos.trans_le hle_dyadic)

/-! ### Section 2: Polynomial growth envelope of fractional Brownian motion -/

/-- **Measurable polynomial growth envelope of fractional Brownian motion**: for any fractional
Brownian motion `B` with Hurst index `0 < H` and any `δ > 0`, there exist `P`-a.e.-measurable
strictly positive random variables `τ_δ` and `ξ` such that almost surely `|B(s)| ≤ ξ T^{H + δ}`
for all `T > τ_δ` and all `s ∈ [0, T]`. -/
theorem exists_aemeasurable_sup_abs_le_rpow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H δ : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H) (hδ : 0 < δ) :
    ∃ (τ_δ ξ : Ω → ℝ), AEMeasurable τ_δ P ∧ AEMeasurable ξ P ∧
      (∀ ω, 0 < τ_δ ω) ∧ (∀ ω, 0 < ξ ω) ∧
      ∀ᵐ ω ∂P, ∀ T > τ_δ ω, ∀ s ∈ Icc 0 T, |B s.toNNReal ω| ≤ ξ ω * T ^ (H + δ) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let lam : ℝ := H / 2
  have hlam₀ : 0 < lam := half_pos hH
  have hlamH : lam < H := half_lt_self hH
  let N : ℕ := max (Nat.floor (1 / (2 * δ)) + 1) (Nat.floor (1 / (2 * (H - lam))) + 1)
  have hN_delta : 1 < 2 * (N : ℝ) * δ := by
    have h1 : 1 / (2 * δ) < (Nat.floor (1 / (2 * δ)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (Nat.floor (1 / (2 * δ)) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_max_left (Nat.floor (1 / (2 * δ)) + 1) (Nat.floor (1 / (2 * (H - lam))) + 1)
    have hlt := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp (h1.trans_le h2)
    linarith
  have hN_exp : 1 < 2 * (N : ℝ) * (H - lam) := by
    have hgap : 0 < H - lam := sub_pos.mpr hlamH
    have h1 : 1 / (2 * (H - lam)) < (Nat.floor (1 / (2 * (H - lam))) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (Nat.floor (1 / (2 * (H - lam))) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_max_right (Nat.floor (1 / (2 * δ)) + 1)
        (Nat.floor (1 / (2 * (H - lam))) + 1)
    have hlt := (div_lt_iff₀ (by positivity : 0 < 2 * (H - lam))).mp (h1.trans_le h2)
    linarith
  set r : ℝ := (2 : ℝ) ^ (1 - 2 * (N : ℝ) * (H - lam))
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C₁ : ℝ := holderChainConst lam ^ (2 * N) * ((2 * N - 1 : ℕ)‼ / (1 - r))
  have hC₁_nonneg : 0 ≤ C₁ := by
    have := holderChainConst_pos hlam₀
    have := sub_pos.mpr hr_lt_one
    positivity
  let E : ℕ → Set Ω := fun n ↦
    {ω | ((n + 1 : ℕ) : ℝ) ^ (H - lam + δ) ≤ fbmHolderConst B ((n + 1 : ℕ) : ℝ) lam ω}
  have hE_le (n : ℕ) :
      P (E n) ≤ ENNReal.ofReal (C₁ * (((n + 1 : ℕ) : ℝ) ^ (2 * (N : ℝ) * δ))⁻¹) := by
    set Tn : ℝ := ((n + 1 : ℕ) : ℝ)
    have hTn_pos : 0 < Tn := by positivity
    set c : ℝ := Tn ^ (2 * (N : ℝ) * (H - lam + δ))
    have hc_pos : 0 < c := by positivity
    have hsub : E n ⊆ {ω | ENNReal.ofReal c ≤
        ENNReal.ofReal (fbmHolderConst B Tn lam ω ^ (2 * N))} := by
      intro ω (hω : Tn ^ (H - lam + δ) ≤ fbmHolderConst B Tn lam ω)
      refine ENNReal.ofReal_le_ofReal ?_
      calc c = (Tn ^ (H - lam + δ)) ^ (2 * N) := by
              dsimp only [c]
              rw [← Real.rpow_natCast (Tn ^ (H - lam + δ)) (2 * N), ← Real.rpow_mul hTn_pos.le]
              congr 1; push_cast; ring
        _ ≤ fbmHolderConst B Tn lam ω ^ (2 * N) := pow_le_pow_left₀ (by positivity) hω (2 * N)
    have hmeas_fn : AEMeasurable
        (fun ω ↦ ENNReal.ofReal (fbmHolderConst B Tn lam ω ^ (2 * N))) P :=
      ((aemeasurable_dyadicHolderConst hB).const_mul _).pow_const _ |>.ennreal_ofReal
    have hlint_fn :
        (∫⁻ ω, ENNReal.ofReal (fbmHolderConst B Tn lam ω ^ (2 * N)) ∂P) ≤
          ENNReal.ofReal (C₁ * Tn ^ (2 * (N : ℝ) * (H - lam))) := by
      have hrew : (fun ω ↦ ENNReal.ofReal (fbmHolderConst B Tn lam ω ^ (2 * N))) =
          fun ω ↦ ENNReal.ofReal (holderChainConst lam ^ (2 * N)) *
            ENNReal.ofReal (dyadicHolderConst (fun t ↦ B t.toNNReal ω) Tn lam ^ (2 * N)) := by
        ext ω
        rw [fbmHolderConst_def, mul_pow,
          ENNReal.ofReal_mul (pow_nonneg (holderChainConst_pos hlam₀).le _)]
      rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (holderChainConst lam ^ (2 * N)) *
            (∫⁻ ω, ENNReal.ofReal (dyadicHolderConst (fun t ↦ B t.toNNReal ω) Tn lam ^ (2 * N)) ∂P)
          ≤ ENNReal.ofReal (holderChainConst lam ^ (2 * N)) *
              ENNReal.ofReal ((2 * N - 1 : ℕ)‼ * Tn ^ (2 * (N : ℝ) * (H - lam)) / (1 - r)) := by
            gcongr
            exact (lintegral_dyadicHolderConst_two_mul_le hB hH hTn_pos hN_exp).1
        _ = ENNReal.ofReal (C₁ * Tn ^ (2 * (N : ℝ) * (H - lam))) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg (holderChainConst_pos hlam₀).le _)]
            congr 1; dsimp only [C₁]; ring
    calc P (E n)
        ≤ P {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (fbmHolderConst B Tn lam ω ^ (2 * N))} :=
          measure_mono hsub
      _ ≤ (∫⁻ ω, ENNReal.ofReal (fbmHolderConst B Tn lam ω ^ (2 * N)) ∂P) / ENNReal.ofReal c :=
          meas_ge_le_lintegral_div hmeas_fn (ENNReal.ofReal_pos.mpr hc_pos).ne'
            ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C₁ * Tn ^ (2 * (N : ℝ) * (H - lam))) / ENNReal.ofReal c :=
          ENNReal.div_le_div_right hlint_fn _
      _ = ENNReal.ofReal (C₁ * (Tn ^ (2 * (N : ℝ) * δ))⁻¹) := by
          rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hc_pos,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow_div : Tn ^ (2 * (N : ℝ) * (H - lam)) * c⁻¹ =
              (Tn ^ (2 * (N : ℝ) * δ))⁻¹ := by
            dsimp only [c]
            rw [← Real.rpow_neg hTn_pos.le, ← Real.rpow_neg hTn_pos.le, ← Real.rpow_add hTn_pos]
            congr 1; ring
          rw [mul_assoc, hpow_div]
  have hsummable : Summable (fun n : ℕ ↦ C₁ * (((n + 1 : ℕ) : ℝ) ^ (2 * (N : ℝ) * δ))⁻¹) :=
    ((Real.summable_nat_rpow_inv.mpr hN_delta).comp_injective Nat.succ_injective).mul_left C₁
  have htsum_lt_top : (∑' n : ℕ, P (E n)) < ⊤ := by
    refine (tsum_le_tsum hE_le).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsummable]
    exact ENNReal.ofReal_lt_top
  have hae_hold : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t₁ ∈ Icc 0 ((n + 1 : ℕ) : ℝ),
      ∀ t₂ ∈ Icc 0 ((n + 1 : ℕ) : ℝ),
      |B t₁.toNNReal ω - B t₂.toNNReal ω| ≤
        fbmHolderConst B ((n + 1 : ℕ) : ℝ) lam ω * |t₁ - t₂| ^ lam :=
    ae_all_iff.mpr fun n ↦
      ae_holder_bound_of_isFractionalBrownianMotion hB hH (by positivity) hlam₀ hlamH
  let τ_δ : Ω → ℝ := fun ω ↦ (⨆ n : ℕ, (E n).indicator (fun _ ↦ ((n + 2 : ℕ) : ℝ)) ω) + 1
  let ξ : Ω → ℝ := fun _ ↦ (2 : ℝ) ^ (H + δ)
  have hEn_meas (n : ℕ) : NullMeasurableSet (E n) P :=
    nullMeasurableSet_le aemeasurable_const ((aemeasurable_dyadicHolderConst hB).const_mul _)
  have hτ_meas : AEMeasurable τ_δ P :=
    (AEMeasurable.iSup fun n ↦ aemeasurable_const.indicator₀ (hEn_meas n)).add_const 1
  have hτ_ge_one (ω : Ω) : 1 ≤ τ_δ ω := by
    have hsup_nn : 0 ≤ ⨆ n : ℕ, (E n).indicator (fun _ ↦ ((n + 2 : ℕ) : ℝ)) ω :=
      Real.iSup_nonneg fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
    dsimp only [τ_δ]; linarith
  refine ⟨τ_δ, ξ, hτ_meas, aemeasurable_const, fun ω ↦ by linarith [hτ_ge_one ω],
    fun _ ↦ by positivity, ?_⟩
  filter_upwards [hB.eval_zero_ae_eq_zero hH, hae_hold,
    ae_eventually_notMem htsum_lt_top.ne] with ω hB0 hhold hev T hT s hs
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  have hT_gt_one : 1 < T := lt_of_le_of_lt (hτ_ge_one ω) hT
  let n : ℕ := Nat.floor T
  have hTn_ge : T < ((n + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one T
  have hbdd_ind : BddAbove (range fun m : ℕ ↦ (E m).indicator (fun _ ↦ ((m + 2 : ℕ) : ℝ)) ω) := by
    refine ⟨((N₀ + 2 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    by_cases hm : ω ∈ E m
    · rw [Set.indicator_of_mem hm]
      have hm_lt : m < N₀ := not_le.mp fun hge ↦ hN₀ m hge hm
      exact_mod_cast Nat.add_le_add_right hm_lt.le 2
    · rw [Set.indicator_of_notMem hm]
      positivity
  have hn_notMem : ω ∉ E n := by
    intro hmem
    have hle : ((n + 2 : ℕ) : ℝ) ≤ ⨆ m : ℕ, (E m).indicator (fun _ ↦ ((m + 2 : ℕ) : ℝ)) ω := by
      rw [← Set.indicator_of_mem hmem (fun _ ↦ ((n + 2 : ℕ) : ℝ))]
      exact le_ciSup hbdd_ind n
    have hTn_lt : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    dsimp only [τ_δ] at hT
    linarith
  have hs_mem : s ∈ Icc 0 ((n + 1 : ℕ) : ℝ) := ⟨hs.1, hs.2.trans hTn_ge.le⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 ((n + 1 : ℕ) : ℝ) := ⟨le_rfl, by positivity⟩
  have hlam_bound : fbmHolderConst B ((n + 1 : ℕ) : ℝ) lam ω ≤
      ((n + 1 : ℕ) : ℝ) ^ (H - lam + δ) :=
    lt_of_not_ge hn_notMem |>.le
  have hs_rpow : |s - 0| ^ lam ≤ ((n + 1 : ℕ) : ℝ) ^ lam := by
    rw [sub_zero, abs_of_nonneg hs.1]
    exact Real.rpow_le_rpow hs.1 hs_mem.2 hlam₀.le
  have hTn_le_twoT : ((n + 1 : ℕ) : ℝ) ≤ 2 * T := by
    have hn_le : (n : ℝ) ≤ T := Nat.floor_le (zero_le_one.trans hT_gt_one.le)
    push_cast; linarith
  calc |B s.toNNReal ω|
      = |B s.toNNReal ω - B (0 : ℝ).toNNReal ω| := by simp [hB0]
    _ ≤ fbmHolderConst B ((n + 1 : ℕ) : ℝ) lam ω * |s - 0| ^ lam := hhold n s hs_mem 0 h0_mem
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ (H - lam + δ) * ((n + 1 : ℕ) : ℝ) ^ lam :=
        mul_le_mul hlam_bound hs_rpow (by positivity) (by positivity)
    _ = ((n + 1 : ℕ) : ℝ) ^ (H + δ) := by
        rw [← Real.rpow_add (by positivity), show H - lam + δ + lam = H + δ by ring]
    _ ≤ (2 * T) ^ (H + δ) := Real.rpow_le_rpow (by positivity) hTn_le_twoT (by positivity)
    _ = ξ ω * T ^ (H + δ) := Real.mul_rpow zero_le_two (by positivity)

/-- **Polynomial growth envelope of fractional Brownian motion** (Theorem 4.2): for any fractional
Brownian motion `B` with Hurst index `0 < H` and any `δ > 0`, almost surely there exist `τ_δ > 0`
and `ξ > 0` such that `|B(s)| ≤ ξ T^{H + δ}` for all `T > τ_δ` and all `s ∈ [0, T]`. -/
theorem ae_eventually_sup_abs_le_rpow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H δ : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH : 0 < H) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∃ τ_δ > 0, ∃ ξ > 0, ∀ T > τ_δ, ∀ s ∈ Icc 0 T,
      |B s.toNNReal ω| ≤ ξ * T ^ (H + δ) := by
  obtain ⟨τ_δ, ξ, _, _, hτ, hξ, hae⟩ := exists_aemeasurable_sup_abs_le_rpow hB hH hδ
  filter_upwards [hae] with ω hω
  exact ⟨τ_δ ω, hτ ω, ξ ω, hξ ω, hω⟩

end Papers.arxiv_2305_15205
