/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristina Topalova, Nadia Zlateva,
   "Perturbation Method in Orlicz Sequence Spaces", arXiv:2304.11647v1,
   https://arxiv.org/abs/2304.11647, DOI: https://doi.org/10.1007/s11228-024-00715-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11647.AbstractPerturbation
public import Papers.arxiv_2304_11647.OrliczDelta2
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.FenchelRockafellar

/-!
# Perturbation Method and Variational Principles in Orlicz Sequence Spaces

This module formalizes Section 4 of H. Topalova and N. Zlateva, *Perturbation Method in Orlicz
Sequence Spaces* (`arXiv:2304.11647v1`), under standard Lean axioms, together with the Tikhonov
well-posedness bridge for the extended Orlicz modular from Section 3. Under `Δ₂` at zero, we
establish closed-ball Lipschitz estimates for `ℓ_∞`-weighted modular perturbations
`g_a(x) = ∑' n, a_n M(|x_n|)`, equip `𝒫 = {g_a | a ∈ ℓ_∞⁺}` with the `ℓ_∞` norm as a concrete
perturbation space on bounded subsets of `ℓ_M`, and prove the additive, subtractive, and weak
Stegall variational principles on `ℓ_M`.

## Main declarations

* `Papers.arxiv_2304_11647.delta2AtZero_iff_isTikhonovWellPosed_eSigma`: equivalence between
  `M.Delta2AtZero` and global Tikhonov well-posedness of `eSigma M` on `OrliczSeqSpace M`.
* `Papers.arxiv_2304_11647.ballSupSigma`, `Papers.arxiv_2304_11647.diamSublevelSigma`,
  `Papers.arxiv_2304_11647.tendsto_diamSublevelSigma_zero`: closed-ball modular supremum `ν(t)`
  and sublevel diameter `φ(t)` with monotonicity, positivity, and vanishing limit at `0⁺`.
* `Papers.arxiv_2304_11647.weightedSigma`,
  `Papers.arxiv_2304_11647.summable_weighted_M_abs`,
  `Papers.arxiv_2304_11647.convexOn_weightedSigma`,
  `Papers.arxiv_2304_11647.weightedSigma_injective`,
  `Papers.arxiv_2304_11647.weightedSigma_add_smul_basisVec_sub`,
  `Papers.arxiv_2304_11647.weightedSigma_symmSecondDiff_basisVec`: weighted modular `g_a`,
  linearity in `a`, convexity, injectivity, and coordinate-direction first and symmetric second
  differences.
* `Papers.arxiv_2304_11647.abs_weightedSigma_le_norm_mul_ballSupSigma`,
  `Papers.arxiv_2304_11647.csSup_abs_weightedSigma_closedBall_le`,
  `Papers.arxiv_2304_11647.abs_weightedSigma_sub_le_of_nonneg`,
  `Papers.arxiv_2304_11647.abs_weightedSigma_sub_le`,
  `Papers.arxiv_2304_11647.lipschitzOnWith_weightedSigma_closedBall`,
  `Papers.arxiv_2304_11647.continuous_weightedSigma`: closed-ball bounds, Lipschitz continuity,
  and global continuity of `g_a`.
* `Papers.arxiv_2304_11647.orliczPerturbationCone`,
  `Papers.arxiv_2304_11647.weightedSigmaSpanLinearEquiv`,
  `Papers.arxiv_2304_11647.exists_peaking_weightedSigma`,
  `Papers.arxiv_2304_11647.orliczPerturbationSpace`,
  `Papers.arxiv_2304_11647.exists_lt_and_isWPMC_orlicz`: cone `𝒫`, linear isomorphism with
  `ℓ_∞`, `PerturbationSpace` on bounded sets, and `wpmc` theorem.
* `Papers.arxiv_2304_11647.exists_lt_and_min_add_weightedSigma`,
  `Papers.arxiv_2304_11647.exists_lt_and_forall_le_add_weightedSigma`,
  `Papers.arxiv_2304_11647.exists_Icc_and_min_sub_weightedSigma`,
  `Papers.arxiv_2304_11647.exists_Icc_and_forall_le_sub_weightedSigma`: additive and
  bounded-domain subtractive Orlicz variational principles on `ℓ_M`.
* `Papers.arxiv_2304_11647.exists_subgradient_weightedSigma_and_min_sub_dual`,
  `Papers.arxiv_2304_11647.exists_lt_and_min_sub_dual_of_delta2AtZero`: weak Stegall supporting
  functional consequence via continuous linear subgradients of `g_a`.

## Source correspondence

Corresponds to Section 4 (`\label{sec:main}`, lines 417–568) and Lemma 3.1 of `main.tex`
(`arXiv:2304.11647v1`):
* Lemma 3.1: `delta2AtZero_iff_isTikhonovWellPosed_eSigma`.
* Equations `(4.1)` and `(4.2)`: `ballSupSigma`,
  `diamSublevelSigma`, `tendsto_diamSublevelSigma_zero`.
* Weighted modular `g_a` (lines 432–436): `weightedSigma`, `weightedSigma_one_left`,
  `convexOn_weightedSigma`.
* Lemma 4.1:
  `abs_weightedSigma_le_norm_mul_ballSupSigma`, `csSup_abs_weightedSigma_closedBall_le`,
  `abs_weightedSigma_sub_le_of_nonneg`, `abs_weightedSigma_sub_le`,
  `lipschitzOnWith_weightedSigma_closedBall`, `continuous_weightedSigma`.
* Cone `𝒫` and Lemma 4.2: `orliczPerturbationCone`,
  `weightedSigmaSpanLinearEquiv`, `exists_peaking_weightedSigma`, `orliczPerturbationSpace`,
  `exists_lt_and_isWPMC_orlicz`.
* Theorem 4.3: `exists_lt_and_min_add_weightedSigma`,
  `exists_lt_and_forall_le_add_weightedSigma`.
* Theorem 4.4: `exists_Icc_and_min_sub_weightedSigma`,
  `exists_Icc_and_forall_le_sub_weightedSigma`.
* Weak Stegall remark (lines 563–566): `exists_subgradient_weightedSigma_and_min_sub_dual`,
  `exists_lt_and_min_sub_dual_of_delta2AtZero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_11647

open Filter Set Topology PaperLib
open scoped ENNReal NNReal Pointwise

/-! ### Tikhonov Well-Posedness Bridge, Ball Supremum, and Sublevel Diameter -/

section BallSupAndSublevelDiam

private lemma eSigma_eq_zero_iff {M : MusielakOrliczSeq.OrliczFun} {x : OrliczSeqSpace M} :
    eSigma M x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ DFunLike.ext x 0 fun n ↦ ?_, ?_⟩
  · have hn := (le_tsum (fun k : ℕ ↦ ENNReal.ofReal (M |x k|)) n).trans_eq
      (eSigma_eq_tsum M x ▸ h0)
    have hMn := le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hn))
      (M.nonneg (abs_nonneg (x n)))
    exact abs_eq_zero.mp ((M.eq_zero_iff (abs_nonneg (x n))).mp hMn)
  · rintro rfl; have hcoe : ((0 : OrliczSeqSpace M) : ℕ → ℝ) = 0 := rfl; simp [hcoe]

/-- Equivalence between `M.Delta2AtZero` and global Tikhonov well-posedness of `eSigma M` on
`OrliczSeqSpace M`. -/
theorem delta2AtZero_iff_isTikhonovWellPosed_eSigma (M : MusielakOrliczSeq.OrliczFun) :
    M.Delta2AtZero ↔
      IsTikhonovWellPosed (fun x : OrliczSeqSpace M ↦ (eSigma M x : EReal)) Set.univ := by
  let F : OrliczSeqSpace M → EReal := fun x ↦ (eSigma M x : EReal)
  have hF0 : F 0 = 0 := by have hcoe : ((0 : OrliczSeqSpace M) : ℕ → ℝ) = 0 := rfl; simp [F, hcoe]
  have hF_nn : ∀ x : OrliczSeqSpace M, (0 : EReal) ≤ F x :=
    fun x ↦ EReal.coe_ennreal_nonneg (eSigma M x)
  have hsInf : sInf (F '' Set.univ) = (0 : EReal) :=
    le_antisymm ((sInf_le (mem_image_of_mem F (mem_univ 0))).trans_eq hF0)
      (le_sInf fun _ ⟨x, _, h⟩ ↦ h ▸ hF_nn x)
  have harg0 : epsArgmin F Set.univ 0 = {(0 : OrliczSeqSpace M)} := by
    ext x; rw [mem_epsArgmin_iff, hsInf, EReal.coe_zero, add_zero, mem_singleton_iff]
    refine ⟨fun ⟨_, hle⟩ ↦ eSigma_eq_zero_iff.mp ?_, fun hx ↦ ⟨mem_univ x, by simp [hx, hF0]⟩⟩
    simpa only [F, EReal.coe_ennreal_eq_zero] using le_antisymm hle (hF_nn x)
  rw [delta2AtZero_iff_tendsto_norm_zero_of_tendsto_eSigma_zero, isTikhonovWellPosed_iff]
  refine ⟨fun hstrong ↦ ⟨⟨0, by simpa using hsInf⟩, 0, mem_univ 0, harg0, fun x _ hfx ↦ ?_⟩, ?_⟩
  · rw [hsInf] at hfx
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <| hstrong x <|
      EReal.tendsto_coe_ennreal.mp (by simpa only [F, EReal.coe_ennreal_zero] using hfx)
  · rintro ⟨-, x₀, -, hx₀_eq, hseq⟩ x hesig
    rcases singleton_eq_singleton_iff.mp (harg0.symm.trans hx₀_eq) with rfl
    have hfx : Tendsto (fun n ↦ F (x n)) atTop (𝓝 (sInf (F '' Set.univ))) := by
      rw [hsInf, ← EReal.coe_ennreal_zero]; exact EReal.tendsto_coe_ennreal.mpr hesig
    exact tendsto_zero_iff_norm_tendsto_zero.mp (hseq x (fun n ↦ mem_univ (x n)) hfx)

/-- The supremum `ν(t) = sup {σ_M(x) | ‖x‖ ≤ t}` of `sigma M` over `Metric.closedBall 0 t`. -/
noncomputable def ballSupSigma (M : MusielakOrliczSeq.OrliczFun) (t : ℝ) : ℝ :=
  sSup ((fun x : OrliczSeqSpace M ↦ sigma M x) '' Metric.closedBall 0 t)
theorem ballSupSigma_def (M : MusielakOrliczSeq.OrliczFun) (t : ℝ) :
    ballSupSigma M t = sSup ((fun x : OrliczSeqSpace M ↦ sigma M x) '' Metric.closedBall 0 t) := rfl
@[simp] theorem ballSupSigma_zero (M : MusielakOrliczSeq.OrliczFun) : ballSupSigma M 0 = 0 := by
  have hcoe : ((0 : OrliczSeqSpace M) : ℕ → ℝ) = 0 := rfl; simp [ballSupSigma_def, hcoe]

section ImplicitBallSup
variable {M : MusielakOrliczSeq.OrliczFun}
/-- Under `M.Delta2AtZero`, `sigma M x ≤ ballSupSigma M t` whenever `‖x‖ ≤ t`. -/
theorem sigma_le_ballSupSigma (hM : M.Delta2AtZero) {x : OrliczSeqSpace M} {t : ℝ} (hx : ‖x‖ ≤ t) :
    sigma M x ≤ ballSupSigma M t :=
  le_csSup (bddAbove_sigma_closedBall hM t) (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hx))
/-- Under `M.Delta2AtZero`, `ballSupSigma M t` is nonnegative for every `t ≥ 0`. -/
theorem ballSupSigma_nonneg (hM : M.Delta2AtZero) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ballSupSigma M t := by
  have h0 : sigma M (0 : OrliczSeqSpace M) = 0 := by
    have hcoe : ((0 : OrliczSeqSpace M) : ℕ → ℝ) = 0 := rfl; simp [hcoe]
  exact h0 ▸ sigma_le_ballSupSigma hM (x := 0) (by simpa using ht)
/-- Under `M.Delta2AtZero`, `ballSupSigma M` is monotone on `[0, ∞)`. -/
theorem ballSupSigma_mono (hM : M.Delta2AtZero) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    ballSupSigma M t₁ ≤ ballSupSigma M t₂ :=
  csSup_le_csSup (bddAbove_sigma_closedBall hM t₂) ((Metric.nonempty_closedBall.mpr ht₁).image _)
    (image_mono (Metric.closedBall_subset_closedBall hle))
/-- Under `M.Delta2AtZero`, `ballSupSigma M t` is strictly positive for every `t > 0`. -/
theorem ballSupSigma_pos (hM : M.Delta2AtZero) {t : ℝ} (ht : 0 < t) : 0 < ballSupSigma M t := by
  have he0_pos : 0 < ‖basisVec M 0‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h1 := congrArg (fun v ↦ v 0) h0; simp at h1
  set c : ℝ := t / ‖basisVec M 0‖
  have hc_pos : 0 < c := div_pos ht he0_pos
  set x : OrliczSeqSpace M := c • basisVec M 0
  have hx_norm : ‖x‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ t he0_pos.ne']
  have hx0 : |x 0| = c := by simp [x, MusielakOrliczSeq.LargeModularSeq.coe_smul, abs_of_pos hc_pos]
  exact ((hx0 ▸ M.pos_of_pos hc_pos).trans_le
    (sigma_def M x ▸ (summable_M_abs_of_delta2AtZero hM x).le_tsum 0
      fun k _ ↦ M.nonneg (abs_nonneg (x k)))).trans_le (sigma_le_ballSupSigma hM hx_norm)

end ImplicitBallSup

/-- The diameter `φ(t) = diam Ω_σ(t)` of the `t`-argmin level set of `sigma M` on `ℓ_M`. -/
noncomputable def diamSublevelSigma (M : MusielakOrliczSeq.OrliczFun) (t : ℝ) : ℝ :=
  Metric.diam (epsArgmin (fun x : OrliczSeqSpace M ↦ (sigma M x : EReal)) Set.univ t)
theorem diamSublevelSigma_def (M : MusielakOrliczSeq.OrliczFun) (t : ℝ) :
    diamSublevelSigma M t =
      Metric.diam (epsArgmin (fun x : OrliczSeqSpace M ↦ (sigma M x : EReal)) Set.univ t) := rfl
/-- Global `t`-argmin level sets of `(sigma M x : EReal)` coincide with `{x | sigma M x ≤ t}`. -/
theorem epsArgmin_coe_sigma_univ (M : MusielakOrliczSeq.OrliczFun) (t : ℝ) :
    epsArgmin (fun x : OrliczSeqSpace M ↦ (sigma M x : EReal)) Set.univ t =
      {x : OrliczSeqSpace M | sigma M x ≤ t} := by
  have hsInf : sInf ((fun x : OrliczSeqSpace M ↦ (sigma M x : EReal)) '' Set.univ) = 0 := by
    refine le_antisymm ?_ (le_sInf fun _ ⟨x, _, h⟩ ↦ h ▸ EReal.coe_nonneg.mpr (sigma_nonneg M x))
    refine (sInf_le (mem_image_of_mem _ (mem_univ (0 : OrliczSeqSpace M)))).trans_eq ?_
    have hcoe : ((0 : OrliczSeqSpace M) : ℕ → ℝ) = 0 := rfl; simp [hcoe]
  ext x; rw [mem_epsArgmin_iff, hsInf, zero_add]; simp
/-- Agreement of `diamSublevelSigma M t` with `Metric.diam {x | sigma M x ≤ t}`. -/
theorem diamSublevelSigma_eq_diam_sublevel (M : MusielakOrliczSeq.OrliczFun) (t : ℝ) :
    diamSublevelSigma M t = Metric.diam {x : OrliczSeqSpace M | sigma M x ≤ t} := by
  rw [diamSublevelSigma_def, epsArgmin_coe_sigma_univ]
/-- Under `M.Delta2AtZero`, `diamSublevelSigma M t → 0` as `t → 0⁺`. -/
theorem tendsto_diamSublevelSigma_zero {M : MusielakOrliczSeq.OrliczFun} (hM : M.Delta2AtZero) :
    Tendsto (diamSublevelSigma M) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_diam_sigma_sublevel_zero hM).congr fun t ↦ (diamSublevelSigma_eq_diam_sublevel M t).symm
end BallSupAndSublevelDiam

/-! ### `ℓ_∞`-Weighted Modular Perturbations `g_a` -/

section WeightedSigma

/-- The `ℓ_∞`-weighted Orlicz modular functional `g_a(x) = ∑' n, a_n * M |x_n|` on `ℓ_M`. -/
noncomputable def weightedSigma (M : MusielakOrliczSeq.OrliczFun)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (x : OrliczSeqSpace M) : ℝ := ∑' n : ℕ, a n * M |x n|
theorem weightedSigma_def (M : MusielakOrliczSeq.OrliczFun)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (x : OrliczSeqSpace M) :
    weightedSigma M a x = ∑' n : ℕ, a n * M |x n| := rfl
/-- Under `M.Delta2AtZero`, `n ↦ a n * M |x n|` is summable for all `a ∈ ℓ_∞` and `x ∈ ℓ_M`. -/
theorem summable_weighted_M_abs {M : MusielakOrliczSeq.OrliczFun} (hM : M.Delta2AtZero)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (x : OrliczSeqSpace M) :
    Summable fun n : ℕ ↦ a n * M |x n| := by
  refine Summable.of_norm_bounded ((summable_M_abs_of_delta2AtZero hM x).mul_left ‖a‖) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.nonneg (abs_nonneg (x n)))]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a n)
    (M.nonneg (abs_nonneg (x n)))
@[simp] theorem weightedSigma_zero_left (M : MusielakOrliczSeq.OrliczFun) (x : OrliczSeqSpace M) :
    weightedSigma M 0 x = 0 := by simp [weightedSigma_def]
@[simp] theorem weightedSigma_zero_right (M : MusielakOrliczSeq.OrliczFun)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) : weightedSigma M a 0 = 0 := by simp [weightedSigma_def]
@[simp] theorem weightedSigma_neg_right (M : MusielakOrliczSeq.OrliczFun)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (x : OrliczSeqSpace M) :
    weightedSigma M a (-x) = weightedSigma M a x := by
  simp [weightedSigma_def, MusielakOrliczSeq.LargeModularSeq.coe_neg]
@[simp] theorem weightedSigma_one_left (M : MusielakOrliczSeq.OrliczFun) (x : OrliczSeqSpace M) :
    weightedSigma M 1 x = sigma M x := by
  have hone : ∀ n : ℕ, (1 : lp (fun _ : ℕ ↦ ℝ) ⊤) n = 1 := fun _ ↦ rfl
  simp [weightedSigma_def, sigma_def, hone]
/-- Under `M.Delta2AtZero`, `weightedSigma M` is additive in the weight sequence `a`. -/
theorem weightedSigma_add_left {M : MusielakOrliczSeq.OrliczFun} (hM : M.Delta2AtZero)
    (a b : lp (fun _ : ℕ ↦ ℝ) ⊤) (x : OrliczSeqSpace M) :
    weightedSigma M (a + b) x = weightedSigma M a x + weightedSigma M b x := by
  rw [weightedSigma_def, weightedSigma_def, weightedSigma_def,
    ← (summable_weighted_M_abs hM a x).tsum_add (summable_weighted_M_abs hM b x)]
  exact tsum_congr fun n ↦ by simp [add_mul]
/-- `weightedSigma M` commutes with negation of the weight sequence `a`. -/
theorem weightedSigma_neg_left (M : MusielakOrliczSeq.OrliczFun)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (x : OrliczSeqSpace M) :
    weightedSigma M (-a) x = -weightedSigma M a x := by
  rw [weightedSigma_def, weightedSigma_def, ← tsum_neg]; exact tsum_congr fun n ↦ by simp
/-- Under `M.Delta2AtZero`, `weightedSigma M` respects subtraction in the weight sequence `a`. -/
theorem weightedSigma_sub_left {M : MusielakOrliczSeq.OrliczFun} (hM : M.Delta2AtZero)
    (a b : lp (fun _ : ℕ ↦ ℝ) ⊤) (x : OrliczSeqSpace M) :
    weightedSigma M (a - b) x = weightedSigma M a x - weightedSigma M b x := by
  rw [sub_eq_add_neg, weightedSigma_add_left hM, weightedSigma_neg_left, sub_eq_add_neg]
/-- `weightedSigma M` is homogeneous in the weight sequence `a`. -/
theorem weightedSigma_smul_left (M : MusielakOrliczSeq.OrliczFun)
    (c : ℝ) (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (x : OrliczSeqSpace M) :
    weightedSigma M (c • a) x = c * weightedSigma M a x := by
  rw [weightedSigma_def, weightedSigma_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by simp [mul_assoc]
@[simp] theorem weightedSigma_basisVec (M : MusielakOrliczSeq.OrliczFun)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (n : ℕ) : weightedSigma M a (basisVec M n) = a n * M 1 := by
  rw [weightedSigma_def, tsum_eq_single n]; · simp
  · intro k hk; simp [hk]
/-- Injectivity of `a ↦ weightedSigma M a` on `lp (fun _ : ℕ ↦ ℝ) ⊤`. -/
theorem weightedSigma_injective (M : MusielakOrliczSeq.OrliczFun) :
    Function.Injective (weightedSigma M) := fun _ _ hab ↦
  lp.ext <| funext fun n ↦ mul_right_cancel₀ (M.pos_of_pos zero_lt_one).ne' <| by
    simpa only [weightedSigma_basisVec] using congrFun hab (basisVec M n)

section ImplicitWeightedSigma
variable {M : MusielakOrliczSeq.OrliczFun}
/-- Nonnegativity of `weightedSigma M a x` for nonnegative weight sequences `a`. -/
theorem weightedSigma_nonneg {a : lp (fun _ : ℕ ↦ ℝ) ⊤} (ha : ∀ n : ℕ, 0 ≤ a n)
    (x : OrliczSeqSpace M) : 0 ≤ weightedSigma M a x :=
  tsum_nonneg fun n ↦ mul_nonneg (ha n) (M.nonneg (abs_nonneg (x n)))
/-- Under `M.Delta2AtZero`, `weightedSigma M a x ≤ sigma M x` whenever `a n ≤ 1` for all `n`. -/
theorem weightedSigma_le_sigma_of_le_one (hM : M.Delta2AtZero) {a : lp (fun _ : ℕ ↦ ℝ) ⊤}
    (ha1 : ∀ n : ℕ, a n ≤ 1) (x : OrliczSeqSpace M) : weightedSigma M a x ≤ sigma M x :=
  (summable_weighted_M_abs hM a x).tsum_le_tsum
    (fun n ↦ mul_le_of_le_one_left (M.nonneg (abs_nonneg (x n))) (ha1 n))
    (summable_M_abs_of_delta2AtZero hM x)

/-- Under `M.Delta2AtZero`, `weightedSigma M a` is convex on `OrliczSeqSpace M` for `a ≥ 0`. -/
theorem convexOn_weightedSigma (hM : M.Delta2AtZero) {a : lp (fun _ : ℕ ↦ ℝ) ⊤}
    (ha : ∀ n : ℕ, 0 ≤ a n) : ConvexOn ℝ Set.univ (weightedSigma M a) := by
  refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
  have hx := summable_weighted_M_abs hM a x
  have hy := summable_weighted_M_abs hM a y
  refine ((summable_weighted_M_abs hM a _).tsum_le_tsum (fun n ↦ ?_)
    ((hx.mul_left t).add (hy.mul_left s))).trans_eq ?_
  · have htri : |(t • x + s • y) n| ≤ t * |x n| + s * |y n| := by
      simpa [MusielakOrliczSeq.LargeModularSeq.coe_add, MusielakOrliczSeq.LargeModularSeq.coe_smul,
        abs_mul, abs_of_nonneg ht, abs_of_nonneg hs] using abs_add_le (t * x n) (s * y n)
    have hnn : 0 ≤ t * |x n| + s * |y n| := by positivity
    linarith [mul_le_mul_of_nonneg_left ((M.monotoneOn (abs_nonneg _) hnn htri).trans
      (M.convex_comb_le ht hs hts (abs_nonneg _) (abs_nonneg _))) (ha n)]
  · rw [(hx.mul_left t).tsum_add (hy.mul_left s), tsum_mul_left, tsum_mul_left, weightedSigma_def,
      weightedSigma_def]
    simp only [smul_eq_mul]

/-- Under `M.Delta2AtZero`, perturbing `x` along `basisVec M n` changes `weightedSigma M a` only in
the `n`-th coordinate. -/
theorem weightedSigma_add_smul_basisVec_sub (hM : M.Delta2AtZero) (a : lp (fun _ : ℕ ↦ ℝ) ⊤)
    (x : OrliczSeqSpace M) (t : ℝ) (n : ℕ) :
    weightedSigma M a (x + t • basisVec M n) - weightedSigma M a x =
      a n * (M |x n + t| - M |x n|) := by
  rw [weightedSigma_def, weightedSigma_def,
    ← (summable_weighted_M_abs hM a _).tsum_sub (summable_weighted_M_abs hM a x),
    tsum_eq_single n]
  · simp only [MusielakOrliczSeq.LargeModularSeq.coe_add,
      MusielakOrliczSeq.LargeModularSeq.coe_smul, basisVec_apply, ↓reduceIte, mul_one]; ring
  · intro k hk; simp [MusielakOrliczSeq.LargeModularSeq.coe_add,
      MusielakOrliczSeq.LargeModularSeq.coe_smul, hk]

/-- Under `M.Delta2AtZero`, the symmetric second difference of `weightedSigma M a` along
`t • basisVec M n` equals `a n * (M |x n + t| + M |x n - t| - 2 * M |x n|)`. -/
theorem weightedSigma_symmSecondDiff_basisVec (hM : M.Delta2AtZero) (a : lp (fun _ : ℕ ↦ ℝ) ⊤)
    (x : OrliczSeqSpace M) (t : ℝ) (n : ℕ) :
    weightedSigma M a (x + t • basisVec M n) + weightedSigma M a (x - t • basisVec M n) -
        2 * weightedSigma M a x = a n * (M |x n + t| + M |x n - t| - 2 * M |x n|) := by
  have h1 := weightedSigma_add_smul_basisVec_sub hM a x t n
  have h2 := weightedSigma_add_smul_basisVec_sub hM a x (-t) n
  have hsub : x + (-t) • basisVec M n = x - t • basisVec M n := by rw [neg_smul, ← sub_eq_add_neg]
  rw [hsub, ← sub_eq_add_neg (x n) t] at h2; linarith

end ImplicitWeightedSigma
end WeightedSigma

/-! ### Boundedness, Lipschitz Estimates, and Continuity of `g_a` -/

section LipschitzBounds
variable {M : MusielakOrliczSeq.OrliczFun}

private lemma norm_max_zero_apply_le (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (n : ℕ) :
    ‖max (a n) 0‖ ≤ ‖a‖ := by
  rw [Real.norm_of_nonneg (le_max_right (a n) 0)]
  exact max_le ((le_abs_self (a n)).trans
    (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a n))
    (norm_nonneg a)
private noncomputable def posPartLp (a : lp (fun _ : ℕ ↦ ℝ) ⊤) : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨(fun n : ℕ ↦ max (a n) 0 : PreLp fun _ : ℕ ↦ ℝ),
    memℓp_infty_iff.mpr ⟨‖a‖, fun _ ⟨n, h⟩ ↦ h ▸ norm_max_zero_apply_le a n⟩⟩
private lemma posPartLp_nonneg (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (n : ℕ) : 0 ≤ posPartLp a n :=
  le_max_right (a n) 0
private lemma norm_posPartLp_le (a : lp (fun _ : ℕ ↦ ℝ) ⊤) : ‖posPartLp a‖ ≤ ‖a‖ :=
  lp.norm_le_of_forall_le (norm_nonneg a) (norm_max_zero_apply_le a)
private lemma eq_posPartLp_sub (a : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    a = posPartLp a - posPartLp (-a) := by
  refine lp.ext (funext fun n ↦ ?_); change a n = max (a n) 0 - max (-a n) 0
  rcases le_or_gt 0 (a n) with ha | ha
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), sub_zero]
  · rw [max_eq_right ha.le, max_eq_left (neg_nonneg.mpr ha.le), zero_sub, neg_neg]

/-- Under `M.Delta2AtZero`, `|weightedSigma M a x| ≤ ‖a‖ * ballSupSigma M K` on `closedBall 0 K`. -/
theorem abs_weightedSigma_le_norm_mul_ballSupSigma (hM : M.Delta2AtZero)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) {K : ℝ} {x : OrliczSeqSpace M} (hx : x ∈ Metric.closedBall 0 K) :
    |weightedSigma M a x| ≤ ‖a‖ * ballSupSigma M K := by
  have hsum := summable_weighted_M_abs hM a x
  calc
    |weightedSigma M a x| ≤ ∑' n : ℕ, ‖a n * M |x n|‖ := by
        rw [weightedSigma_def, ← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, ‖a‖ * M |x n| := hsum.norm.tsum_le_tsum (fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.nonneg (abs_nonneg (x n)))]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a n)
          (M.nonneg (abs_nonneg (x n)))) ((summable_M_abs_of_delta2AtZero hM x).mul_left ‖a‖)
    _ = ‖a‖ * sigma M x := by rw [tsum_mul_left, sigma_def]
    _ ≤ ‖a‖ * ballSupSigma M K := mul_le_mul_of_nonneg_left
        (sigma_le_ballSupSigma hM (mem_closedBall_zero_iff.mp hx)) (norm_nonneg a)

/-- Supremum form of the closed-ball bound for `K ≥ 0`. -/
theorem csSup_abs_weightedSigma_closedBall_le (hM : M.Delta2AtZero)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) {K : ℝ} (hK : 0 ≤ K) :
    sSup ((fun x : OrliczSeqSpace M ↦ |weightedSigma M a x|) '' Metric.closedBall 0 K) ≤
      ‖a‖ * ballSupSigma M K :=
  csSup_le ((Metric.nonempty_closedBall.mpr hK).image _) fun _ ⟨_, hx, h⟩ ↦
    h ▸ abs_weightedSigma_le_norm_mul_ballSupSigma hM a hx

/-- Positive-cone closed-ball Lipschitz estimate with factor `1` when `a ≥ 0` coordinatewise. -/
theorem abs_weightedSigma_sub_le_of_nonneg (hM : M.Delta2AtZero) {a : lp (fun _ : ℕ ↦ ℝ) ⊤}
    (ha : ∀ n : ℕ, 0 ≤ a n) {K : ℝ} {x y : OrliczSeqSpace M}
    (hx : x ∈ Metric.closedBall 0 K) (hy : y ∈ Metric.closedBall 0 K) :
    |weightedSigma M a x - weightedSigma M a y| ≤ ‖a‖ * ballSupSigma M (K + 1) * ‖x - y‖ := by
  have hK_nn : 0 ≤ K := (norm_nonneg x).trans (mem_closedBall_zero_iff.mp hx)
  set B : ℝ := ‖a‖ * ballSupSigma M (K + 1)
  have hB_nn : 0 ≤ B := mul_nonneg (norm_nonneg a) (ballSupSigma_nonneg hM (by linarith))
  have hconv := convexOn_weightedSigma hM ha
  have hone : ∀ u v : OrliczSeqSpace M, u ∈ Metric.closedBall 0 K → v ∈ Metric.closedBall 0 K →
      weightedSigma M a v - weightedSigma M a u ≤ B * ‖v - u‖ := by
    intro u v hu hv
    have huK : ‖u‖ ≤ K := mem_closedBall_zero_iff.mp hu
    have hvK : ‖v‖ ≤ K := mem_closedBall_zero_iff.mp hv
    set d : ℝ := ‖v - u‖ with hd_def
    rcases eq_or_lt_of_le (norm_nonneg (v - u)) with hd0 | hd_pos
    · rw [sub_eq_zero.mp (norm_eq_zero.mp hd0.symm), sub_self]
      exact mul_nonneg hB_nn (norm_nonneg _)
    · rcases le_or_gt d 1 with hd1 | hd1
      · set z : OrliczSeqSpace M := u + d⁻¹ • (v - u)
        have hd_ne : d ≠ 0 := (hd_def ▸ hd_pos).ne'
        have hz_ball : z ∈ Metric.closedBall 0 (K + 1) := by
          rw [mem_closedBall_zero_iff]
          have h1 : ‖d⁻¹ • (v - u)‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← hd_def,
              inv_mul_cancel₀ hd_ne]
          linarith [norm_add_le u (d⁻¹ • (v - u))]
        have hv_eq : (1 - d) • u + d • z = v := DFunLike.ext _ _ fun n ↦ by
          simp only [z, MusielakOrliczSeq.LargeModularSeq.coe_add,
            MusielakOrliczSeq.LargeModularSeq.coe_smul, MusielakOrliczSeq.LargeModularSeq.coe_sub]
          field_simp [hd_ne]; ring
        have hcomb := hconv.2 (mem_univ u) (mem_univ z) (sub_nonneg.mpr hd1)
          (hd_def ▸ hd_pos.le) (sub_add_cancel 1 d)
        rw [hv_eq] at hcomb; simp only [smul_eq_mul] at hcomb
        have hz_le := (le_abs_self _).trans
          (abs_weightedSigma_le_norm_mul_ballSupSigma hM a hz_ball)
        have hstep : weightedSigma M a v - weightedSigma M a u ≤
            d * (weightedSigma M a z - weightedSigma M a u) := by linarith
        exact hstep.trans ((mul_le_mul_of_nonneg_left
          (by linarith [weightedSigma_nonneg ha u]) (hd_def ▸ hd_pos.le)).trans_eq (mul_comm d B))
      · have hv_le : weightedSigma M a v ≤ B :=
          (le_abs_self _).trans (abs_weightedSigma_le_norm_mul_ballSupSigma hM a
            (mem_closedBall_zero_iff.mpr (by linarith)))
        exact (sub_le_self _ (weightedSigma_nonneg ha u)).trans
          (hv_le.trans (le_mul_of_one_le_right hB_nn hd1.le))
  exact abs_sub_le_iff.mpr ⟨hone y x hy hx, (hone x y hx hy).trans_eq (by rw [norm_sub_rev])⟩

/-- Closed-ball Lipschitz estimate for arbitrary `a ∈ ℓ_∞`: under `M.Delta2AtZero`,
`|weightedSigma M a x - weightedSigma M a y| ≤ 2 * ‖a‖ * ballSupSigma M (K + 1) * ‖x - y‖` on
`Metric.closedBall 0 K`. -/
theorem abs_weightedSigma_sub_le (hM : M.Delta2AtZero) (a : lp (fun _ : ℕ ↦ ℝ) ⊤)
    {K : ℝ} {x y : OrliczSeqSpace M}
    (hx : x ∈ Metric.closedBall 0 K) (hy : y ∈ Metric.closedBall 0 K) :
    |weightedSigma M a x - weightedSigma M a y| ≤ 2 * ‖a‖ * ballSupSigma M (K + 1) * ‖x - y‖ := by
  have hK_nn : 0 ≤ K := (norm_nonneg x).trans (mem_closedBall_zero_iff.mp hx)
  have hnu_nn : 0 ≤ ballSupSigma M (K + 1) := ballSupSigma_nonneg hM (by linarith)
  set a₁ := posPartLp a; set a₂ := posPartLp (-a)
  have hdecomp : weightedSigma M a x - weightedSigma M a y =
      (weightedSigma M a₁ x - weightedSigma M a₁ y) -
        (weightedSigma M a₂ x - weightedSigma M a₂ y) := by
    conv_lhs => rw [eq_posPartLp_sub a]
    rw [weightedSigma_sub_left hM, weightedSigma_sub_left hM]; ring
  have hpos := abs_weightedSigma_sub_le_of_nonneg hM (posPartLp_nonneg a) hx hy
  have hneg := abs_weightedSigma_sub_le_of_nonneg hM (posPartLp_nonneg (-a)) hx hy
  have hnp : ‖a₁‖ ≤ ‖a‖ := norm_posPartLp_le a
  have hnn : ‖a₂‖ ≤ ‖a‖ := (norm_posPartLp_le (-a)).trans_eq (norm_neg a)
  have habs : |weightedSigma M a x - weightedSigma M a y| ≤
      (‖a₁‖ + ‖a₂‖) * (ballSupSigma M (K + 1) * ‖x - y‖) := by
    have htri := hdecomp ▸ abs_sub (weightedSigma M a₁ x - weightedSigma M a₁ y)
      (weightedSigma M a₂ x - weightedSigma M a₂ y)
    have hsum : |weightedSigma M a₁ x - weightedSigma M a₁ y| +
        |weightedSigma M a₂ x - weightedSigma M a₂ y| ≤
        ‖a₁‖ * ballSupSigma M (K + 1) * ‖x - y‖ + ‖a₂‖ * ballSupSigma M (K + 1) * ‖x - y‖ :=
      add_le_add hpos hneg
    calc
      |weightedSigma M a x - weightedSigma M a y|
          ≤ |weightedSigma M a₁ x - weightedSigma M a₁ y| +
              |weightedSigma M a₂ x - weightedSigma M a₂ y| := htri
      _ ≤ ‖a₁‖ * ballSupSigma M (K + 1) * ‖x - y‖ +
            ‖a₂‖ * ballSupSigma M (K + 1) * ‖x - y‖ := hsum
      _ = (‖a₁‖ + ‖a₂‖) * (ballSupSigma M (K + 1) * ‖x - y‖) := by ring
  calc
    |weightedSigma M a x - weightedSigma M a y|
        ≤ (‖a₁‖ + ‖a₂‖) * (ballSupSigma M (K + 1) * ‖x - y‖) := habs
    _ ≤ (2 * ‖a‖) * (ballSupSigma M (K + 1) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hnu_nn (norm_nonneg _))
    _ = 2 * ‖a‖ * ballSupSigma M (K + 1) * ‖x - y‖ := by ring

/-- Under `M.Delta2AtZero`, `weightedSigma M a` is `LipschitzOnWith` on `Metric.closedBall 0 K`
(`K ≥ 0`) with Lipschitz constant `2 * ‖a‖ * ballSupSigma M (K + 1)`. -/
theorem lipschitzOnWith_weightedSigma_closedBall (hM : M.Delta2AtZero)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) {K : ℝ} (hK : 0 ≤ K) :
    LipschitzOnWith ⟨2 * ‖a‖ * ballSupSigma M (K + 1),
      mul_nonneg (mul_nonneg zero_le_two (norm_nonneg a)) (ballSupSigma_nonneg hM (by linarith))⟩
      (weightedSigma M a) (Metric.closedBall 0 K) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]; exact abs_weightedSigma_sub_le hM a hx hy

/-- Under `M.Delta2AtZero`, `weightedSigma M a` is globally continuous on `OrliczSeqSpace M`. -/
theorem continuous_weightedSigma (hM : M.Delta2AtZero) (a : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    Continuous (weightedSigma M a) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  refine (lipschitzOnWith_weightedSigma_closedBall hM a (by positivity : 0 ≤ ‖x₀‖ + 1)).continuousOn
    |>.continuousAt (Filter.mem_of_superset (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦ ?_)
  rw [mem_closedBall_zero_iff]
  have hx_lt : ‖x - x₀‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  linarith [show ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ by simpa using norm_add_le x₀ (x - x₀)]

end LipschitzBounds

/-! ### Orlicz Perturbation Cone and Perturbation Space on Bounded Sets -/

section PerturbationSpaceConstruction

variable {M : MusielakOrliczSeq.OrliczFun}

/-- The convex cone `𝒫 = {g_a | a ∈ ℓ_∞⁺}` of nonnegative-weight modular perturbations on `ℓ_M`. -/
noncomputable def orliczPerturbationCone (hM : M.Delta2AtZero) :
    ConvexCone ℝ (OrliczSeqSpace M → ℝ) where
  carrier := {g | ∃ a : lp (fun _ : ℕ ↦ ℝ) ⊤, (∀ n : ℕ, 0 ≤ a n) ∧ g = weightedSigma M a}
  smul_mem' c hc _ := by
    rintro ⟨a, ha, rfl⟩
    exact ⟨c • a, fun n ↦ mul_nonneg hc.le (ha n),
      funext fun x ↦ (weightedSigma_smul_left M c a x).symm⟩
  add_mem' _ := by
    rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun n ↦ add_nonneg (ha n) (hb n),
      funext fun x ↦ (weightedSigma_add_left hM a b x).symm⟩

@[simp, grind =] theorem mem_orliczPerturbationCone_iff {hM : M.Delta2AtZero}
    {g : OrliczSeqSpace M → ℝ} : g ∈ orliczPerturbationCone hM ↔
      ∃ a : lp (fun _ : ℕ ↦ ℝ) ⊤, (∀ n : ℕ, 0 ≤ a n) ∧ g = weightedSigma M a := Iff.rfl
/-- Under `M.Delta2AtZero`, `a ↦ weightedSigma M a` as an `ℝ`-linear map on `ℓ_∞`. -/
noncomputable def weightedSigmaLinearMap (hM : M.Delta2AtZero) :
    lp (fun _ : ℕ ↦ ℝ) ⊤ →ₗ[ℝ] (OrliczSeqSpace M → ℝ) where
  toFun := weightedSigma M
  map_add' a b := funext (weightedSigma_add_left hM a b)
  map_smul' c a := funext (weightedSigma_smul_left M c a)
@[simp] theorem weightedSigmaLinearMap_apply (hM : M.Delta2AtZero)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (x : OrliczSeqSpace M) :
    weightedSigmaLinearMap hM a x = weightedSigma M a x := rfl
/-- The linear span of `orliczPerturbationCone hM` equals `range (weightedSigmaLinearMap hM)`. -/
theorem span_orliczPerturbationCone_eq_range (hM : M.Delta2AtZero) :
    Submodule.span ℝ (orliczPerturbationCone hM : Set (OrliczSeqSpace M → ℝ)) =
      LinearMap.range (weightedSigmaLinearMap hM) := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨a, _, h⟩ ↦ ⟨a, h.symm⟩) ?_
  rintro _ ⟨a, rfl⟩
  have hpos : weightedSigma M (posPartLp a) ∈
      Submodule.span ℝ (orliczPerturbationCone hM : Set (OrliczSeqSpace M → ℝ)) :=
    Submodule.subset_span ⟨posPartLp a, posPartLp_nonneg a, rfl⟩
  have hneg : weightedSigma M (posPartLp (-a)) ∈
      Submodule.span ℝ (orliczPerturbationCone hM : Set (OrliczSeqSpace M → ℝ)) :=
    Submodule.subset_span ⟨posPartLp (-a), posPartLp_nonneg (-a), rfl⟩
  have heq : weightedSigmaLinearMap hM a =
      weightedSigma M (posPartLp a) - weightedSigma M (posPartLp (-a)) := funext fun x ↦ by
    change weightedSigma M a x =
      weightedSigma M (posPartLp a) x - weightedSigma M (posPartLp (-a)) x
    conv_lhs => rw [eq_posPartLp_sub a]
    exact weightedSigma_sub_left hM (posPartLp a) (posPartLp (-a)) x
  exact heq ▸ Submodule.sub_mem _ hpos hneg
@[simp, grind =] theorem mem_span_orliczPerturbationCone_iff {hM : M.Delta2AtZero}
    {g : OrliczSeqSpace M → ℝ} :
    g ∈ Submodule.span ℝ (orliczPerturbationCone hM : Set (OrliczSeqSpace M → ℝ)) ↔
      g ∈ Set.range (weightedSigma M) := by rw [span_orliczPerturbationCone_eq_range]; rfl
/-- Canonical `ℝ`-linear equivalence identifying `Submodule.span ℝ (orliczPerturbationCone hM)`
with `lp (fun _ : ℕ ↦ ℝ) ⊤` via `g_a ↦ a`. -/
noncomputable def weightedSigmaSpanLinearEquiv (hM : M.Delta2AtZero) :
    Submodule.span ℝ (orliczPerturbationCone hM : Set (OrliczSeqSpace M → ℝ)) ≃ₗ[ℝ]
      lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  (LinearEquiv.ofEq _ _ (span_orliczPerturbationCone_eq_range hM)).trans
    (LinearEquiv.ofInjective (weightedSigmaLinearMap hM) (weightedSigma_injective M)).symm
@[simp] theorem weightedSigmaSpanLinearEquiv_symm_coe (hM : M.Delta2AtZero)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    (((weightedSigmaSpanLinearEquiv hM).symm a :
        Submodule.span ℝ (orliczPerturbationCone hM : Set (OrliczSeqSpace M → ℝ))) :
      OrliczSeqSpace M → ℝ) = weightedSigma M a := rfl
@[simp] theorem weightedSigma_weightedSigmaSpanLinearEquiv (hM : M.Delta2AtZero)
    (g : Submodule.span ℝ (orliczPerturbationCone hM : Set (OrliczSeqSpace M → ℝ))) :
    weightedSigma M (weightedSigmaSpanLinearEquiv hM g) = (g : OrliczSeqSpace M → ℝ) :=
  congrArg Subtype.val ((weightedSigmaSpanLinearEquiv hM).symm_apply_apply g)
@[simp] theorem weightedSigmaSpanLinearEquiv_weightedSigma (hM : M.Delta2AtZero)
    (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (ha : weightedSigma M a ∈
      Submodule.span ℝ (orliczPerturbationCone hM : Set (OrliczSeqSpace M → ℝ))) :
    weightedSigmaSpanLinearEquiv hM ⟨weightedSigma M a, ha⟩ = a :=
  weightedSigma_injective M (weightedSigma_weightedSigmaSpanLinearEquiv hM ⟨weightedSigma M a, ha⟩)

private lemma isCompact_closure_image_projN {S : Set (OrliczSeqSpace M)}
    (hS_bdd : Bornology.IsBounded S) (N : ℕ) : IsCompact (closure (projN M N '' S)) := by
  obtain ⟨K, hSK⟩ := hS_bdd.subset_closedBall (0 : OrliczSeqSpace M)
  let V : Submodule ℝ (OrliczSeqSpace M) :=
    LinearMap.range (projN M N : OrliczSeqSpace M →ₗ[ℝ] OrliczSeqSpace M)
  have : FiniteDimensional ℝ V := finiteDimensional_range_projN M N
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hC := (isCompact_closedBall (0 : V) K).image continuous_subtype_val
  refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hC.isClosed)
  rintro _ ⟨z, hzS, rfl⟩; refine ⟨⟨projN M N z, LinearMap.mem_range_self _ z⟩, ?_, rfl⟩
  rw [mem_closedBall_zero_iff]; change ‖projN M N z‖ ≤ K
  exact (norm_projN_le M N z).trans (mem_closedBall_zero_iff.mp (hSK hzS))

/-- Local peaking estimate with controlled `eNetNoncompactness` on bounded subsets of `ℓ_M`. -/
theorem exists_peaking_weightedSigma (hM : M.Delta2AtZero) {S : Set (OrliczSeqSpace M)}
    (hS_bdd : Bornology.IsBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ S, ∃ a : lp (fun _ : ℕ ↦ ℝ) ⊤, (∀ n : ℕ, 0 ≤ a n) ∧ ‖a‖ ≤ ε ∧
      x ∈ epsArgmin (fun y ↦ (weightedSigma M a y : EReal)) S δ ∧
      eNetNoncompactness (epsArgmin (fun y ↦ (weightedSigma M a y : EReal)) S (3 * δ)) ≤
        ENNReal.ofReal ε := by
  obtain ⟨R, hSR⟩ := hS_bdd.subset_closedBall (0 : OrliczSeqSpace M)
  set K : ℝ := max R 1
  have hnuK_pos : 0 < ballSupSigma M K :=
    ballSupSigma_pos hM (zero_lt_one.trans_le (le_max_right R 1))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_diamSublevelSigma_zero hM).eventually (Iio_mem_nhds hε))
  set t₀ : ℝ := r / 2; have ht₀_pos : 0 < t₀ := half_pos hr_pos
  have ht₀_diam : diamSublevelSigma M t₀ < ε := hr_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact half_lt_self hr_pos, ht₀_pos⟩
  set δ : ℝ := ε * t₀ / 4; have hδ_pos : 0 < δ := by positivity
  have h4δ : 4 * δ / ε = t₀ := by dsimp only [δ]; field_simp [hε.ne']
  refine ⟨δ, hδ_pos, fun x hxS ↦ ?_⟩
  have hxK := Metric.closedBall_subset_closedBall (le_max_left R 1) (hSR hxS)
  set θ : ℝ := min (ε / 2) (δ / (4 * ballSupSigma M K))
  have hθ_pos : 0 < θ := lt_min (half_pos hε) (by positivity)
  have hθ_le_ε : θ ≤ ε := (min_le_left _ _).trans (half_lt_self hε).le
  have hθ_nu : θ * ballSupSigma M K < δ / 2 := by
    have hle := mul_le_mul_of_nonneg_right (min_le_right (ε / 2) (δ / (4 * ballSupSigma M K)))
      hnuK_pos.le
    have heq : (δ / (4 * ballSupSigma M K)) * ballSupSigma M K = δ / 4 := by
      field_simp [hnuK_pos.ne']
    linarith
  obtain ⟨N, hN_lt⟩ := ((tendsto_sigma_projComplN_zero hM x).eventually
    (Iio_mem_nhds (show (0 : ℝ) < δ / (2 * ε) by positivity))).exists
  have hε_tail : ε * sigma M (projComplN M N x) < δ / 2 := by
    have hmul := mul_lt_mul_of_pos_left (mem_Iio.mp hN_lt) hε
    have heq : ε * (δ / (2 * ε)) = δ / 2 := by field_simp [hε.ne']
    linarith
  have ha_bnd : ∀ i : ℕ, ‖if i < N then θ else ε‖ ≤ ε := fun i ↦ by
    split_ifs
    · rw [Real.norm_of_nonneg hθ_pos.le]; exact hθ_le_ε
    · rw [Real.norm_of_nonneg hε.le]
  let a_bar : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨(fun i : ℕ ↦ if i < N then θ else ε : PreLp fun _ : ℕ ↦ ℝ),
    memℓp_infty_iff.mpr ⟨ε, fun _ ⟨i, hi⟩ ↦ hi ▸ ha_bnd i⟩⟩
  have ha_nn : ∀ i : ℕ, 0 ≤ a_bar i := fun i ↦ by
    change 0 ≤ if i < N then θ else ε; split_ifs <;> positivity
  have hg_split : ∀ y : OrliczSeqSpace M, weightedSigma M a_bar y =
      θ * sigma M (projN M N y) + ε * sigma M (projComplN M N y) := fun y ↦ by
    have hsN := (summable_M_abs_of_delta2AtZero hM (projN M N y)).mul_left θ
    have hsC := (summable_M_abs_of_delta2AtZero hM (projComplN M N y)).mul_left ε
    rw [sigma_def, sigma_def, ← tsum_mul_left, ← tsum_mul_left, ← hsN.tsum_add hsC,
      weightedSigma_def]
    refine tsum_congr fun i ↦ ?_
    change (if i < N then θ else ε) * M |y i| =
      θ * M |projN M N y i| + ε * M |projComplN M N y i|
    rw [projN_apply, projComplN_apply]; split_ifs <;> simp
  have hgx_lt : weightedSigma M a_bar x < δ := by
    have hadd := sigma_eq_add_proj N (summable_M_abs_of_delta2AtZero hM x)
    have hproj_le : sigma M (projN M N x) ≤ ballSupSigma M K := by
      linarith [sigma_nonneg M (projComplN M N x),
        sigma_le_ballSupSigma hM (mem_closedBall_zero_iff.mp hxK)]
    rw [hg_split x]; linarith [mul_le_mul_of_nonneg_left hproj_le hθ_pos.le]
  let G : OrliczSeqSpace M → EReal := fun y ↦ (weightedSigma M a_bar y : EReal)
  have hsInf_nn : (0 : EReal) ≤ sInf (G '' S) :=
    le_sInf fun _ ⟨z, _, hz⟩ ↦ hz ▸ EReal.coe_nonneg.mpr (weightedSigma_nonneg ha_nn z)
  have hsInf_le : sInf (G '' S) ≤ (δ : EReal) :=
    (sInf_le (mem_image_of_mem G hxS)).trans (EReal.coe_le_coe_iff.mpr hgx_lt.le)
  refine ⟨a_bar, ha_nn, lp.norm_le_of_forall_le hε.le ha_bnd, ⟨hxS, ?_⟩, ?_⟩
  · exact (by rw [zero_add]; exact EReal.coe_le_coe_iff.mpr hgx_lt.le : G x ≤ 0 + (δ : EReal)).trans
      (add_le_add hsInf_nn le_rfl)
  · refine eNetNoncompactness_le_of_exists_isCompact_infDist_le
      ⟨projN M N x, subset_closure (mem_image_of_mem _ hxS)⟩
      (isCompact_closure_image_projN hS_bdd N) hε.le fun y hy ↦ ?_
    obtain ⟨hyS, hGy⟩ := mem_epsArgmin_iff.mp hy
    have hy_val : weightedSigma M a_bar y ≤ 4 * δ := EReal.coe_le_coe_iff.mp <|
      hGy.trans ((add_le_add hsInf_le le_rfl).trans_eq (by rw [← EReal.coe_add]; ring_nf))
    have htail_le : sigma M (projComplN M N y) ≤ t₀ := by
      rw [← h4δ, le_div_iff₀ hε, mul_comm]; rw [hg_split y] at hy_val
      linarith [mul_nonneg hθ_pos.le (sigma_nonneg M (projN M N y))]
    have h0_mem : (0 : OrliczSeqSpace M) ∈ {z : OrliczSeqSpace M | sigma M z ≤ t₀} := by
      have hcoe : ((0 : OrliczSeqSpace M) : ℕ → ℝ) = 0 := rfl; simp [hcoe, ht₀_pos.le]
    have htail_norm : ‖projComplN M N y‖ ≤ ε := (dist_zero_right (projComplN M N y)).symm ▸
      (Metric.dist_le_diam_of_mem (isBounded_sigma_sublevel_of_delta2AtZero hM t₀)
        htail_le h0_mem).trans ((diamSublevelSigma_eq_diam_sublevel M t₀).symm ▸ ht₀_diam.le)
    have hdiff : y - projN M N y = projComplN M N y :=
      eq_sub_iff_add_eq'.mpr (projN_add_projComplN M N y)
    exact (Metric.infDist_le_dist_of_mem (subset_closure (mem_image_of_mem _ hyS))).trans
      (by rwa [dist_eq_norm, hdiff])

/-- Concrete `PerturbationSpace` on any bounded subset `S` of `OrliczSeqSpace M` under
`M.Delta2AtZero`, with cone `orliczPerturbationCone hM` and norm `‖g_a‖ = ‖a‖_∞`. -/
noncomputable def orliczPerturbationSpace (hM : M.Delta2AtZero) {S : Set (OrliczSeqSpace M)}
    (hS_bdd : Bornology.IsBounded S) : PerturbationSpace (OrliczSeqSpace M) S where
  cone := orliczPerturbationCone hM
  normedSpan := NormedAddCommGroup.induced _ _ (weightedSigmaSpanLinearEquiv hM)
    (weightedSigmaSpanLinearEquiv hM).injective
  normedSpaceSpan := NormedSpace.induced ℝ _ _ (weightedSigmaSpanLinearEquiv hM)
  continuousOn_span g hg := by
    obtain ⟨a, rfl⟩ := mem_span_orliczPerturbationCone_iff.mp hg
    exact (continuous_weightedSigma hM a).continuousOn
  isComplete_cone := by
    let e := weightedSigmaSpanLinearEquiv hM
    let ng := NormedAddCommGroup.induced _ _ e e.injective
    refine (@IsUniformInducing.isComplete_iff _ _ ng.toUniformSpace _ e
      {g | (g : OrliczSeqSpace M → ℝ) ∈ orliczPerturbationCone hM}
      (@IsUniformInducing.mk _ _ ng.toUniformSpace _ e rfl)).mp ?_
    have himage : e '' {g | (g : OrliczSeqSpace M → ℝ) ∈ orliczPerturbationCone hM} =
        ⋂ n : ℕ, {a : lp (fun _ : ℕ ↦ ℝ) ⊤ | 0 ≤ a n} := by
      ext a; simp only [mem_image, mem_ofPred_eq, mem_orliczPerturbationCone_iff, mem_iInter]
      refine ⟨?_, fun ha ↦ ⟨e.symm a, ⟨a, ha, rfl⟩, e.apply_symm_apply a⟩⟩
      rintro ⟨g, ⟨b, hb, hgb⟩, rfl⟩
      exact (weightedSigma_injective M
        ((weightedSigma_weightedSigmaSpanLinearEquiv hM g).trans hgb)) ▸ hb
    rw [himage]
    refine (isClosed_iInter fun n ↦ isClosed_le continuous_const ?_).isComplete
    refine continuous_iff_continuousAt.mpr fun a₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun a ha ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at ha
    exact (by simpa only [Real.norm_eq_abs] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (a - a₀) n : |(a - a₀) n| ≤ ‖a - a₀‖).trans_lt ha
  exists_sup_le := by
    obtain ⟨R, hSR⟩ := hS_bdd.subset_closedBall (0 : OrliczSeqSpace M)
    refine ⟨ballSupSigma M (max R 1), ballSupSigma_pos hM (zero_lt_one.trans_le (le_max_right R 1)),
      fun g x hxS ↦ ?_⟩
    have hge := abs_weightedSigma_le_norm_mul_ballSupSigma hM (weightedSigmaSpanLinearEquiv hM g)
      (Metric.closedBall_subset_closedBall (le_max_left R 1) (hSR hxS))
    rwa [weightedSigma_weightedSigmaSpanLinearEquiv hM g, mul_comm] at hge
  exists_small_alpha ε hε := by
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_peaking_weightedSigma hM hS_bdd hε
    refine ⟨δ, hδ_pos, fun x hxS ↦ ?_⟩
    obtain ⟨a, ha_nn, ha_norm, hx_arg, hα⟩ := hδ x hxS
    refine ⟨(weightedSigmaSpanLinearEquiv hM).symm a, ⟨a, ha_nn, rfl⟩, ?_, hx_arg, hα⟩
    change ‖weightedSigmaSpanLinearEquiv hM ((weightedSigmaSpanLinearEquiv hM).symm a)‖ ≤ ε
    simpa only [LinearEquiv.apply_symm_apply] using ha_norm

@[simp] theorem orliczPerturbationSpace_cone (hM : M.Delta2AtZero) {S : Set (OrliczSeqSpace M)}
    (hS_bdd : Bornology.IsBounded S) :
    (orliczPerturbationSpace hM hS_bdd).cone = orliczPerturbationCone hM := rfl
/-- Cone membership characterization for `orliczPerturbationSpace`. -/
theorem mem_orliczPerturbationSpace_cone_iff (hM : M.Delta2AtZero) {S : Set (OrliczSeqSpace M)}
    (hS_bdd : Bornology.IsBounded S) {g : OrliczSeqSpace M → ℝ} :
    g ∈ (orliczPerturbationSpace hM hS_bdd).cone ↔
      ∃ a : lp (fun _ : ℕ ↦ ℝ) ⊤, (∀ n : ℕ, 0 ≤ a n) ∧ g = weightedSigma M a := Iff.rfl
@[simp] theorem norm_orliczPerturbationSpace_span (hM : M.Delta2AtZero)
    {S : Set (OrliczSeqSpace M)} (hS_bdd : Bornology.IsBounded S)
    (g : (orliczPerturbationSpace hM hS_bdd).Span) :
    ‖g‖ = ‖weightedSigmaSpanLinearEquiv hM g‖ := rfl
/-- Norm identity `‖g_a‖_𝒫 = ‖a‖_∞` on `(orliczPerturbationSpace hM hS_bdd).Span`. -/
theorem norm_orliczPerturbationSpace_eq_norm (hM : M.Delta2AtZero) {S : Set (OrliczSeqSpace M)}
    (hS_bdd : Bornology.IsBounded S) (g : (orliczPerturbationSpace hM hS_bdd).Span)
    {a : lp (fun _ : ℕ ↦ ℝ) ⊤} (ha : (g : OrliczSeqSpace M → ℝ) = weightedSigma M a) :
    ‖g‖ = ‖a‖ := by
  rw [norm_orliczPerturbationSpace_span,
    weightedSigma_injective M ((weightedSigma_weightedSigmaSpanLinearEquiv hM g).trans ha)]
end PerturbationSpaceConstruction

/-! ### Additive and Subtractive Variational Principles in Orlicz Sequence Spaces -/

section VariationalPrinciples

variable {M : MusielakOrliczSeq.OrliczFun}

/-- Bounded-set Orlicz variational theorem: under `M.Delta2AtZero`, on any nonempty, closed, and
bounded set `S ⊆ OrliczSeqSpace M`, every proper lower semicontinuous function `f` bounded below
on `S` admits `a ∈ ℓ_∞⁺` with `‖a‖ < ε` making `(f + g_a, S)` `wpmc` and attaining its minimum. -/
theorem exists_lt_and_isWPMC_orlicz (hM : M.Delta2AtZero) {S : Set (OrliczSeqSpace M)}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (hS_bdd : Bornology.IsBounded S)
    {f : OrliczSeqSpace M → EReal} (hf_prop : IsProperOn S f) (hf_lsc : LowerSemicontinuousOn f S)
    (hf_bdd : IsBoundedBelowOn S f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) ⊤, (∀ n : ℕ, 0 ≤ a n) ∧ ‖a‖ < ε ∧
      IsWPMC (fun x ↦ f x + (weightedSigma M a x : EReal)) S ∧
      (epsArgmin (fun x ↦ f x + (weightedSigma M a x : EReal)) S 0).Nonempty := by
  obtain ⟨g, hg_cone, hg_norm, hg_wpmc, hg_ne⟩ :=
    (orliczPerturbationSpace hM hS_bdd).exists_lt_and_isWPMC hS_ne hS_cl hf_prop hf_lsc hf_bdd hε
  obtain ⟨a, ha_nn, hga⟩ := (mem_orliczPerturbationSpace_cone_iff hM hS_bdd).mp hg_cone
  rw [norm_orliczPerturbationSpace_eq_norm hM hS_bdd g hga] at hg_norm
  exact ⟨a, ha_nn, hg_norm, by simpa only [hga] using hg_wpmc, by simpa only [hga] using hg_ne⟩

private lemma ereal_add_coe_add_local (z : EReal) (u v : ℝ) :
    z + ((u + v : ℝ) : EReal) = z + (u : EReal) + (v : EReal) := by
  induction z with | bot => simp | top => simp | coe r => simp only [← EReal.coe_add, add_assoc]

private lemma isProperOn_and_lsc_add_coe {X : Type*} [TopologicalSpace X] {f : X → EReal}
    {u : X → ℝ} (hf_prop : IsProperOn Set.univ f) (hf_lsc : LowerSemicontinuous f)
    (hu_cont : Continuous u) :
    IsProperOn Set.univ (fun x ↦ f x + (u x : EReal)) ∧
      LowerSemicontinuous (fun x ↦ f x + (u x : EReal)) := by
  obtain ⟨hf_bot, x₀, -, hfx₀_top⟩ := hf_prop
  refine ⟨⟨fun x _ ↦ ?_, x₀, mem_univ x₀, EReal.add_ne_top hfx₀_top (EReal.coe_ne_top _)⟩, ?_⟩
  · rw [ne_eq, EReal.add_eq_bot_iff]; push Not; exact ⟨hf_bot x (mem_univ x), EReal.coe_ne_bot _⟩
  · exact hf_lsc.add' (continuous_coe_real_ereal.comp hu_cont).lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

private lemma exists_lt_and_min_add_weightedSigma_of_coercive (hM : M.Delta2AtZero)
    {f : OrliczSeqSpace M → EReal} (hf_prop : IsProperOn Set.univ f)
    (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsBoundedBelowOn Set.univ f)
    (hcoer : ∀ B : ℝ, ∃ K : ℝ, ∀ x : OrliczSeqSpace M, K < ‖x‖ → (B : EReal) < f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) ⊤, (∀ n : ℕ, 0 ≤ a n) ∧ ‖a‖ < ε ∧
      (epsArgmin (fun x ↦ f x + (weightedSigma M a x : EReal)) Set.univ 0).Nonempty := by
  obtain ⟨hf_bot, x₀, -, hfx₀_top⟩ := hf_prop
  lift f x₀ to ℝ using ⟨hfx₀_top, hf_bot x₀ (mem_univ x₀)⟩ with r₀ hr₀
  obtain ⟨K₀, hK₀⟩ := hcoer (r₀ + sigma M x₀)
  let S : Set (OrliczSeqSpace M) := Metric.closedBall 0 (max (‖x₀‖ + 1) K₀)
  have hx₀S : x₀ ∈ S := mem_closedBall_zero_iff.mpr (by linarith [le_max_left (‖x₀‖ + 1) K₀])
  have hfS_prop : IsProperOn S f :=
    ⟨fun x _ ↦ hf_bot x (mem_univ x), x₀, hx₀S, by rw [← hr₀]; exact EReal.coe_ne_top r₀⟩
  obtain ⟨m, hm⟩ := hf_bdd
  obtain ⟨a, ha_nn, ha_norm, -, ⟨x_bar, hx_bar⟩⟩ :=
    exists_lt_and_isWPMC_orlicz hM ⟨x₀, hx₀S⟩ Metric.isClosed_closedBall
      Metric.isBounded_closedBall hfS_prop (hf_lsc.lowerSemicontinuousOn S)
      ⟨m, fun x _ ↦ hm x (mem_univ x)⟩ (lt_min hε zero_lt_one)
  obtain ⟨_, hminS⟩ := mem_epsArgmin_zero_iff.mp hx_bar
  have ha_le1 : ∀ n : ℕ, a n ≤ 1 := fun n ↦
    ((le_abs_self (a n)).trans
      (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a n)).trans
      (ha_norm.le.trans (min_le_right ε 1))
  refine ⟨a, ha_nn, ha_norm.trans_le (min_le_left ε 1), x_bar,
    mem_epsArgmin_zero_iff.mpr ⟨mem_univ x_bar, fun x _ ↦ ?_⟩⟩
  by_cases hxS : x ∈ S
  · exact hminS x hxS
  · have hfx_gt := hK₀ x ((le_max_right (‖x₀‖ + 1) K₀).trans_lt
      (not_le.mp (mem_closedBall_zero_iff.not.mp hxS)))
    have hga_x₀ := weightedSigma_le_sigma_of_le_one hM ha_le1 x₀
    calc
      f x_bar + (weightedSigma M a x_bar : EReal)
          ≤ ((r₀ + weightedSigma M a x₀ : ℝ) : EReal) := by
            simpa only [← hr₀, EReal.coe_add] using hminS x₀ hx₀S
      _ ≤ ((r₀ + sigma M x₀ : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
      _ ≤ f x + (weightedSigma M a x : EReal) := by
          have h1 : ((r₀ + sigma M x₀ : ℝ) : EReal) ≤ f x + 0 := by
            simpa only [add_zero] using hfx_gt.le
          exact h1.trans (add_le_add le_rfl (EReal.coe_nonneg.mpr (weightedSigma_nonneg ha_nn x)))

/-- **Additive Orlicz variational principle**: under `M.Delta2AtZero`, for every proper lower
semicontinuous function `f : OrliczSeqSpace M → EReal` bounded below on `Set.univ` and `ε > 0`,
there exists `a ∈ ℓ_∞` with `∀ n, 0 ≤ a n` and `‖a‖ < ε` such that `f + g_a` attains its global
minimum on `OrliczSeqSpace M`. -/
theorem exists_lt_and_min_add_weightedSigma (hM : M.Delta2AtZero) {f : OrliczSeqSpace M → EReal}
    (hf_prop : IsProperOn Set.univ f) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : IsBoundedBelowOn Set.univ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) ⊤, (∀ n : ℕ, 0 ≤ a n) ∧ ‖a‖ < ε ∧
      (epsArgmin (fun x ↦ f x + (weightedSigma M a x : EReal)) Set.univ 0).Nonempty := by
  set θ : ℝ := ε / 3; have hθ_pos : 0 < θ := by positivity
  let f₁ : OrliczSeqSpace M → EReal := fun x ↦ f x + ((θ * sigma M x : ℝ) : EReal)
  obtain ⟨hf₁_prop, hf₁_lsc⟩ := isProperOn_and_lsc_add_coe hf_prop hf_lsc
    (continuous_const.mul (continuous_sigma_of_delta2AtZero hM))
  obtain ⟨m, hm⟩ := hf_bdd
  have hf₁_bdd : IsBoundedBelowOn Set.univ f₁ := ⟨m, fun x _ ↦
    (add_zero (m : EReal)) ▸ add_le_add (hm x (mem_univ x))
      (EReal.coe_nonneg.mpr (mul_nonneg hθ_pos.le (sigma_nonneg M x)))⟩
  have hf₁_coer : ∀ B : ℝ, ∃ K : ℝ, ∀ x : OrliczSeqSpace M, K < ‖x‖ → (B : EReal) < f₁ x := by
    intro B; refine ⟨max 1 ((B - m + 1) / θ), fun x hx ↦ ?_⟩
    have hmul_B : B - m + 1 < θ * ‖x‖ := by
      have := (div_lt_iff₀ hθ_pos).mp ((le_max_right 1 _).trans_lt hx); linarith
    have he := norm_le_eSigma_of_one_lt_norm ((le_max_left 1 _).trans_lt hx)
    rw [eSigma_eq_ofReal_sigma_of_delta2AtZero hM x] at he
    have hθ_sig := mul_le_mul_of_nonneg_left
      ((ENNReal.ofReal_le_ofReal_iff (sigma_nonneg M x)).mp he) hθ_pos.le
    exact (EReal.coe_lt_coe_iff.mpr (by linarith : B < m + θ * sigma M x)).trans_le
      ((EReal.coe_add m (θ * sigma M x)).trans_le (add_le_add (hm x (mem_univ x)) le_rfl))
  obtain ⟨a', ha'_nn, ha'_norm, hmin⟩ :=
    exists_lt_and_min_add_weightedSigma_of_coercive hM hf₁_prop hf₁_lsc hf₁_bdd hf₁_coer hθ_pos
  let a : lp (fun _ : ℕ ↦ ℝ) ⊤ := θ • 1 + a'
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by change 0 ≤ θ * 1 + a' n; linarith [ha'_nn n]
  have ha_norm : ‖a‖ < ε := by
    have h1 : ‖(1 : lp (fun _ : ℕ ↦ ℝ) ⊤)‖ ≤ 1 :=
      lp.norm_le_of_forall_le zero_le_one fun _ ↦ by change ‖(1 : ℝ)‖ ≤ 1; simp
    have hθ1 : ‖(θ • 1 : lp (fun _ : ℕ ↦ ℝ) ⊤)‖ ≤ θ := by
      rw [norm_smul, Real.norm_of_nonneg hθ_pos.le]; exact mul_le_of_le_one_right hθ_pos.le h1
    linarith [norm_add_le (θ • 1 : lp (fun _ : ℕ ↦ ℝ) ⊤) a', show θ + θ < ε by dsimp [θ]; linarith]
  have hfun_eq : (fun x ↦ f x + (weightedSigma M a x : EReal)) =
      fun x ↦ f₁ x + (weightedSigma M a' x : EReal) := funext fun x ↦ by
    have hws : weightedSigma M a x = θ * sigma M x + weightedSigma M a' x := by
      simp [a, weightedSigma_add_left hM, weightedSigma_smul_left]
    rw [hws, ereal_add_coe_add_local]
  exact ⟨a, ha_nn, ha_norm, hfun_eq ▸ hmin⟩

/-- Pointwise minimizer form of `exists_lt_and_min_add_weightedSigma`. -/
theorem exists_lt_and_forall_le_add_weightedSigma (hM : M.Delta2AtZero)
    {f : OrliczSeqSpace M → EReal} (hf_prop : IsProperOn Set.univ f)
    (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsBoundedBelowOn Set.univ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) ⊤, (∀ n : ℕ, 0 ≤ a n) ∧ ‖a‖ < ε ∧
      ∃ x_bar : OrliczSeqSpace M, f x_bar ≠ ⊤ ∧ ∀ x : OrliczSeqSpace M,
        f x_bar + (weightedSigma M a x_bar : EReal) ≤ f x + (weightedSigma M a x : EReal) := by
  obtain ⟨a, ha_nn, ha_norm, ⟨x_bar, hx_bar⟩⟩ :=
    exists_lt_and_min_add_weightedSigma hM hf_prop hf_lsc hf_bdd hε
  obtain ⟨-, hmin⟩ := mem_epsArgmin_zero_iff.mp hx_bar
  obtain ⟨_, x₀, -, hfx₀⟩ := id hf_prop
  refine ⟨a, ha_nn, ha_norm, x_bar, fun htop ↦ ?_, fun x ↦ hmin x (mem_univ x)⟩
  have hle := hmin x₀ (mem_univ x₀); rw [htop, EReal.top_add_coe] at hle
  exact EReal.add_ne_top hfx₀ (EReal.coe_ne_top _) (top_unique hle)

/-- **Subtractive Orlicz variational principle**: under `M.Delta2AtZero`, for every proper lower
semicontinuous function `f : OrliczSeqSpace M → EReal` bounded below with bounded effective domain
and `0 < δ < ε`, there exists `a ∈ ℓ_∞` with `∀ n, a n ∈ Set.Icc δ ε` such that `f - g_a` attains
its global minimum on `OrliczSeqSpace M`. -/
theorem exists_Icc_and_min_sub_weightedSigma (hM : M.Delta2AtZero) {f : OrliczSeqSpace M → EReal}
    (hf_prop : IsProperOn Set.univ f) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : IsBoundedBelowOn Set.univ f)
    (hf_dom : Bornology.IsBounded {x : OrliczSeqSpace M | f x ≠ ⊤})
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) ⊤, (∀ n : ℕ, a n ∈ Set.Icc δ ε) ∧
      (epsArgmin (fun x ↦ f x - (weightedSigma M a x : EReal)) Set.univ 0).Nonempty := by
  have hε_pos : 0 < ε := hδ.trans hδε
  let f₁ : OrliczSeqSpace M → EReal := fun x ↦ f x + ((-(ε * sigma M x) : ℝ) : EReal)
  obtain ⟨hf₁_prop, hf₁_lsc⟩ := isProperOn_and_lsc_add_coe hf_prop hf_lsc
    ((continuous_const.mul (continuous_sigma_of_delta2AtZero hM)).neg)
  obtain ⟨m, hm⟩ := hf_bdd; obtain ⟨K, hdomK⟩ := hf_dom.subset_closedBall (0 : OrliczSeqSpace M)
  have hf₁_bdd : IsBoundedBelowOn Set.univ f₁ := by
    refine ⟨m - ε * ballSupSigma M K, fun x _ ↦ ?_⟩
    rcases eq_or_ne (f x) ⊤ with htop | hne_top
    · dsimp only [f₁]; rw [htop, EReal.top_add_coe]; exact le_top
    · have hsig_le := mul_le_mul_of_nonneg_left
        (sigma_le_ballSupSigma hM (mem_closedBall_zero_iff.mp (hdomK hne_top))) hε_pos.le
      rw [sub_eq_add_neg, EReal.coe_add]
      exact add_le_add (hm x (mem_univ x)) (EReal.coe_le_coe_iff.mpr (by linarith))
  obtain ⟨a', ha'_nn, ha'_norm, hmin⟩ :=
    exists_lt_and_min_add_weightedSigma hM hf₁_prop hf₁_lsc hf₁_bdd (sub_pos.mpr hδε)
  let a : lp (fun _ : ℕ ↦ ℝ) ⊤ := ε • 1 - a'
  have ha_mem : ∀ n : ℕ, a n ∈ Set.Icc δ ε := fun n ↦ by
    change δ ≤ ε * 1 - a' n ∧ ε * 1 - a' n ≤ ε
    have han_le : a' n ≤ ε - δ := ((le_abs_self (a' n)).trans (by
      simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero a' n)).trans ha'_norm.le
    exact ⟨by linarith, by linarith [ha'_nn n]⟩
  have hfun_eq : (fun x ↦ f x - (weightedSigma M a x : EReal)) =
      fun x ↦ f₁ x + (weightedSigma M a' x : EReal) := funext fun x ↦ by
    have hws : -weightedSigma M a x = -(ε * sigma M x) + weightedSigma M a' x := by
      simp only [a, weightedSigma_sub_left hM, weightedSigma_smul_left, weightedSigma_one_left]
      ring
    rw [sub_eq_add_neg, ← EReal.coe_neg, hws, ereal_add_coe_add_local]
  exact ⟨a, ha_mem, hfun_eq ▸ hmin⟩

/-- Pointwise minimizer form of `exists_Icc_and_min_sub_weightedSigma`. -/
theorem exists_Icc_and_forall_le_sub_weightedSigma (hM : M.Delta2AtZero)
    {f : OrliczSeqSpace M → EReal} (hf_prop : IsProperOn Set.univ f)
    (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsBoundedBelowOn Set.univ f)
    (hf_dom : Bornology.IsBounded {x : OrliczSeqSpace M | f x ≠ ⊤})
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) ⊤, (∀ n : ℕ, a n ∈ Set.Icc δ ε) ∧
      ∃ x_bar : OrliczSeqSpace M, f x_bar ≠ ⊤ ∧ ∀ x : OrliczSeqSpace M,
        f x_bar - (weightedSigma M a x_bar : EReal) ≤ f x - (weightedSigma M a x : EReal) := by
  obtain ⟨a, ha_mem, ⟨x_bar, hx_bar⟩⟩ :=
    exists_Icc_and_min_sub_weightedSigma hM hf_prop hf_lsc hf_bdd hf_dom hδ hδε
  obtain ⟨-, hmin⟩ := mem_epsArgmin_zero_iff.mp hx_bar
  obtain ⟨_, x₀, -, hfx₀⟩ := id hf_prop
  refine ⟨a, ha_mem, x_bar, fun htop ↦ ?_, fun x ↦ hmin x (mem_univ x)⟩
  have hle := hmin x₀ (mem_univ x₀)
  rw [htop, sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe, sub_eq_add_neg, ← EReal.coe_neg]
    at hle
  exact EReal.add_ne_top hfx₀ (EReal.coe_ne_top _) (top_unique hle)

end VariationalPrinciples

/-! ### Weak Stegall Supporting-Functional Consequence -/

section WeakStegall

variable {M : MusielakOrliczSeq.OrliczFun}

private lemma exists_mem_subdifferential_of_convexOn_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu_conv : ConvexOn ℝ Set.univ u) (hu_cont : Continuous u) (x_bar : E) :
    ∃ p : StrongDual ℝ E,
      p ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip (fun x ↦ (u x : EReal)) x_bar := by
  classical
  let f_ind : E → EReal := fun z ↦ if z = x_bar then 0 else ⊤
  have hf_conv : Convex ℝ {q : E × ℝ | f_ind q.1 ≤ q.2} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, f_ind] at hx₁ hx₂ ⊢
    by_cases h₁ : x₁ = x_bar
    · by_cases h₂ : x₂ = x_bar
      · subst x₁; subst x₂; rw [ite_eq_left rfl] at hx₁ hx₂
        have hr₁ : 0 ≤ r₁ := by simpa using hx₁
        have hr₂ : 0 ≤ r₂ := by simpa using hx₂
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          show a • x_bar + b • x_bar = x_bar by rw [← add_smul, hab, one_smul], ↓reduceIte]
        exact EReal.coe_nonneg.mpr (by positivity)
      · rw [ite_eq_right h₂] at hx₂; exact (not_le_of_gt (EReal.coe_lt_top r₂) hx₂).elim
    · rw [ite_eq_right h₁] at hx₁; exact (not_le_of_gt (EReal.coe_lt_top r₁) hx₁).elim
  have hf_bot : ∀ z, f_ind z ≠ ⊥ := fun z ↦ by dsimp only [f_ind]; split_ifs <;> simp
  have hzero_mem : (0 : StrongDual ℝ E) ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ f_ind z + (u z : EReal)) x_bar := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨by simp [f_ind], by simp [f_ind], fun x' ↦ ?_⟩
    by_cases h : x' = x_bar <;> simp [f_ind, h]
  have hfx_top : f_ind x_bar ≠ ⊤ := by simp [f_ind]
  rw [TauCeti.subdifferential_add_coe_of_continuousAt hf_conv hf_bot hfx_top
    hu_conv hu_cont.continuousAt x_bar] at hzero_mem
  obtain ⟨_, -, p, hp, -⟩ := hzero_mem; exact ⟨p, hp⟩

/-- Quantitative weak Stegall supporting-functional consequence under `M.Delta2AtZero`: if `f` is
proper, lower semicontinuous, bounded below, and has effective domain inside `closedBall 0 R`,
then for every `ε > 0` there exist `a ∈ ℓ_∞` (`a n ∈ [ε / 2, ε]`), `x_bar` (`‖x_bar‖ ≤ R`), and
`p ∈ ∂g_a(x_bar)` satisfying `‖p‖ ≤ ε * ballSupSigma M (R + 2) < 2 * ε * ballSupSigma M (R + 2)`
that supports `f` globally at `x_bar` (`x_bar ∈ epsArgmin (f - p) Set.univ 0`). -/
theorem exists_subgradient_weightedSigma_and_min_sub_dual (hM : M.Delta2AtZero)
    {f : OrliczSeqSpace M → EReal} (hf_prop : IsProperOn Set.univ f)
    (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsBoundedBelowOn Set.univ f)
    {R : ℝ} (hf_dom : ∀ x : OrliczSeqSpace M, f x ≠ ⊤ → ‖x‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : lp (fun _ : ℕ ↦ ℝ) ⊤) (x_bar : OrliczSeqSpace M)
      (p : StrongDual ℝ (OrliczSeqSpace M)),
      (∀ n : ℕ, a n ∈ Set.Icc (ε / 2) ε) ∧ ‖a‖ ≤ ε ∧ f x_bar ≠ ⊤ ∧ ‖x_bar‖ ≤ R ∧
      p ∈ TauCeti.subdifferential (topDualPairing ℝ (OrliczSeqSpace M)).flip
        (fun x ↦ (weightedSigma M a x : EReal)) x_bar ∧
      ‖p‖ ≤ ε * ballSupSigma M (R + 2) ∧ ‖p‖ < 2 * ε * ballSupSigma M (R + 2) ∧
      (∀ x : OrliczSeqSpace M, f x_bar + (p (x - x_bar) : EReal) ≤ f x) ∧
      x_bar ∈ epsArgmin (fun x ↦ f x - (p x : EReal)) Set.univ 0 := by
  have hdom_bdd : Bornology.IsBounded {x : OrliczSeqSpace M | f x ≠ ⊤} :=
    Metric.isBounded_closedBall.subset fun x hx ↦ mem_closedBall_zero_iff.mpr (hf_dom x hx)
  obtain ⟨a, ha_mem, x_bar, hfx_top, hmin⟩ :=
    exists_Icc_and_forall_le_sub_weightedSigma hM hf_prop hf_lsc hf_bdd hdom_bdd
      (half_pos hε) (half_lt_self hε)
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ (half_pos hε).le.trans (ha_mem n).1
  have ha_norm : ‖a‖ ≤ ε := lp.norm_le_of_forall_le hε.le fun n ↦ by
    rw [Real.norm_of_nonneg (ha_nn n)]; exact (ha_mem n).2
  have hx_bar_R : ‖x_bar‖ ≤ R := hf_dom x_bar hfx_top
  have hR_nn : 0 ≤ R := (norm_nonneg x_bar).trans hx_bar_R
  obtain ⟨p, hp_sub⟩ := exists_mem_subdifferential_of_convexOn_continuous
    (convexOn_weightedSigma hM ha_nn) (continuous_weightedSigma hM a) x_bar
  have hp_ineq : ∀ x : OrliczSeqSpace M,
      weightedSigma M a x_bar + p (x - x_bar) ≤ weightedSigma M a x := by
    simpa only [LinearMap.flip_apply, topDualPairing_apply] using
      (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ (OrliczSeqSpace M)).flip
        (weightedSigma M a)).mp hp_sub
  have hnu_pos : 0 < ballSupSigma M (R + 2) := ballSupSigma_pos hM (by linarith)
  have hp_norm_le : ‖p‖ ≤ ε * ballSupSigma M (R + 2) := by
    refine ContinuousLinearMap.opNorm_le_bound p (by positivity) fun v ↦ ?_
    have hv_one : ∀ w : OrliczSeqSpace M, p w ≤ (ε * ballSupSigma M (R + 2)) * ‖w‖ := by
      intro w; rcases eq_or_ne w 0 with rfl | hw
      · simp
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        set u : OrliczSeqSpace M := ‖w‖⁻¹ • w
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
        have hx_ball := mem_closedBall_zero_iff.mpr (by linarith : ‖x_bar‖ ≤ R + 1)
        have hxu_ball := mem_closedBall_zero_iff.mpr
          (by linarith [norm_add_le x_bar u] : ‖x_bar + u‖ ≤ R + 1)
        have hsub_u : p u ≤ weightedSigma M a (x_bar + u) - weightedSigma M a x_bar := by
          have := hp_ineq (x_bar + u); rw [add_sub_cancel_left] at this; linarith
        have hlip_u := abs_weightedSigma_sub_le_of_nonneg hM ha_nn hxu_ball hx_ball
        rw [add_sub_cancel_left, hu_norm, mul_one, show R + 1 + 1 = R + 2 by ring] at hlip_u
        have hpu_le := (hsub_u.trans ((le_abs_self _).trans hlip_u)).trans
          (mul_le_mul_of_nonneg_right ha_norm hnu_pos.le)
        have hw_eq : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hw_pos.ne']
        exact (by conv_lhs => rw [hw_eq, map_smul, smul_eq_mul] : p w = ‖w‖ * p u).trans_le
          ((mul_le_mul_of_nonneg_left hpu_le hw_pos.le).trans_eq (mul_comm _ _))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h := hv_one (-v); rw [map_neg, norm_neg] at h; linarith, hv_one v⟩
  have hp_norm_lt : ‖p‖ < 2 * ε * ballSupSigma M (R + 2) := hp_norm_le.trans_lt (by nlinarith)
  have hf_bot := hf_prop.1
  lift f x_bar to ℝ using ⟨hfx_top, hf_bot x_bar (mem_univ x_bar)⟩ with r_bar hr_bar
  have hsupport : ∀ x : OrliczSeqSpace M, (r_bar : EReal) + (p (x - x_bar) : EReal) ≤ f x := by
    intro x; rcases eq_or_ne (f x) ⊤ with htop | hfx
    · rw [htop]; exact le_top
    · lift f x to ℝ using ⟨hfx, hf_bot x (mem_univ x)⟩ with rx hrx
      have hm := hmin x
      rw [← hrx, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hm
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith [hp_ineq x]
  have hmin_p : x_bar ∈ epsArgmin (fun x ↦ f x - (p x : EReal)) Set.univ 0 := by
    refine mem_epsArgmin_zero_iff.mpr ⟨mem_univ x_bar, fun x _ ↦ ?_⟩
    have hadd := add_le_add (hsupport x) (le_rfl : ((-p x : ℝ) : EReal) ≤ ((-p x : ℝ) : EReal))
    rw [← hr_bar, sub_eq_add_neg (r_bar : EReal), sub_eq_add_neg (f x), ← EReal.coe_neg,
      ← EReal.coe_neg, ← EReal.coe_add]
    rw [← EReal.coe_add, ← EReal.coe_add] at hadd
    exact (EReal.coe_eq_coe_iff.mpr (by rw [map_sub]; ring)).trans_le hadd
  exact ⟨a, x_bar, p, ha_mem, ha_norm, hr_bar ▸ EReal.coe_ne_top r_bar, hx_bar_R, hp_sub,
    hp_norm_le, hp_norm_lt, fun x ↦ hr_bar ▸ hsupport x, hmin_p⟩

/-- **Weak Stegall variational principle on `OrliczSeqSpace M`**: under `M.Delta2AtZero`, for every
proper lower semicontinuous function `f : OrliczSeqSpace M → EReal` bounded below with bounded
effective domain and every `η > 0`, there exists a continuous linear functional
`p : StrongDual ℝ (OrliczSeqSpace M)` with `‖p‖ < η` such that `f - p` attains its global minimum
on `OrliczSeqSpace M`. -/
theorem exists_lt_and_min_sub_dual_of_delta2AtZero (hM : M.Delta2AtZero)
    {f : OrliczSeqSpace M → EReal} (hf_prop : IsProperOn Set.univ f)
    (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsBoundedBelowOn Set.univ f)
    (hf_dom : Bornology.IsBounded {x : OrliczSeqSpace M | f x ≠ ⊤}) {η : ℝ} (hη : 0 < η) :
    ∃ p : StrongDual ℝ (OrliczSeqSpace M), ‖p‖ < η ∧
      (epsArgmin (fun x ↦ f x - (p x : EReal)) Set.univ 0).Nonempty := by
  obtain ⟨R, hdomR⟩ := hf_dom.subset_closedBall (0 : OrliczSeqSpace M)
  have hdom : ∀ x : OrliczSeqSpace M, f x ≠ ⊤ → ‖x‖ ≤ R :=
    fun x hx ↦ mem_closedBall_zero_iff.mp (hdomR hx)
  obtain ⟨_, x₀, -, hfx₀⟩ := id hf_prop
  have hR_nn : 0 ≤ R := (norm_nonneg x₀).trans (hdom x₀ hfx₀)
  have hnu_pos : 0 < ballSupSigma M (R + 2) := ballSupSigma_pos hM (by linarith)
  set ε : ℝ := η / (2 * ballSupSigma M (R + 2))
  obtain ⟨-, x_bar, p, -, -, -, -, -, -, hp_lt, -, hx_bar_min⟩ :=
    exists_subgradient_weightedSigma_and_min_sub_dual hM hf_prop hf_lsc hf_bdd hdom
      (ε := ε) (by positivity)
  have h2ε : 2 * ε * ballSupSigma M (R + 2) = η := by dsimp only [ε]; field_simp [hnu_pos.ne']
  exact ⟨p, h2ε ▸ hp_lt, x_bar, hx_bar_min⟩

end WeakStegall

end Papers.arxiv_2304_11647
