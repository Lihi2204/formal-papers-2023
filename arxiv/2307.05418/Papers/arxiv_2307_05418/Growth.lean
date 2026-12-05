module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Gerd Wachsmuth,
   "Stability and Genericity of Bang-Bang Controls in Affine Problems", arXiv:2307.05418,
   https://arxiv.org/abs/2307.05418, DOI: https://doi.org/10.1137/23m1586446. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05418.Defs

import Papers.arxiv_2307_05418.BangBang
import Papers.arxiv_2307_05418.WeakCompactness

/-!
# Growth of the Objective Functional at Strict Local Minimizers

This module formalizes Section 2.3 of Domínguez Corella and Wachsmuth (`arXiv:2307.05418`),
relating positive modulus-of-growth conditions on $\mathcal U$ around a control $u^*$ to $u^*$
being a bang-bang strict local minimizer.

## Main declarations

* `isBangBang_and_isStrictLocalMinimizer_of_growth`,
  `StandingAssumption.isBangBang_and_isStrictLocalMinimizer_of_growth`: Proposition 2.10, proving
  that if $\mathcal J$ admits a positive growth function $\omega : (0, \infty) \to (0, \infty)$ on a
  closed $L^1$-ball of radius $\delta > 0$ around $u^*$, then $u^*$ is a bang-bang strict local
  minimizer with $\delta \le \hat r_{u^*}$.
* `exists_monotone_growth_of_isStrictLocalMinimizer_of_isBangBang`,
  `StandingAssumption.exists_growth_of_isStrictLocalMinimizer_of_isBangBang`: Proposition
  `growthbang`, establishing the converse: at any bang-bang strict local minimizer $u^*$, for a
  suitable radius $\delta \in (0, \hat r_{u^*})$ there exists a non-decreasing growth function
  $\omega : (0, \infty) \to (0, \infty)$ on the $\delta$-ball around $u^*$.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`, Section 2.3):
  - Proposition 2.10 (L302–320): `isBangBang_and_isStrictLocalMinimizer_of_growth`,
    `StandingAssumption.isBangBang_and_isStrictLocalMinimizer_of_growth`.
  - Proposition `\label{growthbang}` (L324–346):
    `exists_monotone_growth_of_isStrictLocalMinimizer_of_isBangBang`,
    `StandingAssumption.exists_growth_of_isStrictLocalMinimizer_of_isBangBang`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2307_05418

section Growth

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

private lemma strict_lt_of_growth {J : feasibleSet U μ → ℝ} {uStar : feasibleSet U μ}
    {δ : ℝ} {ω : ℝ → ℝ} (hω : ∀ t, 0 < t → 0 < ω t)
    (hgrowth : ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ →
      J uStar + ω ‖u.1 - uStar.1‖ ≤ J u) :
    ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ → J uStar < J u := by
  intro u hne hball
  have hnorm_pos : 0 < ‖u.1 - uStar.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (mt Subtype.ext hne))
  have hω_pos : 0 < ω ‖u.1 - uStar.1‖ := hω _ hnorm_pos
  linarith [hgrowth u hne hball]

private lemma ofReal_le_strictMinimalityRadius_of_strict_lt {J : feasibleSet U μ → ℝ}
    {uStar : feasibleSet U μ} {δ : ℝ} (hδ : 0 < δ)
    (hstrict : ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ → J uStar < J u) :
    ENNReal.ofReal δ ≤ strictMinimalityRadius J uStar := by
  rw [ENNReal.ofReal_eq_coe_nnreal hδ.le, strictMinimalityRadius_def]
  exact le_sSup ⟨⟨δ, hδ.le⟩, hstrict, rfl⟩

/-- If a weakly sequentially continuous objective $\mathcal J$ satisfies a positive growth
condition $\mathcal J(u) \ge \mathcal J(u^*) + \omega(\|u - u^*\|_{L^1})$ on the closed ball
of radius $\delta > 0$ around $u^* \in \mathcal U$, then $u^*$ is a bang-bang strict local
minimizer and $\delta \le \hat r_{u^*}$. -/
theorem isBangBang_and_isStrictLocalMinimizer_of_growth
    [IsAtomless μ] [SigmaFinite μ]
    (hUc : IsCompact U) (hUconv : Convex ℝ U)
    {J : feasibleSet U μ → ℝ} (hJ : IsWeakSeqContinuousOn (feasibleSet U μ) J)
    {uStar : feasibleSet U μ} {δ : ℝ} (hδ : 0 < δ) {ω : ℝ → ℝ}
    (hω : ∀ t, 0 < t → 0 < ω t)
    (hgrowth : ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ →
      J uStar + ω ‖u.1 - uStar.1‖ ≤ J u) :
    IsBangBang U μ uStar.1 ∧ IsStrictLocalMinimizer J uStar ∧
      ENNReal.ofReal δ ≤ strictMinimalityRadius J uStar := by
  have hstrict : ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ → J uStar < J u :=
    strict_lt_of_growth hω hgrowth
  have hrad : ENNReal.ofReal δ ≤ strictMinimalityRadius J uStar :=
    ofReal_le_strictMinimalityRadius_of_strict_lt hδ hstrict
  have hmin : IsStrictLocalMinimizer J uStar := (ENNReal.ofReal_pos.mpr hδ).trans_le hrad
  refine ⟨?_, hmin, hrad⟩
  by_contra hnot
  obtain ⟨δ₀, hδ₀, hseq⟩ :=
    exists_seq_norm_sub_eq_and_tendsto_toWeakSpace_of_not_isBangBang hUc hUconv hnot
  let η : ℝ := min δ δ₀
  have hη_pos : 0 < η := lt_min hδ hδ₀
  have hη_le_δ : η ≤ δ := min_le_left δ δ₀
  have hη_le_δ₀ : η ≤ δ₀ := min_le_right δ δ₀
  obtain ⟨uSeq, hnorm, hweak⟩ := hseq η hη_pos hη_le_δ₀
  have hgrow_seq : ∀ n : ℕ, J uStar + ω η ≤ J (uSeq n) := by
    intro n
    have hne : uSeq n ≠ uStar := by
      intro heq
      have h0 : ‖(uSeq n).1 - uStar.1‖ = 0 := by simp [heq]
      linarith [hnorm n]
    have hball : ‖(uSeq n).1 - uStar.1‖ ≤ δ := (hnorm n).le.trans hη_le_δ
    simpa only [hnorm n] using hgrowth (uSeq n) hne hball
  have hJlim : Tendsto (fun n ↦ J (uSeq n)) atTop (𝓝 (J uStar)) :=
    (isWeakSeqContinuousOn_def (feasibleSet U μ) J ▸ hJ) uSeq uStar hweak
  have hle : J uStar + ω η ≤ J uStar :=
    ge_of_tendsto hJlim (Eventually.of_forall hgrow_seq)
  linarith [hω η hη_pos]

/-- Under `StandingAssumption`, a positive growth condition around $u^*$ on a closed ball of
radius $\delta > 0$ implies that $u^*$ is a bang-bang strict local minimizer with
$\delta \le \hat r_{u^*}$. -/
theorem StandingAssumption.isBangBang_and_isStrictLocalMinimizer_of_growth
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    {uStar : feasibleSet U μ} {δ : ℝ} (hδ : 0 < δ) {ω : ℝ → ℝ}
    (hω : ∀ t, 0 < t → 0 < ω t)
    (hgrowth : ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ →
      J uStar + ω ‖u.1 - uStar.1‖ ≤ J u) :
    IsBangBang U μ uStar.1 ∧ IsStrictLocalMinimizer J uStar ∧
      ENNReal.ofReal δ ≤ strictMinimalityRadius J uStar := by
  have := hSA.isAtomless
  have := hSA.isFiniteMeasure
  exact Papers.arxiv_2307_05418.isBangBang_and_isStrictLocalMinimizer_of_growth
    hSA.isCompact hSA.convex hSA.weakSeqContinuous hδ hω hgrowth

private lemma strict_lt_of_ofReal_lt_strictMinimalityRadius {J : feasibleSet U μ → ℝ}
    {uStar : feasibleSet U μ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ_lt : ENNReal.ofReal δ < strictMinimalityRadius J uStar) :
    ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ → J uStar < J u := by
  rw [strictMinimalityRadius_def, lt_sSup_iff] at hδ_lt
  obtain ⟨_, ⟨r, hr, rfl⟩, hlt⟩ := hδ_lt
  rw [ENNReal.ofReal_eq_coe_nnreal hδ, ENNReal.coe_lt_coe] at hlt
  exact fun u hne hu ↦ hr u hne (hu.trans (NNReal.coe_lt_coe.mpr hlt).le)

private lemma exists_norm_sub_eq_of_lt_sSup (hUconv : Convex ℝ U)
    {uStar : feasibleSet U μ} {δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : δ < sSup (Set.range fun u : feasibleSet U μ ↦ ‖u.1 - uStar.1‖)) :
    ∃ u : feasibleSet U μ, ‖u.1 - uStar.1‖ = δ := by
  have hne : (Set.range fun u : feasibleSet U μ ↦ ‖u.1 - uStar.1‖).Nonempty := ⟨_, uStar, rfl⟩
  obtain ⟨_, ⟨u₁, rfl⟩, hu₁⟩ := exists_lt_of_lt_csSup hne hδ_lt
  have hnorm_pos : 0 < ‖u₁.1 - uStar.1‖ := hδ.trans hu₁
  let t : ℝ := δ / ‖u₁.1 - uStar.1‖
  have ht_nonneg : 0 ≤ t := div_nonneg hδ.le hnorm_pos.le
  have ht_le : t ≤ 1 := (div_le_one hnorm_pos).mpr hu₁.le
  have hu_mem : (1 - t) • uStar.1 + t • u₁.1 ∈ feasibleSet U μ :=
    convex_feasibleSet hUconv μ uStar.2 u₁.2 (sub_nonneg.mpr ht_le) ht_nonneg
      (sub_add_cancel 1 t)
  refine ⟨⟨(1 - t) • uStar.1 + t • u₁.1, hu_mem⟩, ?_⟩
  have hdiff : (1 - t) • uStar.1 + t • u₁.1 - uStar.1 = t • (u₁.1 - uStar.1) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg ht_nonneg]
  exact div_mul_cancel₀ δ hnorm_pos.ne'

private noncomputable def shellGapSet (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ)
    (δ η : ℝ) : Set ℝ :=
  {y : ℝ | ∃ u : feasibleSet U μ, η ≤ ‖u.1 - uStar.1‖ ∧ ‖u.1 - uStar.1‖ ≤ δ ∧ J u - J uStar = y}

private noncomputable def growthModulus (J : feasibleSet U μ → ℝ) (uStar : feasibleSet U μ)
    (δ η : ℝ) : ℝ :=
  sInf (shellGapSet J uStar δ η)

private lemma shellGapSet_nonempty (hUconv : Convex ℝ U) {J : feasibleSet U μ → ℝ}
    {uStar : feasibleSet U μ} {δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : δ < sSup (Set.range fun u : feasibleSet U μ ↦ ‖u.1 - uStar.1‖))
    {η : ℝ} (hη : η ≤ δ) :
    (shellGapSet J uStar δ η).Nonempty := by
  obtain ⟨uδ, huδ⟩ := exists_norm_sub_eq_of_lt_sSup hUconv hδ hδ_lt
  exact ⟨J uδ - J uStar, uδ, huδ.symm ▸ hη, huδ.le, rfl⟩

private lemma zero_le_of_mem_shellGapSet {J : feasibleSet U μ → ℝ} {uStar : feasibleSet U μ}
    {δ : ℝ} (hstrict : ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ → J uStar < J u)
    {η : ℝ} (hη_pos : 0 < η) {y : ℝ} (hy : y ∈ shellGapSet J uStar δ η) : 0 ≤ y := by
  rcases hy with ⟨u, hu_ge, hu_le, rfl⟩
  have hne : u ≠ uStar := by
    intro heq
    have h0 : ‖u.1 - uStar.1‖ = 0 := by simp [heq]
    linarith
  exact sub_nonneg.mpr (hstrict u hne hu_le).le

private lemma bddBelow_shellGapSet {J : feasibleSet U μ → ℝ} {uStar : feasibleSet U μ}
    {δ : ℝ} (hstrict : ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ → J uStar < J u)
    {η : ℝ} (hη_pos : 0 < η) :
    BddBelow (shellGapSet J uStar δ η) :=
  ⟨0, fun _ hy ↦ zero_le_of_mem_shellGapSet hstrict hη_pos hy⟩

private lemma growthModulus_pos [IsFiniteMeasure μ] (hUc : IsCompact U) (hUconv : Convex ℝ U)
    {J : feasibleSet U μ → ℝ} (hJ : IsWeakSeqContinuousOn (feasibleSet U μ) J)
    {uStar : feasibleSet U μ} (hbb : IsBangBang U μ uStar.1)
    {δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : δ < sSup (Set.range fun u : feasibleSet U μ ↦ ‖u.1 - uStar.1‖))
    (hstrict : ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ → J uStar < J u)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ δ) :
    0 < growthModulus J uStar δ η := by
  have hne : (shellGapSet J uStar δ η).Nonempty := shellGapSet_nonempty hUconv hδ hδ_lt hη_le
  have hnonneg : 0 ≤ growthModulus J uStar δ η :=
    le_csInf hne fun _ hy ↦ zero_le_of_mem_shellGapSet hstrict hη_pos hy
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hzero' : growthModulus J uStar δ η = 0 := hzero.symm
  have hex : ∀ n : ℕ, ∃ u : feasibleSet U μ,
      η ≤ ‖u.1 - uStar.1‖ ∧ ‖u.1 - uStar.1‖ ≤ δ ∧ J u - J uStar < 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : growthModulus J uStar δ η < 1 / ((n : ℝ) + 1) := by
      rw [hzero']
      positivity
    obtain ⟨_, ⟨u, hu_ge, hu_le, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨u, hu_ge, hu_le, hy⟩
  choose uSeq hu_ge hu_le hu_lt using hex
  obtain ⟨uHat, φ, hφ, hweak⟩ := extract_weak_subseq_feasibleSet hUc hUconv uSeq
  have hball_hat : ‖uHat.1 - uStar.1‖ ≤ δ :=
    norm_sub_le_of_tendsto_toWeakSpace (fun k ↦ hu_le (φ k)) hweak
  have hJ_diff_nonneg : ∀ k : ℕ, 0 ≤ J (uSeq (φ k)) - J uStar := by
    intro k
    have hne_k : uSeq (φ k) ≠ uStar := by
      intro heq
      have h0 : ‖(uSeq (φ k)).1 - uStar.1‖ = 0 := by simp [heq]
      linarith [hu_ge (φ k)]
    exact sub_nonneg.mpr (hstrict (uSeq (φ k)) hne_k (hu_le (φ k))).le
  have hJ_diff_le : ∀ k : ℕ, J (uSeq (φ k)) - J uStar ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
    have hdiv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (hu_lt (φ k)).le.trans hdiv
  have hdiff_zero : Tendsto (fun k ↦ J (uSeq (φ k)) - J uStar) atTop (𝓝 0) :=
    squeeze_zero hJ_diff_nonneg hJ_diff_le (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hJlim : Tendsto (fun k ↦ J (uSeq (φ k))) atTop (𝓝 (J uHat)) :=
    (isWeakSeqContinuousOn_def (feasibleSet U μ) J ▸ hJ) (fun k ↦ uSeq (φ k)) uHat hweak
  have hdiff_hat : Tendsto (fun k ↦ J (uSeq (φ k)) - J uStar) atTop (𝓝 (J uHat - J uStar)) :=
    hJlim.sub_const (J uStar)
  have heq_J : J uHat = J uStar := sub_eq_zero.mp (tendsto_nhds_unique hdiff_hat hdiff_zero)
  have huHat_eq : uHat = uStar := by
    by_contra hne_hat
    linarith [hstrict uHat hne_hat hball_hat]
  have hweak_star :
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) (uSeq (φ k)).1)
        atTop (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 1 μ) uStar.1)) :=
    huHat_eq ▸ hweak
  have hstrong : Tendsto (fun k ↦ (uSeq (φ k)).1) atTop (𝓝 uStar.1) :=
    tendsto_of_tendsto_toWeakSpace_of_isBangBang hUc hUconv hbb hweak_star
  have hnorm_lim : Tendsto (fun k ↦ ‖(uSeq (φ k)).1 - uStar.1‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hstrong
  have hη_le_zero : η ≤ 0 := ge_of_tendsto hnorm_lim (Eventually.of_forall fun k ↦ hu_ge (φ k))
  linarith

/-- If $u^* \in \mathcal U$ is a bang-bang strict local minimizer and $\mathcal J$ is weakly
sequentially continuous, then for a suitable radius $\delta \in (0, \hat r_{u^*})$ there exists a
non-decreasing function $\omega : (0, \infty) \to (0, \infty)$ satisfying the growth inequality
$\mathcal J(u) \ge \mathcal J(u^*) + \omega(\|u - u^*\|_{L^1})$ on the closed $\delta$-ball
around $u^*$. -/
theorem exists_monotone_growth_of_isStrictLocalMinimizer_of_isBangBang
    [IsFiniteMeasure μ] (hUc : IsCompact U) (hUconv : Convex ℝ U)
    {J : feasibleSet U μ → ℝ} (hJ : IsWeakSeqContinuousOn (feasibleSet U μ) J)
    {uStar : feasibleSet U μ} (hmin : IsStrictLocalMinimizer J uStar)
    (hbb : IsBangBang U μ uStar.1) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < strictMinimalityRadius J uStar ∧
      ∃ ω : ℝ → ℝ, (∀ t, 0 < t → 0 < ω t) ∧ MonotoneOn ω (Set.Ioi 0) ∧
        ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ →
          J uStar + ω ‖u.1 - uStar.1‖ ≤ J u := by
  let S : Set ℝ := Set.range fun u : feasibleSet U μ ↦ ‖u.1 - uStar.1‖
  have hSne : S.Nonempty := ⟨_, uStar, rfl⟩
  have hSbdd : BddAbove S := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_feasibleSet hUc.isBounded (μ := μ))
    refine ⟨C + ‖uStar.1‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (norm_sub_le u.1 uStar.1).trans (add_le_add (hC u.1 u.2) le_rfl)
  let M : ℝ := sSup S
  have hM_nonneg : 0 ≤ M := le_csSup hSbdd ⟨uStar, by simp⟩
  rcases eq_or_lt_of_le hM_nonneg with hM_zero | hM_pos
  · have hu_eq : ∀ u : feasibleSet U μ, u = uStar := by
      intro u
      have hle : ‖u.1 - uStar.1‖ ≤ M := le_csSup hSbdd ⟨u, rfl⟩
      have h0 : ‖u.1 - uStar.1‖ = 0 := le_antisymm (hM_zero ▸ hle) (norm_nonneg _)
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h0))
    have htop : strictMinimalityRadius J uStar = ⊤ :=
      isStrictGlobalMinimizer_iff.mpr fun u hne ↦ absurd (hu_eq u) hne
    refine ⟨1, one_pos, ?_, fun _ ↦ 1, fun _ _ ↦ one_pos, monotoneOn_const, fun u hne _ ↦ ?_⟩
    · rw [htop]
      exact ENNReal.ofReal_lt_top
    · exact absurd (hu_eq u) hne
  · let R : ℝ≥0∞ := min (ENNReal.ofReal M) (strictMinimalityRadius J uStar)
    have hR_pos : 0 < R := lt_min (ENNReal.ofReal_pos.mpr hM_pos) hmin
    have hR_ne_top : R ≠ ⊤ := ((min_le_left _ _).trans_lt ENNReal.ofReal_lt_top).ne
    have hR_toReal_pos : 0 < R.toReal := ENNReal.toReal_pos hR_pos.ne' hR_ne_top
    let δ : ℝ := R.toReal / 2
    have hδ_pos : 0 < δ := half_pos hR_toReal_pos
    have hδ_lt_R : ENNReal.ofReal δ < R := by
      have hhalf : δ < R.toReal := half_lt_self hR_toReal_pos
      calc
        ENNReal.ofReal δ < ENNReal.ofReal R.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hR_toReal_pos).mpr hhalf
        _ = R := ENNReal.ofReal_toReal hR_ne_top
    have hδ_lt_M : δ < M :=
      (ENNReal.ofReal_lt_ofReal_iff hM_pos).mp (hδ_lt_R.trans_le (min_le_left _ _))
    have hδ_lt_rad : ENNReal.ofReal δ < strictMinimalityRadius J uStar :=
      hδ_lt_R.trans_le (min_le_right _ _)
    have hstrict : ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ → J uStar < J u :=
      strict_lt_of_ofReal_lt_strictMinimalityRadius hδ_pos.le hδ_lt_rad
    let ω : ℝ → ℝ := fun η ↦ growthModulus J uStar δ (min η δ)
    refine ⟨δ, hδ_pos, hδ_lt_rad, ω, ?_, ?_, ?_⟩
    · intro t ht
      exact growthModulus_pos hUc hUconv hJ hbb hδ_pos hδ_lt_M hstrict
        (lt_min ht hδ_pos) (min_le_right t δ)
    · intro η₁ hη₁ η₂ hη₂ hle
      have h1_pos : 0 < min η₁ δ := lt_min hη₁ hδ_pos
      have h2_le : min η₂ δ ≤ δ := min_le_right η₂ δ
      have hmin_le : min η₁ δ ≤ min η₂ δ := min_le_min hle le_rfl
      have hsub : shellGapSet J uStar δ (min η₂ δ) ⊆ shellGapSet J uStar δ (min η₁ δ) := by
        rintro y ⟨u, hu_ge, hu_le, rfl⟩
        exact ⟨u, hmin_le.trans hu_ge, hu_le, rfl⟩
      exact csInf_le_csInf (bddBelow_shellGapSet hstrict h1_pos)
        (shellGapSet_nonempty hUconv hδ_pos hδ_lt_M h2_le) hsub
    · intro u hne hball
      have hnorm_pos : 0 < ‖u.1 - uStar.1‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (mt Subtype.ext hne))
      have hbdd : BddBelow (shellGapSet J uStar δ ‖u.1 - uStar.1‖) :=
        bddBelow_shellGapSet hstrict hnorm_pos
      have hmem : J u - J uStar ∈ shellGapSet J uStar δ ‖u.1 - uStar.1‖ :=
        ⟨u, le_rfl, hball, rfl⟩
      have hle : growthModulus J uStar δ ‖u.1 - uStar.1‖ ≤ J u - J uStar := csInf_le hbdd hmem
      have hω_eq : ω ‖u.1 - uStar.1‖ = growthModulus J uStar δ ‖u.1 - uStar.1‖ := by
        simp [ω, min_eq_left hball]
      linarith

/-- Under `StandingAssumption`, any bang-bang strict local minimizer $u^*$ admits a radius
$\delta \in (0, \hat r_{u^*})$ and a non-decreasing growth function
$\omega : (0, \infty) \to (0, \infty)$ such that
$\mathcal J(u) \ge \mathcal J(u^*) + \omega(\|u - u^*\|_{L^1})$ on the closed $\delta$-ball
around $u^*$. -/
theorem StandingAssumption.exists_growth_of_isStrictLocalMinimizer_of_isBangBang
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    {uStar : feasibleSet U μ} (hmin : IsStrictLocalMinimizer J uStar)
    (hbb : IsBangBang U μ uStar.1) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < strictMinimalityRadius J uStar ∧
      ∃ ω : ℝ → ℝ, (∀ t, 0 < t → 0 < ω t) ∧ MonotoneOn ω (Set.Ioi 0) ∧
        ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ δ →
          J uStar + ω ‖u.1 - uStar.1‖ ≤ J u := by
  have := hSA.isFiniteMeasure
  exact exists_monotone_growth_of_isStrictLocalMinimizer_of_isBangBang
    hSA.isCompact hSA.convex hSA.weakSeqContinuous hmin hbb

end Growth

end Papers.arxiv_2307_05418
