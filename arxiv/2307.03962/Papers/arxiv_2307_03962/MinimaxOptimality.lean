module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03962.Model
public import Papers.arxiv_2307_03962.PutEquivalence
public import Papers.arxiv_2307_03962.OptimalThresholds

import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
import Mathlib.Algebra.Order.Chebyshev

/-!
# Finite-Sample Minimax Optimality of Block Design Schemes and Shrinkage Improvement

This module formalizes the single-client uniform Fisher trace `uniformChannelFisher` and its
corner-convexity upper bound under $\varepsilon$-LDP, the exact finite-$n$ unbiased minimax lower
bound $L_n(v, k^*, \varepsilon) \le M_n^{\mathrm{unbiased}}(v, \varepsilon)$ over all
$\varepsilon$-LDP schemes (with and without shared randomness), the finite-$n$ shrinkage strict
improvement $M_n(v, \varepsilon) < M_n^{\mathrm{unbiased}}(v, \varepsilon)$, and concrete binary
randomized-response risk and minimax witnesses on `Fin 2`. It re-exports
`Papers.arxiv_2307_03962.OptimalThresholds` (`blockDesignRisk`, `optThresh`, `optKSets`, `kStar`).

## Main declarations

- `Papers.arxiv_2307_03962.uniformChannelFisher`,
  `Papers.arxiv_2307_03962.uniformChannelFisher_def`,
  `Papers.arxiv_2307_03962.uniformChannelFisher_nonneg`,
  `Papers.arxiv_2307_03962.uniformChannelFisher_le_of_isNoSharedLDP`,
  `Papers.arxiv_2307_03962.uniformChannelFisher_le_div_blockDesignRisk`: single-client uniform
  Fisher trace and corner-convexity upper bound under `IsNoSharedLDP`.
- `Papers.arxiv_2307_03962.blockDesignRisk_kStar_le_noSharedExpectedSqError_uniform`,
  `Papers.arxiv_2307_03962.blockDesignRisk_kStar_le_unbiasedNoSharedOptimalPUT`,
  `Papers.arxiv_2307_03962.blockDesignRisk_kStar_le_unbiasedOptimalPUT`: finite-$n$ unbiased
  minimax lower bound.
- `Papers.arxiv_2307_03962.noSharedSchemeLoss_pos_of_unbiased`,
  `Papers.arxiv_2307_03962.exists_shrunk_noSharedSchemeLoss_lt`,
  `Papers.arxiv_2307_03962.optimalPUT_lt_noSharedSchemeLoss`,
  `Papers.arxiv_2307_03962.optimalPUT_lt_unbiasedOptimalPUT`: strict shrinkage improvement over
  unbiased $\varepsilon$-LDP schemes at every finite $n \ge 1$.
- `Papers.arxiv_2307_03962.blockDesignRisk_two_one_eq_binaryRR`,
  `Papers.arxiv_2307_03962.blockDesignRisk_two_one_eq_noSharedSchemeLoss_binaryRR`,
  `Papers.arxiv_2307_03962.unbiasedOptimalPUT_two`: concrete binary randomized-response risk and
  minimax witness for $v = 2$.

## Source correspondence

From `block.tex`:

- Minimax optimality remark (`block.tex:185`):
  `Papers.arxiv_2307_03962.uniformChannelFisher`,
  `Papers.arxiv_2307_03962.uniformChannelFisher_le_of_isNoSharedLDP`,
  `Papers.arxiv_2307_03962.blockDesignRisk_kStar_le_unbiasedOptimalPUT`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_03962

open InformationTheory

open ProbabilityTheory

section ChannelFisherTrace

/-- Single-client uniform Fisher trace of a channel
$\tilde{Q} : \mathrm{Fin}\,v \to Z \to \mathbb{R}$:
$\sum_{z \in Z} \frac{\sum_x \tilde{Q}(z \mid x)^2 - (\sum_x \tilde{Q}(z \mid x))^2 / v}
{(\sum_x \tilde{Q}(z \mid x)) / v}$. -/
noncomputable def uniformChannelFisher (v : ℕ) {Z : Type*} [Fintype Z]
    (tildeQ : Fin v → Z → ℝ) : ℝ :=
  ∑ z : Z,
    (∑ x : Fin v, tildeQ x z ^ 2 - (∑ x : Fin v, tildeQ x z) ^ 2 / (v : ℝ)) /
      ((∑ x : Fin v, tildeQ x z) / (v : ℝ))

/-- Unfolding formula for `Papers.arxiv_2307_03962.uniformChannelFisher`. -/
lemma uniformChannelFisher_def (v : ℕ) {Z : Type*} [Fintype Z] (tildeQ : Fin v → Z → ℝ) :
    uniformChannelFisher v tildeQ =
      ∑ z : Z,
        (∑ x : Fin v, tildeQ x z ^ 2 - (∑ x : Fin v, tildeQ x z) ^ 2 / (v : ℝ)) /
          ((∑ x : Fin v, tildeQ x z) / (v : ℝ)) := by rfl

/-- Nonnegativity of `uniformChannelFisher` when $\tilde{Q} \ge 0$ and $v > 0$. -/
lemma uniformChannelFisher_nonneg {v : ℕ} (hv : 0 < v) {Z : Type*} [Fintype Z]
    {tildeQ : Fin v → Z → ℝ} (hQ : ∀ x z, 0 ≤ tildeQ x z) :
    0 ≤ uniformChannelFisher v tildeQ := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  refine Finset.sum_nonneg fun z _ ↦ div_nonneg ?_ ?_
  · have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x : Fin v ↦ tildeQ x z)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    rw [sub_nonneg, div_le_iff₀ hv_pos, mul_comm]
    exact hcs
  · exact div_nonneg (Finset.sum_nonneg fun x _ ↦ hQ x z) hv_pos.le

private lemma sq_sum_ratio_convex_step {v : ℕ} {e : ℝ} (he : 1 ≤ e) :
    ∀ {w : Fin v → ℝ}, (∀ x, w x ∈ Set.Icc 1 e) →
      ∃ w' : Fin v → ℝ, (∀ x, w' x = 1 ∨ w' x = e) ∧
        (∑ x : Fin v, w x ^ 2) / (∑ x : Fin v, w x) ^ 2 ≤
          (∑ x : Fin v, w' x ^ 2) / (∑ x : Fin v, w' x) ^ 2 := by
  classical
  have hstep : ∀ (n : ℕ) (w : Fin v → ℝ),
      (∀ x, w x ∈ Set.Icc 1 e) →
      (Finset.univ.filter fun x : Fin v ↦ w x ≠ 1 ∧ w x ≠ e).card ≤ n →
      ∃ w' : Fin v → ℝ, (∀ x, w' x = 1 ∨ w' x = e) ∧
        (∑ x : Fin v, w x ^ 2) / (∑ x : Fin v, w x) ^ 2 ≤
          (∑ x : Fin v, w' x ^ 2) / (∑ x : Fin v, w' x) ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro w hw hcard
      have hfilt : Finset.univ.filter (fun x : Fin v ↦ w x ≠ 1 ∧ w x ≠ e) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      refine ⟨w, fun x ↦ ?_, le_rfl⟩
      by_contra hnot
      push Not at hnot
      have hx : x ∈ Finset.univ.filter (fun x : Fin v ↦ w x ≠ 1 ∧ w x ≠ e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnot⟩
      rw [hfilt] at hx
      exact Finset.notMem_empty x hx
    | succ n ih =>
      intro w hw hcard
      by_cases hempty : (Finset.univ.filter fun x : Fin v ↦ w x ≠ 1 ∧ w x ≠ e) = ∅
      · refine ⟨w, fun x ↦ ?_, le_rfl⟩
        by_contra hnot
        push Not at hnot
        have hx : x ∈ Finset.univ.filter (fun x : Fin v ↦ w x ≠ 1 ∧ w x ≠ e) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnot⟩
        rw [hempty] at hx
        exact Finset.notMem_empty x hx
      · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        let A : ℝ := ∑ x ∈ Finset.univ.erase x₀, w x
        let B : ℝ := ∑ x ∈ Finset.univ.erase x₀, w x ^ 2
        have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun x _ ↦ by linarith [(hw x).1]
        have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun x _ ↦ sq_nonneg (w x)
        have hBA : B ≤ A ^ 2 := by
          have hsum_sq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ.erase x₀)
            (f := fun x ↦ w x) (fun x _ ↦ by linarith [(hw x).1])
          exact hsum_sq
        have hw0_pos : 0 < w x₀ := by linarith [(hw x₀).1]
        let f1 : ℝ := (1 + B) / (1 + A) ^ 2
        let fe : ℝ := (e ^ 2 + B) / (e + A) ^ 2
        let K : ℝ := max f1 fe
        have hK_le1 : K ≤ 1 := by
          rw [max_le_iff]
          constructor
          · rw [div_le_one (by positivity)]
            nlinarith
          · rw [div_le_one (by positivity)]
            nlinarith
        have hK_nonneg : 0 ≤ K := le_trans (by positivity) (le_max_left f1 fe)
        let q : ℝ → ℝ := fun t ↦ (t ^ 2 + B) - K * (t + A) ^ 2
        have hq_convex : ConvexOn ℝ (Set.Icc 1 e) q := by
          have hc1 : ConvexOn ℝ (Set.Icc 1 e) (fun t : ℝ ↦ t ^ 2) :=
            (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).subset
              (Set.subset_univ _) (convex_Icc 1 e)
          have hq_eq : q = fun t : ℝ ↦ (1 - K) * t ^ 2 + (-2 * K * A) * t + (B - K * A ^ 2) := by
            ext t; simp only [q]; ring
          rw [hq_eq]
          refine (hc1.smul (sub_nonneg.mpr hK_le1)).add
            ((LinearMap.mul ℝ ℝ (-2 * K * A)).convexOn (convex_Icc 1 e)) |>.add
            (convexOn_const (B - K * A ^ 2) (convex_Icc 1 e))
        have hq1 : q 1 ≤ 0 := by
          dsimp [q]
          have hle : f1 ≤ K := le_max_left f1 fe
          have hden : 0 < (1 + A) ^ 2 := by positivity
          have hm : 1 + B ≤ K * (1 + A) ^ 2 := (div_le_iff₀ hden).mp hle
          linarith
        have hqe : q e ≤ 0 := by
          dsimp [q]
          have hle : fe ≤ K := le_max_right f1 fe
          have hden : 0 < (e + A) ^ 2 := by positivity
          have hm : e ^ 2 + B ≤ K * (e + A) ^ 2 := (div_le_iff₀ hden).mp hle
          linarith
        have hq_mid : q (w x₀) ≤ 0 := by
          rcases eq_or_lt_of_le he with rfl | h1e
          · have hw_eq : w x₀ = 1 := le_antisymm (hw x₀).2 (hw x₀).1
            rw [hw_eq]; exact hq1
          · let α : ℝ := (e - w x₀) / (e - 1)
            let β : ℝ := (w x₀ - 1) / (e - 1)
            have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr (hw x₀).2) (sub_nonneg.mpr he)
            have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr (hw x₀).1) (sub_nonneg.mpr he)
            have hsum : α + β = 1 := by
              dsimp [α, β]; field_simp [(sub_pos.mpr h1e).ne']; ring
            have hcomb : α * 1 + β * e = w x₀ := by
              dsimp [α, β]
              field_simp [(sub_pos.mpr h1e).ne']; ring
            have hcv := hq_convex.2 (Set.left_mem_Icc.mpr he) (Set.right_mem_Icc.mpr he)
              hα hβ hsum
            rw [smul_eq_mul, smul_eq_mul] at hcv
            rw [hcomb] at hcv
            have hrhs : α * q 1 + β * q e ≤ 0 :=
              add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα hq1)
                (mul_nonpos_of_nonneg_of_nonpos hβ hqe)
            exact hcv.trans hrhs
        have hsum_w : ∑ x : Fin v, w x = w x₀ + A :=
          (Finset.add_sum_erase Finset.univ w (Finset.mem_univ x₀)).symm
        have hsum_w2 : ∑ x : Fin v, w x ^ 2 = w x₀ ^ 2 + B :=
          (Finset.add_sum_erase Finset.univ (fun x ↦ w x ^ 2) (Finset.mem_univ x₀)).symm
        have hval_le : (∑ x : Fin v, w x ^ 2) / (∑ x : Fin v, w x) ^ 2 ≤ K := by
          rw [hsum_w, hsum_w2]
          have hden : 0 < (w x₀ + A) ^ 2 := by positivity
          rw [div_le_iff₀ hden]
          dsimp [q] at hq_mid
          linarith
        let c : ℝ := if f1 ≤ fe then e else 1
        have hc_val : c = 1 ∨ c = e := by dsimp [c]; split_ifs <;> simp
        have hK_eq : K = (c ^ 2 + B) / (c + A) ^ 2 := by
          dsimp [K, c]; split_ifs with h
          · exact max_eq_right h
          · simpa [f1] using max_eq_left (le_of_not_ge h)
        let w₁ : Fin v → ℝ := Function.update w x₀ c
        have hw₁ : ∀ x, w₁ x ∈ Set.Icc 1 e := fun x ↦ by
          dsimp [w₁]
          by_cases hx : x = x₀
          · subst hx; simp only [Function.update_self]
            rcases hc_val with h1 | h2
            · rw [h1]; exact Set.left_mem_Icc.mpr he
            · rw [h2]; exact Set.right_mem_Icc.mpr he
          · rw [Function.update_of_ne hx]; exact hw x
        have hsum_w₁ : ∑ x : Fin v, w₁ x = c + A := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
          simp only [w₁, Function.update_self]
          congr 1
          exact Finset.sum_congr rfl fun x hx ↦
            Function.update_of_ne (Finset.mem_erase.mp hx).1 c w
        have hsum_w₁2 : ∑ x : Fin v, w₁ x ^ 2 = c ^ 2 + B := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
          simp only [w₁, Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hx).1 c w]
        have hfilt_sub : (Finset.univ.filter fun x : Fin v ↦ w₁ x ≠ 1 ∧ w₁ x ≠ e) ⊆
            (Finset.univ.filter fun x : Fin v ↦ w x ≠ 1 ∧ w x ≠ e).erase x₀ := by
          intro x hx
          rw [Finset.mem_filter] at hx
          have hxne : x ≠ x₀ := by
            rintro rfl
            simp only [w₁, Function.update_self] at hx
            rcases hc_val with h1 | h2
            · exact hx.2.1 h1
            · exact hx.2.2 h2
          refine Finset.mem_erase.mpr ⟨hxne, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩⟩
          simpa [w₁, hxne] using hx.2
        have hcard1 : (Finset.univ.filter fun x : Fin v ↦ w₁ x ≠ 1 ∧ w₁ x ≠ e).card ≤ n := by
          have hlt := Finset.card_le_card hfilt_sub
          rw [Finset.card_erase_of_mem hx₀] at hlt
          omega
        obtain ⟨w', hw'_val, hw'_le⟩ := ih w₁ hw₁ hcard1
        refine ⟨w', hw'_val, hval_le.trans ?_⟩
        rw [hK_eq, ← hsum_w₁, ← hsum_w₁2]
        exact hw'_le
  intro w hw
  exact hstep v w hw ((Finset.card_filter_le _ _).trans (by simp))

/-- Corner-convexity bound on `uniformChannelFisher` for any $\varepsilon$-LDP mechanism
without shared randomness (`IsNoSharedLDP tildeQ ε`):
$\mathrm{uniformChannelFisher}(v, \tilde{Q}) \le
\frac{v k^* (v - k^*) (e^\varepsilon - 1)^2}{(k^* e^\varepsilon + v - k^*)^2}$. -/
theorem uniformChannelFisher_le_of_isNoSharedLDP {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    {Z : Type*} [Fintype Z] {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε) :
    uniformChannelFisher v tildeQ ≤
      (v : ℝ) * (kStar v ε : ℝ) * ((v : ℝ) - (kStar v ε : ℝ)) * (Real.exp ε - 1) ^ 2 /
        ((kStar v ε : ℝ) * Real.exp ε + (v : ℝ) - (kStar v ε : ℝ)) ^ 2 := by
  classical
  have hv_pos : 0 < v := by omega
  have hv_real_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv_pos
  have hexp_ge1 : 1 ≤ Real.exp ε := Real.one_le_exp hε.le
  have hk_pos : 0 < kStar v ε := kStar_pos hv hε
  have hk_lt : kStar v ε < v := kStar_lt hv hε
  let M : ℝ := (v : ℝ) * (kStar v ε : ℝ) * ((v : ℝ) - (kStar v ε : ℝ)) * (Real.exp ε - 1) ^ 2 /
    ((kStar v ε : ℝ) * Real.exp ε + (v : ℝ) - (kStar v ε : ℝ)) ^ 2
  have hM_nonneg : 0 ≤ M := by
    have : (0 : ℝ) ≤ (v : ℝ) - (kStar v ε : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hk_lt.le)
    positivity
  have hterm : ∀ z : Z,
      (∑ x : Fin v, tildeQ x z ^ 2 - (∑ x : Fin v, tildeQ x z) ^ 2 / (v : ℝ)) /
          ((∑ x : Fin v, tildeQ x z) / (v : ℝ)) ≤
        ((∑ x : Fin v, tildeQ x z) / (v : ℝ)) * M := by
    intro z
    obtain ⟨x₀, hx₀⟩ := hLDP.exists_pos z
    have hpos_all : ∀ x : Fin v, 0 < tildeQ x z := by
      intro x
      have hle := hLDP.pointwise x₀ x z
      have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
      nlinarith
    let S : Finset ℝ := Finset.univ.image (fun x : Fin v ↦ tildeQ x z)
    have hS_ne : S.Nonempty := ⟨tildeQ x₀ z, Finset.mem_image.mpr ⟨x₀, Finset.mem_univ x₀, rfl⟩⟩
    let c : ℝ := S.min' hS_ne
    have hc_mem : c ∈ S := S.min'_mem hS_ne
    obtain ⟨xc, _, hxc⟩ := Finset.mem_image.mp hc_mem
    have hc_pos : 0 < c := by rw [← hxc]; exact hpos_all xc
    let w : Fin v → ℝ := fun x ↦ tildeQ x z / c
    have hw : ∀ x : Fin v, w x ∈ Set.Icc 1 (Real.exp ε) := by
      intro x
      refine ⟨?_, ?_⟩
      · have hle : c ≤ tildeQ x z :=
          S.min'_le (tildeQ x z) (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
        exact (one_le_div hc_pos).mpr hle
      · have hle : tildeQ x z ≤ Real.exp ε * c := by
          rw [← hxc]
          exact hLDP.pointwise x xc z
        exact (div_le_iff₀ hc_pos).mpr hle
    obtain ⟨w', hw'_corner, hw'_le⟩ := sq_sum_ratio_convex_step hexp_ge1 hw
    have hsum_q_pos : 0 < ∑ x : Fin v, tildeQ x z :=
      Finset.sum_pos (fun x _ ↦ hpos_all x) ⟨x₀, Finset.mem_univ x₀⟩
    have hsum_w_pos : 0 < ∑ x : Fin v, w x := by
      have : ∑ x : Fin v, w x = (∑ x : Fin v, tildeQ x z) / c := by
        simp only [w, ← Finset.sum_div]
      rw [this]
      exact div_pos hsum_q_pos hc_pos
    have hLHS_eq :
        (∑ x : Fin v, tildeQ x z ^ 2 - (∑ x : Fin v, tildeQ x z) ^ 2 / (v : ℝ)) /
            ((∑ x : Fin v, tildeQ x z) / (v : ℝ)) =
          ((∑ x : Fin v, tildeQ x z) / (v : ℝ)) *
            ((v : ℝ) ^ 2 * ((∑ x : Fin v, w x ^ 2) / (∑ x : Fin v, w x) ^ 2) - (v : ℝ)) := by
      have h1 : ∑ x : Fin v, tildeQ x z = c * ∑ x : Fin v, w x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by dsimp [w]; field_simp [hc_pos.ne']
      have h2 : ∑ x : Fin v, tildeQ x z ^ 2 = c ^ 2 * ∑ x : Fin v, w x ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp [w]; field_simp [hc_pos.ne']
      rw [h1, h2]
      field_simp [hc_pos.ne', hv_real_pos.ne', hsum_w_pos.ne']
    let A : Finset (Fin v) := Finset.univ.filter fun x ↦ w' x = Real.exp ε
    let k : ℕ := A.card
    have hk_le_v : k ≤ v := (Finset.card_filter_le _ _).trans (by simp)
    have hcorner_bound :
        (v : ℝ) ^ 2 * ((∑ x : Fin v, w' x ^ 2) / (∑ x : Fin v, w' x) ^ 2) - (v : ℝ) ≤ M := by
      rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk_pos'
      · have hk0' : k = 0 := hk0.symm
        have hA_empty : A = ∅ := Finset.card_eq_zero.mp hk0'
        have hw'1 : ∀ x : Fin v, w' x = 1 := fun x ↦ by
          rcases hw'_corner x with h1 | he
          · exact h1
          · exfalso
            have : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, he⟩
            rw [hA_empty] at this
            exact Finset.notMem_empty x this
        have hs1 : ∑ x : Fin v, w' x = (v : ℝ) := by
          simp [hw'1]
        have hs2 : ∑ x : Fin v, w' x ^ 2 = (v : ℝ) := by
          simp [hw'1]
        rw [hs1, hs2]
        have hzero : (v : ℝ) ^ 2 * ((v : ℝ) / (v : ℝ) ^ 2) - (v : ℝ) = 0 := by
          field_simp [hv_real_pos.ne']; ring
        rw [hzero]
        exact hM_nonneg
      · rcases eq_or_lt_of_le hk_le_v with hkv_eq | hkv_lt
        · have hA_univ : A = Finset.univ :=
            Finset.eq_univ_of_card A (by simpa [k, Fintype.card_fin] using hkv_eq)
          have hw'e : ∀ x : Fin v, w' x = Real.exp ε := fun x ↦ by
            have : x ∈ A := hA_univ ▸ Finset.mem_univ x
            exact (Finset.mem_filter.mp this).2
          have hs1 : ∑ x : Fin v, w' x = (v : ℝ) * Real.exp ε := by
            simp [hw'e]
          have hs2 : ∑ x : Fin v, w' x ^ 2 = (v : ℝ) * (Real.exp ε) ^ 2 := by
            simp [hw'e]
          rw [hs1, hs2]
          have hexp_ne : Real.exp ε ≠ 0 := (Real.exp_pos ε).ne'
          have hzero : (v : ℝ) ^ 2 * (((v : ℝ) * Real.exp ε ^ 2) / ((v : ℝ) * Real.exp ε) ^ 2) -
              (v : ℝ) = 0 := by
            field_simp [hv_real_pos.ne', hexp_ne]; ring
          rw [hzero]
          exact hM_nonneg
        · have hsplit1 : ∑ x : Fin v, w' x = (k : ℝ) * Real.exp ε + (v : ℝ) - k := by
            have hsum_part := Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun x : Fin v ↦ w' x = Real.exp ε) w'
            have hp1 : ∑ x ∈ Finset.univ.filter (fun x : Fin v ↦ w' x = Real.exp ε), w' x =
                (k : ℝ) * Real.exp ε := by
              rw [Finset.sum_congr rfl (fun x hx ↦ (Finset.mem_filter.mp hx).2),
                Finset.sum_const, nsmul_eq_mul]
            have hp2 : ∑ x ∈ Finset.univ.filter (fun x : Fin v ↦ ¬ w' x = Real.exp ε), w' x =
                ((v - k : ℕ) : ℝ) := by
              have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin v ↦ ¬ w' x = Real.exp ε),
                  w' x = 1 := fun x hx ↦ by
                rcases hw'_corner x with h | h
                · exact h
                · exact absurd h (Finset.mem_filter.mp hx).2
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hcard_c : (Finset.univ.filter (fun x : Fin v ↦ ¬ w' x = Real.exp ε)).card =
                  v - k := by
                have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
                  (p := fun x : Fin v ↦ w' x = Real.exp ε)
                rw [Finset.card_univ, Fintype.card_fin] at hadd
                change k + (Finset.univ.filter (fun x : Fin v ↦ ¬ w' x = Real.exp ε)).card = v
                  at hadd
                omega
              rw [hcard_c]
            have hvk_cast : ((v - k : ℕ) : ℝ) = (v : ℝ) - k := by
              exact_mod_cast (by omega : ((v - k : ℕ) : ℤ) = (v : ℤ) - k)
            linarith [hsum_part, hp1, hp2, hvk_cast]
          have hsplit2 : ∑ x : Fin v, w' x ^ 2 = (k : ℝ) * Real.exp ε ^ 2 + (v : ℝ) - k := by
            have hsum_part := Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun x : Fin v ↦ w' x = Real.exp ε) (fun x ↦ w' x ^ 2)
            have hp1 : ∑ x ∈ Finset.univ.filter (fun x : Fin v ↦ w' x = Real.exp ε), w' x ^ 2 =
                (k : ℝ) * Real.exp ε ^ 2 := by
              rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
                Finset.sum_const, nsmul_eq_mul]
            have hp2 : ∑ x ∈ Finset.univ.filter (fun x : Fin v ↦ ¬ w' x = Real.exp ε),
                w' x ^ 2 = ((v - k : ℕ) : ℝ) := by
              have h1 : ∀ x ∈ Finset.univ.filter (fun x : Fin v ↦ ¬ w' x = Real.exp ε),
                  w' x ^ 2 = 1 := fun x hx ↦ by
                rcases hw'_corner x with h | h
                · rw [h, one_pow]
                · exact absurd h (Finset.mem_filter.mp hx).2
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hcard_c : (Finset.univ.filter (fun x : Fin v ↦ ¬ w' x = Real.exp ε)).card =
                  v - k := by
                have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
                  (p := fun x : Fin v ↦ w' x = Real.exp ε)
                rw [Finset.card_univ, Fintype.card_fin] at hadd
                change k + (Finset.univ.filter (fun x : Fin v ↦ ¬ w' x = Real.exp ε)).card = v
                  at hadd
                omega
              rw [hcard_c]
            have hvk_cast : ((v - k : ℕ) : ℝ) = (v : ℝ) - k := by
              exact_mod_cast (by omega : ((v - k : ℕ) : ℤ) = (v : ℤ) - k)
            linarith [hsum_part, hp1, hp2, hvk_cast]
          have hden_pos : 0 < (k : ℝ) * Real.exp ε + (v : ℝ) - k := by
            have hk1 : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos'
            have hvk1 : (0 : ℝ) < (v : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkv_lt)
            nlinarith
          have hexp_ident : (v : ℝ) ^ 2 * (((k : ℝ) * Real.exp ε ^ 2 + (v : ℝ) - k) /
              ((k : ℝ) * Real.exp ε + (v : ℝ) - k) ^ 2) - (v : ℝ) =
              ((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v k ε := by
            have hrisk_pos := blockDesignRisk_pos one_pos hk_pos' hkv_lt hε
            rw [blockDesignRisk_def]
            have hv1_ne : (v : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ v := by exact_mod_cast hv
              linarith
            have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos').ne'
            have hvk_ne : (v : ℝ) - k ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hkv_lt)).ne'
            have hexp_sub_ne : Real.exp ε - 1 ≠ 0 :=
              (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
            field_simp [hv1_ne, hk_ne, hvk_ne, hexp_sub_ne, hv_real_pos.ne', hden_pos.ne']
            ring
          have hM_eq : M = ((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε := by
            have hrisk_pos := blockDesignRisk_pos one_pos hk_pos hk_lt hε
            rw [blockDesignRisk_def]
            have hv1_ne : (v : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ v := by exact_mod_cast hv
              linarith
            have hk_ne : (kStar v ε : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
            have hvk_ne : (v : ℝ) - kStar v ε ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hk_lt)).ne'
            have hexp_sub_ne : Real.exp ε - 1 ≠ 0 :=
              (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
            have hdenk : (kStar v ε : ℝ) * Real.exp ε + (v : ℝ) - kStar v ε ≠ 0 := by
              have hk1 : (0 : ℝ) < kStar v ε := Nat.cast_pos.mpr hk_pos
              have hvk1 : (0 : ℝ) < (v : ℝ) - kStar v ε := sub_pos.mpr (Nat.cast_lt.mpr hk_lt)
              nlinarith
            dsimp [M]
            field_simp [hv1_ne, hk_ne, hvk_ne, hexp_sub_ne, hv_real_pos.ne', hdenk]
            ring
          rw [hsplit1, hsplit2, hexp_ident, hM_eq]
          have hrisk_le := blockDesignRisk_kStar_le one_pos hv hε
            (Finset.mem_Ico.mpr ⟨hk_pos', hkv_lt⟩)
          have hrisk_star_pos := blockDesignRisk_pos one_pos hk_pos hk_lt hε
          exact div_le_div_of_nonneg_left (sq_nonneg _) hrisk_star_pos hrisk_le
    rw [hLHS_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (v : ℝ) ^ 2 * ((∑ x : Fin v, w x ^ 2) / (∑ x : Fin v, w x) ^ 2) - (v : ℝ)
        ≤ (v : ℝ) ^ 2 * ((∑ x : Fin v, w' x ^ 2) / (∑ x : Fin v, w' x) ^ 2) - (v : ℝ) := by
          gcongr
      _ ≤ M := hcorner_bound
  have hsum_m : ∑ z : Z, (∑ x : Fin v, tildeQ x z) / (v : ℝ) = 1 := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hq1 : ∀ x : Fin v, ∑ z : Z, tildeQ x z = 1 := fun x ↦ (hLDP.isProbDist x).sum_eq_one
    simp_rw [hq1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hv_real_pos.ne'
  calc uniformChannelFisher v tildeQ
      ≤ ∑ z : Z, ((∑ x : Fin v, tildeQ x z) / (v : ℝ)) * M := Finset.sum_le_sum fun z _ ↦ hterm z
    _ = (∑ z : Z, (∑ x : Fin v, tildeQ x z) / (v : ℝ)) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hsum_m, one_mul]

/-- Bound on `uniformChannelFisher` in terms of `blockDesignRisk 1 v (kStar v ε) ε`. -/
theorem uniformChannelFisher_le_div_blockDesignRisk {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    {Z : Type*} [Fintype Z] {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε) :
    uniformChannelFisher v tildeQ ≤ ((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε := by
  have hk_pos := kStar_pos hv hε
  have hk_lt := kStar_lt hv hε
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hv1_ne : (v : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have hk_ne : (kStar v ε : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
  have hvk_ne : (v : ℝ) - kStar v ε ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hk_lt)).ne'
  have hexp_sub_ne : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
  have hdenk : (kStar v ε : ℝ) * Real.exp ε + (v : ℝ) - kStar v ε ≠ 0 := by
    have hk1 : (0 : ℝ) < kStar v ε := Nat.cast_pos.mpr hk_pos
    have hvk1 : (0 : ℝ) < (v : ℝ) - kStar v ε := sub_pos.mpr (Nat.cast_lt.mpr hk_lt)
    nlinarith [Real.exp_pos ε]
  have hident :
      (v : ℝ) * (kStar v ε : ℝ) * ((v : ℝ) - (kStar v ε : ℝ)) * (Real.exp ε - 1) ^ 2 /
          ((kStar v ε : ℝ) * Real.exp ε + (v : ℝ) - (kStar v ε : ℝ)) ^ 2 =
        ((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε := by
    rw [blockDesignRisk_def]
    field_simp [hv1_ne, hk_ne, hvk_ne, hexp_sub_ne, hv_pos.ne', hdenk]
    ring
  exact (uniformChannelFisher_le_of_isNoSharedLDP hv hε hLDP).trans_eq hident

end ChannelFisherTrace

section UnbiasedMinimaxLowerBound

private lemma sum_prodTypeDist_const_coord_eq {n : ℕ} {Z : Type*} [Fintype Z]
    {m : Z → ℝ} (hm : IsProbDist m) (j : Fin n) (f : Z → ℝ) :
    ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * f (z j) = ∑ u : Z, m u * f u := by
  classical
  rw [sum_typeProfile_eq_sum_otherTypes j]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hterm : ∀ θo : OtherTypes (fun _ : Fin n ↦ Z) j,
      prodTypeDist (fun _ ↦ m) (extendProfile j u θo) * f (extendProfile j u θo j) =
        otherTypeDist (fun _ ↦ m) j θo * (m u * f u) := fun θo ↦ by
    rw [prodTypeDist_extendProfile, extendProfile_self]; ring
  simp_rw [hterm, ← Finset.sum_mul, sum_otherTypeDist (fun _ ↦ hm) j, one_mul]

private lemma sum_prodTypeDist_const_pair_eq_zero {n : ℕ} {Z : Type*} [Fintype Z]
    {m : Z → ℝ} (_hm : IsProbDist m) {j k : Fin n} (hjk : j ≠ k)
    {g₁ g₂ : Z → ℝ} (hg₁ : ∑ u : Z, m u * g₁ u = 0) :
    ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (g₁ (z j) * g₂ (z k)) = 0 := by
  classical
  rw [sum_typeProfile_eq_sum_otherTypes j, Finset.sum_comm]
  refine Finset.sum_eq_zero fun θo _ ↦ ?_
  have hsub : ∀ u : Z,
      prodTypeDist (fun _ ↦ m) (extendProfile j u θo) *
          (g₁ (extendProfile j u θo j) * g₂ (extendProfile j u θo k)) =
        (otherTypeDist (fun _ ↦ m) j θo * g₂ (θo ⟨k, hjk.symm⟩)) * (m u * g₁ u) := fun u ↦ by
    rw [prodTypeDist_extendProfile, extendProfile_self, extendProfile_ne hjk.symm]; ring
  simp_rw [hsub, ← Finset.mul_sum, hg₁, mul_zero]

private lemma uniformPrior_isProbDist {v : ℕ} (hv : 0 < v) :
    IsProbDist (fun _ : Fin v ↦ (1 : ℝ) / (v : ℝ)) := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩
  simp [Nat.cast_ne_zero.mpr hv.ne']

private lemma finset_prod_add_mul_t {n : ℕ} (s : Finset (Fin n)) (a b : Fin n → ℝ) :
    ∃ R : ℝ → ℝ, (∃ C : ℝ, ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, |R t₀| ≤ C) ∧
      (∀ t₀ : ℝ, ∏ i ∈ s, (a i + t₀ * b i) =
        (∏ i ∈ s, a i) + t₀ * (∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j) + t₀ ^ 2 * R t₀) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun _ ↦ 0, ⟨0, fun _ _ ↦ by simp⟩, fun _ ↦ by simp⟩
  | insert i s hi ih =>
    obtain ⟨R, ⟨C, hC⟩, hR_eq⟩ := ih
    let S₁ : ℝ := ∑ j ∈ s, b j * ∏ k ∈ s.erase j, a k
    refine ⟨fun t₀ ↦ b i * S₁ + (a i + t₀ * b i) * R t₀,
      ⟨|b i| * |S₁| + (|a i| + |b i|) * C, fun t₀ ht₀ ↦ ?_⟩, fun t₀ ↦ ?_⟩
    · have ht_abs : |t₀| ≤ 1 := abs_le.mpr ⟨by linarith [ht₀.1], ht₀.2⟩
      calc |b i * S₁ + (a i + t₀ * b i) * R t₀|
          ≤ |b i * S₁| + |(a i + t₀ * b i) * R t₀| := abs_add_le _ _
        _ = |b i| * |S₁| + |a i + t₀ * b i| * |R t₀| := by rw [abs_mul, abs_mul]
        _ ≤ |b i| * |S₁| + (|a i| + |t₀| * |b i|) * C := by
            have h1 : |a i + t₀ * b i| ≤ |a i| + |t₀| * |b i| :=
              (abs_add_le _ _).trans (by rw [abs_mul])
            have h2 := hC t₀ ht₀
            exact add_le_add_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) _
        _ ≤ |b i| * |S₁| + (|a i| + |b i|) * C := by
            gcongr
            · exact le_trans (abs_nonneg _) (hC t₀ ht₀)
            · exact mul_le_of_le_one_left (abs_nonneg _) ht_abs
    · rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
        Finset.erase_insert hi, hR_eq t₀]
      have hterm : ∑ j ∈ s, b j * ∏ k ∈ (insert i s).erase j, a k = a i * S₁ := by
        dsimp [S₁]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        have hmem_er : i ∈ (insert i s).erase j :=
          Finset.mem_erase.mpr ⟨hij, Finset.mem_insert_self i s⟩
        have her_eq : ((insert i s).erase j).erase i = s.erase j := by
          ext k
          simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hki, hkj, hmem⟩ ↦ ⟨hkj, hmem.resolve_left hki⟩,
            fun ⟨hkj, hmem⟩ ↦ ⟨fun h ↦ hi (h ▸ hmem), hkj, Or.inr hmem⟩⟩
        rw [← Finset.mul_prod_erase ((insert i s).erase j) a hmem_er, her_eq]
        ring
      rw [hterm]
      ring

/-- For any $\varepsilon$-LDP mechanism $\tilde{Q}$ and unbiased estimator $\tilde{P}_n$, the
expected squared error at the uniform prior $P_X \equiv 1/v$ is at least
`blockDesignRisk n v (kStar v ε) ε`. -/
theorem blockDesignRisk_kStar_le_noSharedExpectedSqError_uniform {n v : ℕ} (hn : 0 < n)
    (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) {Z : Type*} [Fintype Z]
    {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    {tildeP_hat : (Fin n → Z) → Fin v → ℝ} (hunb : IsUnbiasedNoShared tildeQ tildeP_hat) :
    blockDesignRisk n v (kStar v ε) ε ≤
      noSharedExpectedSqError (fun _ : Fin v ↦ 1 / (v : ℝ)) tildeQ tildeP_hat := by
  have hv_pos : 0 < v := by omega
  have hv_real_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv_pos
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let P_unif : Fin v → ℝ := fun _ ↦ 1 / (v : ℝ)
  have hP_unif : IsProbDist P_unif := uniformPrior_isProbDist hv_pos
  let m : Z → ℝ := fun u ↦ (∑ x : Fin v, tildeQ x u) / (v : ℝ)
  have hm : IsProbDist m := by
    refine isProbDist_iff.mpr ⟨fun u ↦ ?_, ?_⟩
    · exact div_nonneg (Finset.sum_nonneg fun x _ ↦ (hLDP.isProbDist x).nonneg u)
        hv_real_pos.le
    · simp only [m, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have h1 : ∀ x : Fin v, ∑ u : Z, tildeQ x u = 1 := fun x ↦ (hLDP.isProbDist x).sum_eq_one
      simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      exact div_self hv_real_pos.ne'
  have hm_pos : ∀ u : Z, 0 < m u := by
    intro u
    obtain ⟨x₀, hx₀⟩ := hLDP.exists_pos u
    have hsum_pos : 0 < ∑ x : Fin v, tildeQ x u :=
      Finset.sum_pos' (fun x _ ↦ (hLDP.isProbDist x).nonneg u)
        ⟨x₀, Finset.mem_univ x₀, hx₀⟩
    exact div_pos hsum_pos hv_real_pos
  have hsw_unif : ∀ z : Fin n → Z,
      noSharedSampleWeight n v P_unif tildeQ z = prodTypeDist (fun _ ↦ m) z := fun z ↦ by
    simp only [noSharedSampleWeight_apply, prodTypeDist_apply, P_unif, m]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp_rw [one_div_mul_eq_div, ← Finset.sum_div]
  let s : Fin v → Z → ℝ := fun x u ↦ (tildeQ x u - m u) / m u
  have hs_mean : ∀ x : Fin v, ∑ u : Z, m u * s x u = 0 := fun x ↦ by
    have hterm : ∀ u : Z, m u * s x u = tildeQ x u - m u := fun u ↦ by
      dsimp [s]; field_simp [(hm_pos u).ne']
    simp_rw [hterm, Finset.sum_sub_distrib, (hLDP.isProbDist x).sum_eq_one, hm.sum_eq_one,
      sub_self]
  have hs_sum_sq : ∀ x : Fin v,
      ∑ u : Z, m u * s x u ^ 2 =
        (∑ u : Z, tildeQ x u ^ 2 / m u) - 1 := fun x ↦ by
    have hterm : ∀ u : Z, m u * s x u ^ 2 = tildeQ x u ^ 2 / m u - 2 * tildeQ x u + m u := by
      intro u
      dsimp [s]
      field_simp [(hm_pos u).ne']
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (hLDP.isProbDist x).sum_eq_one, hm.sum_eq_one]
    ring
  let S_score : Fin v → (Fin n → Z) → ℝ := fun x z ↦ ∑ i : Fin n, s x (z i)
  have hS_sq : ∀ x : Fin v,
      ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * S_score x z ^ 2 =
        (n : ℝ) * ∑ u : Z, m u * s x u ^ 2 := fun x ↦ by
    have hsq : ∀ z : Fin n → Z,
        prodTypeDist (fun _ ↦ m) z * S_score x z ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            prodTypeDist (fun _ ↦ m) z * (s x (z i) * s x (z j)) := fun z ↦ by
      dsimp [S_score]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        ∑ z : Fin n → Z, ∑ j : Fin n, prodTypeDist (fun _ ↦ m) z * (s x (z i) * s x (z j)) =
          ∑ u : Z, m u * s x u ^ 2 := fun i ↦ by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (s x (z i) * s x (z i)) =
          ∑ u : Z, m u * s x u ^ 2 := by
        simp_rw [← sq]
        exact sum_prodTypeDist_const_coord_eq hm i fun u ↦ s x u ^ 2
      have hoff : ∑ j ∈ Finset.univ.erase i,
          ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (s x (z i) * s x (z j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          sum_prodTypeDist_const_pair_eq_zero hm (Finset.mem_erase.mp hj).1.symm
            (hs_mean x)
      rw [hdiag, hoff, add_zero]
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcov : ∀ x y : Fin v,
      ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (tildeP_hat z y - P_unif y) * S_score x z =
        (if y = x then 1 else 0) - P_unif y := by
    intro x y
    have hP_unif_unb : ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * tildeP_hat z y = P_unif y := by
      have h := (isUnbiasedNoShared_iff.mp hunb) P_unif hP_unif y
      simpa only [← hsw_unif] using h
    have hP_unif_S : ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * S_score x z = 0 := by
      dsimp [S_score]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simpa [prodTypeDist_apply] using
        (sum_prodTypeDist_const_coord_eq hm i (s x)).trans (hs_mean x)
    let L : (Fin n → Z) → ℝ := fun z ↦ prodTypeDist (fun _ ↦ m) z * S_score x z
    have hL_eq : ∀ z : Fin n → Z,
        L z = ∑ i : Fin n, (tildeQ x (z i) - m (z i)) *
          ∏ j ∈ Finset.univ.erase i, m (z j) := fun z ↦ by
      dsimp [L, S_score]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (∏ j : Fin n, m (z j)) * s x (z i) =
        (tildeQ x (z i) - m (z i)) * ∏ j ∈ Finset.univ.erase i, m (z j)
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ m (z j)) (Finset.mem_univ i)]
      dsimp [s]; field_simp [(hm_pos (z i)).ne']
    have hpoly_z : ∀ z : Fin n → Z, ∃ Rz : ℝ → ℝ,
        (∃ Cz : ℝ, ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, |Rz t₀| ≤ Cz) ∧
        (∀ t₀ : ℝ, ∏ i : Fin n, (m (z i) + t₀ * (tildeQ x (z i) - m (z i))) =
          prodTypeDist (fun _ ↦ m) z + t₀ * L z + t₀ ^ 2 * Rz t₀) := fun z ↦ by
      obtain ⟨Rz, hbdd, heq⟩ := finset_prod_add_mul_t Finset.univ
        (fun i ↦ m (z i)) (fun i ↦ tildeQ x (z i) - m (z i))
      refine ⟨Rz, hbdd, fun t₀ ↦ ?_⟩
      rw [heq t₀, hL_eq z, prodTypeDist_apply]
    choose Rz hRz_bdd hRz_eq using hpoly_z
    choose Cz hCz using hRz_bdd
    let R_tot : ℝ → ℝ := fun t₀ ↦ ∑ z : Fin n → Z, Rz z t₀ * tildeP_hat z y
    let C_tot : ℝ := ∑ z : Fin n → Z, Cz z * |tildeP_hat z y|
    have hR_tot_bdd : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, |R_tot t₀| ≤ C_tot := fun t₀ ht₀ ↦ by
      dsimp [R_tot, C_tot]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hCz z t₀ ht₀) (abs_nonneg _)
    have h_diff_eq :
        ∑ z : Fin n → Z, L z * tildeP_hat z y = (if y = x then 1 else 0) - P_unif y := by
      have hid : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
          (∑ z : Fin n → Z, (∏ i : Fin n, (m (z i) + t₀ * (tildeQ x (z i) - m (z i)))) *
            tildeP_hat z y) = P_unif y + t₀ * ((if y = x then 1 else 0) - P_unif y) := by
        intro t₀ ht₀
        let P_t : Fin v → ℝ := fun w ↦ (1 - t₀) * P_unif w + t₀ * (if w = x then 1 else 0)
        have hP_t : IsProbDist P_t := by
          refine isProbDist_iff.mpr ⟨fun w ↦ ?_, ?_⟩
          · have h1 : 0 ≤ 1 - t₀ := sub_nonneg.mpr ht₀.2
            have h2 : 0 ≤ P_unif w := hP_unif.nonneg w
            have h3 : 0 ≤ (if w = x then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            have h4 : 0 ≤ t₀ := ht₀.1
            positivity
          · simp only [P_t, Finset.sum_add_distrib, ← Finset.mul_sum, hP_unif.sum_eq_one,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
            ring
        have hsw_t : ∀ z : Fin n → Z,
            noSharedSampleWeight n v P_t tildeQ z =
              ∏ i : Fin n, (m (z i) + t₀ * (tildeQ x (z i) - m (z i))) := fun z ↦ by
          simp only [noSharedSampleWeight_apply]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hsum_w : ∑ w : Fin v, P_t w * tildeQ w (z i) =
              (1 - t₀) * m (z i) + t₀ * tildeQ x (z i) := by
            simp only [P_t, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            have hm_eq : ∑ w : Fin v, P_unif w * tildeQ w (z i) = m (z i) := by
              simp only [P_unif, m, one_div_mul_eq_div, ← Finset.sum_div]
            have hx_eq : ∑ w : Fin v, (if w = x then (1 : ℝ) else 0) * tildeQ w (z i) =
                tildeQ x (z i) := by
              simp [ite_mul]
            rw [hm_eq, hx_eq]
          rw [hsum_w]
          ring
        have hunb_t := (isUnbiasedNoShared_iff.mp hunb) P_t hP_t y
        simp_rw [hsw_t] at hunb_t
        rw [hunb_t]
        dsimp [P_t]
        ring
      have hexp : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
          t₀ * (∑ z : Fin n → Z, L z * tildeP_hat z y) + t₀ ^ 2 * R_tot t₀ =
            t₀ * ((if y = x then 1 else 0) - P_unif y) := fun t₀ ht₀ ↦ by
        have h1 := hid t₀ ht₀
        have h2 : ∑ z : Fin n → Z, (∏ i : Fin n, (m (z i) + t₀ * (tildeQ x (z i) - m (z i)))) *
              tildeP_hat z y =
            P_unif y + t₀ * (∑ z : Fin n → Z, L z * tildeP_hat z y) + t₀ ^ 2 * R_tot t₀ := by
          have hterm : ∀ z : Fin n → Z,
              (∏ i : Fin n, (m (z i) + t₀ * (tildeQ x (z i) - m (z i)))) * tildeP_hat z y =
                prodTypeDist (fun _ ↦ m) z * tildeP_hat z y +
                  t₀ * (L z * tildeP_hat z y) +
                  t₀ ^ 2 * (Rz z t₀ * tildeP_hat z y) := fun z ↦ by
            rw [hRz_eq z t₀]; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hP_unif_unb]
          rfl
        linarith
      by_contra hne
      let δ : ℝ := |(∑ z : Fin n → Z, L z * tildeP_hat z y) - ((if y = x then 1 else 0) - P_unif y)|
      have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hC_nonneg : 0 ≤ C_tot :=
        Finset.sum_nonneg fun z _ ↦
          mul_nonneg (le_trans (abs_nonneg _) (hCz z 0 ⟨le_rfl, zero_le_one⟩)) (abs_nonneg _)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / (C_tot + 1) by positivity)
      let t₀ : ℝ := 1 / ((N : ℝ) + 1)
      have ht₀_pos : 0 < t₀ := by positivity
      have ht₀_le1 : t₀ ≤ 1 := by
        dsimp [t₀]
        rw [div_le_one (by positivity)]
        linarith
      have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_pos.le, ht₀_le1⟩
      have heq := hexp t₀ ht₀_mem
      have hsub : (∑ z : Fin n → Z, L z * tildeP_hat z y) -
          ((if y = x then 1 else 0) - P_unif y) = - (t₀ * R_tot t₀) := by
        apply mul_left_cancel₀ ht₀_pos.ne'
        linarith
      have hle_abs : δ ≤ t₀ * |R_tot t₀| := by
        dsimp [δ]
        rw [hsub, abs_neg, abs_mul, abs_of_pos ht₀_pos]
      have hle_C : t₀ * |R_tot t₀| ≤ t₀ * C_tot :=
        mul_le_mul_of_nonneg_left (hR_tot_bdd t₀ ht₀_mem) ht₀_pos.le
      have hlt_δ : t₀ * C_tot < δ := by
        have ht₀_lt : t₀ < δ / (C_tot + 1) := by simpa [t₀] using hN
        calc t₀ * C_tot ≤ t₀ * (C_tot + 1) := by gcongr; linarith
          _ < (δ / (C_tot + 1)) * (C_tot + 1) := mul_lt_mul_of_pos_right ht₀_lt (by linarith)
          _ = δ := div_mul_cancel₀ δ (by linarith)
      linarith
    have hLHS : ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (tildeP_hat z y - P_unif y) *
          S_score x z =
        ∑ z : Fin n → Z, L z * tildeP_hat z y := by
      have hterm : ∀ z : Fin n → Z,
          prodTypeDist (fun _ ↦ m) z * (tildeP_hat z y - P_unif y) * S_score x z =
            L z * tildeP_hat z y - P_unif y * (prodTypeDist (fun _ ↦ m) z * S_score x z) :=
        fun z ↦ by dsimp [L]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hP_unif_S, mul_zero, sub_zero]
    rw [hLHS, h_diff_eq]
  have hCS_x : ∀ x : Fin v,
      ((v : ℝ) - 1) ^ 2 / (v : ℝ) ^ 2 ≤
        (∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (tildeP_hat z x - P_unif x) ^ 2) *
          ((n : ℝ) * ∑ u : Z, m u * s x u ^ 2) := by
    intro x
    have hcov_x := hcov x x
    simp only [↓reduceIte] at hcov_x
    have hlhs_eq : (1 - P_unif x) ^ 2 = ((v : ℝ) - 1) ^ 2 / (v : ℝ) ^ 2 := by
      dsimp [P_unif]
      field_simp [hv_real_pos.ne']
    rw [← hlhs_eq, ← hcov_x]
    have hsum_sq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun z : Fin n → Z ↦ Real.sqrt (prodTypeDist (fun _ ↦ m) z) * (tildeP_hat z x - P_unif x))
      (fun z : Fin n → Z ↦ Real.sqrt (prodTypeDist (fun _ ↦ m) z) * S_score x z)
    have hprod_nonneg : ∀ z : Fin n → Z, 0 ≤ prodTypeDist (fun _ ↦ m) z :=
      prodTypeDist_nonneg fun _ u ↦ hm.nonneg u
    have h1 : ∑ z : Fin n → Z,
          (Real.sqrt (prodTypeDist (fun _ ↦ m) z) * (tildeP_hat z x - P_unif x)) *
            (Real.sqrt (prodTypeDist (fun _ ↦ m) z) * S_score x z) =
        ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (tildeP_hat z x - P_unif x) *
          S_score x z := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [show (Real.sqrt (prodTypeDist (fun _ ↦ m) z) * (tildeP_hat z x - P_unif x)) *
          (Real.sqrt (prodTypeDist (fun _ ↦ m) z) * S_score x z) =
          (Real.sqrt (prodTypeDist (fun _ ↦ m) z) * Real.sqrt (prodTypeDist (fun _ ↦ m) z)) *
          (tildeP_hat z x - P_unif x) * S_score x z by ring,
        Real.mul_self_sqrt (hprod_nonneg z)]
    have h2 : ∑ z : Fin n → Z,
          (Real.sqrt (prodTypeDist (fun _ ↦ m) z) * (tildeP_hat z x - P_unif x)) ^ 2 =
        ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (tildeP_hat z x - P_unif x) ^ 2 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hprod_nonneg z)]
    have h3 : ∑ z : Fin n → Z,
          (Real.sqrt (prodTypeDist (fun _ ↦ m) z) * S_score x z) ^ 2 =
        ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * S_score x z ^ 2 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hprod_nonneg z)]
    rw [h1, h2, h3, hS_sq x] at hsum_sq
    exact hsum_sq
  let V : Fin v → ℝ := fun x ↦
    ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (tildeP_hat z x - P_unif x) ^ 2
  let I_x : Fin v → ℝ := fun x ↦ ∑ u : Z, m u * s x u ^ 2
  have hV_nonneg : ∀ x, 0 ≤ V x := fun x ↦
    Finset.sum_nonneg fun z _ ↦
      mul_nonneg (prodTypeDist_nonneg (fun (_ : Fin n) u ↦ hm.nonneg u) z) (sq_nonneg _)
  have hIx_nonneg : ∀ x, 0 ≤ I_x x := fun x ↦
    Finset.sum_nonneg fun u _ ↦ mul_nonneg (hm.nonneg u) (sq_nonneg _)
  have hsum_V : ∑ x : Fin v, V x = noSharedExpectedSqError P_unif tildeQ tildeP_hat := by
    rw [noSharedExpectedSqError_eq_sum]
    simp_rw [hsw_unif]
    dsimp [V]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sub_sq, sub_sq (P_unif x)]
    ring
  have hsum_I : ∑ x : Fin v, I_x x = uniformChannelFisher v tildeQ := by
    dsimp [I_x]
    simp_rw [hs_sum_sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
    rw [Finset.sum_comm, uniformChannelFisher_def]
    have hmain : ∑ u : Z, ∑ x : Fin v, tildeQ x u ^ 2 / m u =
        ∑ u : Z, (∑ x : Fin v, tildeQ x u ^ 2) / m u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_div]
    rw [hmain]
    have hm_sum : (v : ℝ) = ∑ u : Z, ((∑ x : Fin v, tildeQ x u) ^ 2 / (v : ℝ)) / m u := by
      have hterm : ∀ u : Z, ((∑ x : Fin v, tildeQ x u) ^ 2 / (v : ℝ)) / m u =
          ∑ x : Fin v, tildeQ x u := fun u ↦ by
        dsimp [m]; field_simp [(hm_pos u).ne', hv_real_pos.ne']
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hq1 : ∀ x : Fin v, ∑ u : Z, tildeQ x u = 1 := fun x ↦ (hLDP.isProbDist x).sum_eq_one
      simp_rw [hq1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    conv_lhs => rw [hm_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← sub_div]
  have hv1_nonneg : 0 ≤ (v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have hsqrt_x : ∀ x : Fin v,
      ((v : ℝ) - 1) / (v : ℝ) ≤ Real.sqrt (V x) * Real.sqrt ((n : ℝ) * I_x x) := by
    intro x
    have hsq := hCS_x x
    rw [← div_pow] at hsq
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (div_nonneg hv1_nonneg hv_real_pos.le),
      Real.sqrt_mul (hV_nonneg x)] at h1
    exact h1
  have hsum_sqrt : (v : ℝ) - 1 ≤
      ∑ x : Fin v, Real.sqrt (V x) * Real.sqrt ((n : ℝ) * I_x x) := by
    have hlhs : (v : ℝ) - 1 = ∑ _x : Fin v, ((v : ℝ) - 1) / (v : ℝ) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hv_real_pos.ne']
    rw [hlhs]
    exact Finset.sum_le_sum fun x _ ↦ hsqrt_x x
  have hCS_outer : (∑ x : Fin v, Real.sqrt (V x) * Real.sqrt ((n : ℝ) * I_x x)) ^ 2 ≤
      (∑ x : Fin v, V x) * ((n : ℝ) * ∑ x : Fin v, I_x x) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : Fin v ↦ Real.sqrt (V x))
      (fun x : Fin v ↦ Real.sqrt ((n : ℝ) * I_x x))
    have hsq1 : ∑ x : Fin v, Real.sqrt (V x) ^ 2 = ∑ x : Fin v, V x :=
      Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (hV_nonneg x)
    have hsq2 : ∑ x : Fin v, Real.sqrt ((n : ℝ) * I_x x) ^ 2 = (n : ℝ) * ∑ x : Fin v, I_x x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (mul_nonneg hn_real_pos.le (hIx_nonneg x))
    rw [hsq1, hsq2] at hcs
    exact hcs
  have hsq_main : ((v : ℝ) - 1) ^ 2 ≤
      noSharedExpectedSqError P_unif tildeQ tildeP_hat *
        ((n : ℝ) * uniformChannelFisher v tildeQ) := by
    rw [← hsum_V, ← hsum_I]
    exact (pow_le_pow_left₀ hv1_nonneg hsum_sqrt 2).trans hCS_outer
  have hfisher_bound := uniformChannelFisher_le_div_blockDesignRisk hv hε hLDP
  have hk_pos := kStar_pos hv hε
  have hk_lt := kStar_lt hv hε
  have hrisk1_pos := blockDesignRisk_pos one_pos hk_pos hk_lt hε
  have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have hmul_risk : ((v : ℝ) - 1) ^ 2 ≤
      noSharedExpectedSqError P_unif tildeQ tildeP_hat *
        ((n : ℝ) * (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε)) := by
    refine hsq_main.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfisher_bound
      hn_real_pos.le) ?_)
    rw [← hsum_V]
    exact Finset.sum_nonneg fun x _ ↦ hV_nonneg x
  rw [blockDesignRisk_eq_div_n]
  have hdiv_cancel : ((v : ℝ) - 1) ^ 2 * (blockDesignRisk 1 v (kStar v ε) ε / (n : ℝ)) ≤
      ((v : ℝ) - 1) ^ 2 * noSharedExpectedSqError P_unif tildeQ tildeP_hat := by
    have hmul_pos : 0 < blockDesignRisk 1 v (kStar v ε) ε / (n : ℝ) :=
      div_pos hrisk1_pos hn_real_pos
    have hr := mul_le_mul_of_nonneg_right hmul_risk hmul_pos.le
    have hrearr : noSharedExpectedSqError P_unif tildeQ tildeP_hat *
          ((n : ℝ) * (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε)) *
          (blockDesignRisk 1 v (kStar v ε) ε / (n : ℝ)) =
        ((v : ℝ) - 1) ^ 2 * noSharedExpectedSqError P_unif tildeQ tildeP_hat := by
      field_simp [hrisk1_pos.ne', hn_real_pos.ne']
    linarith [hr, hrearr]
  exact le_of_mul_le_mul_left hdiv_cancel (sq_pos_of_pos hv1_pos)

/-- Unbiased minimax lower bound over all $\varepsilon$-LDP mechanisms without shared randomness
and unbiased estimators $\tilde{P}_n$:
`blockDesignRisk n v (kStar v ε) ε ≤ unbiasedNoSharedOptimalPUT n v ε`. -/
theorem blockDesignRisk_kStar_le_unbiasedNoSharedOptimalPUT {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    blockDesignRisk n v (kStar v ε) ε ≤ unbiasedNoSharedOptimalPUT n v ε := by
  rw [unbiasedNoSharedOptimalPUT_def]
  apply le_csInf (unbiasedNoSharedOptimalPUT_nonempty hn (by omega) hε)
  rintro L ⟨Z, _, tildeQ, tildeP_hat, hLDP, hunb, rfl⟩
  exact (blockDesignRisk_kStar_le_noSharedExpectedSqError_uniform hn hv hε hLDP hunb).trans
    (noSharedExpectedSqError_le_noSharedSchemeLoss (uniformPrior_isProbDist (by omega))
      tildeQ tildeP_hat)

/-- Unbiased minimax lower bound over all $\varepsilon$-LDP mechanisms with shared randomness
and unbiased estimators $\hat{P}_n$:
`blockDesignRisk n v (kStar v ε) ε ≤ unbiasedOptimalPUT n v ε`. -/
theorem blockDesignRisk_kStar_le_unbiasedOptimalPUT {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    blockDesignRisk n v (kStar v ε) ε ≤ unbiasedOptimalPUT n v ε := by
  rw [unbiasedOptimalPUT_eq_unbiasedNoSharedOptimalPUT]
  exact blockDesignRisk_kStar_le_unbiasedNoSharedOptimalPUT hn hv hε

end UnbiasedMinimaxLowerBound

section ShrinkageImprovement

/-- Every unbiased estimator $\tilde{P}_n$ for a mechanism $\tilde{Q}$ on $v \ge 2$ symbols
has strictly positive worst-case error `noSharedSchemeLoss tildeQ tildeP_hat > 0`. -/
theorem noSharedSchemeLoss_pos_of_unbiased {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) {Z : Type*} [Fintype Z]
    {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    {tildeP_hat : (Fin n → Z) → Fin v → ℝ} (hunb : IsUnbiasedNoShared tildeQ tildeP_hat) :
    0 < noSharedSchemeLoss tildeQ tildeP_hat :=
  lt_of_lt_of_le (blockDesignRisk_pos hn (kStar_pos hv hε) (kStar_lt hv hε) hε)
    ((blockDesignRisk_kStar_le_noSharedExpectedSqError_uniform hn hv hε hLDP hunb).trans
      (noSharedExpectedSqError_le_noSharedSchemeLoss (uniformPrior_isProbDist (by omega))
        tildeQ tildeP_hat))

/-- Exact shrinkage upper bound: for any $\varepsilon$-LDP mechanism $\tilde{Q}$ and unbiased
estimator $\tilde{P}_n$ with worst-case risk
$R_u := \mathrm{noSharedSchemeLoss}(\tilde{Q}, \tilde{P}_n)$, the James-Stein style estimator
shrunk toward the uniform prior $1/v$ with weight $\alpha := \frac{1}{1 + R_u}$ satisfies
$\mathrm{noSharedSchemeLoss}(\tilde{Q}, \tilde{P}^{\mathrm{shrunk}}_n) \le
\frac{R_u}{1 + R_u} < R_u$. -/
theorem exists_shrunk_noSharedSchemeLoss_lt {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) {Z : Type*} [Fintype Z]
    {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    {tildeP_hat : (Fin n → Z) → Fin v → ℝ} (hunb : IsUnbiasedNoShared tildeQ tildeP_hat) :
    ∃ tildeP_shrunk : (Fin n → Z) → Fin v → ℝ,
      noSharedSchemeLoss tildeQ tildeP_shrunk ≤
        noSharedSchemeLoss tildeQ tildeP_hat /
          (1 + noSharedSchemeLoss tildeQ tildeP_hat) := by
  let R_u : ℝ := noSharedSchemeLoss tildeQ tildeP_hat
  have hRu_pos : 0 < R_u := noSharedSchemeLoss_pos_of_unbiased hn hv hε hLDP hunb
  have h1Ru_pos : 0 < 1 + R_u := by linarith
  let α : ℝ := 1 / (1 + R_u)
  let tildeP_shrunk : (Fin n → Z) → Fin v → ℝ :=
    fun z x ↦ α * tildeP_hat z x + (1 - α) * (1 / (v : ℝ))
  refine ⟨tildeP_shrunk, noSharedSchemeLoss_le_of_forall (by omega) tildeQ tildeP_shrunk ?_⟩
  intro P hP
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hsw_sum1 : ∑ z : Fin n → Z, noSharedSampleWeight n v P tildeQ z = 1 :=
    (isProbDist_noSharedSampleWeight hP hLDP.isProbDist).sum_eq_one
  have h_mean : ∀ x : Fin v,
      ∑ z : Fin n → Z, noSharedSampleWeight n v P tildeQ z * tildeP_hat z x = P x :=
    (isUnbiasedNoShared_iff.mp hunb) P hP
  have h_expand :
      noSharedExpectedSqError P tildeQ tildeP_shrunk =
        α ^ 2 * noSharedExpectedSqError P tildeQ tildeP_hat +
          (1 - α) ^ 2 * ∑ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2 := by
    rw [noSharedExpectedSqError_eq_sum, noSharedExpectedSqError_eq_sum]
    have hterm : ∀ z : Fin n → Z,
        noSharedSampleWeight n v P tildeQ z *
            ∑ x : Fin v, (P x - tildeP_shrunk z x) ^ 2 =
          α ^ 2 * (noSharedSampleWeight n v P tildeQ z *
              ∑ x : Fin v, (P x - tildeP_hat z x) ^ 2) +
            2 * α * (1 - α) * (noSharedSampleWeight n v P tildeQ z *
              ∑ x : Fin v, (tildeP_hat z x - P x) * (1 / (v : ℝ) - P x)) +
            (1 - α) ^ 2 * (noSharedSampleWeight n v P tildeQ z *
              ∑ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2) := by
      intro z
      have hdiff : ∀ x : Fin v, P x - tildeP_shrunk z x =
          α * (P x - tildeP_hat z x) + (1 - α) * (P x - 1 / (v : ℝ)) := fun x ↦ by
        dsimp [tildeP_shrunk]; ring
      have hsq : ∀ x : Fin v, (P x - tildeP_shrunk z x) ^ 2 =
          α ^ 2 * (P x - tildeP_hat z x) ^ 2 +
            2 * α * (1 - α) * ((tildeP_hat z x - P x) * (1 / (v : ℝ) - P x)) +
            (1 - α) ^ 2 * (P x - 1 / (v : ℝ)) ^ 2 := fun x ↦ by
        rw [hdiff x]; ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcross : ∑ z : Fin n → Z,
        noSharedSampleWeight n v P tildeQ z *
          ∑ x : Fin v, (tildeP_hat z x - P x) * (1 / (v : ℝ) - P x) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx : ∑ z : Fin n → Z, noSharedSampleWeight n v P tildeQ z *
          ((tildeP_hat z x - P x) * (1 / (v : ℝ) - P x)) =
          (1 / (v : ℝ) - P x) *
            ((∑ z : Fin n → Z, noSharedSampleWeight n v P tildeQ z * tildeP_hat z x) -
              P x * ∑ z : Fin n → Z, noSharedSampleWeight n v P tildeQ z) := by
        have hterm' : ∀ z : Fin n → Z,
            noSharedSampleWeight n v P tildeQ z * ((tildeP_hat z x - P x) * (1 / (v : ℝ) - P x)) =
              (1 / (v : ℝ) - P x) * (noSharedSampleWeight n v P tildeQ z * tildeP_hat z x -
                P x * noSharedSampleWeight n v P tildeQ z) := fun z ↦ by ring
        simp_rw [hterm', ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hx, h_mean x, hsw_sum1, mul_one, sub_self, mul_zero]
    have hconst : ∑ z : Fin n → Z,
        noSharedSampleWeight n v P tildeQ z * ∑ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2 =
        ∑ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2 := by
      rw [← Finset.sum_mul, hsw_sum1, one_mul]
    rw [hcross, hconst, mul_zero, add_zero]
  have hvar_le : noSharedExpectedSqError P tildeQ tildeP_hat ≤ R_u :=
    noSharedExpectedSqError_le_noSharedSchemeLoss hP tildeQ tildeP_hat
  have hbias_le : ∑ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2 ≤ 1 - 1 / (v : ℝ) := by
    have hsum_sq_eq : ∑ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2 =
        (∑ x : Fin v, P x ^ 2) - 1 / (v : ℝ) := by
      have hterm : ∀ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2 =
          P x ^ 2 - 2 / (v : ℝ) * P x + (1 / (v : ℝ)) ^ 2 := fun x ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hP.sum_eq_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hv_pos.ne']
      ring
    have hsum_sq_le : ∑ x : Fin v, P x ^ 2 ≤ 1 := by
      calc ∑ x : Fin v, P x ^ 2 ≤ ∑ x : Fin v, P x :=
            Finset.sum_le_sum fun x _ ↦ by
              have h0 := hP.nonneg x
              have h1 := hP.le_one x
              nlinarith
        _ = 1 := hP.sum_eq_one
    linarith
  have hbias_le1 : ∑ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / (v : ℝ) := by positivity
    linarith
  rw [h_expand]
  have hstep : α ^ 2 * noSharedExpectedSqError P tildeQ tildeP_hat +
        (1 - α) ^ 2 * ∑ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2 ≤
      α ^ 2 * R_u + (1 - α) ^ 2 * 1 := by
    gcongr
  have hid : α ^ 2 * R_u + (1 - α) ^ 2 * 1 = R_u / (1 + R_u) := by
    dsimp [α]
    field_simp [h1Ru_pos.ne']
    ring
  exact hstep.trans_eq hid

/-- For any $\varepsilon$-LDP mechanism $\tilde{Q}$ and unbiased estimator $\tilde{P}_n$,
the unconstrained PUT minimax risk is strictly smaller than
`noSharedSchemeLoss tildeQ tildeP_hat`. -/
theorem optimalPUT_lt_noSharedSchemeLoss {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) {Z : Type*} [Fintype Z]
    {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    {tildeP_hat : (Fin n → Z) → Fin v → ℝ} (hunb : IsUnbiasedNoShared tildeQ tildeP_hat) :
    optimalPUT n v ε < noSharedSchemeLoss tildeQ tildeP_hat := by
  obtain ⟨tildeP_shrunk, hshrunk⟩ :=
    exists_shrunk_noSharedSchemeLoss_lt hn hv hε hLDP hunb
  have hopt_le : optimalPUT n v ε ≤ noSharedSchemeLoss tildeQ tildeP_shrunk := by
    rw [optimalPUT_eq_noSharedOptimalPUT]
    exact noSharedOptimalPUT_le_noSharedSchemeLoss hLDP tildeP_shrunk
  have hRu_pos : 0 < noSharedSchemeLoss tildeQ tildeP_hat :=
    noSharedSchemeLoss_pos_of_unbiased hn hv hε hLDP hunb
  have h1Ru : 0 < 1 + noSharedSchemeLoss tildeQ tildeP_hat := by linarith
  have hlt : noSharedSchemeLoss tildeQ tildeP_hat / (1 + noSharedSchemeLoss tildeQ tildeP_hat) <
      noSharedSchemeLoss tildeQ tildeP_hat := by
    rw [div_lt_iff₀ h1Ru]
    nlinarith
  exact (hopt_le.trans hshrunk).trans_lt hlt

/-- At every finite sample size $n \ge 1$, the unconstrained PUT minimax risk
`optimalPUT n v ε` is strictly smaller than the unbiased minimax risk `unbiasedOptimalPUT n v ε`. -/
theorem optimalPUT_lt_unbiasedOptimalPUT {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    optimalPUT n v ε < unbiasedOptimalPUT n v ε := by
  have hlb : blockDesignRisk n v (kStar v ε) ε ≤ unbiasedOptimalPUT n v ε :=
    blockDesignRisk_kStar_le_unbiasedOptimalPUT hn hv hε
  have hpos : 0 < unbiasedOptimalPUT n v ε :=
    lt_of_lt_of_le (blockDesignRisk_pos hn (kStar_pos hv hε) (kStar_lt hv hε) hε) hlb
  have h1pos : 0 < 1 + unbiasedOptimalPUT n v ε := by linarith
  have hopt_lt_one : optimalPUT n v ε < 1 := by
    let tildeQ_triv : Fin v → Fin 1 → ℝ := fun _ _ ↦ 1
    have hLDP_triv : IsNoSharedLDP tildeQ_triv ε := by
      rw [isNoSharedLDP_iff_pointwise, isNoSharedMechanism_iff]
      refine ⟨hε, ⟨fun _ ↦ isProbDist_iff.mpr ⟨fun _ ↦ zero_le_one, by simp [tildeQ_triv]⟩,
        fun _ ↦ ⟨⟨0, by omega⟩, by simp [tildeQ_triv]⟩⟩, fun _ _ _ ↦ by
        simpa [tildeQ_triv] using Real.one_le_exp hε.le⟩
    let tildeP_const : (Fin n → Fin 1) → Fin v → ℝ := fun _ _ ↦ 1 / (v : ℝ)
    have hle : optimalPUT n v ε ≤ noSharedSchemeLoss tildeQ_triv tildeP_const := by
      rw [optimalPUT_eq_noSharedOptimalPUT]
      exact noSharedOptimalPUT_le_noSharedSchemeLoss hLDP_triv tildeP_const
    have hsup_le : noSharedSchemeLoss tildeQ_triv tildeP_const ≤ 1 - 1 / (v : ℝ) := by
      refine noSharedSchemeLoss_le_of_forall (by omega) tildeQ_triv tildeP_const fun P hP ↦ ?_
      have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
      rw [noSharedExpectedSqError_eq_sum]
      have hsw : ∑ z : Fin n → Fin 1, noSharedSampleWeight n v P tildeQ_triv z = 1 :=
        (isProbDist_noSharedSampleWeight hP hLDP_triv.isProbDist).sum_eq_one
      have hconst : ∀ z : Fin n → Fin 1,
          ∑ x : Fin v, (P x - tildeP_const z x) ^ 2 = (∑ x : Fin v, P x ^ 2) - 1 / (v : ℝ) := by
        intro z
        have hterm : ∀ x : Fin v, (P x - 1 / (v : ℝ)) ^ 2 =
            P x ^ 2 - 2 / (v : ℝ) * P x + (1 / (v : ℝ)) ^ 2 := fun x ↦ by ring
        simp_rw [tildeP_const, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hP.sum_eq_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hv_pos.ne']
        ring
      simp_rw [hconst, ← Finset.sum_mul, hsw, one_mul]
      have hsq_le1 : ∑ x : Fin v, P x ^ 2 ≤ 1 := by
        calc ∑ x : Fin v, P x ^ 2 ≤ ∑ x : Fin v, P x :=
              Finset.sum_le_sum fun x _ ↦ by
                have h0 := hP.nonneg x; have h1 := hP.le_one x; nlinarith
          _ = 1 := hP.sum_eq_one
      linarith
    have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
    linarith [hle.trans hsup_le, show (0 : ℝ) < 1 / (v : ℝ) by positivity]
  have h1_sub_pos : 0 < 1 - optimalPUT n v ε := sub_pos.mpr hopt_lt_one
  have hle_div : optimalPUT n v ε / (1 - optimalPUT n v ε) ≤ unbiasedOptimalPUT n v ε := by
    rw [unbiasedOptimalPUT_eq_unbiasedNoSharedOptimalPUT, unbiasedNoSharedOptimalPUT_def]
    apply le_csInf (unbiasedNoSharedOptimalPUT_nonempty hn (by omega) hε)
    rintro L ⟨Z, _, tildeQ, tildeP_hat, hLDP, hunb, rfl⟩
    obtain ⟨tildeP_shrunk, hshrunk⟩ :=
      exists_shrunk_noSharedSchemeLoss_lt hn hv hε hLDP hunb
    have hopt_le : optimalPUT n v ε ≤ noSharedSchemeLoss tildeQ tildeP_shrunk := by
      rw [optimalPUT_eq_noSharedOptimalPUT]
      exact noSharedOptimalPUT_le_noSharedSchemeLoss hLDP tildeP_shrunk
    have hRu_pos : 0 < noSharedSchemeLoss tildeQ tildeP_hat :=
      noSharedSchemeLoss_pos_of_unbiased hn hv hε hLDP hunb
    have h1Ru : 0 < 1 + noSharedSchemeLoss tildeQ tildeP_hat := by linarith
    have hmul : optimalPUT n v ε * (1 + noSharedSchemeLoss tildeQ tildeP_hat) ≤
        noSharedSchemeLoss tildeQ tildeP_hat :=
      (le_div_iff₀ h1Ru).mp (hopt_le.trans hshrunk)
    rw [div_le_iff₀ h1_sub_pos]
    linarith
  have hmul' : optimalPUT n v ε ≤ unbiasedOptimalPUT n v ε * (1 - optimalPUT n v ε) :=
    (div_le_iff₀ h1_sub_pos).mp hle_div
  have hle_ratio :
      optimalPUT n v ε ≤ unbiasedOptimalPUT n v ε / (1 + unbiasedOptimalPUT n v ε) := by
    rw [le_div_iff₀ h1pos]
    linarith
  have hlt_ratio : unbiasedOptimalPUT n v ε / (1 + unbiasedOptimalPUT n v ε) <
      unbiasedOptimalPUT n v ε := by
    rw [div_lt_iff₀ h1pos]
    nlinarith
  exact hle_ratio.trans_lt hlt_ratio

end ShrinkageImprovement

section BinaryRRWitness

/-- For $v = 2$ and $k = 1$, `blockDesignRisk n 2 1 ε` matches the exact worst-case loss
$(e^\varepsilon + 1)^2 / (2 n (e^\varepsilon - 1)^2)$ of binary randomized response. -/
lemma blockDesignRisk_two_one_eq_binaryRR (n : ℕ) (ε : ℝ) :
    blockDesignRisk n 2 1 ε =
      (Real.exp ε + 1) ^ 2 / (2 * (n : ℝ) * (Real.exp ε - 1) ^ 2) := by
  rw [blockDesignRisk_def]
  norm_num
  ring

/-- Exact equality between `blockDesignRisk n 2 1 ε` and
`noSharedSchemeLoss (binaryRR ε) (binaryRREstimator n ε)`. -/
lemma blockDesignRisk_two_one_eq_noSharedSchemeLoss_binaryRR {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    blockDesignRisk n 2 1 ε =
      noSharedSchemeLoss (binaryRR ε) (binaryRREstimator n ε) := by
  rw [blockDesignRisk_two_one_eq_binaryRR, noSharedSchemeLoss_binaryRR hn hε]

/-- At $v = 2$, the unbiased minimax risk equals the binary randomized-response block design risk
`blockDesignRisk n 2 (kStar 2 ε) ε`. -/
theorem unbiasedOptimalPUT_two {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    unbiasedOptimalPUT n 2 ε = blockDesignRisk n 2 (kStar 2 ε) ε := by
  apply le_antisymm
  · rw [unbiasedOptimalPUT_eq_unbiasedNoSharedOptimalPUT]
    refine (unbiasedNoSharedOptimalPUT_le_noSharedSchemeLoss (isNoSharedLDP_binaryRR hε)
      (isUnbiasedNoShared_binaryRR hn hε)).trans_eq ?_
    rw [kStar_two hε, ← blockDesignRisk_two_one_eq_noSharedSchemeLoss_binaryRR hn hε]
  · exact blockDesignRisk_kStar_le_unbiasedOptimalPUT hn le_rfl hε

end BinaryRRWitness

end Papers.arxiv_2307_03962
