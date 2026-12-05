module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
public import Papers.arxiv_2308_00385.SeipGenerating
public import Mathlib.Analysis.Calculus.DSlope

import PaperLib.Analysis.SeipSamplingInterpolation.CarlesonMeasure
import PaperLib.Analysis.SeipSamplingInterpolation.SeipWallstenSufficiency
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Bargmann–Fock Lagrange Interpolation, Uniform-Closeness Shifts, and Reindexing Counterexample

This module establishes the Bargmann–Fock Lagrange-type interpolation formula with uniform
convergence on compact sets, translation invariance of uniform closeness to `Λ_β` (`uc_Delta`), and
an explicit counterexample refuting the un-reindexed generating-product formula in Philipp Grohs,
Lukas Liehr, and Martin Rathmair's *"Phase retrieval in Fock space and perturbation of Liouville
sets"* (`arXiv:2308.00385`, DOI `10.4171/rmi/1517`), proved under standard Lean axioms.

## Main declarations

- Bargmann–Fock Lagrange interpolation: `lagrange_seipGeneratingFun_eq_tsum_of_notMem_range`,
  `tendstoUniformlyOn_lagrange_seipGeneratingFun`, `hasSum_lagrange_seipGeneratingFun`,
  `lagrange_seipGeneratingFun_eq_tsum`.
- Translation uniform closeness (`uc_Delta`): `exists_isDeltaUniformlyClose_sub_shift`,
  `exists_isDeltaUniformlyClose_sub_shift_seq`.
- Un-reindexed product counterexample: `counterexampleSeq`, `counterexampleSeq_injective`,
  `isUniformlyDiscreteWith_counterexampleSeq`, `isDeltaUniformlyClose_counterexampleSeq`,
  `norm_counterexampleSeq_one_zero_lt`, `unindexedLiteralProdN`, `unindexedLiteralFun`,
  `deriv_unindexedLiteralProdN_counterexample_eq_zero`,
  `deriv_unindexedLiteralFun_counterexample_eq_zero`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 4.1 (`main.tex:511-530`, unlabelled Lagrange lemma and `\label{uc_Delta}`):
  `lagrange_seipGeneratingFun_eq_tsum_of_notMem_range`,
  `tendstoUniformlyOn_lagrange_seipGeneratingFun`, `hasSum_lagrange_seipGeneratingFun`,
  `lagrange_seipGeneratingFun_eq_tsum`, `exists_isDeltaUniformlyClose_sub_shift`,
  `exists_isDeltaUniformlyClose_sub_shift_seq`.
- Section 4.1 (`main.tex:494-507`, counterexample to un-reindexed `g_Γ` in `\label{g_property}`):
  `counterexampleSeq`, `unindexedLiteralProdN`, `unindexedLiteralFun`,
  `deriv_unindexedLiteralProdN_counterexample_eq_zero`,
  `deriv_unindexedLiteralFun_counterexample_eq_zero`.

## Formalization notes

In `main.tex:494-498`, when the `argmin` element `γ_{00}` occurs at an index `(m₀, n₀) ≠ (0, 0)` of
the enumeration witnessing `Δ`-uniform closeness to `Λ_β`, omitting `(0, 0)` without permuting the
index `(m₀, n₀)` into `(0, 0)` creates a double zero at `γ_{m₀, n₀}`, so `g'_Γ(γ_{m₀, n₀}) = 0` and
the lower bound of Lemma 4.1 (`\label{g_property}`) fails (`counterexampleSeq`,
`deriv_unindexedLiteralFun_counterexample_eq_zero`). Using `reindexedSeq` in `SeipGenerating.lean`
restores simple zeros across `Γ` and all downstream theorems.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2308_00385

/-! ### 4. Lagrange Interpolation in Bargmann–Fock Spaces -/

private lemma exists_gap_in_unit_interval (R₀ : ℝ) (S : Finset ℝ) (m : ℕ) (hS : S.card ≤ m) :
    ∃ r ∈ Set.Icc R₀ (R₀ + 1), ∀ s ∈ S, (2 * ((m : ℝ) + 1))⁻¹ ≤ |r - s| := by
  let w : ℝ := (2 * ((m : ℝ) + 1))⁻¹
  let x : Fin (m + 1) → ℝ := fun k ↦ R₀ + (2 * (k.1 : ℝ) + 1) / (2 * ((m : ℝ) + 1))
  have hx_mem : ∀ k : Fin (m + 1), x k ∈ Set.Icc R₀ (R₀ + 1) := fun k ↦ by
    have hk : (k.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
    have hd : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    refine ⟨by dsimp only [x]
               linarith [div_nonneg (show 0 ≤ 2 * (k.1 : ℝ) + 1 by positivity) hd.le],
      by dsimp only [x]; linarith [(div_le_one hd).mpr (by linarith : 2 * (k.1 : ℝ) + 1 ≤
        2 * ((m : ℝ) + 1))]⟩
  by_contra hall; push Not at hall
  choose φ hφ_mem hφ_lt using fun k ↦ hall (x k) (hx_mem k)
  have hφ_inj : Function.Injective (fun k : Fin (m + 1) ↦ (⟨φ k, hφ_mem k⟩ : S)) := by
    intro k j hkj; have heq : φ k = φ j := congrArg Subtype.val hkj; by_contra hne
    have hsep : 2 * w ≤ |x k - x j| := by
      have hd : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
      rw [show x k - x j = (2 * ((k.1 : ℝ) - (j.1 : ℝ))) / (2 * ((m : ℝ) + 1)) by dsimp [x]; ring,
        abs_div, abs_of_pos hd, abs_mul, abs_two, div_eq_mul_inv]
      have h1z : (1 : ℤ) ≤ |(k.1 : ℤ) - (j.1 : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hne (Fin.ext (Int.ofNat.inj h)))
      have h1 : (1 : ℝ) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| := by exact_mod_cast h1z
      have hw_pos : 0 < w := inv_pos.mpr hd
      dsimp only [w]; nlinarith
    have htri : |x k - x j| ≤ |x k - φ k| + |x j - φ j| := by
      rw [heq, show x k - x j = (x k - φ j) - (x j - φ j) by ring]; exact abs_sub _ _
    linarith [hφ_lt k, hφ_lt j]
  have hcard := Fintype.card_le_of_injective _ hφ_inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega

private lemma lagrange_seipGeneratingFun_ball_data {α β Δ R : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hR : 1 ≤ R) [Fact (0 < α)] (F : Complex.BargmannFockSpace α) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) :
    let g := seipGeneratingFun β γ hsep
    (∀ z ∈ ball (0 : ℂ) R,
      Summable (fun p : ℤ × ℤ ↦ F (γ p) * (dslope g (γ p) z / deriv g (γ p)))) ∧
    TendstoUniformlyOn
      (fun (N : ℕ) (z : ℂ) ↦
        ∑ p ∈ Complex.latticeBox N, F (γ p) * (dslope g (γ p) z / deriv g (γ p)))
      (fun z ↦ ∑' p : ℤ × ℤ, F (γ p) * (dslope g (γ p) z / deriv g (γ p))) atTop (ball 0 R) := by
  classical
  intro g
  have hβ : 0 < β := hα.trans hαβ
  have hR_pos : 0 < R := by linarith
  obtain ⟨δ, hδ⟩ := id hsep
  have huc₀ := huc; rw [isDeltaUniformlyClose_iff] at huc₀; rcases huc₀ with ⟨hΔ, huc_bd⟩
  let a : ℝ := Real.sqrt (Real.pi / β)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
  let ε : ℝ := (β - α) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have : Fact (0 < ε) := ⟨hε⟩
  obtain ⟨C, hC, c, hc, hderiv⟩ := exists_deriv_lowerBound_seipGeneratingFun hβ hΔ hδ.pos
  obtain ⟨D₁, _, hD₁⟩ := Complex.absorb_linear_log_into_sq hc.le hε
  have hg_diff : Differentiable ℂ g := differentiable_seipGeneratingFun hβ hγ hsep huc
  obtain ⟨w_g, _, hw_g⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR_pos.le⟩ hg_diff.continuous.norm.continuousOn
  let M_g : ℝ := max 1 ‖g w_g‖
  have hMg_pos : 0 < M_g := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hcoeff_nn : 0 ≤ ‖F‖ * (M_g / R) / C :=
    div_nonneg (mul_nonneg (norm_nonneg F) (div_nonneg hMg_pos.le hR_pos.le)) hC.le
  let B_term : ℝ := ‖F‖ * (M_g / R) * Real.exp D₁ / C
  have hB_nn : 0 ≤ B_term :=
    div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg F) (div_nonneg hMg_pos.le hR_pos.le))
      (Real.exp_pos _).le) hC.le
  let u : ℤ × ℤ → ℝ := fun p ↦ B_term * Real.exp (-ε * ‖γ p‖ ^ 2)
  have hu_nn : ∀ p : ℤ × ℤ, 0 ≤ u p := fun p ↦ mul_nonneg hB_nn (Real.exp_pos _).le
  have hu_summable : Summable u := by
    obtain ⟨K, hK⟩ := hsep.hasBoundedDiskCounts.forall_radius zero_lt_one
    have htail0 := Complex.summable_exp_neg_mul_sq_tail hε hK 0 (by norm_num : (2 : ℝ) ≤ 2)
    let S_in : Finset (ℤ × ℤ) := (Complex.latticeBox (Nat.ceil ((2 + Δ) / a) + 1)).filter
      (fun p ↦ ‖γ p‖ < 2)
    have hmem_in : ∀ p : ℤ × ℤ, ‖γ p‖ < 2 → p ∈ S_in := fun p hp ↦ by
      refine Finset.mem_filter.mpr ⟨?_, hp⟩
      by_contra hnot
      have h1 : ((Nat.ceil ((2 + Δ) / a) + 1 : ℕ) : ℝ) < (Complex.latticeLInf p : ℝ) := by
        exact_mod_cast Nat.lt_of_not_le (mt Complex.mem_latticeBox_iff.mpr hnot)
      have h2 : (2 + Δ) / a < ((Nat.ceil ((2 + Δ) / a) + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil ((2 + Δ) / a)]
      have h3 := (div_lt_iff₀' ha).mp (h2.trans h1)
      have h4 := Complex.mul_latticeLInf_le_norm_squareLatticePoint ha p
      rw [← squareLatticeSeq_def] at h4
      have h5 := norm_sub_norm_le (squareLatticeSeq β p) (γ p); rw [norm_sub_rev] at h5
      linarith [huc_bd p]
    rw [← Finset.summable_compl_iff S_in]
    let emb : {p : ℤ × ℤ // p ∉ S_in} → {x : Set.range γ // 2 ≤ ‖(x : ℂ) - 0‖} :=
      fun p ↦ ⟨⟨γ p.1, p.1, rfl⟩, by
        rw [sub_zero]; by_contra hlt; push Not at hlt; exact p.2 (hmem_in p.1 hlt)⟩
    have hemb : Function.Injective emb := fun p q h ↦
      Subtype.ext (hγ (congrArg (fun x ↦ (x.1 : ℂ)) h))
    simpa only [Function.comp_def, emb, sub_zero, u] using
      (htail0.comp_injective hemb).mul_left B_term
  let N_R : ℕ := Nat.ceil ((2 * R + Δ) / a) + 1
  have hterm_le : ∀ p ∉ Complex.latticeBox N_R, ∀ z ∈ ball (0 : ℂ) R,
      ‖F (γ p) * (dslope g (γ p) z / deriv g (γ p))‖ ≤ u p := by
    intro p hp z hz
    have h1 : (N_R : ℝ) < (Complex.latticeLInf p : ℝ) := by
      exact_mod_cast Nat.lt_of_not_le (mt Complex.mem_latticeBox_iff.mpr hp)
    have h2 : (2 * R + Δ) / a < (N_R : ℝ) := by
      dsimp only [N_R]; push_cast; linarith [Nat.le_ceil ((2 * R + Δ) / a)]
    have hlam : 2 * R + Δ < ‖squareLatticeSeq β p‖ := by
      have := (div_lt_iff₀' ha).mp (h2.trans h1)
      rw [squareLatticeSeq_def]; linarith [Complex.mul_latticeLInf_le_norm_squareLatticePoint ha p]
    have hγp : 2 * R < ‖γ p‖ := by
      have := norm_sub_norm_le (squareLatticeSeq β p) (γ p); rw [norm_sub_rev] at this
      linarith [huc_bd p]
    have hzw : R < ‖z - γ p‖ := by
      have := norm_sub_norm_le (γ p) z; rw [norm_sub_rev] at this
      linarith [mem_ball_zero_iff.mp hz]
    have hne : z ≠ γ p := fun h ↦ by rw [h, sub_self, norm_zero] at hzw; linarith
    have hdslope_eq : dslope g (γ p) z = g z / (z - γ p) := by
      have hgp0 : g (γ p) = 0 :=
        (seipGeneratingFun_eq_zero_iff hβ hγ hsep huc (γ p)).mpr ⟨p, rfl⟩
      rw [dslope_of_ne g hne, slope_def_field, hgp0, sub_zero]
    have hdslope_le : ‖dslope g (γ p) z‖ ≤ M_g / R := by
      rw [hdslope_eq, norm_div]
      exact div_le_div₀ hMg_pos.le
        ((hw_g (ball_subset_closedBall hz)).trans (le_max_right 1 _)) hR_pos hzw.le
    have hclog_le : c * ‖γ p‖ * Real.log ‖γ p‖ ≤ ε * ‖γ p‖ ^ 2 + D₁ := by
      rcases eq_or_lt_of_le (norm_nonneg (γ p)) with h0 | hp_pos
      · rw [← h0]; simp; linarith [hD₁ 0 le_rfl]
      · have hle1 : c * ‖γ p‖ * Real.log ‖γ p‖ ≤ c * (1 + ‖γ p‖) * Real.log (2 + ‖γ p‖) := by
          have hlog_le := Real.log_le_log hp_pos (by linarith : ‖γ p‖ ≤ 2 + ‖γ p‖)
          have hlog_nn : 0 ≤ Real.log (2 + ‖γ p‖) := Real.log_nonneg (by linarith)
          have hstep1 := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hc.le (norm_nonneg (γ p)))
          have hstep2 := mul_le_mul_of_nonneg_right
            (by linarith [hc.le] : c * ‖γ p‖ ≤ c * (1 + ‖γ p‖)) hlog_nn
          exact hstep1.trans hstep2
        exact hle1.trans (hD₁ ‖γ p‖ (norm_nonneg _))
    have hd_lo := hderiv hγ hδ huc p
    have hd_lo_pos : 0 < C * Real.exp (-c * ‖γ p‖ * Real.log ‖γ p‖) *
        Real.exp ((β / 2) * ‖γ p‖ ^ 2) :=
      mul_pos (mul_pos hC (Real.exp_pos _)) (Real.exp_pos _)
    rw [norm_mul, norm_div]
    calc ‖F (γ p)‖ * (‖dslope g (γ p) z‖ / ‖deriv g (γ p)‖)
        ≤ (Real.exp (α / 2 * ‖γ p‖ ^ 2) * ‖F‖) *
            ((M_g / R) / (C * Real.exp (-c * ‖γ p‖ * Real.log ‖γ p‖) *
              Real.exp ((β / 2) * ‖γ p‖ ^ 2))) :=
          mul_le_mul (F.norm_apply_le (γ p))
            (div_le_div₀ (div_nonneg hMg_pos.le hR_pos.le) hdslope_le hd_lo_pos hd_lo)
            (div_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (Real.exp_pos _).le (norm_nonneg F))
      _ = (‖F‖ * (M_g / R) / C) *
            Real.exp ((α / 2 - β / 2) * ‖γ p‖ ^ 2 + c * ‖γ p‖ * Real.log ‖γ p‖) := by
          have hexp : Real.exp (α / 2 * ‖γ p‖ ^ 2) =
              Real.exp ((α / 2 - β / 2) * ‖γ p‖ ^ 2 + c * ‖γ p‖ * Real.log ‖γ p‖) *
                (Real.exp (-c * ‖γ p‖ * Real.log ‖γ p‖) * Real.exp ((β / 2) * ‖γ p‖ ^ 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have h1 : Real.exp (-c * ‖γ p‖ * Real.log ‖γ p‖) ≠ 0 := (Real.exp_pos _).ne'
          have h2 : Real.exp ((β / 2) * ‖γ p‖ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
          rw [hexp]
          generalize Real.exp ((α / 2 - β / 2) * ‖γ p‖ ^ 2 + c * ‖γ p‖ * Real.log ‖γ p‖) = E0
          generalize Real.exp (-c * ‖γ p‖ * Real.log ‖γ p‖) = E1 at h1 ⊢
          generalize Real.exp ((β / 2) * ‖γ p‖ ^ 2) = E2 at h2 ⊢
          generalize ‖F‖ = NF
          field_simp [hC.ne', h1, h2]
      _ ≤ (‖F‖ * (M_g / R) / C) * Real.exp (D₁ - ε * ‖γ p‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff_nn
          have hαβε : (α / 2 - β / 2) * ‖γ p‖ ^ 2 = -2 * ε * ‖γ p‖ ^ 2 := by
            dsimp only [ε]; ring
          linarith
      _ = u p := by
          dsimp only [u, B_term]; rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
          generalize ‖F‖ = NF; generalize Real.exp D₁ = ED
          generalize Real.exp (-ε * ‖γ p‖ ^ 2) = EE
          ring
  have hsum_z : ∀ z ∈ ball (0 : ℂ) R,
      Summable (fun p : ℤ × ℤ ↦ F (γ p) * (dslope g (γ p) z / deriv g (γ p))) := fun z hz ↦ by
    rw [← Finset.summable_compl_iff (Complex.latticeBox N_R)]
    exact Summable.of_norm_bounded (hu_summable.subtype _)
      (fun p ↦ hterm_le p.1 p.2 z hz)
  refine ⟨hsum_z, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  have htail : Tendsto (fun N : ℕ ↦ ∑' p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N}, u p.1)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε' hε'
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp hu_summable.hasSum ε' hε')
    refine ⟨max N_R (s₀.sup Complex.latticeLInf), fun N hN ↦ ?_⟩
    have hsub : s₀ ⊆ Complex.latticeBox N := fun p hp ↦
      Complex.mem_latticeBox_iff.mpr ((Finset.le_sup hp).trans ((le_max_right _ _).trans hN))
    have heq_t : ∑' p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N}, u p.1 =
        (∑' p, u p) - ∑ p ∈ Complex.latticeBox N, u p :=
      eq_sub_of_add_eq' (hu_summable.sum_add_tsum_compl (s := Complex.latticeBox N))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (tsum_nonneg fun p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N} ↦ hu_nn p.1), heq_t]
    have h1 := hs₀ (Complex.latticeBox N) hsub; rw [Real.dist_eq, abs_lt] at h1; linarith [h1.1]
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htail (η / 2) (half_pos hη)
  refine eventually_atTop.mpr ⟨max N_R N₂, fun N hN z hz ↦ ?_⟩
  have hNR : N_R ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
  have hsub_compl : ∀ p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N}, p.1 ∉ Complex.latticeBox N_R :=
    fun p hp ↦ p.2 (Complex.mem_latticeBox_iff.mpr ((Complex.mem_latticeBox_iff.mp hp).trans hNR))
  have hdiff_eq : (∑' p : ℤ × ℤ, F (γ p) * (dslope g (γ p) z / deriv g (γ p))) -
      ∑ p ∈ Complex.latticeBox N, F (γ p) * (dslope g (γ p) z / deriv g (γ p)) =
      ∑' p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N},
        F (γ p.1) * (dslope g (γ p.1) z / deriv g (γ p.1)) :=
    (eq_sub_of_add_eq' ((hsum_z z hz).sum_add_tsum_compl (s := Complex.latticeBox N))).symm
  rw [dist_eq_norm, hdiff_eq]
  have hsum_sub : Summable (fun p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N} ↦ u p.1) :=
    hu_summable.subtype _
  have hsum_fn : Summable (fun p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N} ↦
      ‖F (γ p.1) * (dslope g (γ p.1) z / deriv g (γ p.1))‖) :=
    hsum_sub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ hterm_le p.1 (hsub_compl p) z hz)
  have hnorm_le : ‖∑' p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N},
      F (γ p.1) * (dslope g (γ p.1) z / deriv g (γ p.1))‖ ≤
      ∑' p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N}, u p.1 :=
    (norm_tsum_le_tsum_norm hsum_fn).trans
      (hsum_fn.tsum_le_tsum (fun p ↦ hterm_le p.1 (hsub_compl p) z hz) hsum_sub)
  have ht_lt := hN₂ N hN2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (tsum_nonneg fun p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N} ↦ hu_nn p.1)] at ht_lt
  linarith [half_lt_self hη]

private lemma residue_fock_div_g_mul_sub {α β Δ : ℝ} (hβ : 0 < β)
    [Fact (0 < α)] (F : Complex.BargmannFockSpace α) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) {w : ℂ} (hw : w ∉ Set.range γ) :
    let g := seipGeneratingFun β γ hsep
    let hfun : ℂ → ℂ := fun ζ ↦ (F ζ : ℂ) / (g ζ * (ζ - w))
    MeromorphicOn hfun Set.univ ∧
    g w ≠ 0 ∧
    TauCeti.Contour.residue hfun w = F w / g w ∧
    (∀ p : ℤ × ℤ, TauCeti.Contour.residue hfun (γ p) =
      -(F (γ p) * (g w / (deriv g (γ p) * (w - γ p)))) / g w) ∧
    (∀ ζ : ℂ, meromorphicOrderAt hfun ζ < 0 → ζ = w ∨ ζ ∈ Set.range γ) := by
  intro g hfun
  have hg_diff : Differentiable ℂ g := differentiable_seipGeneratingFun hβ hγ hsep huc
  have hg_an : ∀ ζ : ℂ, AnalyticAt ℂ g ζ := fun ζ ↦
    hg_diff.differentiableOn.analyticOnNhd isOpen_univ ζ (mem_univ ζ)
  have hf_an : ∀ ζ : ℂ, AnalyticAt ℂ (F : ℂ → ℂ) ζ := fun ζ ↦
    F.differentiable.differentiableOn.analyticOnNhd isOpen_univ ζ (mem_univ ζ)
  have hsub_an : ∀ ζ : ℂ, AnalyticAt ℂ (fun x : ℂ ↦ x - w) ζ := fun _ ↦
    analyticAt_id.sub analyticAt_const
  have hm : MeromorphicOn hfun Set.univ := fun ζ _ ↦
    (hf_an ζ).meromorphicAt.div ((hg_an ζ).meromorphicAt.mul (hsub_an ζ).meromorphicAt)
  have hgw_ne : g w ≠ 0 := mt (seipGeneratingFun_eq_zero_iff hβ hγ hsep huc w).mp hw
  have hres_div1 : ∀ {z : ℂ} {H : ℂ → ℂ}, AnalyticAt ℂ H z → H z = 0 → deriv H z ≠ 0 →
      TauCeti.Contour.residue (fun x ↦ (F x : ℂ) / H x) z = F z / deriv H z :=
    fun {z H} hH hHz hdH ↦ by
      have hd_an : AnalyticAt ℂ (dslope H z) z := hH.dslope z
      have hd_z : dslope H z z ≠ 0 := by rw [dslope_same]; exact hdH
      have hq_an : AnalyticAt ℂ (fun x ↦ (F x : ℂ) / dslope H z x) z :=
        (hf_an z).div hd_an hd_z
      have hev : (fun x ↦ (F x : ℂ) / H x) =ᶠ[𝓝[≠] z]
          fun x ↦ ((F x : ℂ) / dslope H z x) / (x - z) ^ (0 + 1) := by
        filter_upwards [self_mem_nhdsWithin] with x _
        have hsub : (x - z) * dslope H z x = H x := by
          simpa [smul_eq_mul] using sub_smul_dslope_of_zero hHz x
        rw [zero_add, pow_one, div_div, mul_comm (dslope H z x), hsub]
      rw [TauCeti.Contour.residue_congr_nhdsNE hev,
        TauCeti.Contour.residue_div_sub_pow_of_analyticAt hq_an 0]
      simp [dslope_same]
  have hres_w : TauCeti.Contour.residue hfun w = F w / g w := by
    have hdH : HasDerivAt (fun x : ℂ ↦ g x * (x - w)) (deriv g w * (w - w) + g w * 1) w :=
      (hg_diff w).hasDerivAt.mul ((hasDerivAt_id w).sub_const w)
    have hd_val : deriv (fun x : ℂ ↦ g x * (x - w)) w = g w := by rw [hdH.deriv]; ring
    have hH_an : AnalyticAt ℂ (fun x : ℂ ↦ g x * (x - w)) w := (hg_an w).mul (hsub_an w)
    exact (hres_div1 (H := fun x ↦ g x * (x - w)) hH_an (by simp)
      (by rw [hd_val]; exact hgw_ne)).trans (by rw [hd_val])
  have hres_p : ∀ p : ℤ × ℤ, TauCeti.Contour.residue hfun (γ p) =
      -(F (γ p) * (g w / (deriv g (γ p) * (w - γ p)))) / g w := fun p ↦ by
    have hpw : γ p ≠ w := fun h ↦ hw ⟨p, h⟩
    have hgp0 : g (γ p) = 0 := (seipGeneratingFun_eq_zero_iff hβ hγ hsep huc (γ p)).mpr ⟨p, rfl⟩
    have hdg_ne : deriv g (γ p) ≠ 0 := deriv_seipGeneratingFun_ne_zero hβ hγ hsep huc p
    have hdH : HasDerivAt (fun x : ℂ ↦ g x * (x - w))
        (deriv g (γ p) * (γ p - w) + g (γ p) * 1) (γ p) :=
      (hg_diff (γ p)).hasDerivAt.mul ((hasDerivAt_id (γ p)).sub_const w)
    have hd_val : deriv (fun x : ℂ ↦ g x * (x - w)) (γ p) = deriv g (γ p) * (γ p - w) := by
      rw [hdH.deriv, hgp0]; ring
    have hdw_ne : w - γ p ≠ 0 := sub_ne_zero.mpr hpw.symm
    have hpw_ne : γ p - w ≠ 0 := sub_ne_zero.mpr hpw
    have hH_an : AnalyticAt ℂ (fun x : ℂ ↦ g x * (x - w)) (γ p) := (hg_an (γ p)).mul (hsub_an (γ p))
    rw [show TauCeti.Contour.residue hfun (γ p) = F (γ p) / deriv (fun x ↦ g x * (x - w)) (γ p) from
      hres_div1 (H := fun x ↦ g x * (x - w)) hH_an (by simp [hgp0])
        (by rw [hd_val]; exact mul_ne_zero hdg_ne hpw_ne), hd_val]
    field_simp [hgw_ne, hdw_ne, hpw_ne, hdg_ne]; ring
  refine ⟨hm, hgw_ne, hres_w, hres_p, fun ζ hlt ↦ ?_⟩
  by_cases hzw : ζ = w
  · exact Or.inl hzw
  · right; by_contra hnot
    have hg0 : g ζ ≠ 0 := mt (seipGeneratingFun_eq_zero_iff hβ hγ hsep huc ζ).mp hnot
    have han_fun : AnalyticAt ℂ hfun ζ :=
      (hf_an ζ).div ((hg_an ζ).mul (hsub_an ζ)) (mul_ne_zero hg0 (sub_ne_zero.mpr hzw))
    exact not_lt_of_ge han_fun.meromorphicOrderAt_nonneg hlt


private lemma circle_integrand_norm_le {α β Δ δ : ℝ} (hαβ : α < β) (hβ : 0 < β)
    [Fact (0 < α)] (F : Complex.BargmannFockSpace α) {γ : ℤ × ℤ → ℂ}
    (hδ : Metric.IsUniformlyDiscreteWith δ (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β))
    {z : ℂ} {η R₀ R c_lo_g C_star_g D_circ : ℝ} (hR₀_nn : 0 ≤ R₀) (hR_pos : 0 < R)
    (hR₀_R : R₀ ≤ R) (hz_R : 2 * ‖z‖ + 2 ≤ R) (hc_lo_g : 0 < c_lo_g)
    (hmaster_g : ∀ ζ : ℂ, (∀ p : ℤ × ℤ, ζ ≠ squareLatticeSeq β p) →
      c_lo_g * Real.exp ((β / 2) * ‖ζ‖ ^ 2 - C_star_g * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
        (∏ p ∈ Complex.perturbedNearFinset (Real.sqrt (Real.pi / β)) (3 * Δ) δ ζ,
          ‖ζ - reindexedSeq γ hδ.isUniformlyDiscrete p‖) ≤
        ‖seipGeneratingFun β γ hδ.isUniformlyDiscrete ζ‖)
    (hD_circ : ∀ r ≥ 0,
      (C_star_g + 2 * (((2 * (Nat.ceil (Complex.perturbedNearRadius
        (Real.sqrt (Real.pi / β)) (3 * Δ) δ / (Real.sqrt (Real.pi / β) / 2)) + 1) + 1) ^ 2 :
          ℕ) : ℝ)) * (1 + r) * Real.log (2 + r) ≤ ((β - α) / 4) * r ^ 2 + D_circ)
    (hR₀_sm : 2 * (‖F‖ / c_lo_g *
      (4 * (2 / Real.sqrt (Real.pi / β) + (2 * Δ + 8) / Real.sqrt (Real.pi / β) + 8) ^ 2 + 2) ^
        ((2 * (Nat.ceil (Complex.perturbedNearRadius (Real.sqrt (Real.pi / β)) (3 * Δ) δ /
          (Real.sqrt (Real.pi / β) / 2)) + 1) + 1) ^ 2) *
      Real.exp D_circ) * Real.exp (-((β - α) / 4) * R₀ ^ 2) ≤ η / 3)
    (hcircle_avoid : ∀ ζ : ℂ, ‖ζ‖ = R → (∀ p, ζ ≠ squareLatticeSeq β p) ∧
      (∀ p, (2 * (((2 * (2 * (Nat.ceil ((R₀ + 2 + Δ) / Real.sqrt (Real.pi / β)) + 1) + 1) ^ 2 :
        ℕ) : ℝ) + 1))⁻¹ ≤ ‖ζ - reindexedSeq γ hδ.isUniformlyDiscrete p‖)) :
    ∀ ζ ∈ sphere (0 : ℂ) R,
      ‖(F ζ : ℂ) / (seipGeneratingFun β γ hδ.isUniformlyDiscrete ζ * (ζ - z))‖ ≤
        (η / 3) / R := by
  have hΔ : 0 ≤ Δ := (isDeltaUniformlyClose_iff.mp huc).1
  let a : ℝ := Real.sqrt (Real.pi / β)
  let M : ℝ := 3 * Δ
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
  let g := seipGeneratingFun β γ hδ.isUniformlyDiscrete
  let ε : ℝ := (β - α) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let K_near : ℕ := (2 * (Nat.ceil (Complex.perturbedNearRadius a M δ / (a / 2)) + 1) + 1) ^ 2
  let C_poly : ℝ := 4 * (2 / a + (2 * Δ + 8) / a + 8) ^ 2 + 2
  have hC_poly_pos : 0 < C_poly := by dsimp only [C_poly]; positivity
  have hC_pow_pos : 0 < C_poly ^ K_near := pow_pos hC_poly_pos K_near
  let C_circ : ℝ := 2 * (‖F‖ / c_lo_g * C_poly ^ K_near * Real.exp D_circ)
  let N_R : ℕ := Nat.ceil ((R₀ + 2 + Δ) / a) + 1
  let m_R : ℕ := 2 * (2 * N_R + 1) ^ 2
  intro ζ hζ
  have hζR : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm] using hζ
  obtain ⟨hζ_lat, hζ_sep⟩ := hcircle_avoid ζ hζR
  have hhalf_R : R / 2 ≤ ‖ζ - z‖ := by
    have := norm_sub_norm_le ζ z
    rw [hζR] at this; linarith
  have hm_le : 2 * ((m_R : ℝ) + 1) ≤ C_poly * (2 + R) ^ 2 := by
    have hNR_le : (N_R : ℝ) ≤ (R₀ + 2 + Δ) / a + 2 := by
      have hceil : (Nat.ceil ((R₀ + 2 + Δ) / a) : ℝ) < (R₀ + 2 + Δ) / a + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by linarith) ha.le)
      dsimp only [N_R]; push_cast; linarith
    have h2N : 2 * (N_R : ℝ) + 1 ≤ (2 / a + (2 * Δ + 8) / a + 8) * (2 + R) := by
      have := div_le_div_of_nonneg_right (by linarith [hR₀_R] : R₀ + 2 + Δ ≤ R + 2 + Δ) ha.le
      have : 2 * ((R + 2 + Δ) / a) = (2 / a) * R + (2 * Δ + 4) / a := by ring
      have : (2 / a + (2 * Δ + 8) / a + 8) * (2 + R) = ((2 / a) * R + (2 * Δ + 4) / a + 5) +
          (4 / a + (2 * Δ + 12) / a + ((2 * Δ + 8) / a) * R + 8 * R + 11) := by ring
      linarith [show 0 ≤ 4 / a + (2 * Δ + 12) / a + ((2 * Δ + 8) / a) * R + 8 * R + 11 by
        positivity]
    dsimp only [m_R, C_poly]; push_cast
    have hsq := pow_le_pow_left₀ (by positivity) h2N 2
    have h2R1 : (1 : ℝ) ≤ (2 + R) ^ 2 := by nlinarith
    nlinarith [mul_pow (2 / a + (2 * Δ + 8) / a + 8) (2 + R) 2]
  have hCpoly_1 : 1 ≤ C_poly * (2 + R) ^ 2 :=
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) m_R] : (1 : ℝ) ≤ 2 * ((m_R : ℝ) + 1)) hm_le
  have hg_lo : c_lo_g * Real.exp ((β / 2) * R ^ 2 - C_star_g * (1 + R) * Real.log (2 + R)) *
      (C_poly * (2 + R) ^ 2)⁻¹ ^ K_near ≤ ‖g ζ‖ := by
    have hprod_ge : (C_poly * (2 + R) ^ 2)⁻¹ ^ K_near ≤
        ∏ p ∈ Complex.perturbedNearFinset a M δ ζ,
          ‖ζ - reindexedSeq γ hδ.isUniformlyDiscrete p‖ :=
      (pow_le_pow_of_le_one (inv_nonneg.mpr (by linarith [hCpoly_1]))
        (inv_le_one_of_one_le₀ hCpoly_1)
        (Complex.card_perturbedNearFinset_le a M δ ζ)).trans (by
          rw [← Finset.prod_const (s := Complex.perturbedNearFinset a M δ ζ)]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (by linarith [hCpoly_1]))
            fun p _ ↦ (inv_anti₀ (by linarith [Nat.cast_nonneg (α := ℝ) m_R]) hm_le).trans
              (hζ_sep p))
    have h1 := hmaster_g ζ hζ_lat; rw [hζR] at h1
    exact (mul_le_mul_of_nonneg_left hprod_ge
      (mul_nonneg hc_lo_g.le (Real.exp_pos _).le)).trans h1
  have hpow_eq : ((2 + R) ^ 2) ^ K_near = Real.exp ((2 * (K_near : ℝ)) * Real.log (2 + R)) := by
    rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    congr 1; push_cast; ring
  have hexp_comb : C_star_g * (1 + R) * Real.log (2 + R) +
      (2 * (K_near : ℝ)) * Real.log (2 + R) ≤ ε * R ^ 2 + D_circ := by
    have hlog_nn : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
    have hK_nn : 0 ≤ 2 * (K_near : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg K_near)
    have h1 := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hK_nn (by linarith [hR_pos] : (1 : ℝ) ≤ 1 + R)) hlog_nn
    have h2 : (C_star_g + 2 * (K_near : ℝ)) * (1 + R) * Real.log (2 + R) ≤ ε * R ^ 2 + D_circ :=
      hD_circ R hR_pos.le
    have h3 : (C_star_g + 2 * (K_near : ℝ)) * (1 + R) * Real.log (2 + R) =
        C_star_g * (1 + R) * Real.log (2 + R) +
          (2 * (K_near : ℝ)) * (1 + R) * Real.log (2 + R) := by ring
    linarith
  have hab_eps : α / 2 - β / 2 = -2 * ε := by dsimp only [ε]; ring
  have hcoeff_nn : 0 ≤ ‖F‖ / c_lo_g * C_poly ^ K_near :=
    mul_nonneg (div_nonneg (norm_nonneg F) hc_lo_g.le) hC_pow_pos.le
  change ‖(F ζ : ℂ) / (g ζ * (ζ - z))‖ ≤ (η / 3) / R
  rw [norm_div, norm_mul]
  calc ‖F ζ‖ / (‖g ζ‖ * ‖ζ - z‖)
      ≤ (Real.exp (α / 2 * R ^ 2) * ‖F‖) /
          ((c_lo_g * Real.exp ((β / 2) * R ^ 2 - C_star_g * (1 + R) * Real.log (2 + R)) *
            (C_poly * (2 + R) ^ 2)⁻¹ ^ K_near) * (R / 2)) :=
        div_le_div₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg F))
          (by simpa only [hζR] using F.norm_apply_le ζ)
          (mul_pos (mul_pos (mul_pos hc_lo_g (Real.exp_pos _))
            (pow_pos (inv_pos.mpr (mul_pos hC_poly_pos (sq_pos_of_pos (by linarith)))) K_near))
            (half_pos hR_pos))
          (mul_le_mul hg_lo hhalf_R (half_pos hR_pos).le (norm_nonneg _))
    _ = (2 * (‖F‖ / c_lo_g * C_poly ^ K_near * Real.exp ((α / 2 - β / 2) * R ^ 2 +
          C_star_g * (1 + R) * Real.log (2 + R) +
          (2 * (K_near : ℝ)) * Real.log (2 + R)))) / R := by
        rw [mul_inv, mul_pow, inv_pow, inv_pow, hpow_eq]
        have hexp : Real.exp (α / 2 * R ^ 2) *
            Real.exp ((2 * (K_near : ℝ)) * Real.log (2 + R)) =
            Real.exp ((α / 2 - β / 2) * R ^ 2 + C_star_g * (1 + R) * Real.log (2 + R) +
              (2 * (K_near : ℝ)) * Real.log (2 + R)) *
            Real.exp ((β / 2) * R ^ 2 - C_star_g * (1 + R) * Real.log (2 + R)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have h1 : Real.exp ((β / 2) * R ^ 2 - C_star_g * (1 + R) * Real.log (2 + R)) ≠ 0 :=
          (Real.exp_pos _).ne'
        have h2 : Real.exp ((2 * (K_near : ℝ)) * Real.log (2 + R)) ≠ 0 := (Real.exp_pos _).ne'
        have hP : C_poly ^ K_near ≠ 0 := hC_pow_pos.ne'
        generalize ‖F‖ = NF
        generalize C_poly ^ K_near = P at hP ⊢
        generalize Real.exp (α / 2 * R ^ 2) = E1 at hexp ⊢
        generalize Real.exp ((2 * (K_near : ℝ)) * Real.log (2 + R)) = E2 at hexp h2 ⊢
        generalize Real.exp ((α / 2 - β / 2) * R ^ 2 + C_star_g * (1 + R) * Real.log (2 + R) +
          (2 * (K_near : ℝ)) * Real.log (2 + R)) = E3 at hexp ⊢
        generalize
          Real.exp ((β / 2) * R ^ 2 - C_star_g * (1 + R) * Real.log (2 + R)) = E4 at hexp h1 ⊢
        field_simp [hR_pos.ne', hc_lo_g.ne', h1, h2, hP]
        linear_combination NF * hexp
    _ ≤ (2 * (‖F‖ / c_lo_g * C_poly ^ K_near * Real.exp (D_circ - ε * R ^ 2))) / R :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by rw [hab_eps]; linarith)) hcoeff_nn)
          (by norm_num : (0 : ℝ) ≤ 2)) hR_pos.le
    _ ≤ (2 * (‖F‖ / c_lo_g * C_poly ^ K_near * Real.exp D_circ *
          Real.exp (-ε * R₀ ^ 2))) / R := by
        rw [show D_circ - ε * R ^ 2 = D_circ + (-ε * R ^ 2) by ring, Real.exp_add,
          show 2 * (‖F‖ / c_lo_g * C_poly ^ K_near * (Real.exp D_circ * Real.exp (-ε * R ^ 2))) =
            2 * (‖F‖ / c_lo_g * C_poly ^ K_near * Real.exp D_circ * Real.exp (-ε * R ^ 2)) by ring]
        have hsq := pow_le_pow_left₀ hR₀_nn hR₀_R 2
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
            (mul_nonneg hcoeff_nn (Real.exp_pos _).le))
          (by norm_num : (0 : ℝ) ≤ 2)) hR_pos.le
    _ = (C_circ * Real.exp (-ε * R₀ ^ 2)) / R := by
        dsimp only [C_circ]
        generalize ‖F‖ = NF; generalize C_poly ^ K_near = P
        generalize Real.exp D_circ = ED; generalize Real.exp (-ε * R₀ ^ 2) = EE
        ring
    _ ≤ (η / 3) / R := div_le_div_of_nonneg_right hR₀_sm hR_pos.le

private lemma exists_finset_lagrange_residue_approx {α β Δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    [Fact (0 < α)] (F : Complex.BargmannFockSpace α) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) {z : ℂ} (hz : z ∉ Set.range γ)
    (N₁ : ℕ) {η : ℝ} (hη : 0 < η) :
    let g := seipGeneratingFun β γ hsep
    ∃ S_lam : Finset (ℤ × ℤ), Complex.latticeBox N₁ ⊆ S_lam ∧
      ‖(F z : ℂ) / g z -
        (∑ p ∈ S_lam, F (γ p) * (dslope g (γ p) z / deriv g (γ p))) / g z‖ ≤ η / 3 := by
  classical
  intro g
  have hβ : 0 < β := hα.trans hαβ
  obtain ⟨δ, hδ⟩ := id hsep
  have huc₀ := huc; rw [isDeltaUniformlyClose_iff] at huc₀; rcases huc₀ with ⟨hΔ, huc_bd⟩
  let a : ℝ := Real.sqrt (Real.pi / β); let M : ℝ := 3 * Δ
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
  let hfun : ℂ → ℂ := fun ζ ↦ (F ζ : ℂ) / (g ζ * (ζ - z))
  obtain ⟨hh_m, _, hres_z, hres_p, hpoles⟩ :=
    residue_fock_div_g_mul_sub hβ F hγ hsep huc hz
  let s_term : ℤ × ℤ → ℂ := fun p ↦ F (γ p) * (dslope g (γ p) z / deriv g (γ p))
  have hs_eq : ∀ p : ℤ × ℤ,
      F (γ p) * g z / (deriv g (γ p) * (z - γ p)) = s_term p := fun p ↦ by
    have hzp : z ≠ γ p := fun h ↦ hz ⟨p, h.symm⟩
    have hgp0 : g (γ p) = 0 :=
      (seipGeneratingFun_eq_zero_iff hβ hγ hsep huc (γ p)).mpr ⟨p, rfl⟩
    have hdg_ne : deriv g (γ p) ≠ 0 := deriv_seipGeneratingFun_ne_zero hβ hγ hsep huc p
    dsimp only [s_term]; rw [dslope_of_ne g hzp, slope_def_field, hgp0, sub_zero]
    field_simp [sub_ne_zero.mpr hzp, hdg_ne]
  obtain ⟨c_lo_g, hc_lo_g, _, _, C_star_g, _, hmaster_g⟩ :=
    seipGeneratingFun_master_bounds hβ hΔ hδ.pos
  let ε : ℝ := (β - α) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let K_near : ℕ := (2 * (Nat.ceil (Complex.perturbedNearRadius a M δ / (a / 2)) + 1) + 1) ^ 2
  obtain ⟨D_circ, _, hD_circ⟩ := Complex.absorb_linear_log_into_sq
    (show 0 ≤ C_star_g + 2 * (K_near : ℝ) by positivity) hε
  let C_poly : ℝ := 4 * (2 / a + (2 * Δ + 8) / a + 8) ^ 2 + 2
  have hC_poly_pos : 0 < C_poly := by dsimp only [C_poly]; positivity
  have hC_pow_pos : 0 < C_poly ^ K_near := pow_pos hC_poly_pos K_near
  let C_circ : ℝ := 2 * (‖F‖ / c_lo_g * C_poly ^ K_near * Real.exp D_circ)
  have hC_circ_nn : 0 ≤ C_circ :=
    mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg (div_nonneg (norm_nonneg F) hc_lo_g.le) hC_pow_pos.le) (Real.exp_pos _).le)
  let R_box : ℝ := 2 * a * (N₁ : ℝ) + Δ + 2
  obtain ⟨R₀, hR₀_ge, hR₀_sm⟩ :
      ∃ R₀ ≥ max (2 * ‖z‖ + 2) R_box, C_circ * Real.exp (-ε * R₀ ^ 2) ≤ η / 3 := by
    let B₀ := max (max (2 * ‖z‖ + 2) R_box)
      (Real.sqrt ((Real.log ((C_circ + 1) / (η / 3)) + 1) / ε))
    refine ⟨B₀, le_max_left _ _, ?_⟩
    have hsq : (Real.log ((C_circ + 1) / (η / 3)) + 1) / ε ≤ B₀ ^ 2 := by
      by_cases hneg : (Real.log ((C_circ + 1) / (η / 3)) + 1) / ε ≤ 0
      · exact hneg.trans (sq_nonneg B₀)
      · push Not at hneg
        exact (Real.sq_sqrt hneg.le).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
    have hC1_pos : 0 < C_circ + 1 := by linarith [hC_circ_nn]
    have hexp_le : Real.exp (-ε * B₀ ^ 2) ≤ (η / 3) / (C_circ + 1) := by
      rw [show (η / 3) / (C_circ + 1) = Real.exp (-Real.log ((C_circ + 1) / (η / 3))) by
        rw [Real.exp_neg, Real.exp_log (div_pos hC1_pos (by linarith)), inv_div]]
      exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ hε).mp hsq])
    exact (mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le hC1_pos.le).trans_eq
      (mul_div_cancel₀ (η / 3) hC1_pos.ne')
  let N_R : ℕ := Nat.ceil ((R₀ + 2 + Δ) / a) + 1
  let S_rad : Finset ℝ :=
    (Complex.latticeBox N_R).image (fun p ↦ ‖γ p‖) ∪
      (Complex.latticeBox N_R).image (fun p ↦ ‖squareLatticeSeq β p‖)
  let m_R : ℕ := 2 * (2 * N_R + 1) ^ 2
  have hS_card : S_rad.card ≤ m_R :=
    (Finset.card_union_le _ _).trans
      ((add_le_add Finset.card_image_le Finset.card_image_le).trans_eq
        (by rw [Complex.card_latticeBox]; dsimp only [m_R]; ring))
  obtain ⟨R, hR_mem, hR_gap⟩ := exists_gap_in_unit_interval R₀ S_rad m_R hS_card
  have hR_pos : 0 < R := by
    linarith [le_max_left (2 * ‖z‖ + 2) R_box, norm_nonneg z, hR₀_ge, hR_mem.1]
  have hout_gt : ∀ p ∉ Complex.latticeBox N_R,
      R₀ + 2 < ‖γ p‖ ∧ R₀ + 2 < ‖squareLatticeSeq β p‖ := fun p hp ↦ by
    have h1 : (N_R : ℝ) < (Complex.latticeLInf p : ℝ) := by
      exact_mod_cast Nat.lt_of_not_le (mt Complex.mem_latticeBox_iff.mpr hp)
    have h2 : (R₀ + 2 + Δ) / a < (N_R : ℝ) := by
      dsimp only [N_R]; push_cast; linarith [Nat.le_ceil ((R₀ + 2 + Δ) / a)]
    have h3 : R₀ + 2 + Δ < ‖squareLatticeSeq β p‖ := by
      have := (div_lt_iff₀' ha).mp (h2.trans h1)
      rw [squareLatticeSeq_def]; linarith [Complex.mul_latticeLInf_le_norm_squareLatticePoint ha p]
    have h4 := norm_sub_norm_le (squareLatticeSeq β p) (γ p); rw [norm_sub_rev] at h4
    exact ⟨by linarith [huc_bd p], by linarith⟩
  have hcircle_avoid : ∀ ζ : ℂ, ‖ζ‖ = R → (∀ p, ζ ≠ squareLatticeSeq β p) ∧
      (∀ p, (2 * ((m_R : ℝ) + 1))⁻¹ ≤ ‖ζ - reindexedSeq γ hsep p‖) := fun ζ hζR ↦ by
    refine ⟨fun p heq ↦ ?_, fun p ↦ ?_⟩
    · by_cases hp : p ∈ Complex.latticeBox N_R
      · have hg := hR_gap ‖squareLatticeSeq β p‖
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
        rw [← heq, hζR, sub_self, abs_zero] at hg
        linarith [show (0 : ℝ) < (2 * ((m_R : ℝ) + 1))⁻¹ by positivity]
      · linarith [(hout_gt p hp).2, hR_mem.2, congrArg norm heq]
    · set q := Equiv.swap (0, 0) (minNormArgIndex hsep) p
      have hq_eq : reindexedSeq γ hsep p = γ q := reindexedSeq_apply γ hsep p
      rw [hq_eq]; by_cases hq : q ∈ Complex.latticeBox N_R
      · have hg := hR_gap ‖γ q‖ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
        exact hg.trans ((by rw [hζR] : |R - ‖γ q‖| = |‖ζ‖ - ‖γ q‖|).le.trans
          (abs_norm_sub_norm_le ζ (γ q)))
      · have := norm_sub_norm_le (γ q) ζ; rw [norm_sub_rev, hζR] at this
        have hinv1 : (2 * ((m_R : ℝ) + 1))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m_R])
        linarith [(hout_gt q hq).1, hR_mem.2]
  let S_lam : Finset (ℤ × ℤ) := (Complex.latticeBox N_R).filter (fun p ↦ ‖γ p‖ < R)
  let S_poles : Finset ℂ := insert z (S_lam.image γ)
  have hS_sub : (S_poles : Set ℂ) ⊆ ball (0 : ℂ) R := fun x hx ↦ by
    simp only [Finset.mem_coe, S_poles, S_lam, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter] at hx
    rcases hx with hx_eq | ⟨p, ⟨_, hlt⟩, hx_eq⟩
    · rw [hx_eq]; exact mem_ball_zero_iff.mpr
        (by linarith [le_max_left (2 * ‖z‖ + 2) R_box, norm_nonneg z, hR₀_ge, hR_mem.1])
    · rw [← hx_eq]; exact mem_ball_zero_iff.mpr hlt
  have hsupp : ∀ x ∈ closedBall (0 : ℂ) R, meromorphicOrderAt hfun x < 0 → x ∈ S_poles :=
    fun x hx hlt ↦ by
      rcases hpoles x hlt with hx_eq | ⟨p, hx_eq⟩
      · rw [hx_eq]; exact Finset.mem_insert_self z _
      · rw [← hx_eq] at hx ⊢
        have hp_box : p ∈ Complex.latticeBox N_R := by
          by_contra hp; linarith [(hout_gt p hp).1, hR_mem.2, mem_closedBall_zero_iff.mp hx]
        have hne_R : ‖γ p‖ ≠ R := fun heq ↦ by
          have hg := hR_gap ‖γ p‖ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp_box))
          rw [heq, sub_self, abs_zero] at hg
          linarith [show (0 : ℝ) < (2 * ((m_R : ℝ) + 1))⁻¹ by positivity]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem γ (Finset.mem_filter.mpr
          ⟨hp_box, lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx) hne_R⟩))
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hR_pos S_poles (fun x _ ↦ hh_m x (mem_univ x)) hS_sub hsupp
  have hsum_poles : ∑ s ∈ S_poles, TauCeti.Contour.residue hfun s =
      F z / g z - (∑ p ∈ S_lam, s_term p) / g z := by
    have hz_not_in : z ∉ S_lam.image γ := by
      simp only [Finset.mem_image]; rintro ⟨p, _, hp⟩; exact hz ⟨p, hp⟩
    have hres_p' : ∀ p : ℤ × ℤ, TauCeti.Contour.residue hfun (γ p) = -s_term p / g z := fun p ↦ by
      rw [hres_p p, ← hs_eq p]; dsimp only [g]; ring
    rw [Finset.sum_insert hz_not_in, hres_z, Finset.sum_image (fun _ _ _ _ h ↦ hγ h)]
    simp_rw [hres_p', neg_div, Finset.sum_neg_distrib, Finset.sum_div]; dsimp only [g]; ring
  have hbox_sub_Slam : Complex.latticeBox N₁ ⊆ S_lam := fun p hp ↦ by
    have hp_b := Complex.mem_latticeBox_iff.mp hp; rw [Complex.latticeLInf_def, max_le_iff] at hp_b
    have hlam_le : ‖squareLatticeSeq β p‖ ≤ 2 * a * (N₁ : ℝ) := by
      rw [squareLatticeSeq_apply]; dsimp only [a]
      have h1 : |(p.1 : ℝ)| ≤ (N₁ : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hp_b.1
      have h2 : |(p.2 : ℝ)| ≤ (N₁ : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hp_b.2
      have hre : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ≤ 2 * (N₁ : ℝ) := by
        calc ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖
            ≤ ‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |(p.1 : ℝ)| + |(p.2 : ℝ)| := by simp
          _ ≤ 2 * (N₁ : ℝ) := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]; nlinarith
    have hγp_lt : ‖γ p‖ < R := by
      have htri : ‖γ p‖ ≤ ‖γ p - squareLatticeSeq β p‖ + ‖squareLatticeSeq β p‖ := by
        have hsub_add : γ p = (γ p - squareLatticeSeq β p) + squareLatticeSeq β p := by ring
        simpa only [← hsub_add] using
          norm_add_le (γ p - squareLatticeSeq β p) (squareLatticeSeq β p)
      have hR_ge_box : R_box ≤ R := (le_max_right _ _).trans (hR₀_ge.trans hR_mem.1)
      dsimp only [R_box] at hR_ge_box; linarith [huc_bd p]
    have hp_NR : p ∈ Complex.latticeBox N_R := by
      by_contra hnot; linarith [(hout_gt p hnot).1, hR_mem.2]
    exact Finset.mem_filter.mpr ⟨hp_NR, hγp_lt⟩
  have hR₀_nn : 0 ≤ R₀ := by linarith [le_max_left (2 * ‖z‖ + 2) R_box, norm_nonneg z, hR₀_ge]
  have hbound : ∀ ζ ∈ sphere (0 : ℂ) R, ‖hfun ζ‖ ≤ (η / 3) / R :=
    circle_integrand_norm_le hαβ hβ F hδ huc hR₀_nn hR_pos hR_mem.1
      ((le_max_left (2 * ‖z‖ + 2) R_box).trans (hR₀_ge.trans hR_mem.1)) hc_lo_g
      (fun ζ hζ ↦ (hmaster_g hγ hδ huc ζ hζ).1) hD_circ hR₀_sm hcircle_avoid
  have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR_pos.le hbound
  have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsum_eq_ci : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral hfun 0 R =
      ∑ s ∈ S_poles, TauCeti.Contour.residue hfun s := by
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        circleIntegral (fun ζ ↦ (F ζ : ℂ) / (seipGeneratingFun β γ hsep ζ * (ζ - z))) 0 R =
      ∑ s ∈ S_poles,
        TauCeti.Contour.residue (fun ζ ↦ (F ζ : ℂ) / (seipGeneratingFun β γ hsep ζ * (ζ - z))) s
    rw [hres_thm, smul_eq_mul, inv_mul_cancel_left₀ h2pi_ne]
  refine ⟨S_lam, hbox_sub_Slam, ?_⟩
  change ‖F z / g z - (∑ p ∈ S_lam, s_term p) / g z‖ ≤ η / 3
  rw [← hsum_poles, ← hsum_eq_ci]
  exact hci.trans_eq (mul_div_cancel₀ _ hR_pos.ne')

/-- Bargmann–Fock Lagrange interpolation off the node set `Set.range γ`: for `0 < α < β` and
`F : Complex.BargmannFockSpace α`, `F z = ∑' p, F (γ p) * g z / (deriv g (γ p) * (z - γ p))`
for every `z ∉ Set.range γ`. -/
theorem lagrange_seipGeneratingFun_eq_tsum_of_notMem_range {α β Δ : ℝ} (hα : 0 < α)
    (hαβ : α < β) [Fact (0 < α)] (F : Complex.BargmannFockSpace α) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) {z : ℂ} (hz : z ∉ Set.range γ) :
    F z = ∑' p : ℤ × ℤ,
      F (γ p) * seipGeneratingFun β γ hsep z /
        (deriv (seipGeneratingFun β γ hsep) (γ p) * (z - γ p)) := by
  classical
  have hβ : 0 < β := hα.trans hαβ
  let g := seipGeneratingFun β γ hsep
  have hgz_ne : g z ≠ 0 := mt (seipGeneratingFun_eq_zero_iff hβ hγ hsep huc z).mp hz
  let s_term : ℤ × ℤ → ℂ := fun p ↦ F (γ p) * (dslope g (γ p) z / deriv g (γ p))
  have hs_eq : ∀ p : ℤ × ℤ,
      F (γ p) * g z / (deriv g (γ p) * (z - γ p)) = s_term p := fun p ↦ by
    have hzp : z ≠ γ p := fun h ↦ hz ⟨p, h.symm⟩
    have hgp0 : g (γ p) = 0 :=
      (seipGeneratingFun_eq_zero_iff hβ hγ hsep huc (γ p)).mpr ⟨p, rfl⟩
    have hdg_ne : deriv g (γ p) ≠ 0 := deriv_seipGeneratingFun_ne_zero hβ hγ hsep huc p
    dsimp only [s_term]; rw [dslope_of_ne g hzp, slope_def_field, hgp0, sub_zero]
    field_simp [sub_ne_zero.mpr hzp, hdg_ne]
  rw [tsum_congr hs_eq]
  obtain ⟨hsum_z, _⟩ := lagrange_seipGeneratingFun_ball_data hα hαβ
    (R := ‖z‖ + 1) (by linarith [norm_nonneg z]) F hγ hsep huc
  have hsum_s : Summable s_term := hsum_z z (mem_ball_zero_iff.mpr (by linarith))
  suffices hdiv : (F z : ℂ) / g z = (∑' p : ℤ × ℤ, s_term p) / g z from
    (div_left_inj₀ hgz_ne).mp hdiv
  refine eq_of_forall_dist_le fun η hη ↦ ?_
  rw [dist_eq_norm]
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hsum_s.norm.hasSum ((η / 3) * ‖g z‖) (by positivity))
  let N₁ : ℕ := s₀.sup Complex.latticeLInf
  have hN₁_tail : ∑' p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N₁}, ‖s_term p.1‖ ≤
      (η / 3) * ‖g z‖ := by
    have hsub : s₀ ⊆ Complex.latticeBox N₁ := fun p hp ↦
      Complex.mem_latticeBox_iff.mpr (Finset.le_sup hp)
    have heq_t : ∑' p : {p : ℤ × ℤ // p ∉ Complex.latticeBox N₁}, ‖s_term p.1‖ =
        (∑' p, ‖s_term p‖) - ∑ p ∈ Complex.latticeBox N₁, ‖s_term p‖ :=
      eq_sub_of_add_eq' (hsum_s.norm.sum_add_tsum_compl (s := Complex.latticeBox N₁))
    rw [heq_t]
    have h1 := hs₀ (Complex.latticeBox N₁) hsub; rw [Real.dist_eq, abs_lt] at h1; linarith [h1.1]
  have hN₁_rem : ‖(∑' p : ℤ × ℤ, s_term p) - ∑ p ∈ Complex.latticeBox N₁, s_term p‖ ≤
      (η / 3) * ‖g z‖ := by
    rw [← eq_sub_of_add_eq' (hsum_s.sum_add_tsum_compl (s := Complex.latticeBox N₁))]
    exact (norm_tsum_le_tsum_norm (hsum_s.norm.subtype _)).trans hN₁_tail
  obtain ⟨S_lam, hbox_sub_Slam, hres_diff⟩ :=
    exists_finset_lagrange_residue_approx hα hαβ F hγ hsep huc hz N₁ hη
  have hSlam_rem : ‖(∑ p ∈ S_lam, s_term p) / g z -
      (∑ p ∈ Complex.latticeBox N₁, s_term p) / g z‖ ≤ η / 3 := by
    rw [← sub_div, norm_div, ← Finset.sum_sdiff_eq_sub hbox_sub_Slam,
      div_le_iff₀ (norm_pos_iff.mpr hgz_ne)]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ p ∈ S_lam \ Complex.latticeBox N₁, ‖s_term p‖ =
        ∑ p ∈ (S_lam \ Complex.latticeBox N₁).subtype (fun p ↦ p ∉ Complex.latticeBox N₁),
          ‖s_term p.1‖ :=
      (Finset.sum_bij (fun p _ ↦ p.1)
        (fun _ hp ↦ Finset.mem_subtype.mp hp)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_sdiff.mp hp).2⟩, Finset.mem_subtype.mpr hp, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [h1]
    exact ((hsum_s.norm.subtype _).sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)).trans hN₁_tail
  have hN₁_div : ‖(∑ p ∈ Complex.latticeBox N₁, s_term p) / g z -
      (∑' p : ℤ × ℤ, s_term p) / g z‖ ≤ η / 3 := by
    rw [← sub_div, norm_div, norm_sub_rev, div_le_iff₀ (norm_pos_iff.mpr hgz_ne)]
    exact hN₁_rem
  calc ‖(F z : ℂ) / g z - (∑' p : ℤ × ℤ, s_term p) / g z‖
      ≤ ‖(F z : ℂ) / g z - (∑ p ∈ S_lam, s_term p) / g z‖ +
          ‖(∑ p ∈ S_lam, s_term p) / g z - (∑ p ∈ Complex.latticeBox N₁, s_term p) / g z‖ +
          ‖(∑ p ∈ Complex.latticeBox N₁, s_term p) / g z -
            (∑' p : ℤ × ℤ, s_term p) / g z‖ := by
        have : (F z : ℂ) / g z - (∑' p : ℤ × ℤ, s_term p) / g z =
            ((F z : ℂ) / g z - (∑ p ∈ S_lam, s_term p) / g z) +
            ((∑ p ∈ S_lam, s_term p) / g z - (∑ p ∈ Complex.latticeBox N₁, s_term p) / g z) +
            ((∑ p ∈ Complex.latticeBox N₁, s_term p) / g z -
              (∑' p : ℤ × ℤ, s_term p) / g z) := by ring
        rw [this]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ η / 3 + η / 3 + η / 3 := by linarith
    _ = η := by ring

/-- Uniform convergence on every compact subset `K ⊆ ℂ` of the truncated Bargmann–Fock Lagrange
interpolation series over `Complex.latticeBox N`. -/
theorem tendstoUniformlyOn_lagrange_seipGeneratingFun {α β Δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    [Fact (0 < α)] (F : Complex.BargmannFockSpace α) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (N : ℕ) (z : ℂ) ↦ ∑ p ∈ Complex.latticeBox N,
        F (γ p) * (dslope (seipGeneratingFun β γ hsep) (γ p) z /
          deriv (seipGeneratingFun β γ hsep) (γ p)))
      (F : ℂ → ℂ) atTop K := by
  let g := seipGeneratingFun β γ hsep
  let L : ℂ → ℂ := fun z ↦ ∑' p : ℤ × ℤ, F (γ p) * (dslope g (γ p) z / deriv g (γ p))
  have hball : ∀ R : ℝ, 1 ≤ R →
      TendstoUniformlyOn
        (fun (N : ℕ) (z : ℂ) ↦ ∑ p ∈ Complex.latticeBox N,
          F (γ p) * (dslope g (γ p) z / deriv g (γ p))) L atTop (ball 0 R) :=
    fun R hR ↦ (lagrange_seipGeneratingFun_ball_data hα hαβ hR F hγ hsep huc).2
  have hL_cont : Continuous L := by
    rw [continuous_iff_continuousAt]; intro z
    let R := max ‖z‖ 1 + 1
    have hR : 1 ≤ R := by dsimp only [R]; linarith [le_max_right ‖z‖ 1]
    have hzm : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by
      dsimp only [R]; linarith [le_max_left ‖z‖ 1])
    have hg_diff : Differentiable ℂ g := differentiable_seipGeneratingFun (hα.trans hαβ) hγ hsep huc
    have hdp_cont : ∀ p : ℤ × ℤ, Continuous (dslope g (γ p)) := fun p ↦
      continuousOn_univ.mp
        ((continuousOn_dslope univ_mem).2 ⟨hg_diff.continuous.continuousOn, hg_diff _⟩)
    have hcont_on : ContinuousOn L (ball 0 R) := (hball R hR).continuousOn
      ((Eventually.of_forall fun N ↦ by
        have hc : Continuous (fun w : ℂ ↦ ∑ p ∈ Complex.latticeBox N,
            F (γ p) * (dslope g (γ p) w / deriv g (γ p))) := by fun_prop
        exact hc.continuousOn).frequently)
    exact hcont_on.continuousAt (isOpen_ball.mem_nhds hzm)
  have hL_eq : L = (F : ℂ → ℂ) := by
    refine hL_cont.ext_on (dense_compl_of_isUniformlyDiscrete hsep) F.continuous fun z hz ↦ ?_
    have heq1 := lagrange_seipGeneratingFun_eq_tsum_of_notMem_range hα hαβ F hγ hsep huc hz
    rw [heq1]; dsimp only [L]; refine tsum_congr fun p ↦ ?_
    have hzp : z ≠ γ p := fun h ↦ hz ⟨p, h.symm⟩
    have hgp0 : g (γ p) = 0 :=
      (seipGeneratingFun_eq_zero_iff (hα.trans hαβ) hγ hsep huc (γ p)).mpr ⟨p, rfl⟩
    have hdg_ne : deriv g (γ p) ≠ 0 :=
      deriv_seipGeneratingFun_ne_zero (hα.trans hαβ) hγ hsep huc p
    rw [dslope_of_ne g hzp, slope_def_field, hgp0, sub_zero]
    dsimp only [g]; field_simp [sub_ne_zero.mpr hzp, hdg_ne]
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hR : 1 ≤ max r 1 + 1 := by linarith [le_max_right r 1]
  have hsub : K ⊆ ball (0 : ℂ) (max r 1 + 1) := hr.trans fun z hz ↦
    mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hz, le_max_left r 1])
  exact ((hball (max r 1 + 1) hR).mono hsub).congr_right fun z _ ↦ congrFun hL_eq z

/-- Global Bargmann–Fock Lagrange interpolation on all of `ℂ` (`hasSum`): for `0 < α < β` and
`F : Complex.BargmannFockSpace α`, the Lagrange series converges to `F z` at every `z : ℂ`. -/
theorem hasSum_lagrange_seipGeneratingFun {α β Δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    [Fact (0 < α)] (F : Complex.BargmannFockSpace α) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) (z : ℂ) :
    HasSum (fun p : ℤ × ℤ ↦
      F (γ p) * (dslope (seipGeneratingFun β γ hsep) (γ p) z /
        deriv (seipGeneratingFun β γ hsep) (γ p))) (F z) := by
  let R := max ‖z‖ 1 + 1
  have hR : 1 ≤ R := by dsimp only [R]; linarith [le_max_right ‖z‖ 1]
  have hzm : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by
    dsimp only [R]; linarith [le_max_left ‖z‖ 1])
  obtain ⟨hsum, hunif⟩ := lagrange_seipGeneratingFun_ball_data hα hαβ hR F hγ hsep huc
  have ht1 := hunif.tendsto_at hzm
  have ht2 := (tendstoUniformlyOn_lagrange_seipGeneratingFun hα hαβ F hγ hsep huc
    isCompact_singleton).tendsto_at (mem_singleton z)
  have hsum_z := (hsum z hzm).hasSum
  rwa [tendsto_nhds_unique ht1 ht2] at hsum_z

/-- Global Bargmann–Fock Lagrange interpolation on all of `ℂ` (`tsum` form). -/
theorem lagrange_seipGeneratingFun_eq_tsum {α β Δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    [Fact (0 < α)] (F : Complex.BargmannFockSpace α) {γ : ℤ × ℤ → ℂ}
    (hγ : Function.Injective γ) (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) (z : ℂ) :
    F z = ∑' p : ℤ × ℤ,
      F (γ p) * (dslope (seipGeneratingFun β γ hsep) (γ p) z /
        deriv (seipGeneratingFun β γ hsep) (γ p)) :=
  (hasSum_lagrange_seipGeneratingFun hα hαβ F hγ hsep huc z).tsum_eq.symm

/-! ### 5. Uniform Closeness Under Translations (`uc_Delta`) -/

/-- Set-level translation invariance of uniform closeness to `squareLatticeSet β`: if `Γ` is
uniformly close to `squareLatticeSet β` (`β > 0`), there exists `Δ ≥ 0` uniform in `s ∈ ℂ` such
that `Γ - s` is `Δ`-uniformly close to `squareLatticeSet β`. -/
theorem exists_isDeltaUniformlyClose_sub_shift {β : ℝ} (hβ : 0 < β) {Γ : Set ℂ}
    (huc : IsUniformlyClose Γ (squareLatticeSet β)) :
    ∃ Δ ≥ 0, ∀ s : ℂ,
      ∃ (ι : Type) (a : ι ≃ ((· - s) '' Γ)) (b : ι ≃ squareLatticeSet β),
        IsDeltaUniformlyClose Δ (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ)) := by
  rw [isUniformlyClose_iff] at huc
  obtain ⟨ι, a₀, b₀, Δ', hΔ', hclose⟩ := huc
  let step : ℝ := Real.sqrt (Real.pi / β)
  have hstep : 0 < step := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
  refine ⟨Δ' + step, by linarith, fun s ↦ ?_⟩
  let p_s := Complex.nearestSquareLattice step s
  let lam_s := squareLatticeSeq β p_s
  have hshift_s : ‖s - lam_s‖ ≤ step := by
    have hri := Complex.norm_sub_nearestSquareLattice_re_im hstep s
    have hle := Complex.norm_le_abs_re_add_abs_im (s - Complex.squareLatticePoint step p_s)
    dsimp only [lam_s, p_s, step] at hri hle ⊢; rw [squareLatticeSeq_def]; linarith
  let e₁ : Γ ≃ ((· - s) '' Γ) :=
    Equiv.ofBijective (fun x ↦ ⟨(x : ℂ) - s, ⟨x, x.2, rfl⟩⟩)
      ⟨fun x y h ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)),
       fun ⟨_, x, hx, hxs⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxs⟩⟩
  have hmem_shift : ∀ y : ℂ, y ∈ squareLatticeSet β ↔ y - lam_s ∈ squareLatticeSet β := fun y ↦ by
    simp only [mem_squareLatticeSet_iff]
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨p - p_s, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨p + p_s, ?_⟩⟩
    · dsimp only [lam_s]; rw [← hp, squareLatticeSeq_apply, squareLatticeSeq_apply,
        squareLatticeSeq_apply]
      simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
    · dsimp only [lam_s] at hp
      have hy : y = squareLatticeSeq β p + squareLatticeSeq β p_s :=
        (eq_sub_iff_add_eq.mp hp).symm
      rw [hy, squareLatticeSeq_apply, squareLatticeSeq_apply, squareLatticeSeq_apply]
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring
  let e₂ : squareLatticeSet β ≃ squareLatticeSet β :=
    Equiv.ofBijective (fun y ↦ ⟨(y : ℂ) - lam_s, (hmem_shift y).mp y.2⟩)
      ⟨fun x y h ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)),
       fun y ↦ ⟨⟨(y : ℂ) + lam_s, (hmem_shift _).mpr (by simp)⟩,
         Subtype.ext (add_sub_cancel_right _ _)⟩⟩
  refine ⟨ι, a₀.trans e₁, b₀.trans e₂, ?_⟩
  rw [isDeltaUniformlyClose_iff]; refine ⟨by linarith, fun j ↦ ?_⟩
  change ‖((a₀ j : ℂ) - s) - ((b₀ j : ℂ) - lam_s)‖ ≤ Δ' + step
  have htri : ‖((a₀ j : ℂ) - s) - ((b₀ j : ℂ) - lam_s)‖ ≤
      ‖(a₀ j : ℂ) - (b₀ j : ℂ)‖ + ‖s - lam_s‖ := by
    rw [show ((a₀ j : ℂ) - s) - ((b₀ j : ℂ) - lam_s) =
      ((a₀ j : ℂ) - (b₀ j : ℂ)) - (s - lam_s) by ring]
    exact norm_sub_le _ _
  linarith [hclose j]

/-- Sequence-level translation invariance of `Δ`-uniform closeness to `squareLatticeSeq β`. -/
theorem exists_isDeltaUniformlyClose_sub_shift_seq {β Δ : ℝ} (hβ : 0 < β) {γ : ℤ × ℤ → ℂ}
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) (s : ℂ) :
    ∃ p_s : ℤ × ℤ,
      IsDeltaUniformlyClose (Δ + Real.sqrt (Real.pi / β))
        (fun p ↦ γ (p + p_s) - s) (squareLatticeSeq β) := by
  rw [isDeltaUniformlyClose_iff] at huc; rcases huc with ⟨hΔ, huc⟩
  let step : ℝ := Real.sqrt (Real.pi / β)
  have hstep : 0 < step := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
  refine ⟨Complex.nearestSquareLattice step s, ?_⟩
  rw [isDeltaUniformlyClose_iff]; refine ⟨by positivity, fun p ↦ ?_⟩
  set p_s := Complex.nearestSquareLattice step s
  have hshift_s : ‖s - squareLatticeSeq β p_s‖ ≤ step := by
    have hri := Complex.norm_sub_nearestSquareLattice_re_im hstep s
    have hle := Complex.norm_le_abs_re_add_abs_im (s - Complex.squareLatticePoint step p_s)
    dsimp only [p_s, step] at hri hle ⊢; rw [squareLatticeSeq_def]; linarith
  have hlam : squareLatticeSeq β (p + p_s) - squareLatticeSeq β p_s = squareLatticeSeq β p := by
    simp only [squareLatticeSeq_apply, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring
  have htri : ‖γ (p + p_s) - s - squareLatticeSeq β p‖ ≤
      ‖γ (p + p_s) - squareLatticeSeq β (p + p_s)‖ + ‖s - squareLatticeSeq β p_s‖ := by
    rw [show γ (p + p_s) - s - squareLatticeSeq β p =
      (γ (p + p_s) - squareLatticeSeq β (p + p_s)) - (s - squareLatticeSeq β p_s) by
        rw [← hlam]; ring]
    exact norm_sub_le _ _
  linarith [huc (p + p_s)]

/-! ### 6. Counterexample to the Literal Un-Reindexed Generating Product -/

/-- Counterexample sequence `γ₀ : ℤ × ℤ → ℂ` for `β = π` (`Λ_π = ℤ + i ℤ`) swapping the roles of
`(0, 0)` and `(1, 0)` in norm: `γ₀ (0, 0) = 1`, `γ₀ (1, 0) = 1 / 4`, and `γ₀ p = p.1 + i p.2`
otherwise. -/
def counterexampleSeq (p : ℤ × ℤ) : ℂ :=
  if p = (0, 0) then 1 else if p = (1, 0) then (1 / 4 : ℂ) else squareLatticeSeq Real.pi p

/-- Definitional equation for `counterexampleSeq`. -/
theorem counterexampleSeq_def (p : ℤ × ℤ) :
    counterexampleSeq p =
      if p = (0, 0) then 1 else if p = (1, 0) then (1 / 4 : ℂ) else squareLatticeSeq Real.pi p :=
  by rfl

/-- Evaluation of `counterexampleSeq`. -/
@[simp, grind =]
theorem counterexampleSeq_apply (p : ℤ × ℤ) :
    counterexampleSeq p =
      if p = (0, 0) then 1 else if p = (1, 0) then (1 / 4 : ℂ) else squareLatticeSeq Real.pi p :=
  by rfl

private lemma squareLatticeSeq_pi_apply (p : ℤ × ℤ) :
    squareLatticeSeq Real.pi p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  rw [squareLatticeSeq_apply, div_self Real.pi_ne_zero, Real.sqrt_one]; simp

private lemma one_le_norm_squareLatticeSeq_pi {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    1 ≤ ‖squareLatticeSeq Real.pi p‖ := by
  rw [squareLatticeSeq_pi_apply]
  have h1 : (1 : ℝ) ≤ max |(p.1 : ℝ)| |(p.2 : ℝ)| := by
    by_cases h0 : p.1 = 0
    · have hp2 : p.2 ≠ 0 := fun h ↦ hp (Prod.ext h0 h)
      exact le_max_of_le_right (by exact_mod_cast Int.one_le_abs hp2)
    · exact le_max_of_le_left (by exact_mod_cast Int.one_le_abs h0)
  have hre : |(p.1 : ℝ)| ≤ ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_re_le_norm ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have him : |(p.2 : ℝ)| ≤ ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_im_le_norm ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  exact h1.trans (max_le hre him)

/-- `counterexampleSeq` is injective. -/
theorem counterexampleSeq_injective : Function.Injective counterexampleSeq := by
  intro p q hpq
  simp only [counterexampleSeq_apply] at hpq
  by_cases hp0 : p = (0, 0)
  · simp only [hp0, ↓reduceIte] at hpq
    by_cases hq0 : q = (0, 0)
    · exact hp0.trans hq0.symm
    · simp only [hq0, ↓reduceIte] at hpq
      by_cases hq1 : q = (1, 0)
      · simp only [hq1, ↓reduceIte] at hpq; exfalso
        have h1 := congrArg norm hpq; norm_num at h1
      · simp only [hq1, ↓reduceIte] at hpq; exfalso
        exact hq1 (squareLatticeSeq_injective Real.pi_pos (by
          rw [← hpq, squareLatticeSeq_pi_apply]; simp))
  · simp only [hp0, ↓reduceIte] at hpq
    by_cases hp1 : p = (1, 0)
    · simp only [hp1, ↓reduceIte] at hpq
      by_cases hq0 : q = (0, 0)
      · simp only [hq0, ↓reduceIte] at hpq; exfalso
        have h1 := congrArg norm hpq; norm_num at h1
      · simp only [hq0, ↓reduceIte] at hpq
        by_cases hq1 : q = (1, 0)
        · exact hp1.trans hq1.symm
        · simp only [hq1, ↓reduceIte] at hpq; exfalso
          have h1 := one_le_norm_squareLatticeSeq_pi hq0; rw [← hpq] at h1; norm_num at h1
    · simp only [hp1, ↓reduceIte] at hpq
      by_cases hq0 : q = (0, 0)
      · simp only [hq0, ↓reduceIte] at hpq; exfalso
        exact hp1 (squareLatticeSeq_injective Real.pi_pos (by
          rw [hpq, squareLatticeSeq_pi_apply]; simp))
      · simp only [hq0, ↓reduceIte] at hpq
        by_cases hq1 : q = (1, 0)
        · simp only [hq1, ↓reduceIte] at hpq; exfalso
          have h1 := one_le_norm_squareLatticeSeq_pi hp0; rw [hpq] at h1; norm_num at h1
        · simp only [hq1, ↓reduceIte] at hpq; exact squareLatticeSeq_injective Real.pi_pos hpq

/-- `Set.range counterexampleSeq` is `(3 / 4)`-uniformly discrete. -/
theorem isUniformlyDiscreteWith_counterexampleSeq :
    Metric.IsUniformlyDiscreteWith (3 / 4) (Set.range counterexampleSeq) := by
  refine ⟨by norm_num, ?_⟩
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
  have hpq : p ≠ q := fun h ↦ hne (congrArg counterexampleSeq h)
  rw [dist_eq_norm]
  have hlat_sep : ∀ {u v : ℤ × ℤ}, u ≠ v →
      1 ≤ ‖squareLatticeSeq Real.pi u - squareLatticeSeq Real.pi v‖ := by
    intro u v huv
    have hsub : squareLatticeSeq Real.pi u - squareLatticeSeq Real.pi v =
        squareLatticeSeq Real.pi (u - v) := by
      simp only [squareLatticeSeq_pi_apply, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
    rw [hsub]; exact one_le_norm_squareLatticeSeq_pi (sub_ne_zero.mpr huv)
  have hlam1 : squareLatticeSeq Real.pi (1, 0) = 1 := by
    rw [squareLatticeSeq_pi_apply]; simp
  have h14 : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
  simp only [counterexampleSeq_apply]
  by_cases hp0 : p = (0, 0)
  · simp only [hp0, ↓reduceIte]
    by_cases hq0 : q = (0, 0)
    · exact absurd (hp0.trans hq0.symm) hpq
    · simp only [hq0, ↓reduceIte]
      by_cases hq1 : q = (1, 0)
      · simp only [hq1, ↓reduceIte]; norm_num
      · simp only [hq1, ↓reduceIte]
        have h1 := hlat_sep (u := (1, 0)) (v := q) (Ne.symm hq1)
        rw [hlam1] at h1; linarith
  · simp only [hp0, ↓reduceIte]
    by_cases hp1 : p = (1, 0)
    · simp only [hp1, ↓reduceIte]
      by_cases hq0 : q = (0, 0)
      · simp only [hq0, ↓reduceIte]; norm_num
      · simp only [hq0, ↓reduceIte]
        by_cases hq1 : q = (1, 0)
        · exact absurd (hp1.trans hq1.symm) hpq
        · simp only [hq1, ↓reduceIte]
          have h1 := one_le_norm_squareLatticeSeq_pi hq0
          have htri := norm_sub_norm_le (squareLatticeSeq Real.pi q) (1 / 4 : ℂ)
          rw [norm_sub_rev, h14] at htri; linarith
    · simp only [hp1, ↓reduceIte]
      by_cases hq0 : q = (0, 0)
      · simp only [hq0, ↓reduceIte]
        have h1 := hlat_sep (u := p) (v := (1, 0)) hp1
        rw [hlam1] at h1; linarith
      · simp only [hq0, ↓reduceIte]
        by_cases hq1 : q = (1, 0)
        · simp only [hq1, ↓reduceIte]
          have h1 := one_le_norm_squareLatticeSeq_pi hp0
          have htri := norm_sub_norm_le (squareLatticeSeq Real.pi p) (1 / 4 : ℂ)
          rw [h14] at htri; linarith
        · simp only [hq1, ↓reduceIte]; exact (hlat_sep hpq).trans' (by norm_num)

/-- `counterexampleSeq` is `1`-uniformly close to `squareLatticeSeq Real.pi`. -/
theorem isDeltaUniformlyClose_counterexampleSeq :
    IsDeltaUniformlyClose 1 counterexampleSeq (squareLatticeSeq Real.pi) := by
  rw [isDeltaUniformlyClose_iff]; refine ⟨by norm_num, fun p ↦ ?_⟩
  simp only [counterexampleSeq_apply]; split_ifs with hp0 hp1
  · subst hp0; simp
  · subst hp1
    simp only [squareLatticeSeq_pi_apply, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
    norm_num
  · simp

/-- `(1, 0)` is the unique strict norm minimizer of `counterexampleSeq`
(`‖counterexampleSeq (1, 0)‖ = 1 / 4`). -/
theorem norm_counterexampleSeq_one_zero_lt {p : ℤ × ℤ} (hp : p ≠ (1, 0)) :
    ‖counterexampleSeq (1, 0)‖ < ‖counterexampleSeq p‖ := by
  have h10 : counterexampleSeq (1, 0) = 1 / 4 := by simp [counterexampleSeq_apply]
  rw [h10, counterexampleSeq_apply]
  by_cases hp0 : p = (0, 0)
  · simp only [hp0, ↓reduceIte]; norm_num
  · simp only [hp0, hp, ↓reduceIte]
    have h1 := one_le_norm_squareLatticeSeq_pi hp0
    linarith [show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]

/-- Literal un-reindexed generating product placing
`γ (minNormArgIndex hsep)` in the leading factor while retaining the unpermuted sequence `γ` in
the product over `(m, n) ≠ (0, 0)`. -/
def unindexedLiteralProdN (β : ℝ) (γ : ℤ × ℤ → ℂ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) (N : ℕ) (z : ℂ) : ℂ :=
  (z - γ (minNormArgIndex hsep)) * ∏ p ∈ (Complex.latticeBox N).erase (0, 0),
    (1 - z / γ p) * Complex.exp (z / γ p + z ^ 2 / (2 * (squareLatticeSeq β p) ^ 2))

/-- Definitional equation for `unindexedLiteralProdN`. -/
theorem unindexedLiteralProdN_def (β : ℝ) (γ : ℤ × ℤ → ℂ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) (N : ℕ) (z : ℂ) :
    unindexedLiteralProdN β γ hsep N z =
      (z - γ (minNormArgIndex hsep)) * ∏ p ∈ (Complex.latticeBox N).erase (0, 0),
        (1 - z / γ p) * Complex.exp (z / γ p + z ^ 2 / (2 * (squareLatticeSeq β p) ^ 2)) := by rfl

/-- Evaluation of `unindexedLiteralProdN`. -/
@[simp, grind =]
theorem unindexedLiteralProdN_apply (β : ℝ) (γ : ℤ × ℤ → ℂ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) (N : ℕ) (z : ℂ) :
    unindexedLiteralProdN β γ hsep N z =
      (z - γ (minNormArgIndex hsep)) * ∏ p ∈ (Complex.latticeBox N).erase (0, 0),
        (1 - z / γ p) * Complex.exp (z / γ p + z ^ 2 / (2 * (squareLatticeSeq β p) ^ 2)) := by rfl

/-- For `counterexampleSeq`, `minNormArgIndex` is `(1, 0)`, so the literal un-reindexed product
`unindexedLiteralProdN Real.pi counterexampleSeq hsep N` has a double zero at
`counterexampleSeq (1, 0)` and therefore vanishing derivative at `counterexampleSeq (1, 0)` for
every `N ≥ 1`, refuting the literal un-reindexed derivative lower bound. -/
theorem deriv_unindexedLiteralProdN_counterexample_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    deriv (unindexedLiteralProdN Real.pi counterexampleSeq
      isUniformlyDiscreteWith_counterexampleSeq.isUniformlyDiscrete N)
      (counterexampleSeq (1, 0)) = 0 := by
  let hsep := isUniformlyDiscreteWith_counterexampleSeq.isUniformlyDiscrete
  have hmin : minNormArgIndex hsep = (1, 0) := by
    by_contra hne
    have hlt := norm_counterexampleSeq_one_zero_lt hne
    linarith [norm_minNormArgIndex_le hsep (1, 0)]
  have hmem : (1, 0) ∈ (Complex.latticeBox N).erase (0, 0) :=
    Finset.mem_erase.mpr ⟨by decide, Complex.mem_latticeBox_iff.mpr
      (by rw [Complex.latticeLInf_def, show max (1 : ℤ).natAbs (0 : ℤ).natAbs = 1 by decide]
          exact hN)⟩
  let z₀ := counterexampleSeq (1, 0)
  have hz₀ : z₀ = (1 / 4 : ℂ) := by dsimp only [z₀]; simp [counterexampleSeq_apply]
  let R : ℂ → ℂ := fun z ↦
    -4 * Complex.exp (z / z₀ + z ^ 2 / (2 * (squareLatticeSeq Real.pi (1, 0)) ^ 2)) *
      ∏ p ∈ ((Complex.latticeBox N).erase (0, 0)).erase (1, 0),
        (1 - z / counterexampleSeq p) *
          Complex.exp (z / counterexampleSeq p + z ^ 2 / (2 * (squareLatticeSeq Real.pi p) ^ 2))
  have hR_diff : DifferentiableAt ℂ R z₀ := by
    change DifferentiableAt ℂ (fun z : ℂ ↦ -4 * Complex.exp _ * ∏ p ∈ _, _) z₀; fun_prop
  have hfn : unindexedLiteralProdN Real.pi counterexampleSeq hsep N =
      fun z ↦ (z - z₀) ^ 2 * R z := by
    ext z; rw [unindexedLiteralProdN_apply, hmin,
      ← Finset.mul_prod_erase ((Complex.latticeBox N).erase (0, 0))
        (fun p ↦ (1 - z / counterexampleSeq p) *
          Complex.exp (z / counterexampleSeq p + z ^ 2 / (2 * (squareLatticeSeq Real.pi p) ^ 2)))
        hmem]
    change (z - z₀) * (((1 - z / z₀) *
      Complex.exp (z / z₀ + z ^ 2 / (2 * (squareLatticeSeq Real.pi (1, 0)) ^ 2))) *
      ∏ p ∈ _, _) = (z - z₀) ^ 2 * R z
    dsimp only [R]; rw [hz₀]; ring
  have hd : HasDerivAt (fun z : ℂ ↦ (z - z₀) ^ 2 * R z)
      ((2 : ℕ) * (z₀ - z₀) ^ (2 - 1) * 1 * R z₀ + (z₀ - z₀) ^ 2 * deriv R z₀) z₀ :=
    (((hasDerivAt_id z₀).sub_const z₀).pow 2).fun_mul hR_diff.hasDerivAt
  rw [hfn, hd.deriv]; simp


/-- Infinite-product limit of the un-reindexed generating product `unindexedLiteralProdN`. -/
def unindexedLiteralFun (β : ℝ) (γ : ℤ × ℤ → ℂ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) (z : ℂ) : ℂ :=
  limUnder atTop (fun N : ℕ ↦ unindexedLiteralProdN β γ hsep N z)

/-- Definitional equation for `unindexedLiteralFun`. -/
theorem unindexedLiteralFun_def (β : ℝ) (γ : ℤ × ℤ → ℂ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) (z : ℂ) :
    unindexedLiteralFun β γ hsep z =
      limUnder atTop (fun N : ℕ ↦ unindexedLiteralProdN β γ hsep N z) := by rfl

/-- Evaluation of `unindexedLiteralFun`. -/
@[simp, grind =]
theorem unindexedLiteralFun_apply (β : ℝ) (γ : ℤ × ℤ → ℂ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ)) (z : ℂ) :
    unindexedLiteralFun β γ hsep z =
      limUnder atTop (fun N : ℕ ↦ unindexedLiteralProdN β γ hsep N z) := by rfl

/-- The infinite-product limit `unindexedLiteralFun` on `counterexampleSeq` has vanishing
derivative at the node `counterexampleSeq (1, 0) ∈ Set.range counterexampleSeq` (and fails to
vanish at `counterexampleSeq (0, 0) = 1`), refuting the un-reindexed generating-product lower
bound in the limit as `N → ∞`. -/
theorem deriv_unindexedLiteralFun_counterexample_eq_zero :
    let hsep := isUniformlyDiscreteWith_counterexampleSeq.isUniformlyDiscrete
    deriv (unindexedLiteralFun Real.pi counterexampleSeq hsep) (counterexampleSeq (1, 0)) = 0 ∧
      unindexedLiteralFun Real.pi counterexampleSeq hsep (counterexampleSeq (0, 0)) ≠ 0 := by
  intro hsep
  have hmin : minNormArgIndex hsep = (1, 0) := by
    by_contra hne
    linarith [norm_counterexampleSeq_one_zero_lt hne, norm_minNormArgIndex_le hsep (1, 0)]
  have hswap00 : reindexedSeq counterexampleSeq hsep (0, 0) = (1 / 4 : ℂ) := by
    simp [reindexedSeq_apply, hmin, counterexampleSeq_apply]
  have hswap10 : reindexedSeq counterexampleSeq hsep (1, 0) = 1 := by
    have hsw : Equiv.swap ((0 : ℤ), (0 : ℤ)) (1, 0) (1, 0) = (0, 0) := Equiv.swap_apply_right _ _
    simp [reindexedSeq_apply, hmin, hsw, counterexampleSeq_apply]
  have hswap_other : ∀ p : ℤ × ℤ, p ≠ (0, 0) → p ≠ (1, 0) →
      reindexedSeq counterexampleSeq hsep p = counterexampleSeq p := fun p hp0 hp1 ↦ by
    rw [reindexedSeq_apply, hmin, Equiv.swap_apply_of_ne_of_ne hp0 hp1]
  have hlam10 : squareLatticeSeq Real.pi (1, 0) = 1 := by
    rw [squareLatticeSeq_pi_apply]; simp
  have hrel : ∀ {N : ℕ}, 1 ≤ N → ∀ {z : ℂ}, z ≠ 1 →
      unindexedLiteralProdN Real.pi counterexampleSeq hsep N z =
        ((1 - 4 * z) / (1 - z)) * Complex.exp (3 * z) *
          gProdN Real.pi (reindexedSeq counterexampleSeq hsep) N z := fun {N} hN {z} hz1 ↦ by
    have hmem : (1, 0) ∈ (Complex.latticeBox N).erase (0, 0) :=
      Finset.mem_erase.mpr ⟨by decide, Complex.mem_latticeBox_iff.mpr
        (by rw [Complex.latticeLInf_def, show max (1 : ℤ).natAbs (0 : ℤ).natAbs = 1 by decide]
            exact hN)⟩
    rw [unindexedLiteralProdN_apply, gProdN_apply, hmin, hswap00,
      ← Finset.mul_prod_erase ((Complex.latticeBox N).erase (0, 0)) _ hmem,
      ← Finset.mul_prod_erase ((Complex.latticeBox N).erase (0, 0)) _ hmem]
    have hprod_eq :
        (∏ x ∈ ((Complex.latticeBox N).erase (0, 0)).erase (1, 0),
          (1 - z / counterexampleSeq x) *
            Complex.exp (z / counterexampleSeq x +
              z ^ 2 / (2 * squareLatticeSeq Real.pi x ^ 2))) =
        ∏ x ∈ ((Complex.latticeBox N).erase (0, 0)).erase (1, 0),
          (1 - z / reindexedSeq counterexampleSeq hsep x) *
            Complex.exp (z / reindexedSeq counterexampleSeq hsep x +
              z ^ 2 / (2 * squareLatticeSeq Real.pi x ^ 2)) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp1 : p ≠ (1, 0) := (Finset.mem_erase.mp hp).1
      have hp0 : p ≠ (0, 0) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      rw [hswap_other p hp0 hp1]
    have hc10 : counterexampleSeq (1, 0) = (1 / 4 : ℂ) := by simp [counterexampleSeq_apply]
    rw [hprod_eq, hc10, hswap10, hlam10]
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hexp_eq : Complex.exp (3 * z) * Complex.exp (z / 1 + z ^ 2 / (2 * 1 ^ 2)) =
        Complex.exp (z / (1 / 4 : ℂ) + z ^ 2 / (2 * 1 ^ 2)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc (z - (1 / 4 : ℂ)) * (((1 - z / (1 / 4 : ℂ)) *
          Complex.exp (z / (1 / 4 : ℂ) + z ^ 2 / (2 * 1 ^ 2))) *
          ∏ x ∈ ((Complex.latticeBox N).erase (0, 0)).erase (1, 0), _)
        = (z - (1 / 4 : ℂ)) * ((1 - 4 * z) *
            (Complex.exp (3 * z) * Complex.exp (z / 1 + z ^ 2 / (2 * 1 ^ 2))) *
            ∏ x ∈ ((Complex.latticeBox N).erase (0, 0)).erase (1, 0), _) := by
          rw [hexp_eq]; congr 2; ring
      _ = ((1 - 4 * z) / (1 - z)) * Complex.exp (3 * z) *
            ((z - (1 / 4 : ℂ)) * (((1 - z / 1) * Complex.exp (z / 1 + z ^ 2 / (2 * 1 ^ 2))) *
              ∏ x ∈ ((Complex.latticeBox N).erase (0, 0)).erase (1, 0), _)) := by
          field_simp [h1z]
  have htend_g := tendstoLocallyUniformly_gProdN Real.pi_pos counterexampleSeq_injective hsep
    isDeltaUniformlyClose_counterexampleSeq
  let g := seipGeneratingFun Real.pi counterexampleSeq hsep
  have hg_diff : Differentiable ℂ g := differentiable_seipGeneratingFun Real.pi_pos
    counterexampleSeq_injective hsep isDeltaUniformlyClose_counterexampleSeq
  refine ⟨?_, ?_⟩
  · let z₀ : ℂ := counterexampleSeq (1, 0)
    have hz₀_val : z₀ = (1 / 4 : ℂ) := by simp [z₀, counterexampleSeq_apply]
    have hmem_ball : z₀ ∈ ball (1 / 4 : ℂ) (1 / 2) := by
      rw [hz₀_val]; exact mem_ball_self (by norm_num)
    have hev : unindexedLiteralFun Real.pi counterexampleSeq hsep =ᶠ[𝓝 z₀]
        fun z ↦ ((1 - 4 * z) / (1 - z)) * Complex.exp (3 * z) * g z := by
      filter_upwards [isOpen_ball.mem_nhds hmem_ball] with z hz
      have hz1 : z ≠ 1 := by
        intro h1; rw [h1, mem_ball, dist_eq_norm] at hz; norm_num at hz
      have ht_z : Tendsto (fun N ↦ gProdN Real.pi (reindexedSeq counterexampleSeq hsep) N z)
          atTop (𝓝 (g z)) :=
        (htend_g.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
      have ht_mul : Tendsto (fun N ↦
          ((1 - 4 * z) / (1 - z)) * Complex.exp (3 * z) *
            gProdN Real.pi (reindexedSeq counterexampleSeq hsep) N z)
          atTop (𝓝 (((1 - 4 * z) / (1 - z)) * Complex.exp (3 * z) * g z)) :=
        tendsto_const_nhds.mul ht_z
      have ht_u : Tendsto (fun N ↦ unindexedLiteralProdN Real.pi counterexampleSeq hsep N z)
          atTop (𝓝 (((1 - 4 * z) / (1 - z)) * Complex.exp (3 * z) * g z)) :=
        ht_mul.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hrel hN hz1).symm⟩)
      exact ht_u.limUnder_eq
    let φ : ℂ → ℂ := fun z ↦ (1 / (1 - z)) * Complex.exp (3 * z) * g z
    have h1_ne : (1 : ℂ) - z₀ ≠ 0 := by rw [hz₀_val]; norm_num
    have hφ_diff : DifferentiableAt ℂ φ z₀ := by
      have hg_z₀ : DifferentiableAt ℂ g z₀ := hg_diff z₀
      change DifferentiableAt ℂ (fun z ↦ (1 / (1 - z)) * Complex.exp (3 * z) * g z) z₀
      fun_prop (disch := exact h1_ne)
    have hφ_zero : φ z₀ = 0 := by
      have hgz₀ : g z₀ = 0 := (seipGeneratingFun_eq_zero_iff Real.pi_pos
        counterexampleSeq_injective hsep isDeltaUniformlyClose_counterexampleSeq z₀).mpr
        ⟨(1, 0), rfl⟩
      simp [φ, hgz₀]
    have hev2 : unindexedLiteralFun Real.pi counterexampleSeq hsep =ᶠ[𝓝 z₀]
        fun z ↦ (1 - 4 * z) * φ z := by
      filter_upwards [hev] with z hz
      rw [hz]; dsimp only [φ]; ring
    have hd : HasDerivAt (fun z ↦ (1 - 4 * z) * φ z)
        ((-4) * φ z₀ + (1 - 4 * z₀) * deriv φ z₀) z₀ := by
      have hlin : HasDerivAt (fun z : ℂ ↦ 1 - 4 * z) (-4) z₀ := by
        simpa using ((hasDerivAt_id z₀).const_mul (4 : ℂ)).const_sub (1 : ℂ)
      exact hlin.mul hφ_diff.hasDerivAt
    rw [hev2.deriv_eq, hd.deriv, hφ_zero, hz₀_val]; ring
  · have hc00 : counterexampleSeq (0, 0) = 1 := by simp [counterexampleSeq_apply]
    rw [hc00]
    have hdg1_ne : deriv g 1 ≠ 0 := by
      simpa only [hc00] using deriv_seipGeneratingFun_ne_zero Real.pi_pos
        counterexampleSeq_injective hsep isDeltaUniformlyClose_counterexampleSeq (0, 0)
    have hg1_zero : g 1 = 0 := (seipGeneratingFun_eq_zero_iff Real.pi_pos
      counterexampleSeq_injective hsep isDeltaUniformlyClose_counterexampleSeq 1).mpr
      ⟨(0, 0), hc00.symm⟩
    have hlim_N : ∀ {N : ℕ}, 1 ≤ N →
        unindexedLiteralProdN Real.pi counterexampleSeq hsep N 1 =
          3 * Complex.exp 3 *
            deriv (gProdN Real.pi (reindexedSeq counterexampleSeq hsep) N) 1 := fun {N} hN ↦ by
      have hmem : (1, 0) ∈ (Complex.latticeBox N).erase (0, 0) :=
        Finset.mem_erase.mpr ⟨by decide, Complex.mem_latticeBox_iff.mpr
          (by rw [Complex.latticeLInf_def, show max (1 : ℤ).natAbs (0 : ℤ).natAbs = 1 by decide]
              exact hN)⟩
      let P_rest : ℂ → ℂ := fun z ↦
        ∏ x ∈ ((Complex.latticeBox N).erase (0, 0)).erase (1, 0),
          (1 - z / reindexedSeq counterexampleSeq hsep x) *
            Complex.exp (z / reindexedSeq counterexampleSeq hsep x +
              z ^ 2 / (2 * squareLatticeSeq Real.pi x ^ 2))
      have hP_diff : DifferentiableAt ℂ P_rest 1 := by
        change DifferentiableAt ℂ (fun z ↦ ∏ x ∈ _, _) 1; fun_prop
      let A : ℂ → ℂ := fun z ↦
        (z - (1 / 4 : ℂ)) * Complex.exp (z / 1 + z ^ 2 / (2 * 1 ^ 2)) * P_rest z
      have hA_diff : DifferentiableAt ℂ A 1 := by
        change DifferentiableAt ℂ (fun z ↦ (z - _) * Complex.exp _ * P_rest z) 1
        exact (((differentiableAt_id.sub (differentiableAt_const _)).mul
          (by fun_prop)).mul hP_diff)
      have hgN_eq : gProdN Real.pi (reindexedSeq counterexampleSeq hsep) N =
          fun z ↦ (1 - z) * A z := by
        ext z; rw [gProdN_apply, hswap00,
          ← Finset.mul_prod_erase ((Complex.latticeBox N).erase (0, 0)) _ hmem,
          hswap10, hlam10]
        dsimp only [A, P_rest]; ring
      have hd_gN : HasDerivAt (fun z ↦ (1 - z) * A z) ((-1) * A 1 + (1 - 1) * deriv A 1) 1 :=
        ((hasDerivAt_id (1 : ℂ)).const_sub 1).mul hA_diff.hasDerivAt
      rw [hgN_eq, hd_gN.deriv, sub_self, zero_mul, add_zero, neg_one_mul]
      rw [unindexedLiteralProdN_apply, hmin,
        ← Finset.mul_prod_erase ((Complex.latticeBox N).erase (0, 0)) _ hmem]
      have hprod1 :
          (∏ x ∈ ((Complex.latticeBox N).erase (0, 0)).erase (1, 0),
            (1 - (1 : ℂ) / counterexampleSeq x) *
              Complex.exp ((1 : ℂ) / counterexampleSeq x +
                (1 : ℂ) ^ 2 / (2 * squareLatticeSeq Real.pi x ^ 2))) = P_rest 1 := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [hswap_other p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
          (Finset.mem_erase.mp hp).1]
      have hc10 : counterexampleSeq (1, 0) = (1 / 4 : ℂ) := by simp [counterexampleSeq_apply]
      rw [hprod1, hc10, hlam10]; dsimp only [A]
      have hexp1 : Complex.exp (3 : ℂ) * Complex.exp ((1 : ℂ) / 1 + (1 : ℂ) ^ 2 / (2 * 1 ^ 2)) =
          Complex.exp ((1 : ℂ) / (1 / 4 : ℂ) + (1 : ℂ) ^ 2 / (2 * 1 ^ 2)) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc ((1 : ℂ) - (1 / 4 : ℂ)) *
            (((1 - (1 : ℂ) / (1 / 4 : ℂ)) *
              Complex.exp ((1 : ℂ) / (1 / 4 : ℂ) + (1 : ℂ) ^ 2 / (2 * 1 ^ 2))) * P_rest 1)
          = ((1 : ℂ) - (1 / 4 : ℂ)) * ((-3 : ℂ) *
              (Complex.exp (3 : ℂ) * Complex.exp ((1 : ℂ) / 1 + (1 : ℂ) ^ 2 / (2 * 1 ^ 2))) *
              P_rest 1) := by rw [hexp1]; congr 2; norm_num
        _ = 3 * Complex.exp 3 *
              -(((1 : ℂ) - (1 / 4 : ℂ)) *
                Complex.exp ((1 : ℂ) / 1 + (1 : ℂ) ^ 2 / (2 * 1 ^ 2)) * P_rest 1) := by ring
    have ht_deriv : Tendsto
        (fun N ↦ deriv (gProdN Real.pi (reindexedSeq counterexampleSeq hsep) N) 1)
        atTop (𝓝 (deriv g 1)) := by
      have hd_loc := (htend_g.tendstoLocallyUniformlyOn (s := univ)).deriv
        (Eventually.of_forall fun N ↦
          (show Differentiable ℂ (gProdN Real.pi (reindexedSeq counterexampleSeq hsep) N) by
            rw [funext (gProdN_apply Real.pi (reindexedSeq counterexampleSeq hsep) N)]
            fun_prop).differentiableOn)
        isOpen_univ
      exact hd_loc.tendsto_at (mem_univ 1)
    have ht_u1 : Tendsto (fun N ↦ unindexedLiteralProdN Real.pi counterexampleSeq hsep N 1)
        atTop (𝓝 (3 * Complex.exp 3 * deriv g 1)) :=
      (tendsto_const_nhds.mul ht_deriv).congr'
        (eventually_atTop.mpr ⟨1, fun N hN ↦ (hlim_N hN).symm⟩)
    rw [unindexedLiteralFun_apply, ht_u1.limUnder_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) hdg1_ne

end Papers.arxiv_2308_00385
