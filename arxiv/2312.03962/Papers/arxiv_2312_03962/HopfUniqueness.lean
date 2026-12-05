module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.HopfDensity

import PaperLib.Probability.Diffusion.EllipticPositivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Global Uniqueness of the Projective-Polar Hopf Invariant Measure

This module proves global two-dimensional uniqueness and existence-uniqueness of the invariant
probability measure of `Papers.«arxiv-2312.03962».hopfGenerator μ a b σ` on
`Set.Ioi (0 : ℝ) × AddCircle Real.pi`
for all `0 < σ` and `0 < a ∨ a = 0 ∧ μ < 0`.

## Main declarations

* `Papers.«arxiv-2312.03962».eq_of_isHopfInvariantProbMeasure` : global uniqueness of invariant
  probability measures
  of `Papers.«arxiv-2312.03962».hopfGenerator μ a b σ` , proved via the bounded smooth
  Radon–Nikodym density ratio
  `f = ρ₁ / ((ρ₁ + ρ₂) / 2)`, growing-width logarithmic radial cutoffs, and the Bakry–Émery carré
  du champ criterion `ProbabilityTheory.integral_carreDuChamp_eq_zero_of_withDensity_cutoff`.
* `Papers.«arxiv-2312.03962».existsUnique_isHopfInvariantProbMeasure` : global existence and
  uniqueness of the
  invariant probability measure on `Set.Ioi (0 : ℝ) × AddCircle Real.pi`.

## Source correspondence

* Section 1.1 (`\eqref{r}`, `\eqref{psi}`): uniqueness of the stationary distribution `ν̃` of the
  projective-polar Hopf diffusion ↔ `Papers.«arxiv-2312.03962».eq_of_isHopfInvariantProbMeasure`,
  `Papers.«arxiv-2312.03962».existsUnique_isHopfInvariantProbMeasure`.

## Formalization notes

* None in the global uniqueness results covered by this module.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Growing-width logarithmic radial cutoffs and generator/carré du champ estimates -/

private lemma hasCompactSupport_hopfGenerator (μ a b σ : ℝ)
    {φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hsupp : HasCompactSupport φ) :
    HasCompactSupport (hopfGenerator μ a b σ φ) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ ?_
  by_contra hnot
  have h0 : ∀ w ∈ (tsupport φ)ᶜ, φ w = 0 := fun _ hw ↦ image_eq_zero_of_notMem_tsupport hw
  have hevR : (fun r : ℝ ↦ if hr : 0 < r then φ (⟨r, hr⟩, p.2) else 0) =ᶠ[𝓝 p.1.1] fun _ ↦ 0 := by
    have hmem : {r : Set.Ioi (0 : ℝ) | (r, p.2) ∈ (tsupport φ)ᶜ} ∈ 𝓝 p.1 :=
      ((isClosed_tsupport _).isOpen_compl.preimage
        (continuous_id.prodMk continuous_const)).mem_nhds hnot
    rw [nhds_subtype_eq_comap] at hmem; obtain ⟨V, hV_nhds, hV_sub⟩ := hmem
    filter_upwards [Filter.inter_mem (isOpen_Ioi.mem_nhds p.1.2) hV_nhds] with r ⟨hr0, hrV⟩
    have hr' : 0 < r := hr0
    rw [dite_eq_left_of_eq_true (eq_true hr')]; exact h0 _ (hV_sub hrV)
  have hevP : (fun t : ℝ ↦ φ (p.1, p.2 + (t : AddCircle Real.pi))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    have hcont : Continuous (fun t : ℝ ↦ (p.1, p.2 + (t : AddCircle Real.pi))) :=
      continuous_const.prodMk (continuous_const.add QuotientAddGroup.continuous_mk)
    filter_upwards [((isClosed_tsupport _).isOpen_compl.preimage hcont).mem_nhds
      (by simpa using hnot)] with t ht; exact h0 _ ht
  have hpPP : partialPsiPsi φ p = 0 := by
    obtain ⟨r, ψ⟩ := p
    induction ψ using Quotient.inductionOn' with
    | h θ =>
      rw [partialPsiPsi_mk]
      have hevP' : (fun φ₀ : ℝ ↦ φ (r, (φ₀ : AddCircle Real.pi))) =ᶠ[𝓝 θ] fun _ ↦ 0 := by
        have hcont : Continuous (fun φ₀ : ℝ ↦ (r, (φ₀ : AddCircle Real.pi))) :=
          continuous_const.prodMk QuotientAddGroup.continuous_mk
        filter_upwards [((isClosed_tsupport _).isOpen_compl.preimage hcont).mem_nhds hnot]
          with φ₀ hφ₀; exact h0 _ hφ₀
      rw [hevP'.deriv.deriv_eq]; simp
  exact Function.mem_support.mp hp (by
    rw [hopfGenerator_apply, hopfGenR_apply, hopfGenPsi_apply,
      show partialR φ p = 0 by rw [partialR_def, hevR.deriv_eq, deriv_const],
      show partialRR φ p = 0 by rw [partialRR_eq_deriv_deriv, hevR.deriv.deriv_eq]; simp,
      show partialPsi φ p = 0 by rw [partialPsi_def, hevP.deriv_eq, deriv_const], hpPP]; ring)

private def logCutoff1D (n : ℕ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((u + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1)) *
    Real.smoothTransition ((n : ℝ) + 2 - u)

private lemma logCutoff1D_contDiff (n : ℕ) : ContDiff ℝ ∞ (logCutoff1D n) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma logCutoff1D_bounds (n : ℕ) (u : ℝ) : 0 ≤ logCutoff1D n u ∧ logCutoff1D n u ≤ 1 := by
  dsimp only [logCutoff1D]
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    by nlinarith [Real.smoothTransition.nonneg ((u + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1)),
      Real.smoothTransition.le_one ((u + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1)),
      Real.smoothTransition.nonneg ((n : ℝ) + 2 - u),
      Real.smoothTransition.le_one ((n : ℝ) + 2 - u)]⟩

private lemma logCutoff1D_eq_one {n : ℕ} {u : ℝ} (hlo : -((n : ℝ) + 1) ≤ u)
    (hhi : u ≤ (n : ℝ) + 1) : logCutoff1D n u = 1 := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp only [logCutoff1D]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hN).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private lemma logCutoff1D_eq_zero_of_le {n : ℕ} {u : ℝ} (hu : u ≤ -2 * ((n : ℝ) + 1)) :
    logCutoff1D n u = 0 := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp only [logCutoff1D]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le),
    zero_mul]

private lemma logCutoff1D_eq_zero_of_ge {n : ℕ} {u : ℝ} (hu : (n : ℝ) + 2 ≤ u) :
    logCutoff1D n u = 0 := by
  dsimp only [logCutoff1D]
  have hz : Real.smoothTransition ((n : ℝ) + 2 - u) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [hz, mul_zero]

private lemma logCutoff1D_deriv_bounds :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ (n : ℕ) (u : ℝ), u ≤ 0 →
        |deriv (logCutoff1D n) u| ≤ M₁ / ((n : ℝ) + 1) ∧
        |deriv (deriv (logCutoff1D n)) u| ≤ M₂ / ((n : ℝ) + 1) ^ 2) ∧
      (∀ (n : ℕ) (u : ℝ), 0 ≤ u →
        |deriv (logCutoff1D n) u| ≤ M₁ ∧
        |deriv (deriv (logCutoff1D n)) u| ≤ M₂) ∧
      (∀ (n : ℕ) (u : ℝ),
        u < -2 * ((n : ℝ) + 1) ∨ (-((n : ℝ) + 1) < u ∧ u < (n : ℝ) + 1) ∨ (n : ℝ) + 2 < u →
        deriv (logCutoff1D n) u = 0 ∧ deriv (deriv (logCutoff1D n)) u = 0) := by
  have hst_cd : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hst1_cd : ContDiff ℝ 1 (deriv Real.smoothTransition) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hst_cd |>.2.2
  have hst1_cont : Continuous (deriv Real.smoothTransition) := hst1_cd.continuous
  have hst2_cont : Continuous (deriv (deriv Real.smoothTransition)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hst1_cd).2.2.continuous
  obtain ⟨u₁, _, hu₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (continuous_abs.comp hst1_cont).continuousOn
  obtain ⟨u₂, _, hu₂⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (continuous_abs.comp hst2_cont).continuousOn
  let B₁ : ℝ := |deriv Real.smoothTransition u₁|
  let B₂ : ℝ := |deriv (deriv Real.smoothTransition) u₂|
  have hst1_le : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ B₁ := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact hu₁ ht
    · have h0 : deriv Real.smoothTransition t = 0 := by
        rcases not_and_or.mp ht with hlt | hgt
        · push Not at hlt
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 := by
            filter_upwards [gt_mem_nhds hlt] with s hs
            exact Real.smoothTransition.zero_of_nonpos hs.le
          rw [hev.deriv_eq, deriv_const]
        · push Not at hgt
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 := by
            filter_upwards [lt_mem_nhds hgt] with s hs
            exact Real.smoothTransition.one_of_one_le hs.le
          rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact abs_nonneg _
  have hst2_le : ∀ t : ℝ, |deriv (deriv Real.smoothTransition) t| ≤ B₂ := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact hu₂ ht
    · have h0 : deriv (deriv Real.smoothTransition) t = 0 := by
        rcases not_and_or.mp ht with hlt | hgt
        · push Not at hlt
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 := by
            filter_upwards [gt_mem_nhds hlt] with s hs
            exact Real.smoothTransition.zero_of_nonpos hs.le
          rw [hev.deriv.deriv_eq]; simp
        · push Not at hgt
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 := by
            filter_upwards [lt_mem_nhds hgt] with s hs
            exact Real.smoothTransition.one_of_one_le hs.le
          rw [hev.deriv.deriv_eq]; simp
      rw [h0, abs_zero]; exact abs_nonneg _
  have hst1_d := hst1_cd.differentiable one_ne_zero
  refine ⟨B₁, B₂, abs_nonneg _, abs_nonneg _, fun n u hu ↦ ?_, fun n u hu ↦ ?_, fun n u hu ↦ ?_⟩
  · have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hev : logCutoff1D n =ᶠ[𝓝 u]
        fun s ↦ Real.smoothTransition ((s + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1)) := by
      filter_upwards [Iio_mem_nhds (show u < 1 by linarith)] with s (hs : s < 1)
      dsimp only [logCutoff1D]
      have hone : Real.smoothTransition ((n : ℝ) + 2 - s) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [hone, mul_one]
    have hlin : ∀ s : ℝ, HasDerivAt (fun t ↦ (t + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1))
        (1 / ((n : ℝ) + 1)) s := fun s ↦ ((hasDerivAt_id s).add_const _).div_const _
    have hd1 : ∀ s : ℝ,
        deriv (fun t ↦ Real.smoothTransition ((t + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1))) s =
          deriv Real.smoothTransition ((s + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1)) /
            ((n : ℝ) + 1) := fun s ↦ by
      have hd := (((hst_cd.differentiable two_ne_zero _).hasDerivAt).comp s (hlin s)).deriv
      change deriv (Real.smoothTransition ∘ fun t ↦ (t + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1)) s = _
      rw [hd]; ring
    have hd1_u : deriv (logCutoff1D n) u =
        deriv Real.smoothTransition ((u + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
      rw [hev.deriv_eq, hd1]
    have hd2_u : deriv (deriv (logCutoff1D n)) u =
        deriv (deriv Real.smoothTransition) ((u + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1)) /
          ((n : ℝ) + 1) ^ 2 := by
      rw [hev.deriv.deriv_eq, funext hd1]
      have hd := ((((hst1_d _).hasDerivAt).comp u (hlin u)).div_const ((n : ℝ) + 1)).deriv
      change deriv (fun x ↦
        (deriv Real.smoothTransition ∘ fun t ↦ (t + 2 * ((n : ℝ) + 1)) / ((n : ℝ) + 1)) x /
          ((n : ℝ) + 1)) u = _
      rw [hd]; field_simp [hN.ne']
    rw [hd1_u, hd2_u, abs_div, abs_div, abs_of_pos hN, abs_of_pos (sq_pos_of_pos hN)]
    exact ⟨div_le_div_of_nonneg_right (hst1_le _) hN.le,
      div_le_div_of_nonneg_right (hst2_le _) (sq_nonneg _)⟩
  · have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hev : logCutoff1D n =ᶠ[𝓝 u] fun s ↦ Real.smoothTransition ((n : ℝ) + 2 - s) := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < u by linarith)] with s (hs : -1 < s)
      dsimp only [logCutoff1D]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hN).mpr (by linarith)), one_mul]
    have hlin : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (n : ℝ) + 2 - t) (-1) s := fun s ↦
      (hasDerivAt_id s).const_sub ((n : ℝ) + 2)
    have hd1 : ∀ s : ℝ, deriv (fun t ↦ Real.smoothTransition ((n : ℝ) + 2 - t)) s =
        -deriv Real.smoothTransition ((n : ℝ) + 2 - s) := fun s ↦ by
      have hd := (((hst_cd.differentiable two_ne_zero _).hasDerivAt).comp s (hlin s)).deriv
      change deriv (Real.smoothTransition ∘ fun t ↦ (n : ℝ) + 2 - t) s = _
      rw [hd]; ring
    have hd1_u : deriv (logCutoff1D n) u = -deriv Real.smoothTransition ((n : ℝ) + 2 - u) := by
      rw [hev.deriv_eq, hd1]
    have hd2_u : deriv (deriv (logCutoff1D n)) u =
        deriv (deriv Real.smoothTransition) ((n : ℝ) + 2 - u) := by
      rw [hev.deriv.deriv_eq, funext hd1]
      have hd := ((((hst1_d _).hasDerivAt).comp u (hlin u)).neg).deriv
      change deriv (-(deriv Real.smoothTransition ∘ fun t ↦ (n : ℝ) + 2 - t)) u = _
      rw [hd]; ring
    rw [hd1_u, abs_neg, hd2_u]; exact ⟨hst1_le _, hst2_le _⟩
  · rcases hu with hlo | ⟨hmid1, hmid2⟩ | hhi
    · have hev : logCutoff1D n =ᶠ[𝓝 u] fun _ ↦ 0 := by
        filter_upwards [gt_mem_nhds hlo] with s hs; exact logCutoff1D_eq_zero_of_le hs.le
      exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hev.deriv.deriv_eq]; simp⟩
    · have hev : logCutoff1D n =ᶠ[𝓝 u] fun _ ↦ 1 := by
        filter_upwards [Filter.inter_mem (lt_mem_nhds hmid1) (gt_mem_nhds hmid2)] with s ⟨hs1, hs2⟩
        exact logCutoff1D_eq_one hs1.le hs2.le
      exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hev.deriv.deriv_eq]; simp⟩
    · have hev : logCutoff1D n =ᶠ[𝓝 u] fun _ ↦ 0 := by
        filter_upwards [lt_mem_nhds hhi] with s hs; exact logCutoff1D_eq_zero_of_ge hs.le
      exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hev.deriv.deriv_eq]; simp⟩

private def hopfRadialCutoff (n : ℕ) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  logCutoff1D n (Real.log p.1.1)

private lemma isHopfSmooth_hopfRadialCutoff (n : ℕ) : IsHopfSmooth 2 (hopfRadialCutoff n) := by
  rw [isHopfSmooth_iff]
  have hcomp : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ logCutoff1D n (Real.log q.1))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    ((logCutoff1D_contDiff n).of_le (by simp)).comp_contDiffOn
      (Real.contDiffOn_log.comp contDiff_fst.contDiffOn
        fun q (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ) ↦ (hq.1 : 0 < q.1).ne')
  exact hcomp.congr fun q hq ↦ dite_eq_left_of_eq_true (eq_true hq.1)

private lemma hasCompactSupport_hopfRadialCutoff (n : ℕ) :
    HasCompactSupport (hopfRadialCutoff n) := by
  let a₀ : ℝ := Real.exp (-2 * ((n : ℝ) + 1))
  let b₀ : ℝ := Real.exp ((n : ℝ) + 2)
  have hK_rad : IsCompact (Subtype.val ⁻¹' Set.Icc a₀ b₀ : Set (Set.Ioi (0 : ℝ))) := by
    have heq : (Subtype.val ⁻¹' Set.Icc a₀ b₀ : Set (Set.Ioi (0 : ℝ))) =
        (fun x : Set.Icc a₀ b₀ ↦
          (⟨x.1, lt_of_lt_of_le (Real.exp_pos _) x.2.1⟩ : Set.Ioi (0 : ℝ))) '' Set.univ := by
      ext r; exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, trivial, rfl⟩, fun ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩
    rw [heq]; have _ : CompactSpace (Set.Icc a₀ b₀) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val _)
  refine HasCompactSupport.of_support_subset_isCompact (hK_rad.prod isCompact_univ) fun p hp ↦ ?_
  refine ⟨?_, trivial⟩; by_contra hnot; apply Function.mem_support.mp hp
  rcases not_and_or.mp hnot with hlt | hgt
  · push Not at hlt
    have hlog := Real.log_lt_log p.1.2 hlt; rw [Real.log_exp] at hlog
    exact logCutoff1D_eq_zero_of_le hlog.le
  · push Not at hgt
    have hlog := Real.log_lt_log (Real.exp_pos _) hgt; rw [Real.log_exp] at hlog
    exact logCutoff1D_eq_zero_of_ge hlog.le

private lemma hopfGenerator_hopfRadialCutoff_eq (μ a b σ : ℝ) (n : ℕ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a b σ (hopfRadialCutoff n) p =
      (μ - a * p.1.1 ^ 2) * deriv (logCutoff1D n) (Real.log p.1.1) +
        (σ ^ 2 / (2 * p.1.1 ^ 2)) * deriv (deriv (logCutoff1D n)) (Real.log p.1.1) ∧
    bilinearCarreDuChamp (hopfGenerator μ a b σ) (hopfRadialCutoff n) (hopfRadialCutoff n) p =
      (σ ^ 2 / (2 * p.1.1 ^ 2)) * (deriv (logCutoff1D n) (Real.log p.1.1)) ^ 2 := by
  let g : ℝ → ℝ := fun r ↦ logCutoff1D n (Real.log r)
  have hr : 0 < p.1.1 := p.1.2
  have h1D_d1 : Differentiable ℝ (logCutoff1D n) :=
    (logCutoff1D_contDiff n).differentiable (by simp)
  have h1D_d2 : Differentiable ℝ (deriv (logCutoff1D n)) :=
    (((contDiff_succ_iff_deriv (n := 1)).mp
      ((logCutoff1D_contDiff n).of_le (by simp))).2.2).differentiable one_ne_zero
  have hd1 : deriv g p.1.1 = deriv (logCutoff1D n) (Real.log p.1.1) * p.1.1⁻¹ :=
    ((h1D_d1 (Real.log p.1.1)).hasDerivAt.comp p.1.1 (Real.hasDerivAt_log hr.ne')).deriv
  have hd2 : deriv (deriv g) p.1.1 =
      (deriv (deriv (logCutoff1D n)) (Real.log p.1.1) - deriv (logCutoff1D n) (Real.log p.1.1)) /
        p.1.1 ^ 2 := by
    have hev : deriv g =ᶠ[𝓝 p.1.1] fun r ↦ deriv (logCutoff1D n) (Real.log r) * r⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with r (hr' : 0 < r)
      exact ((h1D_d1 (Real.log r)).hasDerivAt.comp r (Real.hasDerivAt_log hr'.ne')).deriv
    rw [hev.deriv_eq]
    have hcomp : HasDerivAt (fun r ↦ deriv (logCutoff1D n) (Real.log r))
        (deriv (deriv (logCutoff1D n)) (Real.log p.1.1) * p.1.1⁻¹) p.1.1 :=
      (h1D_d2 (Real.log p.1.1)).hasDerivAt.comp p.1.1 (Real.hasDerivAt_log hr.ne')
    rw [(hcomp.fun_mul (hasDerivAt_inv hr.ne')).deriv]; field_simp [hr.ne']; ring
  refine ⟨?_, ?_⟩
  · change hopfGenerator μ a b σ (fun q ↦ g q.1.1) p = _
    rw [hopfGenerator_fst_comp, diffusionGenerator_apply, hd1, hd2, hopfRadialDrift_apply]
    field_simp [hr.ne']; ring
  · rw [bilinearCarreDuChamp_hopfGenerator μ a b σ (isHopfSmooth_hopfRadialCutoff n)
      (isHopfSmooth_hopfRadialCutoff n) p]
    change (σ ^ 2 / 2) * partialR (fun q ↦ g q.1.1) p * partialR (fun q ↦ g q.1.1) p +
      (σ ^ 2 / (2 * p.1.1 ^ 2)) * partialPsi (fun q ↦ g q.1.1) p *
        partialPsi (fun q ↦ g q.1.1) p = _
    rw [partialR_fst_comp, partialPsi_fst_comp, hd1]; field_simp [hr.ne']; ring

private lemma hopfRadialCutoff_tendsto_zero {μ a b σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0)
    {μ_bar : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hμ_bar : IsHopfInvariantProbMeasure μ a b σ μ_bar) :
    Tendsto (fun n ↦ ∫ p, |hopfGenerator μ a b σ (hopfRadialCutoff n) p| ∂μ_bar) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ p, bilinearCarreDuChamp (hopfGenerator μ a b σ)
      (hopfRadialCutoff n) (hopfRadialCutoff n) p ∂μ_bar) atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure μ_bar := hμ_bar.isProbabilityMeasure
  have hfst : Measure.map Prod.fst μ_bar = radialMeasure μ a σ :=
    map_fst_eq_radialMeasure_of_isHopfInvariantProbMeasure hσ ha hμ_bar
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hM_neg, hM_pos, hM_zero⟩ := logCutoff1D_deriv_bounds
  have hZ_pos : 0 < radialNormConst μ a σ := radialNormConst_pos_of_nonneg_a hσ ha
  have ha_nn : 0 ≤ a := by rcases ha with h | ⟨rfl, _⟩; exacts [h.le, le_rfl]
  have hdens_cont : ContinuousOn (radialDensity μ a σ) (Set.Ioi (0 : ℝ)) := by
    have hun : ContinuousOn (fun r : ℝ ↦
        (2 * r * Real.exp ((μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4)) /
          radialNormConst μ a σ) (Set.Ioi (0 : ℝ)) :=
      (((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_pow 2)).sub
          (continuous_const.mul (continuous_pow 4))))).div_const _).continuousOn
    exact hun.congr fun r (hr : 0 < r) ↦ by rw [radialDensity_def, radialUnnorm_of_pos μ a σ hr]
  set K₀ : ℝ := 2 * Real.exp (|μ| / σ ^ 2) / radialNormConst μ a σ
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have _ : IsProbabilityMeasure (radialMeasure μ a σ) :=
    isProbabilityMeasure_radialMeasure_of_nonneg_a hσ ha
  have hdens_le : ∀ r : ℝ, 0 < r → r ≤ 1 → radialDensity μ a σ r ≤ K₀ * r := by
    intro r hr0 hr1
    rw [radialDensity_def, radialUnnorm_of_pos μ a σ hr0]
    have hexp : μ * r ^ 2 / σ ^ 2 - a / (2 * σ ^ 2) * r ^ 4 ≤ |μ| / σ ^ 2 := by
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      rw [show μ * r ^ 2 / σ ^ 2 = (μ / σ ^ 2) * r ^ 2 by ring]
      nlinarith [div_le_div_of_nonneg_right (le_abs_self μ) (sq_nonneg σ),
        show 0 ≤ |μ| / σ ^ 2 by positivity, show 0 ≤ (a / (2 * σ ^ 2)) * r ^ 4 by positivity]
    have hmul : 2 * r * Real.exp (μ * r ^ 2 / σ ^ 2 - a / (2 * σ ^ 2) * r ^ 4) ≤
        2 * Real.exp (|μ| / σ ^ 2) * r := by nlinarith [Real.exp_le_exp.mpr hexp]
    have hdiv := div_le_div_of_nonneg_right hmul hZ_pos.le
    simpa only [K₀, div_mul_eq_mul_div] using hdiv
  have hinner_int : ∀ n : ℕ,
      (∫ r in Set.Ioc (Real.exp (-2 * ((n : ℝ) + 1))) (Real.exp (-((n : ℝ) + 1))),
        (1 / r ^ 2) * radialDensity μ a σ r) ≤ K₀ * ((n : ℝ) + 1) := fun n ↦ by
    let lo : ℝ := Real.exp (-2 * ((n : ℝ) + 1))
    let hi : ℝ := Real.exp (-((n : ℝ) + 1))
    have hlo_pos : 0 < lo := Real.exp_pos _
    have hlo_lt_hi : lo < hi := Real.exp_lt_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hhi_le : hi ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsub_oi : Set.Icc lo hi ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ lt_of_lt_of_le hlo_pos hr.1
    have hcont_l : ContinuousOn (fun r : ℝ ↦ (1 / r ^ 2) * radialDensity μ a σ r)
        (Set.Icc lo hi) :=
      ((continuousOn_const.div (continuousOn_pow 2) fun r hr ↦
        (pow_pos (hsub_oi hr) 2).ne')).mul (hdens_cont.mono hsub_oi)
    have hcont_r : ContinuousOn (fun r : ℝ ↦ K₀ * r⁻¹) (Set.Icc lo hi) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun r hr ↦ (hsub_oi hr).ne')
    have hmono : (∫ r in Set.Ioc lo hi, (1 / r ^ 2) * radialDensity μ a σ r) ≤
        ∫ r in Set.Ioc lo hi, K₀ * r⁻¹ := by
      refine setIntegral_mono_on (hcont_l.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (hcont_r.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun r hr ↦ ?_
      have hr0 : 0 < r := lt_trans hlo_pos hr.1
      calc (1 / r ^ 2) * radialDensity μ a σ r
          ≤ (1 / r ^ 2) * (K₀ * r) :=
            mul_le_mul_of_nonneg_left (hdens_le r hr0 (hr.2.trans hhi_le)) (by positivity)
        _ = K₀ * r⁻¹ := by field_simp [hr0.ne']
    refine hmono.trans_eq ?_
    rw [← intervalIntegral.integral_of_le hlo_lt_hi.le, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hlo_pos (lt_trans hlo_pos hlo_lt_hi),
      show hi / lo = Real.exp ((n : ℝ) + 1) by
        dsimp only [lo, hi]; rw [← Real.exp_sub]; congr 1; ring,
      Real.log_exp]
  let h_rad : Set.Ioi (0 : ℝ) → ℝ := fun r ↦ |μ| + |a| * r.1 ^ 2 + σ ^ 2 / 2
  have hh_rad_int : Integrable h_rad (radialMeasure μ a σ) :=
    ((integrable_const |μ|).add
      ((integrable_sq_radialMeasure_of_nonneg_a hσ ha).const_mul |a|)).add
      (integrable_const (σ ^ 2 / 2))
  have hlog_m : Measurable (fun r : Set.Ioi (0 : ℝ) ↦ Real.log r.1) :=
    (Real.continuousOn_log.comp_continuous continuous_subtype_val fun r ↦ r.2.ne').measurable
  have houter_tendsto : Tendsto (fun n : ℕ ↦
      ∫ r in {r : Set.Ioi (0 : ℝ) | (n : ℝ) + 1 ≤ Real.log r.1}, h_rad r ∂(radialMeasure μ a σ))
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ∫ r in {r : Set.Ioi (0 : ℝ) | (n : ℝ) + 1 ≤ Real.log r.1},
        h_rad r ∂(radialMeasure μ a σ)) =
      fun n : ℕ ↦ ∫ r, ({r : Set.Ioi (0 : ℝ) | (n : ℝ) + 1 ≤ Real.log r.1}).indicator h_rad r
        ∂(radialMeasure μ a σ) := funext fun n ↦
      (integral_indicator (measurableSet_Ici.preimage hlog_m)).symm
    rw [heq]
    have h0 : (0 : ℝ) = ∫ _ : Set.Ioi (0 : ℝ), (0 : ℝ) ∂(radialMeasure μ a σ) :=
      (integral_zero _ _).symm
    have ht := tendsto_integral_of_dominated_convergence h_rad (fun n ↦
        hh_rad_int.aestronglyMeasurable.indicator (measurableSet_Ici.preimage hlog_m)) hh_rad_int
      (fun n ↦ ae_of_all _ fun r ↦ by
        rw [Real.norm_eq_abs]; by_cases hr : (n : ℝ) + 1 ≤ Real.log r.1
        · rw [Set.indicator_of_mem hr, abs_of_nonneg (by dsimp only [h_rad]; positivity)]
        · rw [Set.indicator_of_notMem hr, abs_zero]; dsimp only [h_rad]; positivity)
      (ae_of_all _ fun r ↦ by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (Real.log r.1)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hnot : ¬ ((n : ℝ) + 1 ≤ Real.log r.1) := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact (Set.indicator_of_notMem hnot h_rad).symm)
    rwa [integral_zero] at ht
  have hdecomp : ∀ (n : ℕ) (F : ℝ → ℝ) (c_in c_out : ℝ),
      ContinuousOn F (Set.Ioi (0 : ℝ)) → (∀ r > 0, 0 ≤ F r) → 0 ≤ c_in → 0 ≤ c_out →
      (∀ r > 0, Real.log r < -2 * ((n : ℝ) + 1) ∨
        (-((n : ℝ) + 1) < Real.log r ∧ Real.log r < (n : ℝ) + 1) ∨
        (n : ℝ) + 2 < Real.log r → F r = 0) →
      (∀ r > 0, -2 * ((n : ℝ) + 1) ≤ Real.log r → Real.log r ≤ -((n : ℝ) + 1) →
        F r ≤ c_in / r ^ 2) →
      (∀ r : Set.Ioi (0 : ℝ), (n : ℝ) + 1 ≤ Real.log r.1 → F r.1 ≤ c_out * h_rad r) →
      ∫ p, F p.1.1 ∂μ_bar ≤ c_in * (K₀ * ((n : ℝ) + 1)) +
        c_out * ∫ r in {r : Set.Ioi (0 : ℝ) | (n : ℝ) + 1 ≤ Real.log r.1},
          h_rad r ∂(radialMeasure μ a σ) := by
    intro n F c_in c_out hF_cont hF_nn hc_in hc_out hF_zero hF_in hF_out
    have hF_c : Continuous (fun r : Set.Ioi (0 : ℝ) ↦ F r.1) :=
      hF_cont.comp_continuous continuous_subtype_val fun r ↦ r.2
    have hpush : ∫ p, F p.1.1 ∂μ_bar = ∫ r : Set.Ioi (0 : ℝ), F r.1 ∂(radialMeasure μ a σ) := by
      rw [← hfst, integral_map measurable_fst.aemeasurable hF_c.aestronglyMeasurable]
    rw [hpush]
    let lo : ℝ := Real.exp (-2 * ((n : ℝ) + 1))
    let hi : ℝ := Real.exp (-((n : ℝ) + 1))
    let A : Set (Set.Ioi (0 : ℝ)) := {r | lo < r.1 ∧ r.1 ≤ hi}
    let B : Set (Set.Ioi (0 : ℝ)) := {r | (n : ℝ) + 1 ≤ Real.log r.1}
    have hA_meas : MeasurableSet A :=
      (measurableSet_Ioi.preimage measurable_subtype_coe).inter
        (measurableSet_Iic.preimage measurable_subtype_coe)
    have hB_meas : MeasurableSet B := measurableSet_Ici.preimage hlog_m
    have hF_supp : HasCompactSupport (fun r : Set.Ioi (0 : ℝ) ↦ F r.1) := by
      let b₀ : ℝ := Real.exp ((n : ℝ) + 2)
      have hK : IsCompact (Subtype.val ⁻¹' Set.Icc lo b₀ : Set (Set.Ioi (0 : ℝ))) := by
        have heq : (Subtype.val ⁻¹' Set.Icc lo b₀ : Set (Set.Ioi (0 : ℝ))) =
            (fun x : Set.Icc lo b₀ ↦
              (⟨x.1, lt_of_lt_of_le (Real.exp_pos _) x.2.1⟩ : Set.Ioi (0 : ℝ))) '' Set.univ := by
          ext r; exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, trivial, rfl⟩, fun ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩
        rw [heq]; have _ : CompactSpace (Set.Icc lo b₀) :=
          isCompact_iff_compactSpace.mp isCompact_Icc
        exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val _)
      refine HasCompactSupport.of_support_subset_isCompact hK fun r hr ↦ ?_
      by_contra hnot; apply Function.mem_support.mp hr; apply hF_zero r.1 r.2
      rcases not_and_or.mp hnot with hlt | hgt
      · push Not at hlt
        have h := Real.log_lt_log r.2 hlt; rw [Real.log_exp] at h; exact Or.inl h
      · push Not at hgt
        have h := Real.log_lt_log (Real.exp_pos _) hgt; rw [Real.log_exp] at h
        exact Or.inr (Or.inr h)
    have hF_int : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ F r.1) (radialMeasure μ a σ) :=
      hF_c.integrable_of_hasCompactSupport hF_supp
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun r hA hB ↦ by
      have h1 : Real.log r.1 ≤ -((n : ℝ) + 1) := by
        have := Real.log_le_log r.2 hA.2; rwa [Real.log_exp] at this
      have h2 : (n : ℝ) + 1 ≤ Real.log r.1 := hB
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hae_zero : ∀ᵐ r : Set.Ioi (0 : ℝ) ∂(radialMeasure μ a σ),
        r ∈ (A ∪ B)ᶜ → F r.1 = 0 := by
      let r_lo : Set.Ioi (0 : ℝ) := ⟨lo, Real.exp_pos _⟩
      have hsing : radialMeasure μ a σ {r_lo} = 0 := by
        rw [radialMeasure_def, withDensity_apply _ (measurableSet_singleton _)]
        have hcomap : Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume {r_lo} = 0 := by
          rw [Measure.comap_apply Subtype.val Subtype.val_injective
            (fun _ hs ↦ measurableSet_Ioi.subtype_image hs) _ (measurableSet_singleton _),
            Set.image_singleton, Real.volume_singleton]
        exact setLIntegral_measure_zero _ _ hcomap
      have hae_ne : ∀ᵐ r : Set.Ioi (0 : ℝ) ∂(radialMeasure μ a σ), r ≠ r_lo := by
        rw [ae_iff]
        have hset : {a : Set.Ioi (0 : ℝ) | ¬ a ≠ r_lo} = {r_lo} := by ext a; simp
        rw [hset]; exact hsing
      filter_upwards [hae_ne] with r hr_ne hnot
      have hnotA : ¬ (lo < r.1 ∧ r.1 ≤ hi) := fun h ↦ hnot (Or.inl h)
      have hnotB : ¬ ((n : ℝ) + 1 ≤ Real.log r.1) := fun h ↦ hnot (Or.inr h)
      push Not at hnotB
      apply hF_zero r.1 r.2
      rcases not_and_or.mp hnotA with hle | hgt
      · push Not at hle
        have hlt : r.1 < lo := lt_of_le_of_ne hle fun heq ↦ hr_ne (Subtype.ext heq)
        have h := Real.log_lt_log r.2 hlt; rw [Real.log_exp] at h; exact Or.inl h
      · push Not at hgt
        have h := Real.log_lt_log (Real.exp_pos _) hgt; rw [Real.log_exp] at h
        exact Or.inr (Or.inl ⟨h, hnotB⟩)
    have htot : ∫ r : Set.Ioi (0 : ℝ), F r.1 ∂(radialMeasure μ a σ) =
        (∫ r in A, F r.1 ∂(radialMeasure μ a σ)) + ∫ r in B, F r.1 ∂(radialMeasure μ a σ) := by
      rw [← setIntegral_union hAB_disj hB_meas hF_int.integrableOn hF_int.integrableOn]
      exact (setIntegral_eq_integral_of_ae_compl_eq_zero hae_zero).symm
    have hB_le : (∫ r in B, F r.1 ∂(radialMeasure μ a σ)) ≤
        c_out * ∫ r in B, h_rad r ∂(radialMeasure μ a σ) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hF_int.integrableOn (hh_rad_int.const_mul c_out).integrableOn
        hB_meas fun r hr ↦ hF_out r hr
    have hA_le : (∫ r in A, F r.1 ∂(radialMeasure μ a σ)) ≤ c_in * (K₀ * ((n : ℝ) + 1)) := by
      rw [← integral_indicator hA_meas]
      let g_real : ℝ → ℝ := fun r ↦ if r ∈ Set.Ioc lo hi then F r else 0
      have hg_eq : ∀ r : Set.Ioi (0 : ℝ),
          A.indicator (fun x : Set.Ioi (0 : ℝ) ↦ F x.1) r = g_real r.1 := fun r ↦ by
        dsimp only [g_real]; by_cases hr : r.1 ∈ Set.Ioc lo hi
        · have hrA : r ∈ A := hr
          rw [Set.indicator_of_mem hrA, ite_eq_left_iff.mpr fun h ↦ absurd hr h]
        · have hrA : r ∉ A := hr
          rw [Set.indicator_of_notMem hrA, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
      simp_rw [hg_eq]; rw [integral_radialMeasure_eq μ a σ g_real]
      have hsub_oi : Set.Icc lo hi ⊆ Set.Ioi (0 : ℝ) :=
        fun r hr ↦ lt_of_lt_of_le (Real.exp_pos _) hr.1
      have hIoc_eq : (∫ r in Set.Ioi (0 : ℝ), g_real r * radialDensity μ a σ r) =
          ∫ r in Set.Ioc lo hi, F r * radialDensity μ a σ r := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (.of_forall fun r ↦ ?_)
        by_cases hr : r ∈ Set.Ioc lo hi
        · rw [Set.indicator_of_mem (lt_trans (Real.exp_pos _) hr.1), Set.indicator_of_mem hr]
          dsimp only [g_real]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
        · rw [Set.indicator_of_notMem hr]
          by_cases hr0 : r ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hr0]; dsimp only [g_real]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, zero_mul]
          · rw [Set.indicator_of_notMem hr0]
      rw [hIoc_eq]
      have hcont_l : ContinuousOn (fun r : ℝ ↦ F r * radialDensity μ a σ r) (Set.Icc lo hi) :=
        (hF_cont.mono hsub_oi).mul (hdens_cont.mono hsub_oi)
      have hcont_r : ContinuousOn (fun r : ℝ ↦ c_in * ((1 / r ^ 2) * radialDensity μ a σ r))
          (Set.Icc lo hi) :=
        continuousOn_const.mul ((continuousOn_const.div (continuousOn_pow 2) fun r hr ↦
          (pow_pos (hsub_oi hr) 2).ne').mul (hdens_cont.mono hsub_oi))
      have hmono : (∫ r in Set.Ioc lo hi, F r * radialDensity μ a σ r) ≤
          ∫ r in Set.Ioc lo hi, c_in * ((1 / r ^ 2) * radialDensity μ a σ r) := by
        refine setIntegral_mono_on (hcont_l.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (hcont_r.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
          fun r hr ↦ ?_
        have hr0 : 0 < r := lt_trans (Real.exp_pos _) hr.1
        have hlog_ge : -2 * ((n : ℝ) + 1) ≤ Real.log r := by
          have := Real.log_le_log (Real.exp_pos _) hr.1.le; rwa [Real.log_exp] at this
        have hlog_le : Real.log r ≤ -((n : ℝ) + 1) := by
          have := Real.log_le_log hr0 hr.2; rwa [Real.log_exp] at this
        have hFr := hF_in r hr0 hlog_ge hlog_le
        calc F r * radialDensity μ a σ r
            ≤ (c_in / r ^ 2) * radialDensity μ a σ r :=
              mul_le_mul_of_nonneg_right hFr (radialDensity_nonneg μ a σ r)
          _ = c_in * ((1 / r ^ 2) * radialDensity μ a σ r) := by ring
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (hinner_int n) hc_in)
    linarith
  have hN_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨squeeze_zero (g := fun n : ℕ ↦
      ((|μ| + |a|) * M₁ + (σ ^ 2 / 2) * M₂) / ((n : ℝ) + 1) * K₀ +
        (M₁ + M₂) * ∫ r in {r : Set.Ioi (0 : ℝ) | (n : ℝ) + 1 ≤ Real.log r.1},
          h_rad r ∂(radialMeasure μ a σ))
      (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) ?_,
    squeeze_zero (g := fun n : ℕ ↦
      ((σ ^ 2 / 2) * M₁ ^ 2) / ((n : ℝ) + 1) * K₀ +
        M₁ ^ 2 * ∫ r in {r : Set.Ioi (0 : ℝ) | (n : ℝ) + 1 ≤ Real.log r.1},
          h_rad r ∂(radialMeasure μ a σ))
      (fun n ↦ integral_nonneg fun p ↦
        bilinearCarreDuChamp_hopfGenerator_self_nonneg μ a b σ (isHopfSmooth_hopfRadialCutoff n) p)
      (fun n ↦ ?_) ?_⟩
  · let F : ℝ → ℝ := fun r ↦
      |(μ - a * r ^ 2) * deriv (logCutoff1D n) (Real.log r) +
        (σ ^ 2 / (2 * r ^ 2)) * deriv (deriv (logCutoff1D n)) (Real.log r)|
    have hEq : (∫ p, |hopfGenerator μ a b σ (hopfRadialCutoff n) p| ∂μ_bar) =
        ∫ p, F p.1.1 ∂μ_bar :=
      integral_congr_ae (ae_of_all _ fun p ↦
        congrArg abs (hopfGenerator_hopfRadialCutoff_eq μ a b σ n p).1)
    rw [hEq]
    have h1D_c2 : ContDiff ℝ 2 (logCutoff1D n) := (logCutoff1D_contDiff n).of_le (by simp)
    have h1D_c1 : ContDiff ℝ 1 (deriv (logCutoff1D n)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp h1D_c2).2.2
    have hF_cont : ContinuousOn F (Set.Ioi (0 : ℝ)) := by
      have hd1_c : ContinuousOn (fun r : ℝ ↦ deriv (logCutoff1D n) (Real.log r))
          (Set.Ioi (0 : ℝ)) :=
        h1D_c1.continuous.comp_continuousOn
          (Real.continuousOn_log.mono fun _ (h : 0 < _) ↦ h.ne')
      have hd2_c : ContinuousOn (fun r : ℝ ↦ deriv (deriv (logCutoff1D n)) (Real.log r))
          (Set.Ioi (0 : ℝ)) :=
        ((contDiff_succ_iff_deriv (n := 0)).mp h1D_c1).2.2.continuous.comp_continuousOn
          (Real.continuousOn_log.mono fun _ (h : 0 < _) ↦ h.ne')
      have hden_c : ContinuousOn (fun r : ℝ ↦ (2 : ℝ) * r ^ 2) (Set.Ioi (0 : ℝ)) :=
        continuousOn_const.mul (continuousOn_pow 2)
      exact continuous_abs.comp_continuousOn
        (((continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2))).mul hd1_c).add
          ((continuousOn_const.div hden_c
            fun r (hr : 0 < r) ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hr.ne')).mul hd2_c))
    let c_in : ℝ := ((|μ| + |a|) * M₁ + (σ ^ 2 / 2) * M₂) / ((n : ℝ) + 1) ^ 2
    let c_out : ℝ := M₁ + M₂
    have hle := hdecomp n F c_in c_out hF_cont (fun _ _ ↦ abs_nonneg _) (by positivity)
      (by positivity)
      (fun r _ hr ↦ by
        obtain ⟨h1, h2⟩ := hM_zero n (Real.log r) hr; dsimp only [F]; rw [h1, h2]; simp)
      (fun r hr0 hge hle ↦ by
        have hlog0 : Real.log r ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hr1 : r ≤ 1 := by
          have := Real.exp_le_exp.mpr hlog0; rwa [Real.exp_log hr0, Real.exp_zero] at this
        have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        obtain ⟨h1, h2⟩ := hM_neg n (Real.log r) hlog0
        have hr2_le : r ^ 2 ≤ 1 := by nlinarith
        have h1_r2 : r ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
          have h1e : 2 * ((n : ℝ) + 1) ≤ Real.exp (2 * ((n : ℝ) + 1)) := by
            linarith [Real.add_one_le_exp (2 * ((n : ℝ) + 1))]
          have hr2_exp : r ^ 2 ≤ Real.exp (-2 * ((n : ℝ) + 1)) := by
            have h2l : Real.log (r ^ 2) ≤ -2 * ((n : ℝ) + 1) := by
              rw [Real.log_pow]; push_cast; linarith
            have hexp := Real.exp_le_exp.mpr h2l
            rwa [Real.exp_log (sq_pos_of_pos hr0)] at hexp
          calc r ^ 2 ≤ Real.exp (-2 * ((n : ℝ) + 1)) := hr2_exp
            _ = (Real.exp (2 * ((n : ℝ) + 1)))⁻¹ := by rw [← Real.exp_neg, neg_mul]
            _ ≤ (2 * ((n : ℝ) + 1))⁻¹ := inv_anti₀ (by positivity) h1e
            _ ≤ 1 / ((n : ℝ) + 1) := by
              rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
        have hterm1 : |(μ - a * r ^ 2) * deriv (logCutoff1D n) (Real.log r)| ≤
            ((|μ| + |a|) * M₁ / ((n : ℝ) + 1) ^ 2) / r ^ 2 := by
          rw [abs_mul]
          have hma : |μ - a * r ^ 2| ≤ |μ| + |a| := by
            calc |μ - a * r ^ 2| ≤ |μ| + |a * r ^ 2| := abs_sub _ _
              _ = |μ| + |a| * r ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
              _ ≤ |μ| + |a| := by nlinarith [abs_nonneg a]
          have h1' : |deriv (logCutoff1D n) (Real.log r)| ≤
              (M₁ / ((n : ℝ) + 1) ^ 2) / r ^ 2 := by
            refine h1.trans ?_
            rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have hmul : r ^ 2 * ((n : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1_r2
            have hkey : ((n : ℝ) + 1) ^ 2 * r ^ 2 ≤ (n : ℝ) + 1 := by
              calc ((n : ℝ) + 1) ^ 2 * r ^ 2 = ((n : ℝ) + 1) * (r ^ 2 * ((n : ℝ) + 1)) := by ring
                _ ≤ ((n : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
                _ = (n : ℝ) + 1 := mul_one _
            exact mul_le_mul_of_nonneg_left hkey hM₁_nn
          calc |μ - a * r ^ 2| * |deriv (logCutoff1D n) (Real.log r)|
              ≤ (|μ| + |a|) * ((M₁ / ((n : ℝ) + 1) ^ 2) / r ^ 2) :=
                mul_le_mul hma h1' (abs_nonneg _) (by positivity)
            _ = ((|μ| + |a|) * M₁ / ((n : ℝ) + 1) ^ 2) / r ^ 2 := by ring
        have hterm2 : |(σ ^ 2 / (2 * r ^ 2)) * deriv (deriv (logCutoff1D n)) (Real.log r)| ≤
            ((σ ^ 2 / 2) * M₂ / ((n : ℝ) + 1) ^ 2) / r ^ 2 := by
          rw [abs_mul, abs_of_nonneg (show 0 ≤ σ ^ 2 / (2 * r ^ 2) by positivity)]
          calc (σ ^ 2 / (2 * r ^ 2)) * |deriv (deriv (logCutoff1D n)) (Real.log r)|
              ≤ (σ ^ 2 / (2 * r ^ 2)) * (M₂ / ((n : ℝ) + 1) ^ 2) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = ((σ ^ 2 / 2) * M₂ / ((n : ℝ) + 1) ^ 2) / r ^ 2 := by ring
        calc F r ≤ |(μ - a * r ^ 2) * deriv (logCutoff1D n) (Real.log r)| +
              |(σ ^ 2 / (2 * r ^ 2)) * deriv (deriv (logCutoff1D n)) (Real.log r)| := abs_add_le _ _
          _ ≤ ((|μ| + |a|) * M₁ / ((n : ℝ) + 1) ^ 2) / r ^ 2 +
              ((σ ^ 2 / 2) * M₂ / ((n : ℝ) + 1) ^ 2) / r ^ 2 := add_le_add hterm1 hterm2
          _ = c_in / r ^ 2 := by dsimp only [c_in]; ring)
      (fun r hr ↦ by
        have hlog0 : 0 ≤ Real.log r.1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hr1 : 1 ≤ r.1 := by
          have := Real.exp_le_exp.mpr hlog0; rwa [Real.exp_log r.2, Real.exp_zero] at this
        have hr2_ge : 1 ≤ r.1 ^ 2 := by nlinarith
        obtain ⟨h1, h2⟩ := hM_pos n (Real.log r.1) hlog0
        have hma : |μ - a * r.1 ^ 2| ≤ |μ| + |a| * r.1 ^ 2 := by
          calc |μ - a * r.1 ^ 2| ≤ |μ| + |a * r.1 ^ 2| := abs_sub _ _
            _ = |μ| + |a| * r.1 ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg r.1)]
        have hs2 : σ ^ 2 / (2 * r.1 ^ 2) ≤ σ ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg σ) zero_lt_two (by linarith)
        calc F r.1 ≤ |(μ - a * r.1 ^ 2) * deriv (logCutoff1D n) (Real.log r.1)| +
              |(σ ^ 2 / (2 * r.1 ^ 2)) * deriv (deriv (logCutoff1D n)) (Real.log r.1)| :=
              abs_add_le _ _
          _ = |μ - a * r.1 ^ 2| * |deriv (logCutoff1D n) (Real.log r.1)| +
              (σ ^ 2 / (2 * r.1 ^ 2)) * |deriv (deriv (logCutoff1D n)) (Real.log r.1)| := by
              rw [abs_mul, abs_mul,
                abs_of_nonneg (show 0 ≤ σ ^ 2 / (2 * r.1 ^ 2) by positivity)]
          _ ≤ (|μ| + |a| * r.1 ^ 2) * M₁ + (σ ^ 2 / 2) * M₂ :=
              add_le_add (mul_le_mul hma h1 (abs_nonneg _) (by positivity))
                (mul_le_mul hs2 h2 (abs_nonneg _) (by positivity))
          _ ≤ c_out * h_rad r := by
              dsimp only [c_out, h_rad]
              have hnn1 : 0 ≤ M₁ * (σ ^ 2 / 2) := by positivity
              have hnn2 : 0 ≤ M₂ * (|μ| + |a| * r.1 ^ 2) := by positivity
              linarith)
    refine hle.trans_eq ?_
    dsimp only [c_in, c_out]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  · have h1 : Tendsto (fun n : ℕ ↦
        ((|μ| + |a|) * M₁ + σ ^ 2 / 2 * M₂) * K₀ * (1 / ((n : ℝ) + 1)) +
          (M₁ + M₂) * ∫ r in {r : Set.Ioi (0 : ℝ) | (n : ℝ) + 1 ≤ Real.log r.1},
            h_rad r ∂(radialMeasure μ a σ)) atTop (𝓝 0) := by
      simpa using (hN_inv.const_mul (((|μ| + |a|) * M₁ + σ ^ 2 / 2 * M₂) * K₀)).add
        (houter_tendsto.const_mul (M₁ + M₂))
    exact h1.congr fun n ↦ by ring
  · let F : ℝ → ℝ := fun r ↦ (σ ^ 2 / (2 * r ^ 2)) * (deriv (logCutoff1D n) (Real.log r)) ^ 2
    have hEq : (∫ p, bilinearCarreDuChamp (hopfGenerator μ a b σ)
          (hopfRadialCutoff n) (hopfRadialCutoff n) p ∂μ_bar) = ∫ p, F p.1.1 ∂μ_bar :=
      integral_congr_ae (ae_of_all _ fun p ↦ (hopfGenerator_hopfRadialCutoff_eq μ a b σ n p).2)
    rw [hEq]
    have h1D_c2 : ContDiff ℝ 2 (logCutoff1D n) := (logCutoff1D_contDiff n).of_le (by simp)
    have hF_cont : ContinuousOn F (Set.Ioi (0 : ℝ)) := by
      have hd1_c : ContinuousOn (fun r : ℝ ↦ deriv (logCutoff1D n) (Real.log r))
          (Set.Ioi (0 : ℝ)) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp h1D_c2).2.2.continuous.comp_continuousOn
          (Real.continuousOn_log.mono fun _ (h : 0 < _) ↦ h.ne')
      have hden_c : ContinuousOn (fun r : ℝ ↦ (2 : ℝ) * r ^ 2) (Set.Ioi (0 : ℝ)) :=
        continuousOn_const.mul (continuousOn_pow 2)
      exact (continuousOn_const.div hden_c
        fun r (hr : 0 < r) ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hr.ne')).mul (hd1_c.pow 2)
    let c_in : ℝ := ((σ ^ 2 / 2) * M₁ ^ 2) / ((n : ℝ) + 1) ^ 2
    let c_out : ℝ := M₁ ^ 2
    have hle := hdecomp n F c_in c_out hF_cont (fun r hr ↦ by dsimp only [F]; positivity)
      (by positivity) (by positivity)
      (fun r _ hr ↦ by
        obtain ⟨h1, _⟩ := hM_zero n (Real.log r) hr; dsimp only [F]; rw [h1]; simp)
      (fun r hr0 _ hle ↦ by
        have hlog0 : Real.log r ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        obtain ⟨h1, _⟩ := hM_neg n (Real.log r) hlog0
        have hsq : (deriv (logCutoff1D n) (Real.log r)) ^ 2 ≤ M₁ ^ 2 / ((n : ℝ) + 1) ^ 2 := by
          rw [← sq_abs (deriv (logCutoff1D n) (Real.log r)), ← div_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc F r = (σ ^ 2 / (2 * r ^ 2)) * (deriv (logCutoff1D n) (Real.log r)) ^ 2 := rfl
          _ ≤ (σ ^ 2 / (2 * r ^ 2)) * (M₁ ^ 2 / ((n : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = c_in / r ^ 2 := by dsimp only [c_in]; ring)
      (fun r hr ↦ by
        have hlog0 : 0 ≤ Real.log r.1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hr1 : 1 ≤ r.1 := by
          have := Real.exp_le_exp.mpr hlog0; rwa [Real.exp_log r.2, Real.exp_zero] at this
        have hr2_ge : 1 ≤ r.1 ^ 2 := by nlinarith
        obtain ⟨h1, _⟩ := hM_pos n (Real.log r.1) hlog0
        have hsq : (deriv (logCutoff1D n) (Real.log r.1)) ^ 2 ≤ M₁ ^ 2 := by
          rw [← sq_abs (deriv (logCutoff1D n) (Real.log r.1))]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hs2 : σ ^ 2 / (2 * r.1 ^ 2) ≤ σ ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg σ) zero_lt_two (by linarith)
        calc F r.1 ≤ (σ ^ 2 / 2) * M₁ ^ 2 :=
              mul_le_mul hs2 hsq (sq_nonneg _) (by positivity)
          _ ≤ c_out * h_rad r := by
              dsimp only [c_out, h_rad]
              have hnn : 0 ≤ M₁ ^ 2 * (|μ| + |a| * r.1 ^ 2) := by positivity
              linarith)
    refine hle.trans_eq ?_
    dsimp only [c_in, c_out]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  · have h1 : Tendsto (fun n : ℕ ↦
        ((σ ^ 2 / 2) * M₁ ^ 2 * K₀) * (1 / ((n : ℝ) + 1)) +
          M₁ ^ 2 * ∫ r in {r : Set.Ioi (0 : ℝ) | (n : ℝ) + 1 ≤ Real.log r.1},
            h_rad r ∂(radialMeasure μ a σ)) atTop (𝓝 0) := by
      simpa using (hN_inv.const_mul ((σ ^ 2 / 2) * M₁ ^ 2 * K₀)).add
        (houter_tendsto.const_mul (M₁ ^ 2))
    exact h1.congr fun n ↦ by ring

/-! ### Part 2: Descending periodic densities and global 2D uniqueness -/

private def descendPeriodic (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  h !₂[Real.log p.1.1, Quotient.out p.2]

private lemma descendPeriodic_iso2 {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hper : ∀ x, h (x + EuclideanSpace.single (1 : Fin 2) Real.pi) = h x)
    (x : EuclideanSpace ℝ (Fin 2)) :
    descendPeriodic h (iso2 x) = h x := by
  dsimp only [descendPeriodic]
  rw [iso2_fst, iso2_snd, Real.log_exp]
  have hmod : ((Quotient.out (x 1 : AddCircle Real.pi) : ℝ) : AddCircle Real.pi) =
      (x 1 : AddCircle Real.pi) := QuotientAddGroup.out_eq' _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hmod
  obtain ⟨k, hk⟩ := hmod
  have hk' : (k : ℝ) * Real.pi = -(Quotient.out (x 1 : AddCircle Real.pi) : ℝ) + x 1 := by
    simpa [zsmul_eq_mul] using hk
  have hvec : !₂[x 0, (Quotient.out (x 1 : AddCircle Real.pi) : ℝ)] =
      x + ((-k : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi := by
    ext i; fin_cases i
    · simp
    · simp; linarith
  rw [hvec]
  have hper_z : ∀ (z : EuclideanSpace ℝ (Fin 2)) (m : ℤ),
      h (z + (m : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi) = h z := fun z m ↦ by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [show (((n : ℤ) + 1 : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi =
          ((n : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi +
            EuclideanSpace.single (1 : Fin 2) Real.pi by
        push_cast; rw [add_smul, one_smul], ← add_assoc, hper, ih]
    | pred n ih =>
      have hstep := hper (z + ((-(n : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi)
      rw [add_assoc, show ((-(n : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi +
          EuclideanSpace.single (1 : Fin 2) Real.pi =
          ((-(n : ℤ) : ℤ) : ℝ) • EuclideanSpace.single (1 : Fin 2) Real.pi by
        push_cast; rw [sub_smul, one_smul, sub_add_cancel]] at hstep
      exact hstep.symm.trans ih
  exact hper_z x (-k)

private lemma isHopfSmooth_descendPeriodic {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsm : ContDiff ℝ ∞ h) (hper : ∀ x, h (x + EuclideanSpace.single (1 : Fin 2) Real.pi) = h x) :
    IsHopfSmooth 2 (descendPeriodic h) := by
  rw [isHopfSmooth_iff]
  let g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ !₂[Real.log q.1, q.2]
  have hg_cd : ContDiffOn ℝ 2 g (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    rw [show g = fun q ↦ Real.log q.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        q.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from by ext q i; fin_cases i <;> simp [g]]
    exact ((Real.contDiffOn_log.comp contDiff_fst.contDiffOn
      fun q (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ) ↦ (hq.1 : 0 < q.1).ne').smul
        contDiffOn_const).add (contDiff_snd.contDiffOn.smul contDiffOn_const)
  refine ((hsm.of_le (by simp)).comp_contDiffOn hg_cd).congr fun q hq ↦ ?_
  have hr : 0 < q.1 := hq.1
  rw [dite_eq_left_of_eq_true (eq_true hr)]
  have hiso : iso2 (g q) = (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) := by
    ext
    · simp [iso2_def, g, Real.exp_log hr]
    · rfl
  rw [← hiso, descendPeriodic_iso2 hper]; rfl

private lemma continuous_bilinearCarreDuChamp_hopfGenerator (μ a b σ : ℝ)
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} (hF : IsHopfSmooth 2 F) :
    Continuous (bilinearCarreDuChamp (hopfGenerator μ a b σ) F F) := by
  rw [show bilinearCarreDuChamp (hopfGenerator μ a b σ) F F =
    fun p ↦ (σ ^ 2 / 2) * partialR F p * partialR F p +
      (σ ^ 2 / (2 * p.1.1 ^ 2)) * partialPsi F p * partialPsi F p from
    funext fun p ↦ bilinearCarreDuChamp_hopfGenerator μ a b σ hF hF p]
  have hden : Continuous (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ (2 : ℝ) * p.1.1 ^ 2) :=
    continuous_const.mul ((continuous_subtype_val.comp continuous_fst).pow 2)
  exact ((continuous_const.mul (hF.partialR (m := 1) (by norm_num)).continuous).mul
    (hF.partialR (m := 1) (by norm_num)).continuous).add
    (((continuous_const.div hden fun p ↦
        mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) (pow_ne_zero 2 (p.1.2 : 0 < p.1.1).ne')).mul
      (hF.partialPsi (m := 1) (by norm_num)).continuous).mul
      (hF.partialPsi (m := 1) (by norm_num)).continuous)

/-- **Global 2D uniqueness of the projective-polar invariant probability measure**: for `0 < σ` and
`0 < a ∨ a = 0 ∧ μ < 0`, `hopfGenerator μ a b σ` has at most one invariant probability
measure on `Set.Ioi (0 : ℝ) × AddCircle Real.pi`. -/
theorem eq_of_isHopfInvariantProbMeasure {μ a b σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0)
    {ν₁ ν₂ : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hν₁ : IsHopfInvariantProbMeasure μ a b σ ν₁)
    (hν₂ : IsHopfInvariantProbMeasure μ a b σ ν₂) : ν₁ = ν₂ := by
  have _ : IsProbabilityMeasure ν₁ := hν₁.isProbabilityMeasure
  have _ : IsProbabilityMeasure ν₂ := hν₂.isProbabilityMeasure
  obtain ⟨ρ₁, hρ₁_sm, hρ₁_pos, hρ₁_per, hν₁_eq⟩ :=
    exists_smooth_pos_density_of_isHopfInvariantProbMeasure hσ.ne' hν₁
  obtain ⟨ρ₂, hρ₂_sm, hρ₂_pos, hρ₂_per, hν₂_eq⟩ :=
    exists_smooth_pos_density_of_isHopfInvariantProbMeasure hσ.ne' hν₂
  let μ_bar : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi) :=
    ((1 / 2 : ℝ≥0∞) • ν₁) + ((1 / 2 : ℝ≥0∞) • ν₂)
  have hμ_bar_prob : IsProbabilityMeasure μ_bar := by
    constructor
    simp only [μ_bar, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hμ_bar_inv : IsHopfInvariantProbMeasure μ a b σ μ_bar := by
    refine ⟨hμ_bar_prob, fun φ hφ hsupp ↦ ?_⟩
    have hL_cont : Continuous (hopfGenerator μ a b σ φ) := hφ.continuous_hopfGenerator μ a b σ
    have hL_supp : HasCompactSupport (hopfGenerator μ a b σ φ) :=
      hasCompactSupport_hopfGenerator μ a b σ hsupp
    have hint1 : Integrable (hopfGenerator μ a b σ φ) ((1 / 2 : ℝ≥0∞) • ν₁) :=
      (hL_cont.integrable_of_hasCompactSupport hL_supp).smul_measure (by simp)
    have hint2 : Integrable (hopfGenerator μ a b σ φ) ((1 / 2 : ℝ≥0∞) • ν₂) :=
      (hL_cont.integrable_of_hasCompactSupport hL_supp).smul_measure (by simp)
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      hν₁.integral_hopfGenerator_eq_zero hφ hsupp, hν₂.integral_hopfGenerator_eq_zero hφ hsupp]
    simp
  let ρ_bar : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (ρ₁ x + ρ₂ x) / 2
  have hρ_bar_pos : ∀ x, 0 < ρ_bar x := fun x ↦ half_pos (add_pos (hρ₁_pos x) (hρ₂_pos x))
  let f_euclid : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ρ₁ x / ρ_bar x
  have hf_e_sm : ContDiff ℝ ∞ f_euclid :=
    hρ₁_sm.div ((hρ₁_sm.add hρ₂_sm).div_const 2) (fun x ↦ (hρ_bar_pos x).ne')
  have hf_e_per : ∀ x, f_euclid (x + EuclideanSpace.single (1 : Fin 2) Real.pi) = f_euclid x :=
    fun x ↦ by dsimp only [f_euclid, ρ_bar]; rw [hρ₁_per x, hρ₂_per x]
  let f : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := descendPeriodic f_euclid
  have hf_sm : IsHopfSmooth 2 f := isHopfSmooth_descendPeriodic hf_e_sm hf_e_per
  have hf_bounds : ∀ p, 0 ≤ f p ∧ f p ≤ 2 := fun p ↦ by
    dsimp only [f, descendPeriodic, f_euclid]
    set x : EuclideanSpace ℝ (Fin 2) := !₂[Real.log p.1.1, Quotient.out p.2]
    refine ⟨div_nonneg (hρ₁_pos x).le (hρ_bar_pos x).le, ?_⟩
    rw [div_le_iff₀ (hρ_bar_pos x)]; dsimp only [ρ_bar]; linarith [hρ₂_pos x]
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ∈ Set.Ico 0 Real.pi}
  have hν₁_wd : ν₁ = μ_bar.withDensity (fun p ↦ ENNReal.ofReal (f p)) := by
    have hμ_bar_strip : μ_bar = Measure.map iso2
        ((volume.restrict S₀).withDensity (fun x ↦ ENNReal.ofReal (ρ_bar x))) := by
      ext A hA
      simp only [μ_bar, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hν₁_eq, hν₂_eq, Measure.map_apply continuous_iso2.measurable hA,
        Measure.map_apply continuous_iso2.measurable hA,
        Measure.map_apply continuous_iso2.measurable hA,
        withDensity_apply _ (continuous_iso2.measurable hA),
        withDensity_apply _ (continuous_iso2.measurable hA),
        withDensity_apply _ (continuous_iso2.measurable hA),
        ← lintegral_const_mul _ hρ₁_sm.continuous.measurable.ennreal_ofReal,
        ← lintegral_const_mul _ hρ₂_sm.continuous.measurable.ennreal_ofReal,
        ← lintegral_add_left (hρ₁_sm.continuous.measurable.ennreal_ofReal.const_mul _)]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [ρ_bar]
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; simp
      rw [show (ρ₁ x + ρ₂ x) / 2 = (1 / 2 : ℝ) * ρ₁ x + (1 / 2 : ℝ) * ρ₂ x by ring,
        ENNReal.ofReal_add (by linarith [hρ₁_pos x]) (by linarith [hρ₂_pos x]),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), hhalf]
    have hρ_bar_m : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (ρ_bar x)) :=
      ((hρ₁_sm.continuous.add hρ₂_sm.continuous).div_const 2).measurable.ennreal_ofReal
    ext A hA
    rw [hν₁_eq, hμ_bar_strip, withDensity_apply _ hA,
      Measure.map_apply continuous_iso2.measurable hA,
      withDensity_apply _ (continuous_iso2.measurable hA),
      setLIntegral_map hA hf_sm.continuous.measurable.ennreal_ofReal continuous_iso2.measurable]
    have hrhs := setLIntegral_withDensity_eq_setLIntegral_mul (volume.restrict S₀) hρ_bar_m
      (hf_sm.continuous.measurable.ennreal_ofReal.comp continuous_iso2.measurable)
      (continuous_iso2.measurable hA)
    change ∫⁻ a in iso2 ⁻¹' A, ENNReal.ofReal (ρ₁ a) ∂volume.restrict S₀ =
      ∫⁻ x in iso2 ⁻¹' A, ((fun p ↦ ENNReal.ofReal (f p)) ∘ iso2) x
        ∂(volume.restrict S₀).withDensity (fun x ↦ ENNReal.ofReal (ρ_bar x))
    rw [hrhs]
    refine setLIntegral_congr_fun (continuous_iso2.measurable hA) fun x _ ↦ ?_
    change ENNReal.ofReal (ρ₁ x) = ENNReal.ofReal (ρ_bar x) * ENNReal.ofReal (f (iso2 x))
    dsimp only [f]
    rw [descendPeriodic_iso2 hf_e_per x, ← ENNReal.ofReal_mul (hρ_bar_pos x).le]
    dsimp only [f_euclid]; rw [mul_div_cancel₀ _ (hρ_bar_pos x).ne']
  obtain ⟨hLχ_lim, hΓχ_lim⟩ := hopfRadialCutoff_tendsto_zero hσ ha hμ_bar_inv
  have hΓf_cont := continuous_bilinearCarreDuChamp_hopfGenerator μ a b σ hf_sm
  have hΓf_zero : Integrable (bilinearCarreDuChamp (hopfGenerator μ a b σ) f f) μ_bar ∧
      ∫ p, bilinearCarreDuChamp (hopfGenerator μ a b σ) f f p ∂μ_bar = 0 := by
    refine integral_carreDuChamp_eq_zero_of_withDensity_cutoff (M := 2) (χ := hopfRadialCutoff)
      hf_sm.continuous.measurable (fun p ↦ (hf_bounds p).1) (fun p ↦ (hf_bounds p).2)
      (fun n p ↦ logCutoff1D_bounds n (Real.log p.1.1))
      (fun p ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_gt |Real.log p.1.1|
        filter_upwards [eventually_ge_atTop N] with n hn
        have hle : |Real.log p.1.1| ≤ (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [abs_le] at hle; exact (logCutoff1D_eq_one hle.1 hle.2).symm))
      (fun n p ↦ neg_half_sq_add_mul_diffusion_eq (isDiffusionOperatorOn_hopfGenerator μ a b σ)
        (fun _ _ h1 h2 ↦ h1.add h2) (fun _ h1 ↦ h1.neg) (fun _ _ h1 h2 ↦ h1.mul h2)
        (fun _ _ h1 h2 ↦ hopfGenerator_add μ a b σ h1 h2 p)
        (isHopfSmooth_hopfRadialCutoff n) hf_sm)
      (fun n ↦ ((((isHopfSmooth_hopfRadialCutoff n).mul hf_sm).mul
          ((isHopfSmooth_hopfRadialCutoff n).mul hf_sm)).continuous_hopfGenerator
            μ a b σ).integrable_of_hasCompactSupport
        (hasCompactSupport_hopfGenerator μ a b σ
          (((hasCompactSupport_hopfRadialCutoff n).mul_right).mul_right)))
      (fun n ↦ hμ_bar_inv.integral_hopfGenerator_eq_zero
        (((isHopfSmooth_hopfRadialCutoff n).mul hf_sm).mul
          ((isHopfSmooth_hopfRadialCutoff n).mul hf_sm))
        (((hasCompactSupport_hopfRadialCutoff n).mul_right).mul_right))
      (fun n ↦ by
        rw [← hν₁_wd]
        exact (((isHopfSmooth_hopfRadialCutoff n).mul
          ((isHopfSmooth_hopfRadialCutoff n).mul hf_sm)).continuous_hopfGenerator
            μ a b σ).integrable_of_hasCompactSupport
          (hasCompactSupport_hopfGenerator μ a b σ
            ((hasCompactSupport_hopfRadialCutoff n).mul_right)))
      (fun n ↦ by
        rw [← hν₁_wd]
        exact hν₁.integral_hopfGenerator_eq_zero
          ((isHopfSmooth_hopfRadialCutoff n).mul ((isHopfSmooth_hopfRadialCutoff n).mul hf_sm))
          ((hasCompactSupport_hopfRadialCutoff n).mul_right))
      (fun n ↦ ((isHopfSmooth_hopfRadialCutoff n).continuous_hopfGenerator
          μ a b σ).integrable_of_hasCompactSupport
        (hasCompactSupport_hopfGenerator μ a b σ (hasCompactSupport_hopfRadialCutoff n)))
      (fun n ↦ (continuous_bilinearCarreDuChamp_hopfGenerator μ a b σ
          (isHopfSmooth_hopfRadialCutoff n)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_hopfRadialCutoff n)
          fun p hp ↦ by
            by_contra hnot
            have h0 : ∀ w ∈ (tsupport (hopfRadialCutoff n))ᶜ, hopfRadialCutoff n w = 0 :=
              fun _ hw ↦ image_eq_zero_of_notMem_tsupport hw
            have hevR : (fun r : ℝ ↦ if hr : 0 < r then hopfRadialCutoff n (⟨r, hr⟩, p.2) else 0)
                =ᶠ[𝓝 p.1.1] fun _ ↦ 0 := by
              have hmem : {r : Set.Ioi (0 : ℝ) | (r, p.2) ∈ (tsupport (hopfRadialCutoff n))ᶜ} ∈
                  𝓝 p.1 :=
                ((isClosed_tsupport _).isOpen_compl.preimage
                  (continuous_id.prodMk continuous_const)).mem_nhds hnot
              rw [nhds_subtype_eq_comap] at hmem; obtain ⟨V, hV_nhds, hV_sub⟩ := hmem
              filter_upwards [Filter.inter_mem (isOpen_Ioi.mem_nhds p.1.2) hV_nhds] with
                r ⟨hr0, hrV⟩
              have hr' : 0 < r := hr0
              rw [dite_eq_left_of_eq_true (eq_true hr')]; exact h0 _ (hV_sub hrV)
            have hpPsi : partialPsi (hopfRadialCutoff n) p = 0 :=
              partialPsi_fst_comp (fun r ↦ logCutoff1D n (Real.log r)) p
            exact Function.mem_support.mp hp (by
              rw [bilinearCarreDuChamp_hopfGenerator μ a b σ (isHopfSmooth_hopfRadialCutoff n)
                (isHopfSmooth_hopfRadialCutoff n) p,
                show partialR _ p = 0 by rw [partialR_def, hevR.deriv_eq, deriv_const], hpPsi]
              ring)))
      (fun p ↦ bilinearCarreDuChamp_hopfGenerator_self_nonneg μ a b σ hf_sm p)
      (fun n p ↦ bilinearCarreDuChamp_hopfGenerator_self_nonneg μ a b σ
        (isHopfSmooth_hopfRadialCutoff n) p)
      hΓf_cont.aestronglyMeasurable hLχ_lim hΓχ_lim
  have hopen_bar : μ_bar.IsOpenPosMeasure :=
    isOpenPosMeasure_of_isHopfInvariantProbMeasure hσ.ne' hμ_bar_inv
  have hΓf_eq_zero : ∀ p, bilinearCarreDuChamp (hopfGenerator μ a b σ) f f p = 0 := by
    have hae0 : bilinearCarreDuChamp (hopfGenerator μ a b σ) f f =ᵐ[μ_bar] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun p ↦ bilinearCarreDuChamp_hopfGenerator_self_nonneg
        μ a b σ hf_sm p) hΓf_zero.1).mp hΓf_zero.2
    exact fun p ↦ congrFun (Measure.eq_of_ae_eq hae0 hΓf_cont continuous_const) p
  have hf_const : ∀ p q : Set.Ioi (0 : ℝ) × AddCircle Real.pi, f p = f q := by
    have hgrad0 : ∀ p, partialR f p = 0 ∧ partialPsi f p = 0 := fun p ↦ by
      have h0 := hΓf_eq_zero p
      rw [bilinearCarreDuChamp_hopfGenerator μ a b σ hf_sm hf_sm p] at h0
      have h1 : 0 < σ ^ 2 / 2 := by positivity
      have hr : 0 < p.1.1 := p.1.2
      have h2 : 0 < σ ^ 2 / (2 * p.1.1 ^ 2) := by positivity
      have hsum : (σ ^ 2 / 2) * (partialR f p) ^ 2 +
          (σ ^ 2 / (2 * p.1.1 ^ 2)) * (partialPsi f p) ^ 2 = 0 := by linarith
      have hr0 : (partialR f p) ^ 2 = 0 := by
        nlinarith [sq_nonneg (partialR f p), sq_nonneg (partialPsi f p)]
      have hp0 : (partialPsi f p) ^ 2 = 0 := by
        nlinarith [sq_nonneg (partialR f p), sq_nonneg (partialPsi f p)]
      exact ⟨sq_eq_zero_iff.mp hr0, sq_eq_zero_iff.mp hp0⟩
    have hconst_r : ∀ (ψ : AddCircle Real.pi) (r₁ r₂ : Set.Ioi (0 : ℝ)),
        f (r₁, ψ) = f (r₂, ψ) := fun ψ r₁ r₂ ↦ by
      induction ψ using Quotient.inductionOn' with
      | h θ =>
        let ψ₀ : AddCircle Real.pi := (θ : AddCircle Real.pi)
        let g : ℝ → ℝ := fun u ↦ f (⟨Real.exp u, Real.exp_pos u⟩, ψ₀)
        have hg_diff : Differentiable ℝ g := fun u ↦ by
          have hcomp : ContDiffAt ℝ 2 (fun v : ℝ ↦ f (⟨Real.exp v, Real.exp_pos v⟩, ψ₀)) u := by
            have := (isHopfSmooth_iff 2 f).mp hf_sm (Real.exp u, θ) ⟨Real.exp_pos u, trivial⟩
            have hcd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦
                if hr : 0 < q.1 then f (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0)
                (Real.exp u, θ) :=
              this.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨Real.exp_pos u, trivial⟩)
            have hmap : ContDiffAt ℝ 2 (fun v : ℝ ↦ (Real.exp v, θ)) u :=
              Real.contDiff_exp.contDiffAt.prodMk contDiffAt_const
            refine (hcd.comp u hmap).congr_of_eventuallyEq (.of_forall fun v ↦ ?_)
            change f (⟨Real.exp v, Real.exp_pos v⟩, ψ₀) =
              if hr : 0 < Real.exp v then f (⟨Real.exp v, hr⟩, ψ₀) else 0
            rw [dite_eq_left_of_eq_true (eq_true (Real.exp_pos v))]
          exact hcomp.differentiableAt (by norm_num)
        have hg_deriv : ∀ u, deriv g u = 0 := fun u ↦ by
          have hcd_r : DifferentiableAt ℝ
              (fun r : ℝ ↦ if hr : 0 < r then f (⟨r, hr⟩, ψ₀) else 0) (Real.exp u) := by
            have := (isHopfSmooth_iff 2 f).mp hf_sm (Real.exp u, θ) ⟨Real.exp_pos u, trivial⟩
            have hcd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦
                if hr : 0 < q.1 then f (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0)
                (Real.exp u, θ) :=
              this.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨Real.exp_pos u, trivial⟩)
            have hmap : ContDiffAt ℝ 2 (fun r : ℝ ↦ (r, θ)) (Real.exp u) :=
              contDiffAt_id.prodMk contDiffAt_const
            exact (hcd.comp (Real.exp u) hmap).differentiableAt (by norm_num)
          have hhd := hcd_r.hasDerivAt.comp u (Real.hasDerivAt_exp u)
          have heq : (fun v : ℝ ↦ if hr : 0 < Real.exp v then
              f (⟨Real.exp v, hr⟩, ψ₀) else 0) = g :=
            funext fun v ↦ dite_eq_left_of_eq_true (eq_true (Real.exp_pos v))
          rw [show deriv g u = deriv (fun r : ℝ ↦ if hr : 0 < r then f (⟨r, hr⟩, ψ₀) else 0)
              (Real.exp u) * Real.exp u from by
            have := hhd.deriv; rwa [show ((fun r : ℝ ↦ if hr : 0 < r then f (⟨r, hr⟩, ψ₀) else 0) ∘
              Real.exp) = g from heq] at this]
          have hpR : deriv (fun r : ℝ ↦ if hr : 0 < r then f (⟨r, hr⟩, ψ₀) else 0)
              (Real.exp u) = 0 :=
            (partialR_def f (⟨Real.exp u, Real.exp_pos u⟩, ψ₀)).symm.trans (hgrad0 _).1
          rw [hpR, zero_mul]
        have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv (Real.log r₁.1) (Real.log r₂.1)
        have heq1 : (⟨Real.exp (Real.log r₁.1), Real.exp_pos _⟩ : Set.Ioi (0 : ℝ)) = r₁ :=
          Subtype.ext (Real.exp_log r₁.2)
        have heq2 : (⟨Real.exp (Real.log r₂.1), Real.exp_pos _⟩ : Set.Ioi (0 : ℝ)) = r₂ :=
          Subtype.ext (Real.exp_log r₂.2)
        dsimp only [g] at hconst; rw [heq1, heq2] at hconst; exact hconst
    have hconst_psi : ∀ (r : Set.Ioi (0 : ℝ)) (ψ₁ ψ₂ : AddCircle Real.pi),
        f (r, ψ₁) = f (r, ψ₂) := fun r ψ₁ ψ₂ ↦ by
      induction ψ₁ using Quotient.inductionOn' with
      | h θ₁ =>
        induction ψ₂ using Quotient.inductionOn' with
        | h θ₂ =>
          let h : ℝ → ℝ := fun θ ↦ f (r, (θ : AddCircle Real.pi))
          have hh_diff : Differentiable ℝ h := fun θ ↦ by
            have := (isHopfSmooth_iff 2 f).mp hf_sm (r.1, θ) ⟨r.2, trivial⟩
            have hcd := this.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨r.2, trivial⟩)
            have hmap : ContDiffAt ℝ 2 (fun t : ℝ ↦ (r.1, t)) θ :=
              contDiffAt_const.prodMk contDiffAt_id
            refine ((hcd.comp θ hmap).differentiableAt (by norm_num)).congr_of_eventuallyEq
              (.of_forall fun t ↦ ?_)
            have hr0 : 0 < r.1 := r.2
            change f (r, (t : AddCircle Real.pi)) =
              if hr : 0 < r.1 then f (⟨r.1, hr⟩, (t : AddCircle Real.pi)) else 0
            rw [dite_eq_left_of_eq_true (eq_true hr0)]
          have hh_deriv : ∀ θ, deriv h θ = 0 := fun θ ↦
            (partialPsi_mk f r θ).symm.trans (hgrad0 (r, (θ : AddCircle Real.pi))).2
          exact is_const_of_deriv_eq_zero hh_diff hh_deriv θ₁ θ₂
    intro p q; exact (hconst_r p.2 p.1 q.1).trans (hconst_psi q.1 p.2 q.2)
  let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (⟨1, zero_lt_one⟩, (0 : AddCircle Real.pi))
  have hf_eq_one : ∀ p, f p = 1 := by
    have hc : ENNReal.ofReal (f p₀) = 1 := by
      have h1 : ν₁ Set.univ = 1 := measure_univ
      rw [hν₁_wd, withDensity_apply _ MeasurableSet.univ,
        show (fun p ↦ ENNReal.ofReal (f p)) = fun _ ↦ ENNReal.ofReal (f p₀) from
          funext fun p ↦ congrArg ENNReal.ofReal (hf_const p p₀),
        setLIntegral_const, measure_univ, mul_one] at h1
      exact h1
    have hfp0 : f p₀ = 1 := by
      have := congrArg ENNReal.toReal hc
      rw [ENNReal.toReal_ofReal (hf_bounds p₀).1, ENNReal.toReal_one] at this; exact this
    intro p; exact (hf_const p p₀).trans hfp0
  have hν₁_bar : ν₁ = μ_bar := by
    rw [hν₁_wd, show (fun p ↦ ENNReal.ofReal (f p)) =
        (1 : (Set.Ioi (0 : ℝ) × AddCircle Real.pi) → ℝ≥0∞) from
      funext fun p ↦ by rw [hf_eq_one p, ENNReal.ofReal_one]; rfl, withDensity_one]
  ext A hA
  have heq : ν₁ A = (1 / 2 : ℝ≥0∞) * ν₁ A + (1 / 2 : ℝ≥0∞) * ν₂ A := by
    simpa only [μ_bar, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using congrArg (fun m : Measure _ ↦ m A) hν₁_bar
  have hfin1 : ν₁ A ≠ ⊤ := measure_ne_top ν₁ A
  have hfin2 : ν₂ A ≠ ⊤ := measure_ne_top ν₂ A
  have hr := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hfin1)
      (ENNReal.mul_ne_top (by norm_num) hfin2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num] at hr
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp (by linarith)

/-- **Existence and uniqueness of the 2D projective-polar invariant probability measure**: for all
`0 < σ` and `0 < a ∨ a = 0 ∧ μ < 0`, `hopfGenerator μ a b σ` admits a unique invariant
probability measure on `Set.Ioi (0 : ℝ) × AddCircle Real.pi`. -/
theorem existsUnique_isHopfInvariantProbMeasure {μ a b σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    ∃! ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi), IsHopfInvariantProbMeasure μ a b σ ν := by
  obtain ⟨ν, hν⟩ := exists_isHopfInvariantProbMeasure hσ ha
  exact ⟨ν, hν, fun ν' hν' ↦ eq_of_isHopfInvariantProbMeasure hσ ha hν' hν⟩

end Papers.arxiv_2312_03962

end
