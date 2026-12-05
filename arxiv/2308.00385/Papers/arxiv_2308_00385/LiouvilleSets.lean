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
public import Papers.arxiv_2308_00385.LagrangeInterpolation

import PaperLib.Analysis.SeipSamplingInterpolation.PlanarLattice
import PaperLib.Analysis.SeipSamplingInterpolation.SeipWallstenNecessity
import PaperLib.Analysis.SeipSamplingInterpolation.SeipWallstenSufficiency
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Papers.arxiv_2308_00385.DeterministicPhaseRetrieval
import Papers.arxiv_2308_00385.PerelomovCritical

/-!
# Liouville Sets in Bargmann–Fock Space, Sampling Inclusion, and Lattice Characterization

This module establishes the Bargmann–Fock Liouville property for separated sequences uniformly
close to `Λ_β` (`β > α`), deduces that every set containing a set of stable sampling is a Liouville
set, characterizes lattice Liouville sets by the strict Nyquist inequality `s(Λ) < π / α`, proves
the strict two-step hierarchy `𝒮_S ⊂ 𝒮_L ⊂ 𝒮_U` via critical lattices and the three-line
Phragmén–Lindelöf Liouville set of zero lower Beurling density, and records the classical
Whittaker–Iyer–Pfluger–Maitland unit-cell and half- and quarter-plane lattice Liouville corollaries
in Philipp Grohs, Lukas Liehr, and Martin Rathmair's *"Phase retrieval in Fock space and
perturbation of Liouville sets"* (`arXiv:2308.00385`, DOI `10.4171/rmi/1517`), under standard Lean
axioms.

## Main declarations

- Uniform closeness to `Λ_β` implies Fock Liouville:
  `isFockLiouvilleSet_of_isDeltaUniformlyClose`, `isFockLiouvilleSet_of_isUniformlyClose`,
  `isFockLiouvilleSet_gaussianIntegers`, `isFockLiouvilleSet_maitland_box`.
- Stable sampling sets and lattice Liouville characterization:
  `isFockLiouvilleSet_of_isSamplingSet`, `isFockLiouvilleSet_of_contains_isSamplingSet`,
  `isFockLiouvilleSet_lattice_iff`, `isFockLiouvilleSet_realMatrixLattice_iff`,
  `isFockLiouvilleSet_lattice_iff_density`, `isFockHalfLiouvilleSet_rectLattice_upperHalf`,
  `isFockQuarterLiouvilleSet_rectLattice_firstQuadrant`.
- Three-line Phragmén–Lindelöf Liouville set and strict hierarchy `𝒮_S ⊂ 𝒮_L ⊂ 𝒮_U`:
  `threeLineSet`, `isFockLiouvilleSet_threeLineSet`,
  `minDiskCount_subset_threeLineSet_eq_zero`,
  `lowerBeurlingDensity_subset_threeLineSet_eq_zero`,
  `not_isSamplingSet_of_subset_threeLineSet`,
  `stableSamplingSupersets`, `fockLiouvilleSets`, `fockUniquenessSets`,
  `stableSamplingSupersets_ssubset_fockLiouvilleSets`,
  `fockLiouvilleSets_ssubset_fockUniquenessSets`,
  `stableSamplingSupersets_ssubset_liouville_ssubset_uniqueness`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 2.3 (`main.tex:273-285`, `\label{thm:Main2}`, `\label{thm:Main3}`):
  `stableSamplingSupersets_ssubset_liouville_ssubset_uniqueness`,
  `isFockLiouvilleSet_lattice_iff`, `isFockLiouvilleSet_realMatrixLattice_iff`,
  `isFockLiouvilleSet_lattice_iff_density`.
- Section 4.2 (`main.tex:536-660`, `\label{thm:uc_implies_liouville}`,
  `\label{cor:stable_sampling}`, proofs of `\ref{thm:Main3}` and `\ref{thm:Main2}`):
  `isFockLiouvilleSet_of_isDeltaUniformlyClose`, `isFockLiouvilleSet_of_isUniformlyClose`,
  `isFockLiouvilleSet_of_isSamplingSet`, `isFockLiouvilleSet_of_contains_isSamplingSet`,
  `threeLineSet`, `isFockLiouvilleSet_threeLineSet`,
  `not_isSamplingSet_of_subset_threeLineSet`.
- Section 4.3 (`main.tex:684-687`, Whittaker–Iyer–Pfluger–Maitland comparison):
  `isFockLiouvilleSet_gaussianIntegers`, `isFockLiouvilleSet_maitland_box`.
- Section 6.3 (`main.tex:1322-1327`, half-plane and first-quadrant lattice examples):
  `isFockHalfLiouvilleSet_rectLattice_upperHalf`,
  `isFockQuarterLiouvilleSet_rectLattice_firstQuadrant`.

-/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Separated Uniformly Close Perturbations of `Λ_β` Are Liouville Sets -/

private lemma exists_bound_mul_log_sub_sq {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∃ B > 0, ∀ r : ℝ, 0 ≤ r → c * r * Real.log r - (β / 2) * r ^ 2 ≤ B - r := by
  obtain ⟨D, hD, habs⟩ := Complex.absorb_linear_log_into_sq hc.le (by positivity : 0 < β / 4)
  refine ⟨D + 1 / β + 1, by positivity, fun r hr ↦ ?_⟩
  have hsq : 0 ≤ (β / 4) * (r - 2 / β) ^ 2 := by positivity
  have hr_le : r ≤ (β / 4) * r ^ 2 + 1 / β := by
    have hid : (β / 4) * r ^ 2 + 1 / β - r = (β / 4) * (r - 2 / β) ^ 2 := by
      field_simp [hβ.ne']; ring
    linarith
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [mul_zero, Real.log_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    linarith [hD, div_pos one_pos hβ]
  · have hlog_le : c * r * Real.log r ≤ c * (1 + r) * Real.log (2 + r) := by
      have h1 := mul_le_mul_of_nonneg_left
        (Real.log_le_log hr_pos (by linarith : r ≤ 2 + r)) (mul_nonneg hc.le hr_pos.le)
      have h2 := mul_le_mul_of_nonneg_right (by linarith [hc.le] : c * r ≤ c * (1 + r))
        (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + r))
      exact h1.trans h2
    linarith [habs r hr]

private lemma summable_exp_sub_norm_squareLatticeSeq {β C₀ : ℝ} (hβ : 0 < β) :
    Summable (fun p : ℤ × ℤ ↦ Real.exp (C₀ - ‖squareLatticeSeq β p‖)) := by
  let a : ℝ := Real.sqrt (Real.pi / β)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
  let c : ℝ := a / 2
  have hc : 0 < c := half_pos ha
  have hq_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt
  let S₁ : ℝ := 2 * ∑' k : ℕ, (Real.exp (-c)) ^ k
  have hS₁_nn : 0 ≤ S₁ := mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity)
  have h1d : ∀ A : Finset ℤ, (∑ m ∈ A, Real.exp (-c * |(m : ℝ)|)) ≤ S₁ := fun A ↦ by
    let M : ℕ := A.sup Int.natAbs
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (M + 1))
      (g := Int.natAbs) (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hm)))]
    have hfib : ∀ k ∈ Finset.range (M + 1),
        (∑ m ∈ A with m.natAbs = k, Real.exp (-c * |(m : ℝ)|)) ≤ 2 * (Real.exp (-c)) ^ k :=
      fun k _ ↦ by
        have hsub : {m ∈ A | m.natAbs = k} ⊆ ({(k : ℤ), -(k : ℤ)} : Finset ℤ) := fun m hm ↦ by
          have hk : m.natAbs = k := (Finset.mem_filter.mp hm).2
          rcases Int.natAbs_eq m with h | h <;> rw [hk] at h <;> simp [h]
        have hval : ∀ m ∈ ({m ∈ A | m.natAbs = k} : Finset ℤ),
            Real.exp (-c * |(m : ℝ)|) = (Real.exp (-c)) ^ k := fun m hm ↦ by
          have hk : |(m : ℝ)| = (k : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, (Finset.mem_filter.mp hm).2,
              Int.cast_natCast]
          rw [hk, ← Real.exp_nat_mul]; congr 1; ring
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _))
          (by positivity)
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hgeom.sum_le_tsum _ (fun _ _ ↦ by positivity)) zero_le_two
  refine summable_of_sum_le (c := Real.exp C₀ * S₁ ^ 2) (fun _ ↦ (Real.exp_pos _).le) fun s ↦ ?_
  have hpt : ∀ p : ℤ × ℤ, Real.exp (C₀ - ‖squareLatticeSeq β p‖) ≤
      Real.exp C₀ * (Real.exp (-c * |(p.1 : ℝ)|) * Real.exp (-c * |(p.2 : ℝ)|)) := fun p ↦ by
    have hnorm : c * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) ≤ ‖squareLatticeSeq β p‖ := by
      rw [squareLatticeSeq_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      have hsq : ((|(p.1 : ℝ)| + |(p.2 : ℝ)|) / 2) ^ 2 ≤
          ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add]
        nlinarith [sq_nonneg (|(p.1 : ℝ)| - |(p.2 : ℝ)|), sq_abs (p.1 : ℝ), sq_abs (p.2 : ℝ)]
      have hle := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ (|(p.1 : ℝ)| + |(p.2 : ℝ)|) / 2)
        (norm_nonneg _)).mp hsq
      dsimp only [c]; nlinarith
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  let A₁ : Finset ℤ := s.image Prod.fst
  let A₂ : Finset ℤ := s.image Prod.snd
  have hsub : s ⊆ A₁ ×ˢ A₂ := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ s, Real.exp (C₀ - ‖squareLatticeSeq β p‖)
      ≤ ∑ p ∈ s, Real.exp C₀ * (Real.exp (-c * |(p.1 : ℝ)|) * Real.exp (-c * |(p.2 : ℝ)|)) :=
        Finset.sum_le_sum fun p _ ↦ hpt p
    _ = Real.exp C₀ * ∑ p ∈ s, Real.exp (-c * |(p.1 : ℝ)|) * Real.exp (-c * |(p.2 : ℝ)|) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp C₀ * ∑ p ∈ A₁ ×ˢ A₂,
          Real.exp (-c * |(p.1 : ℝ)|) * Real.exp (-c * |(p.2 : ℝ)|) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
          (Real.exp_pos _).le
    _ = Real.exp C₀ * ((∑ m ∈ A₁, Real.exp (-c * |(m : ℝ)|)) *
          (∑ n ∈ A₂, Real.exp (-c * |(n : ℝ)|))) := by
        rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ Real.exp C₀ * S₁ ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (h1d A₁) (h1d A₂) (Finset.sum_nonneg fun _ _ ↦ by positivity) hS₁_nn)
          (Real.exp_pos _).le

/-- Sequence-level Liouville theorem for separated perturbations of `Λ_β`: if `0 < α < β` and
`γ : ℤ × ℤ → ℂ` is injective, separated, and `Δ`-uniformly close to `squareLatticeSeq β`, then
`Set.range γ` is a Liouville set for `Complex.BargmannFockSpace α`. -/
theorem isFockLiouvilleSet_of_isDeltaUniformlyClose {α β Δ : ℝ} [hα : Fact (0 < α)]
    (hαβ : α < β) {γ : ℤ × ℤ → ℂ} (hγ : Function.Injective γ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (huc : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β)) :
    IsFockLiouvilleSet α (Set.range γ) := by
  have hα_pos : 0 < α := hα.out
  have hβ : 0 < β := hα_pos.trans hαβ
  obtain ⟨δ, hδ⟩ := id hsep
  have hΔ_nn : 0 ≤ Δ := (isDeltaUniformlyClose_iff.mp huc).1
  let Δ' : ℝ := Δ + Real.sqrt (Real.pi / β)
  have hΔ'_nn : 0 ≤ Δ' := by dsimp only [Δ']; positivity
  let ε : ℝ := (β - α) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hαε_pos : 0 < α + ε := add_pos hα_pos hε
  have : Fact (0 < α + ε) := ⟨hαε_pos⟩
  have hαε_lt : α + ε < β := by dsimp only [ε]; linarith
  obtain ⟨C, hC, c, hc, hderiv⟩ := exists_deriv_lowerBound_seipGeneratingFun hβ hΔ'_nn hδ.pos
  obtain ⟨B, _, hB⟩ := exists_bound_mul_log_sub_sq hβ hc
  have hsum_lam : Summable (fun p : ℤ × ℤ ↦ Real.exp (B + Δ' - ‖squareLatticeSeq β p‖)) :=
    summable_exp_sub_norm_squareLatticeSeq hβ
  let K : ℝ := ∑' p : ℤ × ℤ, Real.exp (B + Δ' - ‖squareLatticeSeq β p‖)
  have hK_nn : 0 ≤ K := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [isFockLiouvilleSet_iff]
  intro F ⟨M, hM⟩
  let L : ℝ := max M 0
  have hL_nn : 0 ≤ L := le_max_right M 0
  have hFL : ∀ z ∈ Set.range γ, ‖F z‖ ≤ L := fun z hz ↦ (hM z hz).trans (le_max_left M 0)
  have hoff : ∀ s : ℂ, s ∉ Set.range γ → ‖F s‖ ≤ L * K / C := fun s hs ↦ by
    obtain ⟨p_s, huc_s⟩ := exists_isDeltaUniformlyClose_sub_shift_seq hβ huc s
    let γ_s : ℤ × ℤ → ℂ := fun p ↦ γ (p + p_s) - s
    have hγ_s_inj : Function.Injective γ_s := fun p q h ↦
      add_right_cancel (hγ (sub_left_inj.mp h))
    have hrange_s : Set.range γ_s = (· - s) '' Set.range γ := by
      ext w; simp only [Set.mem_range, Set.mem_image, γ_s]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨γ (p + p_s), ⟨p + p_s, rfl⟩, hp⟩,
        fun ⟨_, ⟨q, rfl⟩, hw⟩ ↦ ⟨q - p_s, by simp [hw]⟩⟩
    have hδ_s : Metric.IsUniformlyDiscreteWith δ (Set.range γ_s) := by
      refine ⟨hδ.pos, fun x hx y hy hne ↦ ?_⟩
      rw [hrange_s] at hx hy
      rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
      rw [dist_eq_norm, show x₀ - s - (y₀ - s) = x₀ - y₀ by ring, ← dist_eq_norm]
      exact hδ.le_dist hx₀ hy₀ (fun h ↦ hne (by rw [h]))
    have hsep_s : Metric.IsUniformlyDiscrete (Set.range γ_s) := hδ_s.isUniformlyDiscrete
    have h0_notMem : (0 : ℂ) ∉ Set.range γ_s := by
      rw [hrange_s]; rintro ⟨w, hw, hw0⟩; exact hs (sub_eq_zero.mp hw0 ▸ hw)
    obtain ⟨F_s, hF_s⟩ := bargmannFock_shift_mem hε F s
    have hlag := lagrange_seipGeneratingFun_eq_tsum_of_notMem_range hαε_pos hαε_lt F_s
      hγ_s_inj hsep_s huc_s h0_notMem
    rw [hF_s 0, zero_add] at hlag
    let g_s := seipGeneratingFun β γ_s hsep_s
    have hg0_norm : ‖g_s 0‖ = ‖reindexedSeq γ_s hsep_s (0, 0)‖ :=
      norm_seipGeneratingFun_zero hβ hγ_s_inj hsep_s huc_s
    have hterm_bd : ∀ p : ℤ × ℤ,
        ‖F_s (γ_s p) * g_s 0 / (deriv g_s (γ_s p) * (0 - γ_s p))‖ ≤
          (L / C) * Real.exp (B + Δ' - ‖squareLatticeSeq β p‖) := fun p ↦ by
      have hγp_ne : γ_s p ≠ 0 := fun h0 ↦ h0_notMem ⟨p, h0⟩
      have hdist_le : ‖g_s 0‖ / ‖γ_s p‖ ≤ 1 := by
        rw [div_le_one (norm_pos_iff.mpr hγp_ne), hg0_norm]
        obtain ⟨q, hq⟩ : ∃ q, reindexedSeq γ_s hsep_s q = γ_s p := by
          have : γ_s p ∈ Set.range (reindexedSeq γ_s hsep_s) := by
            rw [range_reindexedSeq]; exact ⟨p, rfl⟩
          exact this
        rw [← hq]; exact norm_reindexedSeq_zero_le hsep_s q
      have hFs_le : ‖F_s (γ_s p)‖ ≤ L := by
        rw [hF_s (γ_s p), show γ_s p + s = γ (p + p_s) by dsimp [γ_s]; ring]
        exact hFL _ ⟨p + p_s, rfl⟩
      have hd_lo := hderiv hγ_s_inj hδ_s huc_s p
      have hd_pos : 0 < C * Real.exp (-c * ‖γ_s p‖ * Real.log ‖γ_s p‖) *
          Real.exp ((β / 2) * ‖γ_s p‖ ^ 2) := by positivity
      have hexp_inv : (Real.exp (-c * ‖γ_s p‖ * Real.log ‖γ_s p‖) *
          Real.exp ((β / 2) * ‖γ_s p‖ ^ 2))⁻¹ =
          Real.exp (c * ‖γ_s p‖ * Real.log ‖γ_s p‖ - (β / 2) * ‖γ_s p‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
      have hdisp_p : ‖squareLatticeSeq β p‖ - Δ' ≤ ‖γ_s p‖ := by
        have h1 : ‖γ_s p - squareLatticeSeq β p‖ ≤ Δ' := (isDeltaUniformlyClose_iff.mp huc_s).2 p
        have h2 := norm_sub_norm_le (squareLatticeSeq β p) (γ_s p)
        have h3 : ‖squareLatticeSeq β p - γ_s p‖ = ‖γ_s p - squareLatticeSeq β p‖ :=
          norm_sub_rev _ _
        linarith
      have hexp_le : Real.exp (c * ‖γ_s p‖ * Real.log ‖γ_s p‖ - (β / 2) * ‖γ_s p‖ ^ 2) ≤
          Real.exp (B + Δ' - ‖squareLatticeSeq β p‖) :=
        Real.exp_le_exp.mpr ((hB ‖γ_s p‖ (norm_nonneg _)).trans (by linarith))
      have hrew : ‖F_s (γ_s p) * g_s 0 / (deriv g_s (γ_s p) * (0 - γ_s p))‖ =
          ‖F_s (γ_s p)‖ * (‖g_s 0‖ / ‖γ_s p‖) / ‖deriv g_s (γ_s p)‖ := by
        rw [norm_div, norm_mul, norm_mul, zero_sub, norm_neg]; ring
      rw [hrew]
      calc ‖F_s (γ_s p)‖ * (‖g_s 0‖ / ‖γ_s p‖) / ‖deriv g_s (γ_s p)‖
          ≤ (L * 1) / (C * Real.exp (-c * ‖γ_s p‖ * Real.log ‖γ_s p‖) *
              Real.exp ((β / 2) * ‖γ_s p‖ ^ 2)) :=
            div_le_div₀ (mul_nonneg hL_nn zero_le_one)
              (mul_le_mul hFs_le hdist_le (by positivity) hL_nn) hd_pos hd_lo
        _ = (L / C) * Real.exp (c * ‖γ_s p‖ * Real.log ‖γ_s p‖ - (β / 2) * ‖γ_s p‖ ^ 2) := by
            rw [mul_one, div_eq_mul_inv, mul_assoc C, mul_inv, hexp_inv]; ring
        _ ≤ (L / C) * Real.exp (B + Δ' - ‖squareLatticeSeq β p‖) :=
            mul_le_mul_of_nonneg_left hexp_le (div_nonneg hL_nn hC.le)
    have hmaj : Summable (fun p : ℤ × ℤ ↦
        (L / C) * Real.exp (B + Δ' - ‖squareLatticeSeq β p‖)) := hsum_lam.mul_left (L / C)
    have hsum_fn : Summable (fun p : ℤ × ℤ ↦
        ‖F_s (γ_s p) * g_s 0 / (deriv g_s (γ_s p) * (0 - γ_s p))‖) :=
      hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
    rw [hlag]
    exact (norm_tsum_le_tsum_norm hsum_fn).trans
      ((hsum_fn.tsum_le_tsum hterm_bd hmaj).trans_eq (by rw [tsum_mul_left]; ring))
  let M_glob : ℝ := max L (L * K / C)
  have hglob : ∀ s : ℂ, ‖F s‖ ≤ M_glob := fun s ↦ by
    by_cases hs : s ∈ Set.range γ
    · exact (hFL s hs).trans (le_max_left _ _)
    · exact (hoff s hs).trans (le_max_right _ _)
  obtain ⟨c₀, hc₀⟩ := F.differentiable.exists_eq_const_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨M_glob, fun _ ⟨s, hs⟩ ↦ hs ▸ hglob s⟩)
  exact ⟨c₀, fun z ↦ congrFun hc₀ z⟩

/-- Set-level Liouville theorem for separated perturbations of `Λ_β`: if `0 < α < β` and `Γ ⊆ ℂ`
is separated and uniformly close to `squareLatticeSet β`, then `Γ` is a Liouville set for
`Complex.BargmannFockSpace α`. -/
theorem isFockLiouvilleSet_of_isUniformlyClose {α β : ℝ} [hα : Fact (0 < α)] (hαβ : α < β)
    {Γ : Set ℂ} (hsep : Metric.IsUniformlyDiscrete Γ)
    (huc : IsUniformlyClose Γ (squareLatticeSet β)) :
    IsFockLiouvilleSet α Γ := by
  have hβ : 0 < β := hα.out.trans hαβ
  rw [isUniformlyClose_iff, squareLatticeSet_def] at huc
  obtain ⟨ι, a, b, Δ, hΔ, hclose⟩ := huc
  let e_lat : ℤ × ℤ ≃ Set.range (squareLatticeSeq β) :=
    Equiv.ofInjective (squareLatticeSeq β) (squareLatticeSeq_injective hβ)
  let σ : ℤ × ℤ ≃ Γ := e_lat.trans (b.symm.trans a)
  let γ : ℤ × ℤ → ℂ := fun p ↦ (σ p : ℂ)
  have hγ_inj : Function.Injective γ := Subtype.val_injective.comp σ.injective
  have hrange : Set.range γ = Γ := by
    ext z; simp only [Set.mem_range, γ]
    exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ (σ p).2, fun hz ↦ ⟨σ.symm ⟨z, hz⟩, by simp⟩⟩
  have huc_seq : IsDeltaUniformlyClose Δ γ (squareLatticeSeq β) := by
    rw [isDeltaUniformlyClose_iff]; refine ⟨hΔ, fun p ↦ ?_⟩
    have hb : (b (b.symm (e_lat p)) : ℂ) = squareLatticeSeq β p := by
      rw [Equiv.apply_symm_apply]; simp [e_lat]
    simpa only [γ, σ, Equiv.trans_apply, hb] using hclose (b.symm (e_lat p))
  rw [← hrange]
  exact isFockLiouvilleSet_of_isDeltaUniformlyClose hαβ hγ_inj (hrange ▸ hsep) huc_seq

/-- Classical Whittaker–Iyer–Pfluger corollary: for `0 < α < π`, the Gaussian integer lattice
`ℤ + i ℤ = squareLatticeSet π` is a Liouville set for `Complex.BargmannFockSpace α`. -/
theorem isFockLiouvilleSet_gaussianIntegers {α : ℝ} [Fact (0 < α)] (hα : α < Real.pi) :
    IsFockLiouvilleSet α (Submodule.span ℤ ({(1 : ℂ), Complex.I} : Set ℂ) : Set ℂ) := by
  have hset : (Submodule.span ℤ ({(1 : ℂ), Complex.I} : Set ℂ) : Set ℂ) =
      Set.range (squareLatticeSeq Real.pi) := by
    ext z; rw [SetLike.mem_coe, Submodule.mem_span_pair]
    simp only [Set.mem_range, squareLatticeSeq_apply, div_self Real.pi_ne_zero, Real.sqrt_one,
      Complex.ofReal_one, one_mul, zsmul_eq_mul]
    exact ⟨fun ⟨m, n, h⟩ ↦ ⟨(m, n), by simpa [mul_comm _ Complex.I] using h⟩,
      fun ⟨⟨m, n⟩, h⟩ ↦ ⟨m, n, by simpa [mul_comm _ Complex.I] using h⟩⟩
  have hud : Metric.IsUniformlyDiscrete (Set.range (squareLatticeSeq Real.pi)) := by
    rw [← hset]
    exact Complex.isUniformlyDiscrete_span_int_pair
      (by simp : (starRingEnd ℂ (1 : ℂ) * Complex.I).im ≠ 0)
  have huc : IsDeltaUniformlyClose 0 (squareLatticeSeq Real.pi) (squareLatticeSeq Real.pi) :=
    isDeltaUniformlyClose_iff.mpr ⟨le_rfl, fun _ ↦ by simp⟩
  rw [hset]
  exact isFockLiouvilleSet_of_isDeltaUniformlyClose hα
    (squareLatticeSeq_injective Real.pi_pos) hud huc

/-- Classical Maitland unit-cell corollary: for `0 < α < π`, every injective separated sequence
`γ : ℤ × ℤ → ℂ` with `(γ (n, m)).re ∈ [n - 1, n]` and `(γ (n, m)).im ∈ [m - 1, m]` for all
`(n, m) ∈ ℤ × ℤ` forms a Liouville set for `Complex.BargmannFockSpace α`. -/
theorem isFockLiouvilleSet_maitland_box {α : ℝ} [Fact (0 < α)] (hα : α < Real.pi)
    {γ : ℤ × ℤ → ℂ} (hγ : Function.Injective γ)
    (hsep : Metric.IsUniformlyDiscrete (Set.range γ))
    (hbox : ∀ p : ℤ × ℤ, (p.1 : ℝ) - 1 ≤ (γ p).re ∧ (γ p).re ≤ (p.1 : ℝ) ∧
      (p.2 : ℝ) - 1 ≤ (γ p).im ∧ (γ p).im ≤ (p.2 : ℝ)) :
    IsFockLiouvilleSet α (Set.range γ) := by
  have huc : IsDeltaUniformlyClose 2 γ (squareLatticeSeq Real.pi) := by
    rw [isDeltaUniformlyClose_iff]; refine ⟨by norm_num, fun p ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hbox p
    have hlam : squareLatticeSeq Real.pi p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      simp [squareLatticeSeq_apply, Real.pi_ne_zero]
    rw [hlam]
    have hle := Complex.norm_le_abs_re_add_abs_im (γ p - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
    have hre : |(γ p - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).re| ≤ 1 := by
      simp only [sub_re, add_re, intCast_re, mul_re, intCast_im, I_re, mul_zero, I_im, mul_one,
        sub_zero, add_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have him : |(γ p - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).im| ≤ 1 := by
      simp only [sub_im, add_im, intCast_im, mul_im, intCast_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  exact isFockLiouvilleSet_of_isDeltaUniformlyClose hα hγ hsep huc

/-! ### 2. Stable Sampling Sets and Lattice Liouville Characterization -/

/-- Every set of stable sampling for `Complex.BargmannFockSpace α` is a Liouville set for
`Complex.BargmannFockSpace α`. -/
theorem isFockLiouvilleSet_of_isSamplingSet {α : ℝ} [hα : Fact (0 < α)] {Γ : Set ℂ} {A B : ℝ}
    (hs : RKHS.IsSamplingSet (Complex.BargmannFockSpace α) Γ A B) :
    IsFockLiouvilleSet α Γ := by
  obtain ⟨Γ', hΓ'_sub, hΓ'_ud, A', B', hs'⟩ :=
    Complex.exists_uniformlyDiscrete_subset_isSamplingSet_bargmannFock hs
  have hdens : α / Real.pi < Complex.lowerBeurlingDensity Γ' :=
    Complex.div_pi_lt_lowerBeurlingDensity_of_isSamplingSet_bargmannFock hs'
  have hα_lt : α < Real.pi * Complex.lowerBeurlingDensity Γ' := by
    have := (div_lt_iff₀ Real.pi_pos).mp hdens; linarith
  let β : ℝ := (α + Real.pi * Complex.lowerBeurlingDensity Γ') / 2
  have hαβ : α < β := by dsimp only [β]; linarith
  have hβ_pos : 0 < β := hα.out.trans hαβ
  let a : ℝ := Real.sqrt (Real.pi / β)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ_pos)
  have ha_inv : (a ^ 2)⁻¹ < Complex.lowerBeurlingDensity Γ' := by
    dsimp only [a]; rw [Real.sq_sqrt (div_pos Real.pi_pos hβ_pos).le, inv_div]
    rw [div_lt_iff₀ Real.pi_pos]; dsimp only [β]; linarith
  obtain ⟨M, hM_nn, ψ, hψ_inj, hψ_mem, hψ_bd⟩ :=
    Complex.exists_bounded_displacement_injection_squareLattice hΓ'_ud.hasBoundedDiskCounts ha
      ha_inv
  have hψ_sub : Set.range ψ ⊆ Γ := fun _ ⟨p, hp⟩ ↦ hp ▸ hΓ'_sub (hψ_mem p)
  have hψ_ud : Metric.IsUniformlyDiscrete (Set.range ψ) :=
    hΓ'_ud.subset fun _ ⟨p, hp⟩ ↦ hp ▸ hψ_mem p
  have hψ_uc : IsDeltaUniformlyClose M ψ (squareLatticeSeq β) :=
    isDeltaUniformlyClose_iff.mpr ⟨hM_nn, fun p ↦ by simpa [squareLatticeSeq_def, a] using hψ_bd p⟩
  exact (isFockLiouvilleSet_of_isDeltaUniformlyClose hαβ hψ_inj hψ_ud hψ_uc).mono hψ_sub

/-- Every subset `Λ ⊆ ℂ` that contains a set of stable sampling for `Complex.BargmannFockSpace α`
is a Liouville set for `Complex.BargmannFockSpace α`. -/
theorem isFockLiouvilleSet_of_contains_isSamplingSet {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    (hΛ : ∃ (Γ : Set ℂ) (A B : ℝ), Γ ⊆ Λ ∧
      RKHS.IsSamplingSet (Complex.BargmannFockSpace α) Γ A B) :
    IsFockLiouvilleSet α Λ := by
  obtain ⟨Γ, A, B, hsub, hs⟩ := hΛ
  exact (isFockLiouvilleSet_of_isSamplingSet hs).mono hsub

/-- Characterization of lattice Liouville sets in `Complex.BargmannFockSpace α`: a planar lattice
`span ℤ {ω₁, ω₂}` (`(conj ω₁ * ω₂).im ≠ 0`) is a Liouville set for `BargmannFockSpace α` if and
only if its fundamental parallelogram area satisfies `latticeArea ω₁ ω₂ < π / α`. -/
theorem isFockLiouvilleSet_lattice_iff {α : ℝ} [Fact (0 < α)] {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    IsFockLiouvilleSet α (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ↔
      latticeArea ω₁ ω₂ < Real.pi / α := by
  refine ⟨latticeArea_lt_of_isFockLiouvilleSet hω, fun hlt ↦ ?_⟩
  rw [latticeArea_apply] at hlt
  obtain ⟨A, B, hs⟩ := Complex.exists_isSamplingSet_bargmannFock_span_int_pair hω hlt
  exact isFockLiouvilleSet_of_isSamplingSet hs

/-- Matrix-lattice characterization of Fock Liouville sets: for `A : Matrix (Fin 2) (Fin 2) ℝ`
with `A.det ≠ 0`, `Complex.realMatrixLattice A` is a Liouville set for `BargmannFockSpace α` if and
only if `|A.det| < π / α`. -/
theorem isFockLiouvilleSet_realMatrixLattice_iff {α : ℝ} [hα : Fact (0 < α)]
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    IsFockLiouvilleSet α (Complex.realMatrixLattice A) ↔ |A.det| < Real.pi / α := by
  rw [Complex.realMatrixLattice_eq_span_int_pair]
  have him : (starRingEnd ℂ ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I) *
      ((A 0 1 : ℂ) + (A 1 1 : ℂ) * Complex.I)).im = A.det := by
    rw [Matrix.det_fin_two, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_add]
    ring
  rw [isFockLiouvilleSet_lattice_iff (by rwa [him]), latticeArea_apply, him]

/-- Density form of the lattice Liouville characterization: for `A : Matrix (Fin 2) (Fin 2) ℝ`
with `A.det ≠ 0`, `Complex.realMatrixLattice A` is a Liouville set for `BargmannFockSpace α` if and
only if `α / π < Complex.lowerBeurlingDensity (Complex.realMatrixLattice A)`. -/
theorem isFockLiouvilleSet_lattice_iff_density {α : ℝ} [hα : Fact (0 < α)]
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    IsFockLiouvilleSet α (Complex.realMatrixLattice A) ↔
      α / Real.pi < Complex.lowerBeurlingDensity (Complex.realMatrixLattice A) := by
  rw [isFockLiouvilleSet_realMatrixLattice_iff hA,
    Complex.lowerBeurlingDensity_realMatrixLattice hA]
  have hdet_pos : 0 < |A.det| := abs_pos.mpr hA
  rw [lt_div_iff₀ hα.out, div_lt_iff₀ Real.pi_pos, lt_inv_mul_iff₀ hdet_pos, mul_comm]

/-- Restricting a rectangular lattice `a ℤ + i b ℤ` (`a, b > 0`, `a * b < π / α`) to the closed
upper half-plane `{z | 0 ≤ z.im}` produces a `1/2`-Liouville set for `BargmannFockSpace α`. -/
theorem isFockHalfLiouvilleSet_rectLattice_upperHalf {α a b : ℝ} [Fact (0 < α)]
    (ha : 0 < a) (hb : 0 < b) (hab : a * b < Real.pi / α) :
    IsFockHalfLiouvilleSet α
      {z ∈ Complex.realMatrixLattice (rectLatticeMatrix a b) | 0 ≤ z.im} := by
  rw [isFockHalfLiouvilleSet_iff]
  let Γ := Complex.realMatrixLattice (rectLatticeMatrix a b)
  let Λ := {z ∈ Γ | 0 ≤ z.im}
  have hmem_L : Γ ∈ reflectionInvariantLattices :=
    mem_reflectionInvariantLattices_iff.mpr ⟨a, b, ha.ne', hb.ne', Or.inl rfl⟩
  have hdet : (rectLatticeMatrix a b).det ≠ 0 := by
    rw [det_rectLatticeMatrix]; exact mul_ne_zero ha.ne' hb.ne'
  have hΓ_liouv : IsFockLiouvilleSet α Γ := by
    rw [isFockLiouvilleSet_realMatrixLattice_iff hdet, det_rectLatticeMatrix,
      abs_of_pos (mul_pos ha hb)]
    exact hab
  have hunion : Λ ∪ (starRingEnd ℂ '' Λ) = Γ := by
    ext z; constructor
    · rintro (hz | ⟨w, hw, rfl⟩)
      · exact hz.1
      · exact conj_mem_of_mem_reflectionInvariantLattices hmem_L hw.1
    · intro hz
      by_cases him : 0 ≤ z.im
      · exact Or.inl ⟨hz, him⟩
      · push Not at him
        refine Or.inr ⟨starRingEnd ℂ z,
          ⟨conj_mem_of_mem_reflectionInvariantLattices hmem_L hz, ?_⟩, Complex.conj_conj z⟩
        simp [him.le]
  rwa [hunion]

/-- Restricting a rectangular lattice `a ℤ + i b ℤ` (`a, b > 0`, `a * b < π / α`) to the closed
first quadrant `{z | 0 ≤ z.re ∧ 0 ≤ z.im}` produces a `1/4`-Liouville set for
`BargmannFockSpace α`. -/
theorem isFockQuarterLiouvilleSet_rectLattice_firstQuadrant {α a b : ℝ} [Fact (0 < α)]
    (ha : 0 < a) (hb : 0 < b) (hab : a * b < Real.pi / α) :
    IsFockQuarterLiouvilleSet α
      {z ∈ Complex.realMatrixLattice (rectLatticeMatrix a b) | 0 ≤ z.re ∧ 0 ≤ z.im} := by
  rw [isFockQuarterLiouvilleSet_iff]
  let Γ := Complex.realMatrixLattice (rectLatticeMatrix a b)
  let Q := {z ∈ Γ | 0 ≤ z.re ∧ 0 ≤ z.im}
  have hmem_L : Γ ∈ reflectionInvariantLattices :=
    mem_reflectionInvariantLattices_iff.mpr ⟨a, b, ha.ne', hb.ne', Or.inl rfl⟩
  have hdet : (rectLatticeMatrix a b).det ≠ 0 := by
    rw [det_rectLatticeMatrix]; exact mul_ne_zero ha.ne' hb.ne'
  have hΓ_liouv : IsFockLiouvilleSet α Γ := by
    rw [isFockLiouvilleSet_realMatrixLattice_iff hdet, det_rectLatticeMatrix,
      abs_of_pos (mul_pos ha hb)]
    exact hab
  have hunion :
      Q ∪ (starRingEnd ℂ '' Q) ∪ (Neg.neg '' Q) ∪ (Neg.neg '' (starRingEnd ℂ '' Q)) = Γ := by
    ext z; constructor
    · rintro (((hz | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
      · exact hz.1
      · exact conj_mem_of_mem_reflectionInvariantLattices hmem_L hw.1
      · exact neg_mem_of_mem_reflectionInvariantLattices hmem_L hw.1
      · exact neg_mem_of_mem_reflectionInvariantLattices hmem_L
          (conj_mem_of_mem_reflectionInvariantLattices hmem_L hw.1)
    · intro hz
      by_cases hre : 0 ≤ z.re <;> by_cases him : 0 ≤ z.im
      · exact Or.inl (Or.inl (Or.inl ⟨hz, hre, him⟩))
      · push Not at him
        exact Or.inl (Or.inl (Or.inr ⟨starRingEnd ℂ z,
          ⟨conj_mem_of_mem_reflectionInvariantLattices hmem_L hz, by simp [hre], by simp [him.le]⟩,
          Complex.conj_conj z⟩))
      · push Not at hre
        exact Or.inr ⟨-z, ⟨-(starRingEnd ℂ z),
          ⟨neg_mem_of_mem_reflectionInvariantLattices hmem_L
            (conj_mem_of_mem_reflectionInvariantLattices hmem_L hz),
            by simp [hre.le], by simp [him]⟩, by simp⟩, neg_neg z⟩
      · push Not at hre him
        exact Or.inl (Or.inr ⟨-z,
          ⟨neg_mem_of_mem_reflectionInvariantLattices hmem_L hz,
            by simp [hre.le], by simp [him.le]⟩, neg_neg z⟩)
  rwa [hunion]

/-! ### 3. Three-Line Phragmén–Lindelöf Liouville Set and Strict Hierarchy `𝒮_S ⊂ 𝒮_L ⊂ 𝒮_U` -/

/-- Union of the three planar lines through the origin at angles `0`, `π / 3`, and `2 π / 3`. -/
def threeLineSet : Set ℂ :=
  {z : ℂ | ∃ (k : Fin 3) (r : ℝ),
    z = (r : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * Real.pi / 3)}

/-- Definitional equation for `threeLineSet`. -/
theorem threeLineSet_def :
    threeLineSet = {z : ℂ | ∃ (k : Fin 3) (r : ℝ),
      z = (r : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * Real.pi / 3)} := by rfl

/-- Membership characterization for `threeLineSet`. -/
@[simp, grind =]
theorem mem_threeLineSet_iff {z : ℂ} :
    z ∈ threeLineSet ↔ ∃ (k : Fin 3) (r : ℝ),
      z = (r : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * Real.pi / 3) := by rfl

private lemma mul_exp_nat_pi_div_three_mem_threeLineSet (m : ℕ) (t : ℝ) :
    (t : ℂ) * Complex.exp (Complex.I * (m : ℂ) * Real.pi / 3) ∈ threeLineSet := by
  let q : ℕ := m / 3
  let r : ℕ := m % 3
  have hr_lt : r < 3 := Nat.mod_lt m (by omega)
  have hm_eq : (m : ℂ) = 3 * (q : ℂ) + (r : ℂ) := by
    exact_mod_cast (Nat.div_add_mod m 3).symm
  refine ⟨⟨r, hr_lt⟩, t * (-1 : ℝ) ^ q, ?_⟩
  have hexp_split : Complex.I * (m : ℂ) * Real.pi / 3 =
      (q : ℂ) * (Real.pi * Complex.I) + Complex.I * (r : ℂ) * Real.pi / 3 := by
    rw [hm_eq]; ring
  rw [hexp_split, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  push_cast
  ring

/-- The union `threeLineSet` of three equally spaced lines through `0` is a Liouville set for
`BargmannFockSpace α` for every `α > 0`. -/
theorem isFockLiouvilleSet_threeLineSet {α : ℝ} [hα : Fact (0 < α)] :
    IsFockLiouvilleSet α threeLineSet := by
  have hα_pos : 0 < α := hα.out
  rw [isFockLiouvilleSet_iff]
  intro F ⟨M, hM⟩
  let C : ℝ := max M 0
  have h0_mem : (0 : ℂ) ∈ threeLineSet := ⟨0, 0, by simp⟩
  have hC_ray : ∀ (m : ℕ) (ζ : ℂ), ζ.im = (m : ℝ) * Real.pi / 3 →
      ‖F (Complex.exp ζ)‖ ≤ C := fun m ζ hζ ↦ by
    have hmem : Complex.exp ζ ∈ threeLineSet := by
      have hdecomp : ζ = (ζ.re : ℂ) + Complex.I * (m : ℂ) * Real.pi / 3 := by
        conv_lhs => rw [← Complex.re_add_im ζ, hζ]
        push_cast; ring
      rw [hdecomp, Complex.exp_add, ← Complex.ofReal_exp]
      exact mul_exp_nat_pi_div_three_mem_threeLineSet m (Real.exp ζ.re)
    exact (hM _ hmem).trans (le_max_left _ _)
  have hglob : ∀ z : ℂ, ‖F z‖ ≤ C := fun z ↦ by
    by_cases hz0 : z = 0
    · rw [hz0]; exact (hM 0 h0_mem).trans (le_max_left _ _)
    · let ζ : ℂ := Complex.log z + ((2 * Real.pi : ℝ) : ℂ) * Complex.I
      have hexp_ζ : Complex.exp ζ = z := by
        dsimp only [ζ]
        rw [Complex.exp_add, Complex.exp_log hz0, Complex.ofReal_mul, Complex.ofReal_ofNat,
          show 2 * (Real.pi : ℂ) * Complex.I = ((1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by simp,
          Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      have hζ_im_pos : 0 ≤ ζ.im := by
        dsimp only [ζ]
        simp only [add_im, log_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
          add_zero]
        linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
      have hpi3_pos : 0 < Real.pi / 3 := by positivity
      let m : ℕ := ⌊ζ.im / (Real.pi / 3)⌋₊
      let a : ℝ := (m : ℝ) * Real.pi / 3
      let b : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / 3
      have hza : a ≤ ζ.im := by
        have h1 : (m : ℝ) ≤ ζ.im / (Real.pi / 3) :=
          Nat.floor_le (div_nonneg hζ_im_pos hpi3_pos.le)
        have h2 := (le_div_iff₀ hpi3_pos).mp h1
        dsimp only [a]; linarith
      have hzb : ζ.im ≤ b := by
        have h1 : ζ.im / (Real.pi / 3) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 := (div_lt_iff₀ hpi3_pos).mp h1
        dsimp only [b]; push_cast; linarith
      let g : ℂ → ℂ := fun w ↦ F (Complex.exp w)
      have hgd : DiffContOnCl ℂ g (Complex.im ⁻¹' Ioo a b) :=
        (F.differentiable.comp Complex.differentiable_exp).diffContOnCl
      have hg_growth : ∃ c < Real.pi / (b - a), ∃ B,
          g =O[comap (_root_.abs ∘ Complex.re) atTop ⊓ 𝓟 (Complex.im ⁻¹' Ioo a b)]
            fun w ↦ Real.exp (B * Real.exp (c * |w.re|)) := by
        have hba : Real.pi / (b - a) = 3 := by
          dsimp only [a, b]; push_cast; field_simp [Real.pi_pos.ne']; ring
        refine ⟨2, by rw [hba]; norm_num, α / 2, ?_⟩
        refine (IsBigOWith.of_bound (c := ‖F‖) (Filter.Eventually.of_forall fun w ↦ ?_)).isBigO
        dsimp only [g]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm ‖F‖]
        refine (F.norm_apply_le (Complex.exp w)).trans (mul_le_mul_of_nonneg_right ?_
          (norm_nonneg F))
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat]
        exact Real.exp_le_exp.mpr (by linarith [le_abs_self w.re])
      rw [← hexp_ζ]
      change ‖g ζ‖ ≤ C
      exact PhragmenLindelof.horizontal_strip hgd hg_growth (hC_ray m) (hC_ray (m + 1)) hza hzb
  obtain ⟨c, hc⟩ := F.differentiable.exists_eq_const_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨C, fun _ ⟨z, hz⟩ ↦ hz ▸ hglob z⟩)
  exact ⟨c, fun z ↦ congrFun hc z⟩

/-- For every subset `S ⊆ threeLineSet` and every radius `r : ℝ`, there exists a closed disk of
radius `r` disjoint from `S`, so `Complex.minDiskCount S r = 0`. -/
theorem minDiskCount_subset_threeLineSet_eq_zero {S : Set ℂ} (hS : S ⊆ threeLineSet) (r : ℝ) :
    Complex.minDiskCount S r = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  by_cases hr : r < 0
  · refine (Complex.minDiskCount_le_ncard S r 0).trans ?_
    rw [Metric.closedBall_eq_empty.mpr hr, inter_empty, ncard_empty]
  · push Not at hr
    let z_r : ℂ := ((2 * r + 1 : ℝ) : ℂ) * Complex.exp (Complex.I * Real.pi / 6)
    have hdisj : S ∩ Metric.closedBall z_r r = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hwS hwB
      obtain ⟨k, t, rfl⟩ := mem_threeLineSet_iff.mp (hS hwS)
      let θ_k : ℝ := (k : ℕ) * Real.pi / 3
      let u_k : ℂ := Complex.exp ((θ_k : ℂ) * Complex.I)
      have hu_eq : Complex.exp (Complex.I * ((k : ℕ) : ℂ) * Real.pi / 3) = u_k := by
        dsimp only [u_k, θ_k]; push_cast; ring_nf
      rw [Metric.mem_closedBall, dist_eq_norm, hu_eq] at hwB
      have hnorm_u : ‖starRingEnd ℂ u_k‖ = 1 := by
        dsimp only [u_k]
        rw [Complex.norm_conj, Complex.norm_exp_ofReal_mul_I]
      have hprod : starRingEnd ℂ u_k * (z_r - (t : ℂ) * u_k) =
          ((2 * r + 1 : ℝ) : ℂ) *
            Complex.exp (((Real.pi / 6 - θ_k : ℝ) : ℂ) * Complex.I) - (t : ℂ) := by
        have hconj_u : starRingEnd ℂ u_k = Complex.exp (-((θ_k : ℝ) : ℂ) * Complex.I) := by
          dsimp only [u_k]
          rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul]
        have huu : starRingEnd ℂ u_k * u_k = 1 := by
          rw [Complex.conj_mul', ← Complex.norm_conj, hnorm_u]
          norm_num
        calc starRingEnd ℂ u_k * (z_r - (t : ℂ) * u_k)
            = starRingEnd ℂ u_k * z_r - (t : ℂ) * (starRingEnd ℂ u_k * u_k) := by ring
          _ = ((2 * r + 1 : ℝ) : ℂ) *
                (Complex.exp (-((θ_k : ℝ) : ℂ) * Complex.I) *
                  Complex.exp (Complex.I * Real.pi / 6)) - (t : ℂ) := by
              rw [huu, mul_one, hconj_u]; dsimp only [z_r]; ring
          _ = ((2 * r + 1 : ℝ) : ℂ) *
                Complex.exp (((Real.pi / 6 - θ_k : ℝ) : ℂ) * Complex.I) - (t : ℂ) := by
              rw [← Complex.exp_add]
              congr 3
              push_cast
              ring
      have him_prod : (starRingEnd ℂ u_k * (z_r - (t : ℂ) * u_k)).im =
          (2 * r + 1) * Real.sin (Real.pi / 6 - θ_k) := by
        rw [hprod, sub_im, ofReal_im, sub_zero, Complex.im_ofReal_mul, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_im, ofReal_im, zero_add, mul_im,
          ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero]
      have hsin_ge : (1 / 2 : ℝ) ≤ |Real.sin (Real.pi / 6 - θ_k)| := by
        dsimp only [θ_k]
        rcases k with ⟨_ | _ | _ | k, hk⟩
        · simp [Real.sin_pi_div_six]
        · rw [show Real.pi / 6 - ((0 + 1 : ℕ) : ℝ) * Real.pi / 3 = -(Real.pi / 6) by
            push_cast; ring, Real.sin_neg, abs_neg, Real.sin_pi_div_six]
          norm_num
        · rw [show Real.pi / 6 - ((0 + 1 + 1 : ℕ) : ℝ) * Real.pi / 3 = -(Real.pi / 2) by
            push_cast; ring, Real.sin_neg, abs_neg, Real.sin_pi_div_two]
          norm_num
        · omega
      have hdist_ge : r + 1 / 2 ≤ ‖(t : ℂ) * u_k - z_r‖ := by
        rw [norm_sub_rev]
        have h1 : |(starRingEnd ℂ u_k * (z_r - (t : ℂ) * u_k)).im| ≤
            ‖starRingEnd ℂ u_k * (z_r - (t : ℂ) * u_k)‖ := Complex.abs_im_le_norm _
        rw [norm_mul, hnorm_u, one_mul, him_prod, abs_mul, abs_of_pos (by positivity)] at h1
        nlinarith
      linarith
    refine (Complex.minDiskCount_le_ncard S r z_r).trans ?_
    rw [hdisj, ncard_empty]

/-- Every subset `S ⊆ threeLineSet` has zero lower Beurling density. -/
theorem lowerBeurlingDensity_subset_threeLineSet_eq_zero {S : Set ℂ} (hS : S ⊆ threeLineSet) :
    Complex.lowerBeurlingDensity S = 0 := by
  rw [Complex.lowerBeurlingDensity_def]
  have hzero : (fun r : ℝ ↦ (Complex.minDiskCount S r : ℝ) / (Real.pi * r ^ 2)) =
      fun _ : ℝ ↦ (0 : ℝ) := by
    ext r
    rw [minDiskCount_subset_threeLineSet_eq_zero hS r, Nat.cast_zero, zero_div]
  rw [hzero, liminf_const]

/-- No subset `S ⊆ threeLineSet` is a set of stable sampling for `BargmannFockSpace α`. -/
theorem not_isSamplingSet_of_subset_threeLineSet {α : ℝ} [hα : Fact (0 < α)] {S : Set ℂ}
    (hS : S ⊆ threeLineSet) :
    ¬ ∃ A B : ℝ, RKHS.IsSamplingSet (Complex.BargmannFockSpace α) S A B := by
  rintro ⟨A, B, hs⟩
  have hle := Complex.div_pi_lt_lowerBeurlingDensity_of_isSamplingSet_bargmannFock hs
  rw [lowerBeurlingDensity_subset_threeLineSet_eq_zero hS] at hle
  linarith [div_pos hα.out Real.pi_pos]

/-- Collection `𝒮_S` of all planar subsets containing a set of stable sampling for
`Complex.BargmannFockSpace α`. -/
def stableSamplingSupersets (α : ℝ) [Fact (0 < α)] : Set (Set ℂ) :=
  {Λ | ∃ (Γ : Set ℂ) (A B : ℝ), Γ ⊆ Λ ∧
    RKHS.IsSamplingSet (Complex.BargmannFockSpace α) Γ A B}

/-- Membership characterization for `stableSamplingSupersets`. -/
@[simp, grind =]
theorem mem_stableSamplingSupersets_iff {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ} :
    Λ ∈ stableSamplingSupersets α ↔
      ∃ (Γ : Set ℂ) (A B : ℝ), Γ ⊆ Λ ∧
        RKHS.IsSamplingSet (Complex.BargmannFockSpace α) Γ A B := by rfl

/-- Collection `𝒮_L` of all Liouville sets for `Complex.BargmannFockSpace α`. -/
def fockLiouvilleSets (α : ℝ) [Fact (0 < α)] : Set (Set ℂ) :=
  {Λ | IsFockLiouvilleSet α Λ}

/-- Membership characterization for `fockLiouvilleSets`. -/
@[simp, grind =]
theorem mem_fockLiouvilleSets_iff {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ} :
    Λ ∈ fockLiouvilleSets α ↔ IsFockLiouvilleSet α Λ := by rfl

/-- Collection `𝒮_U` of all uniqueness sets for `Complex.BargmannFockSpace α`. -/
def fockUniquenessSets (α : ℝ) [Fact (0 < α)] : Set (Set ℂ) :=
  {Λ | Complex.IsFockUniquenessSet α Λ}

/-- Membership characterization for `fockUniquenessSets`. -/
@[simp, grind =]
theorem mem_fockUniquenessSets_iff {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ} :
    Λ ∈ fockUniquenessSets α ↔ Complex.IsFockUniquenessSet α Λ := by rfl

/-- Proper inclusion `𝒮_S ⊂ 𝒮_L`: every superset of a stable sampling set is a Fock Liouville set,
whereas `threeLineSet` is a Fock Liouville set containing no stable sampling set. -/
theorem stableSamplingSupersets_ssubset_fockLiouvilleSets (α : ℝ) [Fact (0 < α)] :
    stableSamplingSupersets α ⊂ fockLiouvilleSets α := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun Λ hΛ ↦ isFockLiouvilleSet_of_contains_isSamplingSet hΛ,
    fun heq ↦ ?_⟩
  have hmem : threeLineSet ∈ stableSamplingSupersets α := by
    rw [heq]; exact isFockLiouvilleSet_threeLineSet (α := α)
  rcases hmem with ⟨Γ, A, B, hsub, hs⟩
  exact not_isSamplingSet_of_subset_threeLineSet hsub ⟨A, B, hs⟩

/-- Proper inclusion `𝒮_L ⊂ 𝒮_U`: every Fock Liouville set is a Fock uniqueness set, whereas the
critical square lattice `√(π / α) (ℤ + i ℤ)` is a Fock uniqueness set that is not a Liouville
set. -/
theorem fockLiouvilleSets_ssubset_fockUniquenessSets (α : ℝ) [hα : Fact (0 < α)] :
    fockLiouvilleSets α ⊂ fockUniquenessSets α := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun Λ hΛ ↦ hΛ.isFockUniquenessSet, fun heq ↦ ?_⟩
  let a : ℝ := Real.sqrt (Real.pi / α)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos Real.pi_pos hα.out)
  let ω₁ : ℂ := (a : ℂ)
  let ω₂ : ℂ := (a : ℂ) * Complex.I
  have him : (starRingEnd ℂ ω₁ * ω₂).im = Real.pi / α := by
    dsimp only [ω₁, ω₂]
    simp only [Complex.conj_ofReal, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, sub_zero, mul_one, add_zero]
    exact Real.sq_sqrt (div_pos Real.pi_pos hα.out).le |> fun h ↦ by nlinarith [sq a]
  have hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0 := by
    rw [him]; exact (div_pos Real.pi_pos hα.out).ne'
  have hcrit : latticeArea ω₁ ω₂ = Real.pi / α := by
    rw [latticeArea_apply, him, abs_of_pos (div_pos Real.pi_pos hα.out)]
  have hU : (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ∈ fockUniquenessSets α :=
    (perelomov_uniqueness hω).mpr hcrit.le
  have hL : IsFockLiouvilleSet α (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) := by
    rw [← mem_fockLiouvilleSets_iff, heq]; exact hU
  exact critical_lattice_not_liouville hω hcrit hL

/-- Full strict hierarchy `𝒮_S ⊂ 𝒮_L ⊂ 𝒮_U` between supersets of stable sampling sets, Fock
Liouville sets, and Fock uniqueness sets in `Complex.BargmannFockSpace α`. -/
theorem stableSamplingSupersets_ssubset_liouville_ssubset_uniqueness (α : ℝ) [Fact (0 < α)] :
    stableSamplingSupersets α ⊂ fockLiouvilleSets α ∧
      fockLiouvilleSets α ⊂ fockUniquenessSets α :=
  ⟨stableSamplingSupersets_ssubset_fockLiouvilleSets α,
    fockLiouvilleSets_ssubset_fockUniquenessSets α⟩

end Papers.arxiv_2308_00385
