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
public import Papers.arxiv_2308_00385.LiouvilleSets
public import Papers.arxiv_2308_00385.RandomGaborCore
public import Papers.arxiv_2308_00385.DensityLowerBoundsCore

import PaperLib.Analysis.SeipSamplingInterpolation.PlanarLattice
import Papers.arxiv_2308_00385.BargmannSymmetries
import Papers.arxiv_2308_00385.PerelomovCritical
import Papers.arxiv_2308_00385.RandomAngleBounds
import Papers.arxiv_2308_00385.RandomPhaseRetrieval
import Papers.arxiv_2308_00385.UniformDensityInvariance

/-!
# Random and Deterministic Gabor Phase Retrieval and Density Lower Bounds

This module completes the Gabor and Fock phase-retrieval results of Philipp Grohs, Lukas Liehr,
and Martin Rathmair's *"Phase retrieval in Fock space and perturbation of Liouville sets"*
(`arXiv:2308.00385`, DOI `10.4171/rmi/1517`), uniting the lattice Liouville characterization with
the random and deterministic symmetric perturbation reductions under standard Lean axioms.

## Main declarations

- Coordinate-axis reflection characterization and unperturbed-lattice failure on `realL2`:
  `mem_reflectionInvariantLattices_iff_axis_invariant`,
  `not_isGaborPhaseRetrievalSet_realL2_of_mem_reflectionInvariantLattices`,
  `not_isGaborPhaseRetrievalSet_univ_of_mem_reflectionInvariantLattices`.
- Unconditional random Gabor phase-retrieval uniqueness theorems on `L²(ℝ)`, `L²(ℝ, ℝ)`, and
  `L²_e(ℝ, ℝ)`:
  `ae_isGaborPhaseRetrievalSet_univ_lattice`,
  `ae_isGaborPhaseRetrievalSet_univ_lattice_fiberwise`,
  `ae_isGaborPhaseRetrievalSet_univ_realMatrixLattice`,
  `ae_isGaborPhaseRetrievalSet_univ_of_isUniformlyDistributed_lattice`,
  `ae_isGaborPhaseRetrievalSet_realL2_upperHalf`,
  `ae_isGaborPhaseRetrievalSet_realL2`,
  `ae_isGaborPhaseRetrievalSet_realL2_of_isUniformlyDistributed`,
  `ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2`,
  `ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2_of_isUniformlyDistributed`.
- Translation invariance of lattice Liouville sets:
  `isFockLiouvilleSet_lattice_sub`, `isFockLiouvilleSet_lattice_add`,
  `isFockLiouvilleSet_realMatrixLattice_sub`, `isFockLiouvilleSet_realMatrixLattice_add`.
- Unconditional deterministic Gabor and Fock phase-retrieval density existence theorems:
  `exists_gaborPhaseRetrievalSet_univ_of_gt_twelve`,
  `exists_gaborPhaseRetrievalSet_realL2_of_gt_six`,
  `exists_separated_gaborPhaseRetrievalSet_evenRealL2_of_gt_three`,
  `gaborDensityThreshold`, `gaborSignalClass`,
  `exists_gaborPhaseRetrievalSet_density_lower_bound`,
  `isFockPhaseRetrievalSet_of_lattice_area_lt`,
  `exists_fockPhaseRetrievalSet_of_gt_twelve_mul_div_pi`,
  `thirdGaussianIntegers_mem_reflectionInvariant_and_liouville`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 1 and Section 2.3 (`main.tex:145-148`, `286`):
  `isFockPhaseRetrievalSet_of_lattice_area_lt`,
  `exists_fockPhaseRetrievalSet_of_gt_twelve_mul_div_pi`.
- Section 2.5 (`main.tex:338-368`, `\label{thm:Main5}` and coordinate-axis characterization /
  non-uniqueness of `ℒ` on `L²(ℝ, ℝ)`):
  `ae_isGaborPhaseRetrievalSet_univ_lattice`,
  `ae_isGaborPhaseRetrievalSet_univ_lattice_fiberwise`,
  `ae_isGaborPhaseRetrievalSet_univ_realMatrixLattice`,
  `ae_isGaborPhaseRetrievalSet_univ_of_isUniformlyDistributed_lattice`,
  `mem_reflectionInvariantLattices_iff_axis_invariant`,
  `not_isGaborPhaseRetrievalSet_realL2_of_mem_reflectionInvariantLattices`.
- Section 2.5 and Section 6.4 (`main.tex:370-376`, `1474-1477`, `\label{thm:Main6}`):
  `ae_isGaborPhaseRetrievalSet_realL2_upperHalf`,
  `ae_isGaborPhaseRetrievalSet_realL2`,
  `ae_isGaborPhaseRetrievalSet_realL2_of_isUniformlyDistributed`.
- Section 2.5 and Section 6.4 (`main.tex:380-386`, `\label{thm:Main7}`):
  `ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2`,
  `ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2_of_isUniformlyDistributed`.
- Section 2.5 and Section 6.5 (`main.tex:393-401`, `1556-1636`, `\label{lma:liouville_shift}`,
  `\label{thm:density_lower_bound}`):
  `isFockLiouvilleSet_lattice_sub`, `isFockLiouvilleSet_lattice_add`,
  `exists_gaborPhaseRetrievalSet_univ_of_gt_twelve`,
  `exists_gaborPhaseRetrievalSet_realL2_of_gt_six`,
  `exists_separated_gaborPhaseRetrievalSet_evenRealL2_of_gt_three`,
  `exists_gaborPhaseRetrievalSet_density_lower_bound`.

-/

public noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Axis-Reflection Characterization and Non-Uniqueness of `reflectionInvariantLattices` -/

private lemma realMatrixLattice_zero_mem (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (0 : ℂ) ∈ Complex.realMatrixLattice A :=
  ⟨0, 0, by simp⟩

private lemma realMatrixLattice_neg_mem (A : Matrix (Fin 2) (Fin 2) ℝ) {z : ℂ}
    (hz : z ∈ Complex.realMatrixLattice A) : -z ∈ Complex.realMatrixLattice A := by
  rcases (Complex.mem_realMatrixLattice_iff A z).mp hz with ⟨m, n, rfl⟩
  refine ⟨-m, -n, Complex.ext ?_ ?_⟩ <;> simp <;> ring

private lemma realMatrixLattice_add_mem (A : Matrix (Fin 2) (Fin 2) ℝ) {z w : ℂ}
    (hz : z ∈ Complex.realMatrixLattice A) (hw : w ∈ Complex.realMatrixLattice A) :
    z + w ∈ Complex.realMatrixLattice A := by
  rcases (Complex.mem_realMatrixLattice_iff A z).mp hz with ⟨m₁, n₁, rfl⟩
  rcases (Complex.mem_realMatrixLattice_iff A w).mp hw with ⟨m₂, n₂, rfl⟩
  refine ⟨m₁ + m₂, n₁ + n₂, Complex.ext ?_ ?_⟩ <;> simp <;> ring

private lemma realMatrixLattice_sub_mem (A : Matrix (Fin 2) (Fin 2) ℝ) {z w : ℂ}
    (hz : z ∈ Complex.realMatrixLattice A) (hw : w ∈ Complex.realMatrixLattice A) :
    z - w ∈ Complex.realMatrixLattice A := by
  rw [sub_eq_add_neg]
  exact realMatrixLattice_add_mem A hz (realMatrixLattice_neg_mem A hw)

private lemma realMatrixLattice_zsmul_mem (A : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ) {z : ℂ}
    (hz : z ∈ Complex.realMatrixLattice A) : (k : ℂ) * z ∈ Complex.realMatrixLattice A := by
  rcases (Complex.mem_realMatrixLattice_iff A z).mp hz with ⟨m, n, rfl⟩
  refine ⟨k * m, k * n, Complex.ext ?_ ?_⟩ <;> simp <;> ring

private lemma exists_pos_period_of_discrete_real_set {G : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h0 : (0 : ℝ) ∈ G) (hsub : ∀ a ∈ G, ∀ b ∈ G, a - b ∈ G)
    (hne : ∃ a ∈ G, a ≠ 0)
    (hsep : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → δ ≤ |a - b|) :
    ∃ p > 0, p ∈ G ∧ ∀ x : ℝ, x ∈ G ↔ ∃ k : ℤ, x = p * (k : ℝ) := by
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := hne
  have hneg : ∀ a ∈ G, -a ∈ G := fun a ha ↦ by simpa using hsub 0 h0 a ha
  let x₀ : ℝ := |a₀|
  have hx₀_pos : 0 < x₀ := abs_pos.mpr ha₀_ne
  have hx₀_mem : x₀ ∈ G := by
    rcases le_or_gt 0 a₀ with h | h
    · simpa [x₀, abs_of_nonneg h] using ha₀_mem
    · simpa [x₀, abs_of_neg h] using hneg a₀ ha₀_mem
  let S : Set ℝ := {x ∈ G | 0 < x ∧ x ≤ x₀}
  have hS_fin : S.Finite := by
    let N : ℕ := ⌊x₀ / δ⌋₊ + 1
    let f : S → Fin N := fun x ↦
      ⟨⌊x.1 / δ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right x.2.2.2 hδ.le))⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      by_contra hne_xy
      have hfl : ⌊x.1 / δ⌋₊ = ⌊y.1 / δ⌋₊ := congrArg Fin.val hxy
      have hx_nn : 0 ≤ x.1 / δ := div_nonneg x.2.2.1.le hδ.le
      have hy_nn : 0 ≤ y.1 / δ := div_nonneg y.2.2.1.le hδ.le
      have hx1 := Nat.floor_le hx_nn
      have hx2 := Nat.lt_floor_add_one (x.1 / δ)
      have hy1 := Nat.floor_le hy_nn
      have hy2 := Nat.lt_floor_add_one (y.1 / δ)
      rw [hfl] at hx1 hx2
      have h1 : x.1 - y.1 < δ := by
        have hd1 : (x.1 - y.1) / δ < 1 := by rw [sub_div]; linarith
        exact (div_lt_one hδ).mp hd1
      have h2 : y.1 - x.1 < δ := by
        have hd2 : (y.1 - x.1) / δ < 1 := by rw [sub_div]; linarith
        exact (div_lt_one hδ).mp hd2
      have hltδ : |x.1 - y.1| < δ := abs_lt.mpr ⟨by linarith, h1⟩
      linarith [hsep x.1 x.2.1 y.1 y.2.1 hne_xy]
    exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)
  have hS_ne : hS_fin.toFinset.Nonempty :=
    ⟨x₀, hS_fin.mem_toFinset.mpr ⟨hx₀_mem, hx₀_pos, le_rfl⟩⟩
  let p : ℝ := hS_fin.toFinset.min' hS_ne
  have hp_S : p ∈ S := hS_fin.mem_toFinset.mp (Finset.min'_mem _ hS_ne)
  have hp_pos : 0 < p := hp_S.2.1
  have hp_G : p ∈ G := hp_S.1
  have hp_min : ∀ x ∈ G, 0 < x → p ≤ x := fun x hxG hxpos ↦ by
    rcases le_or_gt x x₀ with hle | hgt
    · exact Finset.min'_le _ x (hS_fin.mem_toFinset.mpr ⟨hxG, hxpos, hle⟩)
    · exact hp_S.2.2.trans hgt.le
  have hzmul : ∀ k : ℤ, p * (k : ℝ) ∈ G := by
    have hnat : ∀ n : ℕ, p * (n : ℝ) ∈ G := by
      intro n
      induction n with
      | zero => simpa using h0
      | succ n ih =>
          have hadd : p * (n : ℝ) + p ∈ G := by
            simpa [sub_neg_eq_add] using hsub (p * (n : ℝ)) ih (-p) (hneg p hp_G)
          simpa [Nat.cast_add, mul_add] using hadd
    intro k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact_mod_cast hnat n
    · simpa [Int.cast_neg, mul_neg] using hneg (p * (n : ℝ)) (hnat n)
  refine ⟨p, hp_pos, hp_G, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · let k : ℤ := ⌊x / p⌋
    let r : ℝ := x - p * (k : ℝ)
    have hr_G : r ∈ G := hsub x hx (p * (k : ℝ)) (hzmul k)
    have hr_nn : 0 ≤ r := by
      have h1 : (k : ℝ) ≤ x / p := Int.floor_le (x / p)
      have h2 := (le_div_iff₀ hp_pos).mp h1
      dsimp only [r]; linarith
    have hr_lt : r < p := by
      have h1 : x / p < (k : ℝ) + 1 := Int.lt_floor_add_one (x / p)
      have h2 := (div_lt_iff₀ hp_pos).mp h1
      dsimp only [r]; linarith
    have hr0 : r = 0 := by
      by_contra hr_ne
      exact not_lt_of_ge (hp_min r hr_G (lt_of_le_of_ne hr_nn (Ne.symm hr_ne))) hr_lt
    exact ⟨k, sub_eq_zero.mp hr0⟩
  · rintro ⟨k, rfl⟩
    exact hzmul k

/-- An invertible real `2 × 2` matrix lattice `Complex.realMatrixLattice A` (`A.det ≠ 0`) belongs
to `reflectionInvariantLattices` if and only if it is invariant under reflection across both
coordinate axes (`z ↦ starRingEnd ℂ z` and `z ↦ -starRingEnd ℂ z`). -/
theorem mem_reflectionInvariantLattices_iff_axis_invariant {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) :
    Complex.realMatrixLattice A ∈ reflectionInvariantLattices ↔
      ∀ z ∈ Complex.realMatrixLattice A,
        starRingEnd ℂ z ∈ Complex.realMatrixLattice A ∧
          -starRingEnd ℂ z ∈ Complex.realMatrixLattice A := by
  let Γ : Set ℂ := Complex.realMatrixLattice A
  constructor
  · intro hΛ z hz
    exact ⟨conj_mem_of_mem_reflectionInvariantLattices hΛ hz,
      neg_mem_of_mem_reflectionInvariantLattices hΛ
        (conj_mem_of_mem_reflectionInvariantLattices hΛ hz)⟩
  · intro haxis
    have hconj : ∀ z ∈ Γ, starRingEnd ℂ z ∈ Γ := fun z hz ↦ (haxis z hz).1
    obtain ⟨δ, hδ_pos, hδ_sep⟩ :=
      Metric.isUniformlyDiscrete_iff.mp (Complex.isUniformlyDiscrete_realMatrixLattice hA)
    let ω₁ : ℂ := (A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I
    let ω₂ : ℂ := (A 0 1 : ℂ) + (A 1 1 : ℂ) * Complex.I
    have hω₁ : ω₁ ∈ Γ := ⟨1, 0, by simp [ω₁]⟩
    have hω₂ : ω₂ ∈ Γ := ⟨0, 1, by simp [ω₂]⟩
    have hdet_eq : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by rwa [Matrix.det_fin_two] at hA
    let G_re : Set ℝ := {x : ℝ | (x : ℂ) ∈ Γ}
    let G_im : Set ℝ := {y : ℝ | (y : ℂ) * Complex.I ∈ Γ}
    have h2re_mem : ∀ z ∈ Γ, 2 * z.re ∈ G_re := fun z hz ↦ by
      have hsum : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp; ring
      change ((2 * z.re : ℝ) : ℂ) ∈ Γ
      rw [← hsum]
      exact realMatrixLattice_add_mem A hz (hconj z hz)
    have h2im_mem : ∀ z ∈ Γ, 2 * z.im ∈ G_im := fun z hz ↦ by
      have hdiff : z - starRingEnd ℂ z = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp; ring
      change ((2 * z.im : ℝ) : ℂ) * Complex.I ∈ Γ
      rw [← hdiff]
      exact realMatrixLattice_sub_mem A hz (hconj z hz)
    have hre_ne : ∃ x ∈ G_re, x ≠ 0 := by
      by_cases h00 : A 0 0 ≠ 0
      · refine ⟨2 * ω₁.re, h2re_mem ω₁ hω₁, ?_⟩
        have hre1 : ω₁.re = A 0 0 := by simp [ω₁]
        rw [hre1]; exact mul_ne_zero two_ne_zero h00
      · push Not at h00
        have h01 : A 0 1 ≠ 0 := fun h01 ↦ hdet_eq (by simp [h00, h01])
        refine ⟨2 * ω₂.re, h2re_mem ω₂ hω₂, ?_⟩
        have hre2 : ω₂.re = A 0 1 := by simp [ω₂]
        rw [hre2]; exact mul_ne_zero two_ne_zero h01
    have him_ne : ∃ y ∈ G_im, y ≠ 0 := by
      by_cases h10 : A 1 0 ≠ 0
      · refine ⟨2 * ω₁.im, h2im_mem ω₁ hω₁, ?_⟩
        have him1 : ω₁.im = A 1 0 := by simp [ω₁]
        rw [him1]; exact mul_ne_zero two_ne_zero h10
      · push Not at h10
        have h11 : A 1 1 ≠ 0 := fun h11 ↦ hdet_eq (by simp [h10, h11])
        refine ⟨2 * ω₂.im, h2im_mem ω₂ hω₂, ?_⟩
        have him2 : ω₂.im = A 1 1 := by simp [ω₂]
        rw [him2]; exact mul_ne_zero two_ne_zero h11
    obtain ⟨p₀, hp₀_pos, hp₀_mem, hp₀_iff⟩ := exists_pos_period_of_discrete_real_set hδ_pos
      (realMatrixLattice_zero_mem A)
      (fun a ha b hb ↦ by
        change ((a - b : ℝ) : ℂ) ∈ Γ
        rw [Complex.ofReal_sub]
        exact realMatrixLattice_sub_mem A ha hb)
      hre_ne
      (fun a ha b hb hab ↦ by
        have h := hδ_sep (a : ℂ) ha (b : ℂ) hb (Complex.ofReal_injective.ne hab)
        simpa [dist_eq_norm, ← Complex.ofReal_sub, Real.norm_eq_abs] using h)
    obtain ⟨q₀, hq₀_pos, hq₀_mem, hq₀_iff⟩ := exists_pos_period_of_discrete_real_set hδ_pos
      (by
        change ((0 : ℝ) : ℂ) * Complex.I ∈ Γ
        simpa using realMatrixLattice_zero_mem A)
      (fun a ha b hb ↦ by
        change ((a - b : ℝ) : ℂ) * Complex.I ∈ Γ
        rw [Complex.ofReal_sub, sub_mul]
        exact realMatrixLattice_sub_mem A ha hb)
      him_ne
      (fun a ha b hb hab ↦ by
        have hne_c : (a : ℂ) * Complex.I ≠ (b : ℂ) * Complex.I := fun h ↦
          hab (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h))
        have h := hδ_sep _ ha _ hb hne_c
        simpa [dist_eq_norm, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
          Real.norm_eq_abs] using h)
    have hrect_sub : ∀ a b : ℤ,
        ((p₀ * (a : ℝ) : ℝ) : ℂ) + ((q₀ * (b : ℝ) : ℝ) : ℂ) * Complex.I ∈ Γ := fun a b ↦ by
      have ha_mem : ((p₀ * (a : ℝ) : ℝ) : ℂ) ∈ Γ := (hp₀_iff _).mpr ⟨a, rfl⟩
      have hb_mem : ((q₀ * (b : ℝ) : ℝ) : ℂ) * Complex.I ∈ Γ := (hq₀_iff _).mpr ⟨b, rfl⟩
      exact realMatrixLattice_add_mem A ha_mem hb_mem
    have hcoords : ∀ z ∈ Γ, ∃ m n : ℤ,
        z = (((p₀ / 2) * (m : ℝ) : ℝ) : ℂ) + (((q₀ / 2) * (n : ℝ) : ℝ) : ℂ) * Complex.I ∧
          (Even m ↔ Even n) := by
      intro z hz
      obtain ⟨m, hm⟩ := (hp₀_iff (2 * z.re)).mp (h2re_mem z hz)
      obtain ⟨n, hn⟩ := (hq₀_iff (2 * z.im)).mp (h2im_mem z hz)
      have hz_eq : z = (((p₀ / 2) * (m : ℝ) : ℝ) : ℂ) +
          (((q₀ / 2) * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp <;> linarith
      refine ⟨m, n, hz_eq, ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
      · have hre_k : (((p₀ / 2) * (m : ℝ) : ℝ) : ℂ) = ((p₀ * (k : ℝ) : ℝ) : ℂ) := by
          congr 1; subst hk; push_cast; ring
        have him_mem : (((q₀ / 2) * (n : ℝ) : ℝ) : ℂ) * Complex.I ∈ Γ := by
          have hsub := realMatrixLattice_sub_mem A hz ((hp₀_iff _).mpr ⟨k, rfl⟩)
          rwa [hz_eq, hre_k, add_sub_cancel_left] at hsub
        obtain ⟨ℓ, hℓ⟩ := (hq₀_iff ((q₀ / 2) * (n : ℝ))).mp him_mem
        have hn_eq : (n : ℝ) = 2 * (ℓ : ℝ) := by
          have : q₀ * ((n : ℝ) - 2 * (ℓ : ℝ)) = 0 := by linarith
          linarith [mul_eq_zero.mp this |>.resolve_left hq₀_pos.ne']
        have hn_int : n = 2 * ℓ := by exact_mod_cast hn_eq
        exact ⟨ℓ, by omega⟩
      · have him_k : (((q₀ / 2) * (n : ℝ) : ℝ) : ℂ) * Complex.I =
            ((q₀ * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
          congr 2; subst hk; push_cast; ring
        have hre_mem : (((p₀ / 2) * (m : ℝ) : ℝ) : ℂ) ∈ Γ := by
          have hsub := realMatrixLattice_sub_mem A hz ((hq₀_iff _).mpr ⟨k, rfl⟩)
          rwa [hz_eq, him_k, add_sub_cancel_right] at hsub
        obtain ⟨ℓ, hℓ⟩ := (hp₀_iff ((p₀ / 2) * (m : ℝ))).mp hre_mem
        have hm_eq : (m : ℝ) = 2 * (ℓ : ℝ) := by
          have : p₀ * ((m : ℝ) - 2 * (ℓ : ℝ)) = 0 := by linarith
          linarith [mul_eq_zero.mp this |>.resolve_left hp₀_pos.ne']
        have hm_int : m = 2 * ℓ := by exact_mod_cast hm_eq
        exact ⟨ℓ, by omega⟩
    by_cases hall_even : ∀ z ∈ Γ, ∀ m : ℤ, z.re = (p₀ / 2) * (m : ℝ) → Even m
    · refine mem_reflectionInvariantLattices_iff.mpr
        ⟨p₀, q₀, hp₀_pos.ne', hq₀_pos.ne', Or.inl ?_⟩
      ext z
      rw [mem_realMatrixLattice_rectLatticeMatrix_iff]
      constructor
      · intro hz
        obtain ⟨m, n, hz_eq, hpar⟩ := hcoords z hz
        have hm_ev : Even m := hall_even z hz m (by simp [hz_eq])
        have hn_ev : Even n := hpar.mp hm_ev
        rcases hm_ev with ⟨a, rfl⟩
        rcases hn_ev with ⟨b, rfl⟩
        refine ⟨a, b, ?_⟩
        rw [hz_eq]
        apply Complex.ext <;> simp <;> ring
      · rintro ⟨a, b, rfl⟩
        exact hrect_sub a b
    · push Not at hall_even
      obtain ⟨z₀, hz₀_mem, m₀, hm₀_re, hm₀_not_even⟩ := hall_even
      obtain ⟨m₁, n₁, hz₀_eq, hpar₀⟩ := hcoords z₀ hz₀_mem
      have hm₁_eq : m₁ = m₀ := by
        have hre : (p₀ / 2) * (m₁ : ℝ) = (p₀ / 2) * (m₀ : ℝ) := by
          have := congrArg Complex.re hz₀_eq
          simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
            sub_self, add_zero] at this
          linarith
        exact Int.cast_injective (mul_left_cancel₀ (by positivity) hre)
      subst m₁
      have hm₀_odd : Odd m₀ := hm₀_not_even
      have hn₁_odd : Odd n₁ :=
        Int.not_even_iff_odd.mp (mt hpar₀.mpr (Int.not_even_iff_odd.mpr hm₀_not_even))
      rcases hm₀_odd with ⟨a₀, ha₀⟩
      rcases hn₁_odd with ⟨b₀, hb₀⟩
      have hhalf_mem : ((p₀ / 2 : ℝ) : ℂ) + ((q₀ / 2 : ℝ) : ℂ) * Complex.I ∈ Γ := by
        have hsub := realMatrixLattice_sub_mem A hz₀_mem (hrect_sub a₀ b₀)
        have heq : z₀ - (((p₀ * (a₀ : ℝ) : ℝ) : ℂ) + ((q₀ * (b₀ : ℝ) : ℝ) : ℂ) * Complex.I) =
            ((p₀ / 2 : ℝ) : ℂ) + ((q₀ / 2 : ℝ) : ℂ) * Complex.I := by
          rw [hz₀_eq, ha₀, hb₀]
          apply Complex.ext <;> simp <;> ring
        rwa [heq] at hsub
      have hhalf_conj_mem : ((p₀ / 2 : ℝ) : ℂ) - ((q₀ / 2 : ℝ) : ℂ) * Complex.I ∈ Γ := by
        have h := hconj _ hhalf_mem
        have heq : (starRingEnd ℂ) (((p₀ / 2 : ℝ) : ℂ) + ((q₀ / 2 : ℝ) : ℂ) * Complex.I) =
            ((p₀ / 2 : ℝ) : ℂ) - ((q₀ / 2 : ℝ) : ℂ) * Complex.I := by
          rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
          ring
        rwa [heq] at h
      refine mem_reflectionInvariantLattices_iff.mpr
        ⟨p₀ / 2, q₀ / 2, by positivity, by positivity, Or.inr ?_⟩
      ext z
      rw [mem_realMatrixLattice_diagSymLatticeMatrix_iff]
      constructor
      · intro hz
        obtain ⟨m, n, hz_eq, hpar⟩ := hcoords z hz
        have hmn_even : Even (m + n) := by
          rcases Int.even_or_odd m with hm | hm
          · rcases hpar.mp hm with ⟨b, rfl⟩
            rcases hm with ⟨a, rfl⟩
            exact ⟨a + b, by omega⟩
          · have hn : Odd n := Int.not_even_iff_odd.mp (mt hpar.mpr (Int.not_even_iff_odd.mpr hm))
            rcases hm with ⟨a, rfl⟩
            rcases hn with ⟨b, rfl⟩
            exact ⟨a + b + 1, by omega⟩
        rcases hmn_even with ⟨u, hu⟩
        refine ⟨u, u - n, ?_⟩
        rw [hz_eq]
        have hm_u : (m : ℝ) = 2 * (u : ℝ) - (n : ℝ) := by exact_mod_cast (by omega : m = 2 * u - n)
        apply Complex.ext <;> simp [hm_u] <;> ring
      · rintro ⟨u, v, rfl⟩
        have h1 := realMatrixLattice_zsmul_mem A u hhalf_mem
        have h2 := realMatrixLattice_zsmul_mem A v hhalf_conj_mem
        have hsum := realMatrixLattice_add_mem A h1 h2
        convert hsum using 1
        apply Complex.ext <;> simp <;> ring

/-- No reflection-invariant lattice `Λ ∈ reflectionInvariantLattices` is a uniqueness set for the
Gabor phase retrieval problem in `realL2` (`L²(ℝ, ℝ)`). -/
theorem not_isGaborPhaseRetrievalSet_realL2_of_mem_reflectionInvariantLattices {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) :
    ¬ IsGaborPhaseRetrievalSet realL2 Λ := by
  have hre_mult : ∃ p : ℝ, p ≠ 0 ∧ ∀ v ∈ Λ, ∃ k : ℤ, v.re = p * (k : ℝ) := by
    rcases mem_reflectionInvariantLattices_iff.mp hΛ with ⟨p, q, hp, _, rfl | rfl⟩
    · refine ⟨p, hp, fun v hv ↦ ?_⟩
      rcases mem_realMatrixLattice_rectLatticeMatrix_iff.mp hv with ⟨m, n, rfl⟩
      exact ⟨m, by simp⟩
    · refine ⟨p, hp, fun v hv ↦ ?_⟩
      rcases mem_realMatrixLattice_diagSymLatticeMatrix_iff.mp hv with ⟨m, n, rfl⟩
      exact ⟨m + n, by simp; ring⟩
  obtain ⟨p, hp_ne, hp_re⟩ := hre_mult
  let b : ℝ := 1 / (2 * p)
  let w₀ : ℂ := (b : ℂ) * Complex.I
  let E₁ : Complex.BargmannFockSpace Real.pi := Complex.fockKernel Real.pi (-w₀)
  let E₂ : Complex.BargmannFockSpace Real.pi := Complex.fockKernel Real.pi w₀
  let Fpos : Complex.BargmannFockSpace Real.pi := (1 - Complex.I) • E₁ + (1 + Complex.I) • E₂
  let Fneg : Complex.BargmannFockSpace Real.pi := (1 + Complex.I) • E₁ + (1 - Complex.I) • E₂
  have hE₁_apply : ∀ z : ℂ, E₁ z = Complex.exp ((Real.pi : ℂ) * w₀ * z) := fun z ↦ by
    dsimp only [E₁, w₀]
    rw [Complex.fockKernel_apply]
    congr 1
    simp
  have hE₂_apply : ∀ z : ℂ, E₂ z = Complex.exp (-(Real.pi : ℂ) * w₀ * z) := fun z ↦ by
    dsimp only [E₂, w₀]
    rw [Complex.fockKernel_apply]
    congr 1
    simp
  have hFpos_apply : ∀ z : ℂ, Fpos z = (1 - Complex.I) * E₁ z + (1 + Complex.I) * E₂ z := fun z ↦ by
    simp only [Fpos, ← Complex.inner_fockKernel_left, inner_add_right, inner_smul_right]
  have hFneg_apply : ∀ z : ℂ, Fneg z = (1 + Complex.I) * E₁ z + (1 - Complex.I) * E₂ z := fun z ↦ by
    simp only [Fneg, ← Complex.inner_fockKernel_left, inner_add_right, inner_smul_right]
  have hconj_E₁ : ∀ z : ℂ, starRingEnd ℂ (E₁ (starRingEnd ℂ z)) = E₂ z := fun z ↦ by
    rw [hE₁_apply, hE₂_apply, ← Complex.exp_conj]
    congr 1
    simp [w₀]
  have hconj_E₂ : ∀ z : ℂ, starRingEnd ℂ (E₂ (starRingEnd ℂ z)) = E₁ z := fun z ↦ by
    rw [hE₂_apply, hE₁_apply, ← Complex.exp_conj]
    congr 1
    simp [w₀]
  have hFpos_sym : (Fpos : ℂ → ℂ) ∈ symConj := by
    refine mem_symConj_iff.mpr ⟨Fpos.differentiable, fun z ↦ ?_⟩
    rw [hFpos_apply, hFpos_apply, map_add, map_mul, map_mul, hconj_E₁, hconj_E₂]
    simp only [map_sub, map_add, map_one, Complex.conj_I, sub_neg_eq_add]
    ring
  have hFneg_sym : (Fneg : ℂ → ℂ) ∈ symConj := by
    refine mem_symConj_iff.mpr ⟨Fneg.differentiable, fun z ↦ ?_⟩
    rw [hFneg_apply, hFneg_apply, map_add, map_mul, map_mul, hconj_E₁, hconj_E₂]
    simp only [map_sub, map_add, map_one, Complex.conj_I, sub_neg_eq_add]
    ring
  have hmod_eq : ∀ v ∈ Λ, ‖Fpos v‖ = ‖Fneg v‖ := by
    intro v hv
    obtain ⟨k, hk⟩ := hp_re v hv
    have hexp_k : Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) = (-1 : ℂ) ^ k := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hexp_neg_k : Complex.exp (-((k : ℂ) * ((Real.pi : ℂ) * Complex.I))) = (-1 : ℂ) ^ k := by
      rw [show -((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) =
          ((-k : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, inv_eq_one_div]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h2 : (-1 : ℂ) ^ (m + m) = 1 := by
          rw [zpow_add₀ (by norm_num), ← sq]
          have : ((-1 : ℂ) ^ m) ^ 2 = ((-1 : ℂ) ^ 2) ^ m := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
          rw [this]; norm_num
        rw [h2]; norm_num
      · have h2 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
          rw [zpow_add₀ (by norm_num), zpow_one, zpow_mul]
          norm_num
        rw [h2]; norm_num
    have h2bp : 2 * b * p = 1 := by
      dsimp only [b]
      field_simp [hp_ne]
    have hconj_v1 : starRingEnd ℂ (E₁ v) = (-1 : ℂ) ^ k * E₁ v := by
      rw [hE₁_apply, ← Complex.exp_conj, ← hexp_neg_k, ← Complex.exp_add]
      congr 1
      have hv_re : ((v.re : ℂ)) = (p : ℂ) * (k : ℂ) := by exact_mod_cast hk
      have h2bp_c : 2 * (b : ℂ) * (p : ℂ) = 1 := by exact_mod_cast h2bp
      conv_lhs => rw [← Complex.re_add_im v]
      conv_rhs => rw [← Complex.re_add_im v]
      simp only [w₀, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
      linear_combination -(Real.pi : ℂ) * (k : ℂ) * Complex.I * h2bp_c -
        2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I * hv_re
    have hconj_v2 : starRingEnd ℂ (E₂ v) = (-1 : ℂ) ^ k * E₂ v := by
      rw [hE₂_apply, ← Complex.exp_conj, ← hexp_k, ← Complex.exp_add]
      congr 1
      have hv_re : ((v.re : ℂ)) = (p : ℂ) * (k : ℂ) := by exact_mod_cast hk
      have h2bp_c : 2 * (b : ℂ) * (p : ℂ) = 1 := by exact_mod_cast h2bp
      conv_lhs => rw [← Complex.re_add_im v]
      conv_rhs => rw [← Complex.re_add_im v]
      simp only [w₀, map_mul, map_neg, map_add, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (Real.pi : ℂ) * (k : ℂ) * Complex.I * h2bp_c +
        2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I * hv_re
    have hconj_Fpos : starRingEnd ℂ (Fpos v) = (-1 : ℂ) ^ k * Fneg v := by
      rw [hFpos_apply, hFneg_apply, map_add, map_mul, map_mul, hconj_v1, hconj_v2]
      simp only [map_sub, map_add, map_one, Complex.conj_I, sub_neg_eq_add]
      ring
    have hnorm_sign : ‖(-1 : ℂ) ^ k‖ = 1 := by simp
    rw [← Complex.norm_conj (Fpos v), hconj_Fpos, norm_mul, hnorm_sign, one_mul]
  have hnot_phase : ¬ Gabor.PhaseEquiv (Fpos : ℂ → ℂ) (Fneg : ℂ → ℂ) := by
    rw [Gabor.phaseEquiv_iff]
    rintro ⟨θ, hθ⟩
    let v₁ : ℂ := ((p / 2 : ℝ) : ℂ)
    have hbp : (b : ℂ) * (p : ℂ) = (1 / 2 : ℂ) := by
      dsimp only [b]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hp_ne]
    have hexp_ratio : E₁ v₁ = Complex.I * E₂ v₁ := by
      rw [hE₁_apply, hE₂_apply]
      have harg : (Real.pi : ℂ) * w₀ * v₁ = -(Real.pi : ℂ) * w₀ * v₁ +
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [w₀, v₁]
        push_cast
        linear_combination (Real.pi : ℂ) * Complex.I * hbp
      have hexp_pi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      rw [harg, Complex.exp_add, hexp_pi2, mul_comm]
    have hFneg_v₁ : Fneg v₁ = 0 := by
      rw [hFneg_apply, hexp_ratio]
      have hcoef : (1 + Complex.I) * Complex.I + (1 - Complex.I) = 0 := by
        calc (1 + Complex.I) * Complex.I + (1 - Complex.I)
            = Complex.I ^ 2 + 1 := by ring
          _ = 0 := by rw [Complex.I_sq]; ring
      linear_combination E₂ v₁ * hcoef
    have hFpos_v₁ : Fpos v₁ ≠ 0 := by
      rw [hFpos_apply, hexp_ratio]
      have hcoef : (1 - Complex.I) * Complex.I + (1 + Complex.I) = 2 * (1 + Complex.I) := by
        calc (1 - Complex.I) * Complex.I + (1 + Complex.I)
            = -Complex.I ^ 2 + 1 + 2 * Complex.I := by ring
          _ = 2 * (1 + Complex.I) := by rw [Complex.I_sq]; ring
      rw [show (1 - Complex.I) * (Complex.I * E₂ v₁) + (1 + Complex.I) * E₂ v₁ =
        ((1 - Complex.I) * Complex.I + (1 + Complex.I)) * E₂ v₁ by ring, hcoef]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_
      · intro h1
        have := congrArg Complex.im h1
        simp at this
      · rw [hE₂_apply]
        exact Complex.exp_ne_zero _
    have hv₁_eq := hθ v₁
    rw [hFneg_v₁, mul_zero] at hv₁_eq
    exact hFpos_v₁ hv₁_eq
  let f : Lp ℂ 2 (volume : Measure ℝ) := Gabor.bargmannTransformPi.symm Fpos
  let h : Lp ℂ 2 (volume : Measure ℝ) := Gabor.bargmannTransformPi.symm Fneg
  have hf_B : Gabor.bargmannTransformPi f = Fpos := Gabor.bargmannTransformPi.apply_symm_apply Fpos
  have hh_B : Gabor.bargmannTransformPi h = Fneg := Gabor.bargmannTransformPi.apply_symm_apply Fneg
  have hf_real : f ∈ realL2 := (bargmannTransformPi_mem_symConj_iff f).mp (hf_B.symm ▸ hFpos_sym)
  have hh_real : h ∈ realL2 := (bargmannTransformPi_mem_symConj_iff h).mp (hh_B.symm ▸ hFneg_sym)
  intro hPR
  have heq_on : ∀ u ∈ Λ, ‖gaborTransform f u.re u.im‖ = ‖gaborTransform h u.re u.im‖ := by
    intro u hu
    rw [norm_gaborTransform_eq_iff_norm_bargmannTransformPi_eq, hf_B, hh_B]
    exact hmod_eq (starRingEnd ℂ u) (conj_mem_of_mem_reflectionInvariantLattices hΛ hu)
  have hph := (lpPhaseEquiv_iff_bargmannTransformPi_phaseEquiv f h).mp
    (isGaborPhaseRetrievalSet_iff.mp hPR f hf_real h hh_real heq_on)
  rw [hf_B, hh_B] at hph
  exact hnot_phase hph

/-- Corollary: no reflection-invariant lattice `Λ ∈ reflectionInvariantLattices` is a Gabor
phase-retrieval uniqueness set on `L²(ℝ)` (`Set.univ`). -/
theorem not_isGaborPhaseRetrievalSet_univ_of_mem_reflectionInvariantLattices {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) :
    ¬ IsGaborPhaseRetrievalSet Set.univ Λ :=
  fun hU ↦ not_isGaborPhaseRetrievalSet_realL2_of_mem_reflectionInvariantLattices hΛ
    (hU.anti_class (Set.subset_univ realL2))

/-! ### 2. Unconditional Random Gabor Phase Retrieval on `L²(ℝ)`, `L²(ℝ, ℝ)`, and `L²_e(ℝ, ℝ)` -/

private lemma isFockLiouvilleSet_conj_span_of_density_gt_four {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (hd : 4 < Complex.lowerBeurlingDensity (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) :
    IsFockLiouvilleSet (4 * Real.pi)
      (starRingEnd ℂ '' (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) := by
  have him_conj : (starRingEnd ℂ (starRingEnd ℂ ω₁) * starRingEnd ℂ ω₂).im =
      -(starRingEnd ℂ ω₁ * ω₂).im := by
    rw [← map_mul, Complex.conj_im]
  have hω_conj : (starRingEnd ℂ (starRingEnd ℂ ω₁) * starRingEnd ℂ ω₂).im ≠ 0 := by
    rw [him_conj, neg_ne_zero]; exact hω
  have himg : starRingEnd ℂ '' (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) =
      (Submodule.span ℤ ({starRingEnd ℂ ω₁, starRingEnd ℂ ω₂} : Set ℂ) : Set ℂ) := by
    ext z
    simp only [mem_image, SetLike.mem_coe, Complex.mem_span_int_pair_iff]
    constructor
    · rintro ⟨w, ⟨m, n, rfl⟩, rfl⟩
      exact ⟨m, n, by simp⟩
    · rintro ⟨m, n, rfl⟩
      refine ⟨(m : ℂ) * ω₁ + (n : ℂ) * ω₂, ⟨m, n, rfl⟩, by simp⟩
  rw [himg, isFockLiouvilleSet_lattice_iff hω_conj, latticeArea_apply, him_conj, abs_neg]
  rw [Complex.lowerBeurlingDensity_span_int_pair hω] at hd
  have hpos : 0 < |(starRingEnd ℂ ω₁ * ω₂).im| := abs_pos.mpr hω
  have hlt : |(starRingEnd ℂ ω₁ * ω₂).im| < 4⁻¹ := by
    have hmul : 4 * |(starRingEnd ℂ ω₁ * ω₂).im| < 1 := by
      have := mul_lt_mul_of_pos_right hd hpos
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  have hpi : Real.pi / (4 * Real.pi) = (4 : ℝ)⁻¹ := by
    field_simp [Real.pi_pos.ne']
  rwa [hpi]

/-- Density characterization of Fock Liouville sets inside `reflectionInvariantLattices`. -/
theorem isFockLiouvilleSet_of_mem_reflectionInvariantLattices_iff {α : ℝ} [Fact (0 < α)]
    {Λ : Set ℂ} (hΛ : Λ ∈ reflectionInvariantLattices) :
    IsFockLiouvilleSet α Λ ↔ α / Real.pi < Complex.lowerBeurlingDensity Λ := by
  rcases mem_reflectionInvariantLattices_iff.mp hΛ with ⟨p, q, hp, hq, rfl | rfl⟩
  · exact isFockLiouvilleSet_lattice_iff_density (by simp [hp, hq])
  · exact isFockLiouvilleSet_lattice_iff_density (by simp [hp, hq])

private lemma isFockLiouvilleSet_four_pi_of_mem_reflectionInvariantLattices {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) (hd : 4 < Complex.lowerBeurlingDensity Λ) :
    IsFockLiouvilleSet (4 * Real.pi) Λ := by
  rw [isFockLiouvilleSet_of_mem_reflectionInvariantLattices_iff hΛ,
    mul_div_cancel_right₀ 4 Real.pi_pos.ne']
  exact hd

/-- Random Gabor phase retrieval on `L²(ℝ)` from a planar lattice of density `> 4`: if `2 * π < γ`,
`Λ = span ℤ {ω₁, ω₂}` has `Complex.lowerBeurlingDensity Λ > 4`, and `(Z (z, ℓ))` are independent
complex random variables uniformly distributed on `Metric.closedBall z (exp (-γ ‖z‖²))`, then
`{Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 3)}` is a Gabor phase-retrieval uniqueness set in `L²(ℝ)` almost
surely. -/
theorem ae_isGaborPhaseRetrievalSet_univ_lattice
    {γ : ℝ} (hγ : 2 * Real.pi < γ) {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (hd : 4 < Complex.lowerBeurlingDensity (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ↥(Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) × Fin 3 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : ↥(Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) (ℓ : Fin 3),
      MeasureTheory.pdf.IsUniform (Z (z, ℓ))
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsGaborPhaseRetrievalSet Set.univ {Z (z, ℓ) ω | (z) (ℓ : Fin 3)} :=
  ae_isGaborPhaseRetrievalSet_univ_of_liouville hγ
    (Complex.hasBoundedDiskCounts_span_int_pair hω)
    (isFockLiouvilleSet_conj_span_of_density_gt_four hω hd) hIndep hUnif

/-- Fiberwise-independent strengthening of `ae_isGaborPhaseRetrievalSet_univ_lattice` requiring
independence of `ℓ ↦ Z (z, ℓ)` only within each lattice site `z ∈ Λ`. -/
theorem ae_isGaborPhaseRetrievalSet_univ_lattice_fiberwise
    {γ : ℝ} (hγ : 2 * Real.pi < γ) {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (hd : 4 < Complex.lowerBeurlingDensity (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ↥(Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) × Fin 3 → Ω → ℂ}
    (hIndep : ∀ z : ↥(Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ),
      ProbabilityTheory.iIndepFun (fun ℓ : Fin 3 ↦ Z (z, ℓ)) P)
    (hUnif : ∀ (z : ↥(Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) (ℓ : Fin 3),
      MeasureTheory.pdf.IsUniform (Z (z, ℓ))
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsGaborPhaseRetrievalSet Set.univ {Z (z, ℓ) ω | (z) (ℓ : Fin 3)} := by
  let Λ : Set ℂ := (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)
  let Λ' : Set ℂ := starRingEnd ℂ '' Λ
  have hΛ'_fin : Complex.HasBoundedDiskCounts Λ' :=
    Complex.hasBoundedDiskCounts_image_conj (Complex.hasBoundedDiskCounts_span_int_pair hω)
  have hΛ'_liouv : IsFockLiouvilleSet (4 * Real.pi) Λ' :=
    isFockLiouvilleSet_conj_span_of_density_gt_four hω hd
  let β : ℝ := (γ - 2 * Real.pi) / 2
  have hβ_mem : β ∈ Set.Ioo 0 (γ - 2 * Real.pi) :=
    ⟨by dsimp only [β]; linarith, by dsimp only [β]; linarith⟩
  obtain ⟨hΛ'_count, hsum⟩ :=
    summable_norm_mul_exp_neg_sq_of_hasBoundedDiskCounts hΛ'_fin hβ_mem.1
  have hw_mem : ∀ w : Λ', starRingEnd ℂ (w : ℂ) ∈ Λ := by
    rintro ⟨_, ⟨z, hz, rfl⟩⟩; simpa only [Complex.conj_conj] using hz
  let W : Λ' × Fin 3 → Ω → ℂ := fun p ω ↦
    starRingEnd ℂ (Z (⟨starRingEnd ℂ p.1.1, hw_mem p.1⟩, p.2) ω)
  have hIndep_W : ∀ w : Λ', ProbabilityTheory.iIndepFun (fun ℓ : Fin 3 ↦ W (w, ℓ)) P :=
    fun w ↦ (hIndep ⟨starRingEnd ℂ w.1, hw_mem w⟩).comp (fun _ ↦ starRingEnd ℂ)
      (fun _ ↦ Complex.continuous_conj.measurable)
  have hUnif_W : ∀ (w : Λ') (ℓ : Fin 3),
      MeasureTheory.pdf.IsUniform (W (w, ℓ))
        (Metric.closedBall (w : ℂ) (Real.exp (-γ * ‖(w : ℂ)‖ ^ 2))) P := fun w ℓ ↦ by
    simpa only [W, Complex.conj_conj, Complex.norm_conj] using
      isUniform_conj (hUnif ⟨starRingEnd ℂ w.1, hw_mem w⟩ ℓ)
  filter_upwards [ae_isFockPhaseRetrievalSet_of_countable_summable_prod hγ hΛ'_count hΛ'_liouv
    ⟨β, hβ_mem, hsum⟩ hIndep_W hUnif_W] with ω hω_pr
  refine isGaborPhaseRetrievalSet_univ_of_fock ?_
  have hset : starRingEnd ℂ '' {Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 3)} =
      {W (w, ℓ) ω | (w : Λ') (ℓ : Fin 3)} := by
    ext v
    constructor
    · rintro ⟨_, ⟨z, ℓ, rfl⟩, rfl⟩
      refine ⟨⟨starRingEnd ℂ (z : ℂ), ⟨z.1, z.2, rfl⟩⟩, ℓ, ?_⟩
      have hsub : (⟨starRingEnd ℂ (starRingEnd ℂ (z : ℂ)),
          hw_mem ⟨starRingEnd ℂ (z : ℂ), ⟨z.1, z.2, rfl⟩⟩⟩ : Λ) = z :=
        Subtype.ext (Complex.conj_conj (z : ℂ))
      simp only [W, hsub]
    · rintro ⟨w, ℓ, rfl⟩
      exact ⟨Z (⟨starRingEnd ℂ w.1, hw_mem w⟩, ℓ) ω, ⟨⟨starRingEnd ℂ w.1, hw_mem w⟩, ℓ, rfl⟩, rfl⟩
  rwa [hset]

/-- Uniform-density (`IsUniformlyDistributed`) formulation of
`ae_isGaborPhaseRetrievalSet_univ_lattice`. -/
theorem ae_isGaborPhaseRetrievalSet_univ_of_isUniformlyDistributed_lattice
    {γ d : ℝ} (hγ : 2 * Real.pi < γ) {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (hdist : IsUniformlyDistributed (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) d)
    (hd : 4 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ↥(Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) × Fin 3 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : ↥(Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) (ℓ : Fin 3),
      MeasureTheory.pdf.IsUniform (Z (z, ℓ))
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsGaborPhaseRetrievalSet Set.univ {Z (z, ℓ) ω | (z) (ℓ : Fin 3)} := by
  have hd_eq : Complex.lowerBeurlingDensity (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) = d :=
    (isUniformlyDistributed_iff_beurlingDensity_eq.mp hdist).2.1
  exact ae_isGaborPhaseRetrievalSet_univ_lattice hγ hω (hd_eq ▸ hd) hIndep hUnif

/-- Real-matrix lattice formulation of random Gabor phase retrieval on `L²(ℝ)` for
`Complex.realMatrixLattice A` (`A.det ≠ 0`, `Complex.lowerBeurlingDensity > 4`). -/
theorem ae_isGaborPhaseRetrievalSet_univ_realMatrixLattice
    {γ : ℝ} (hγ : 2 * Real.pi < γ) {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (hd : 4 < Complex.lowerBeurlingDensity (Complex.realMatrixLattice A))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ↥(Complex.realMatrixLattice A) × Fin 3 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : ↥(Complex.realMatrixLattice A)) (ℓ : Fin 3),
      MeasureTheory.pdf.IsUniform (Z (z, ℓ))
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsGaborPhaseRetrievalSet Set.univ {Z (z, ℓ) ω | (z) (ℓ : Fin 3)} := by
  have him : (starRingEnd ℂ ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I) *
      ((A 0 1 : ℂ) + (A 1 1 : ℂ) * Complex.I)).im = A.det := by
    rw [Matrix.det_fin_two, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_add]
    ring
  have hliouv : IsFockLiouvilleSet (4 * Real.pi)
      (starRingEnd ℂ '' Complex.realMatrixLattice A) := by
    rw [Complex.realMatrixLattice_eq_span_int_pair] at hd ⊢
    exact isFockLiouvilleSet_conj_span_of_density_gt_four (him.symm ▸ hA) hd
  exact ae_isGaborPhaseRetrievalSet_univ_of_liouville hγ
    (Complex.hasBoundedDiskCounts_realMatrixLattice hA) hliouv hIndep hUnif

/-- Stronger three-quarter-sample random Gabor phase retrieval on `realL2` (`L²(ℝ, ℝ)`): for
`2 * π < γ` and `Λ ∈ reflectionInvariantLattices` of density `> 4`, the sample set
`{Z (z, 0) ω | z : Λ} ∪ {Z (z, 1) ω | 0 ≤ z.im}` is a Gabor phase-retrieval uniqueness set in
`realL2` almost surely. -/
theorem ae_isGaborPhaseRetrievalSet_realL2_upperHalf
    {γ : ℝ} (hγ : 2 * Real.pi < γ)
    {Λ : Set ℂ} (hΛ : Λ ∈ reflectionInvariantLattices)
    (hd : 4 < Complex.lowerBeurlingDensity Λ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ × Fin 2 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 2),
      MeasureTheory.pdf.IsUniform (Z (z, ℓ))
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsGaborPhaseRetrievalSet realL2
      ({Z (z, 0) ω | z : Λ} ∪ {Z (z, 1) ω | (z : Λ) (_ : 0 ≤ (z : ℂ).im)}) :=
  ae_isGaborPhaseRetrievalSet_realL2_upperHalf_of_liouville hγ hΛ
    (isFockLiouvilleSet_four_pi_of_mem_reflectionInvariantLattices hΛ hd) hIndep hUnif

/-- Random Gabor phase retrieval on `realL2` (`L²(ℝ, ℝ)`) from two independent perturbations of a
reflection-invariant lattice `Λ ∈ reflectionInvariantLattices` of density `> 4`. -/
theorem ae_isGaborPhaseRetrievalSet_realL2
    {γ : ℝ} (hγ : 2 * Real.pi < γ)
    {Λ : Set ℂ} (hΛ : Λ ∈ reflectionInvariantLattices)
    (hd : 4 < Complex.lowerBeurlingDensity Λ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ × Fin 2 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 2),
      MeasureTheory.pdf.IsUniform (Z (z, ℓ))
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsGaborPhaseRetrievalSet realL2 {Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 2)} :=
  ae_isGaborPhaseRetrievalSet_realL2_of_liouville hγ hΛ
    (isFockLiouvilleSet_four_pi_of_mem_reflectionInvariantLattices hΛ hd) hIndep hUnif

/-- Uniform-density (`IsUniformlyDistributed Λ d`, `4 < d`) formulation of
`ae_isGaborPhaseRetrievalSet_realL2`. -/
theorem ae_isGaborPhaseRetrievalSet_realL2_of_isUniformlyDistributed
    {γ d : ℝ} (hγ : 2 * Real.pi < γ)
    {Λ : Set ℂ} (hΛ : Λ ∈ reflectionInvariantLattices)
    (hdist : IsUniformlyDistributed Λ d) (hd : 4 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ × Fin 2 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 2),
      MeasureTheory.pdf.IsUniform (Z (z, ℓ))
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsGaborPhaseRetrievalSet realL2 {Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 2)} := by
  have hd_eq : Complex.lowerBeurlingDensity Λ = d :=
    (isUniformlyDistributed_iff_beurlingDensity_eq.mp hdist).2.1
  exact ae_isGaborPhaseRetrievalSet_realL2 hγ hΛ (hd_eq ▸ hd) hIndep hUnif

/-- Separated single-perturbation random Gabor phase retrieval on `evenRealL2` (`L²_e(ℝ, ℝ)`):
for `2 * π < γ` and `Λ ∈ reflectionInvariantLattices` of density `> 4`, a single independent
uniform perturbation `Z : Λ → Ω → ℂ` on `Metric.closedBall z (exp (-γ ‖z‖²))` yields a separated
Gabor phase-retrieval uniqueness set in `evenRealL2` almost surely. -/
theorem ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2
    {γ : ℝ} (hγ : 2 * Real.pi < γ)
    {Λ : Set ℂ} (hΛ : Λ ∈ reflectionInvariantLattices)
    (hd : 4 < Complex.lowerBeurlingDensity Λ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ z : Λ,
      MeasureTheory.pdf.IsUniform (Z z)
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, Metric.IsUniformlyDiscrete (Set.range fun z : Λ ↦ Z z ω) ∧
      IsGaborPhaseRetrievalSet evenRealL2 (Set.range fun z : Λ ↦ Z z ω) :=
  ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2_of_liouville hγ hΛ
    (isFockLiouvilleSet_four_pi_of_mem_reflectionInvariantLattices hΛ hd) hIndep hUnif

/-- Uniform-density (`IsUniformlyDistributed Λ d`, `4 < d`) formulation of
`ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2`. -/
theorem ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2_of_isUniformlyDistributed
    {γ d : ℝ} (hγ : 2 * Real.pi < γ)
    {Λ : Set ℂ} (hΛ : Λ ∈ reflectionInvariantLattices)
    (hdist : IsUniformlyDistributed Λ d) (hd : 4 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ z : Λ,
      MeasureTheory.pdf.IsUniform (Z z)
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, Metric.IsUniformlyDiscrete (Set.range fun z : Λ ↦ Z z ω) ∧
      IsGaborPhaseRetrievalSet evenRealL2 (Set.range fun z : Λ ↦ Z z ω) := by
  have hd_eq : Complex.lowerBeurlingDensity Λ = d :=
    (isUniformlyDistributed_iff_beurlingDensity_eq.mp hdist).2.1
  exact ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2 hγ hΛ (hd_eq ▸ hd) hIndep hUnif

/-! ### 3. Translation Invariance of Lattice Liouville Sets -/

/-- If a planar lattice `Λ = span ℤ {ω₁, ω₂}` (`(conj ω₁ * ω₂).im ≠ 0`) is a Liouville set for
`BargmannFockSpace α`, then every right translate `Λ - w` (`(· - w) '' Λ`) is also a Liouville
set for `BargmannFockSpace α`. -/
theorem isFockLiouvilleSet_lattice_sub {α : ℝ} [hα : Fact (0 < α)] {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (hΛ : IsFockLiouvilleSet α (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) (w : ℂ) :
    IsFockLiouvilleSet α ((· - w) '' (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) := by
  have hα_pos : 0 < α := hα.out
  have hs_lt : latticeArea ω₁ ω₂ < Real.pi / α := (isFockLiouvilleSet_lattice_iff hω).mp hΛ
  have hs_pos : 0 < latticeArea ω₁ ω₂ := by
    rw [latticeArea_apply]; exact abs_pos.mpr hω
  have hmul_lt : α * latticeArea ω₁ ω₂ < Real.pi := by
    have := (lt_div_iff₀ hα_pos).mp hs_lt
    linarith
  have hα_lt_div : α < Real.pi / latticeArea ω₁ ω₂ := (lt_div_iff₀ hs_pos).mpr hmul_lt
  let ε : ℝ := (Real.pi / latticeArea ω₁ ω₂ - α) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have : Fact (0 < α + ε) := ⟨by linarith⟩
  have hs_lt_ε : latticeArea ω₁ ω₂ < Real.pi / (α + ε) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 : α + ε < Real.pi / latticeArea ω₁ ω₂ := by dsimp only [ε]; linarith
    have h2 := (lt_div_iff₀ hs_pos).mp h1
    linarith
  have hΛ_ε : IsFockLiouvilleSet (α + ε) (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) :=
    (isFockLiouvilleSet_lattice_iff hω).mpr hs_lt_ε
  rw [isFockLiouvilleSet_iff] at hΛ_ε ⊢
  intro F ⟨M, hM⟩
  obtain ⟨F_w, hF_w⟩ := bargmannFock_shift_mem hε_pos F (-w)
  have hbd : ∃ C : ℝ, ∀ z ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ), ‖F_w z‖ ≤ C :=
    ⟨M, fun z hz ↦ by
      rw [hF_w z, ← sub_eq_add_neg]
      exact hM (z - w) ⟨z, hz, rfl⟩⟩
  obtain ⟨c, hc⟩ := hΛ_ε F_w hbd
  refine ⟨c, fun z ↦ ?_⟩
  have hz := hc (z + w)
  rw [hF_w (z + w), add_neg_cancel_right] at hz
  exact hz

/-- Left-addition form `(w + ·) '' Λ` of `isFockLiouvilleSet_lattice_sub`. -/
theorem isFockLiouvilleSet_lattice_add {α : ℝ} [Fact (0 < α)] {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (hΛ : IsFockLiouvilleSet α (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) (w : ℂ) :
    IsFockLiouvilleSet α ((w + ·) '' (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) := by
  have heq : ((w + ·) '' (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) =
      ((· - (-w)) '' (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) := by
    ext z; simp [sub_neg_eq_add, add_comm]
  rw [heq]
  exact isFockLiouvilleSet_lattice_sub hω hΛ (-w)

/-- Right-subtraction translation invariance for `Complex.realMatrixLattice A` (`A.det ≠ 0`). -/
theorem isFockLiouvilleSet_realMatrixLattice_sub {α : ℝ} [Fact (0 < α)]
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (hΛ : IsFockLiouvilleSet α (Complex.realMatrixLattice A)) (w : ℂ) :
    IsFockLiouvilleSet α ((· - w) '' Complex.realMatrixLattice A) := by
  have him : (starRingEnd ℂ ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I) *
      ((A 0 1 : ℂ) + (A 1 1 : ℂ) * Complex.I)).im = A.det := by
    rw [Matrix.det_fin_two, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_add]
    ring
  rw [Complex.realMatrixLattice_eq_span_int_pair] at hΛ ⊢
  exact isFockLiouvilleSet_lattice_sub (him.symm ▸ hA) hΛ w

/-- Left-addition translation invariance for `Complex.realMatrixLattice A` (`A.det ≠ 0`). -/
theorem isFockLiouvilleSet_realMatrixLattice_add {α : ℝ} [Fact (0 < α)]
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (hΛ : IsFockLiouvilleSet α (Complex.realMatrixLattice A)) (w : ℂ) :
    IsFockLiouvilleSet α ((w + ·) '' Complex.realMatrixLattice A) := by
  have heq : ((w + ·) '' Complex.realMatrixLattice A) =
      ((· - (-w)) '' Complex.realMatrixLattice A) := by
    ext z; simp [sub_neg_eq_add, add_comm]
  rw [heq]
  exact isFockLiouvilleSet_realMatrixLattice_sub hA hΛ (-w)

/-! ### 4. Unconditional Deterministic Gabor and Fock Density Lower Bounds -/

private lemma isFockLiouvilleSet_squareLattice_of_lt {α v : ℝ} [hα : Fact (0 < α)] (hv : 0 < v)
    (hv_sq : v ^ 2 < Real.pi / α) :
    IsFockLiouvilleSet α (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ) ∧
      (starRingEnd ℂ (v : ℂ) * (Complex.I * (v : ℂ))).im ≠ 0 := by
  have him : (starRingEnd ℂ (v : ℂ) * (Complex.I * (v : ℂ))).im = v ^ 2 := by
    simp only [Complex.conj_ofReal, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, add_zero, one_mul]
    ring
  have hω : (starRingEnd ℂ (v : ℂ) * (Complex.I * (v : ℂ))).im ≠ 0 := by
    rw [him]; exact (sq_pos_of_pos hv).ne'
  refine ⟨(isFockLiouvilleSet_lattice_iff hω).mpr ?_, hω⟩
  rwa [latticeArea_apply, him, abs_of_pos (sq_pos_of_pos hv)]

/-- For every `d > 12`, there exists a uniformly distributed uniqueness set `U ⊆ ℂ` for the Gabor
phase retrieval problem in `L²(ℝ)` (`Set.univ`) having uniform density `d`. -/
theorem exists_gaborPhaseRetrievalSet_univ_of_gt_twelve {d : ℝ} (hd : 12 < d) :
    ∃ U : Set ℂ, IsUniformlyDistributed U d ∧ IsGaborPhaseRetrievalSet Set.univ U := by
  have hv := sqrt_three_div_mem_Ioo hd
  have hv_sq : Real.sqrt (3 / d) ^ 2 < Real.pi / (4 * Real.pi) := by
    rw [Real.sq_sqrt (by positivity), show Real.pi / (4 * Real.pi) = 1 / 4 by
      field_simp [Real.pi_pos.ne']]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact exists_gaborPhaseRetrievalSet_univ_of_squareLattice_liouville hd
    (isFockLiouvilleSet_squareLattice_of_lt hv.1 hv_sq).1

/-- For every `d > 6`, there exists a uniformly distributed uniqueness set `U ⊆ ℂ` for the Gabor
phase retrieval problem in `realL2` (`L²(ℝ, ℝ)`) having uniform density `d`. -/
theorem exists_gaborPhaseRetrievalSet_realL2_of_gt_six {d : ℝ} (hd : 6 < d) :
    ∃ U : Set ℂ, IsUniformlyDistributed U d ∧ IsGaborPhaseRetrievalSet realL2 U := by
  have hv := sqrt_three_div_two_mul_mem_Ioo hd
  have hv_sq : Real.sqrt (3 / (2 * d)) ^ 2 < Real.pi / (4 * Real.pi) := by
    rw [Real.sq_sqrt (by positivity), show Real.pi / (4 * Real.pi) = 1 / 4 by
      field_simp [Real.pi_pos.ne']]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  obtain ⟨hL, hω⟩ := isFockLiouvilleSet_squareLattice_of_lt hv.1 hv_sq
  exact exists_gaborPhaseRetrievalSet_realL2_of_shiftedSquare_liouville hd
    (isFockLiouvilleSet_lattice_add hω hL _)

/-- For every `d > 3`, there exists a separated (`Metric.IsUniformlyDiscrete`), uniformly
distributed uniqueness set `U ⊆ ℂ` for the Gabor phase retrieval problem in `evenRealL2`
(`L²_e(ℝ, ℝ)`) having uniform density `d`. -/
theorem exists_separated_gaborPhaseRetrievalSet_evenRealL2_of_gt_three {d : ℝ} (hd : 3 < d) :
    ∃ U : Set ℂ, Metric.IsUniformlyDiscrete U ∧ IsUniformlyDistributed U d ∧
      IsGaborPhaseRetrievalSet evenRealL2 U := by
  have hv := sqrt_three_div_four_mul_mem_Ioo hd
  have hv_sq : Real.sqrt (3 / (4 * d)) ^ 2 < Real.pi / (4 * Real.pi) := by
    rw [Real.sq_sqrt (by positivity), show Real.pi / (4 * Real.pi) = 1 / 4 by
      field_simp [Real.pi_pos.ne']]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  obtain ⟨hL, hω⟩ := isFockLiouvilleSet_squareLattice_of_lt hv.1 hv_sq
  exact exists_separated_gaborPhaseRetrievalSet_evenRealL2_of_quarterFull_liouville hd
    (isFockLiouvilleSet_lattice_add hω hL _)

/-- Density threshold table `d_1 = 12`, `d_2 = 6`, `d_3 = 3` indexed by `Fin 3`. -/
def gaborDensityThreshold : Fin 3 → ℝ :=
  ![12, 6, 3]

/-- Signal-class table `X_1 = L²(ℝ)`, `X_2 = L²(ℝ, ℝ)`, `X_3 = L²_e(ℝ, ℝ)` indexed by `Fin 3`. -/
def gaborSignalClass : Fin 3 → Set (Lp ℂ 2 (volume : Measure ℝ)) :=
  ![Set.univ, realL2, evenRealL2]

/-- Evaluation of `gaborDensityThreshold` at `0`. -/
@[simp]
theorem gaborDensityThreshold_zero : gaborDensityThreshold 0 = 12 := by rfl

/-- Evaluation of `gaborDensityThreshold` at `1`. -/
@[simp]
theorem gaborDensityThreshold_one : gaborDensityThreshold 1 = 6 := by rfl

/-- Evaluation of `gaborDensityThreshold` at `2`. -/
@[simp]
theorem gaborDensityThreshold_two : gaborDensityThreshold 2 = 3 := by rfl

/-- Evaluation of `gaborSignalClass` at `0`. -/
@[simp]
theorem gaborSignalClass_zero : gaborSignalClass 0 = Set.univ := by rfl

/-- Evaluation of `gaborSignalClass` at `1`. -/
@[simp]
theorem gaborSignalClass_one : gaborSignalClass 1 = realL2 := by rfl

/-- Evaluation of `gaborSignalClass` at `2`. -/
@[simp]
theorem gaborSignalClass_two : gaborSignalClass 2 = evenRealL2 := by rfl

/-- Unified three-part Gabor phase-retrieval density theorem: for each `j : Fin 3` and every
`d > gaborDensityThreshold j`, there exists a uniformly distributed uniqueness set `U` for the
Gabor phase retrieval problem in `gaborSignalClass j` with uniform density `d`, and for `j = 2`
(`evenRealL2`) `U` is also separated. -/
theorem exists_gaborPhaseRetrievalSet_density_lower_bound (j : Fin 3) {d : ℝ}
    (hd : gaborDensityThreshold j < d) :
    ∃ U : Set ℂ, IsUniformlyDistributed U d ∧
      IsGaborPhaseRetrievalSet (gaborSignalClass j) U ∧
      (j = 2 → Metric.IsUniformlyDiscrete U) := by
  fin_cases j
  · obtain ⟨U, hdist, hpr⟩ := exists_gaborPhaseRetrievalSet_univ_of_gt_twelve (by simpa using hd)
    exact ⟨U, hdist, hpr, fun h ↦ absurd h (by decide)⟩
  · obtain ⟨U, hdist, hpr⟩ := exists_gaborPhaseRetrievalSet_realL2_of_gt_six (by simpa using hd)
    exact ⟨U, hdist, hpr, fun h ↦ absurd h (by decide)⟩
  · obtain ⟨U, hud, hdist, hpr⟩ :=
      exists_separated_gaborPhaseRetrievalSet_evenRealL2_of_gt_three (by simpa using hd)
    exact ⟨U, hdist, hpr, fun _ ↦ hud⟩

/-- Perturbing any planar lattice `Λ = span ℤ {ω₁, ω₂}` of fundamental area `s(Λ) < π / (4 * α)` by
three `exp (-γ ‖z‖²)`-close sequences (`γ > 2 * α`) satisfying `IsAngleCondition` yields a
finite-density uniqueness set for phase retrieval in `BargmannFockSpace α`. -/
theorem isFockPhaseRetrievalSet_of_lattice_area_lt {α γ : ℝ} [Fact (0 < α)] (hγ : 2 * α < γ)
    {ω₁ ω₂ : ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (harea : latticeArea ω₁ ω₂ < Real.pi / (4 * α))
    {a b c : ↥(Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) → ℂ}
    (ha : IsFClose a Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hb : IsFClose b Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hc : IsFClose c Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)))
    (hang : IsAngleCondition α γ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) a b c) :
    IsFockPhaseRetrievalSet α (Set.range a ∪ Set.range b ∪ Set.range c) ∧
      Complex.HasBoundedDiskCounts (Set.range a ∪ Set.range b ∪ Set.range c) := by
  have hliouv : IsFockLiouvilleSet (4 * α) (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) :=
    (isFockLiouvilleSet_lattice_iff hω).mpr harea
  have hfin_Λ : Complex.HasBoundedDiskCounts (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) :=
    Complex.hasBoundedDiskCounts_span_int_pair hω
  have hclose_bd : ∀ {seq : ↥(Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) → ℂ},
      IsFClose seq Subtype.val (fun z ↦ Real.exp (-γ * ‖z‖ ^ 2)) →
      Complex.HasBoundedDiskCounts (Set.range seq) := by
    intro seq hseq
    rcases isFClose_iff.mp hseq with ⟨κ, hκ_pos, hκ⟩
    obtain ⟨K, hK⟩ := hfin_Λ.forall_radius (R := 1 + κ) (by linarith)
    refine Complex.hasBoundedDiskCounts_iff.mpr ⟨1, zero_lt_one, K, fun z₀ ↦ ?_⟩
    have hγ_pos : 0 < γ := by
      have hα_pos : 0 < α := Fact.out
      linarith
    have hmap : ∀ u ∈ Set.range seq ∩ Metric.closedBall z₀ 1,
        ∃ x : ↥(Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ),
          seq x = u ∧ (x : ℂ) ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ∩
            Metric.closedBall z₀ (1 + κ) := by
      rintro _ ⟨⟨x, rfl⟩, hball⟩
      refine ⟨x, rfl, x.2, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hball ⊢
      have hexp_le : Real.exp (-γ * ‖(x : ℂ)‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖(x : ℂ)‖])
      have hdx : ‖seq x - (x : ℂ)‖ ≤ κ :=
        (hκ x).trans ((mul_le_mul_of_nonneg_left hexp_le hκ_pos.le).trans_eq (mul_one κ))
      have htri : ‖(x : ℂ) - z₀‖ ≤ ‖(x : ℂ) - seq x‖ + ‖seq x - z₀‖ := by
        simpa using norm_add_le ((x : ℂ) - seq x) (seq x - z₀)
      rw [norm_sub_rev (x : ℂ) (seq x)] at htri
      linarith
    choose g hg_eq hg_mem using hmap
    let G : ↥(Set.range seq ∩ Metric.closedBall z₀ 1) →
        ↥((Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ∩ Metric.closedBall z₀ (1 + κ)) :=
      fun u ↦ ⟨(g u.1 u.2 : ℂ), hg_mem u.1 u.2⟩
    have hG_inj : Function.Injective G := by
      intro u₁ u₂ h
      have hval : (G u₁).1 = (G u₂).1 := congrArg Subtype.val h
      have hsub_eq : g u₁.1 u₁.2 = g u₂.1 u₂.2 := Subtype.ext hval
      exact Subtype.ext ((hg_eq u₁.1 u₁.2).symm.trans (by rw [hsub_eq, hg_eq u₂.1 u₂.2]))
    have : Finite ↥((Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ∩
        Metric.closedBall z₀ (1 + κ)) := (hK z₀).1.to_subtype
    have hfin_u : (Set.range seq ∩ Metric.closedBall z₀ 1).Finite :=
      Set.finite_coe_iff.mp (Finite.of_injective G hG_inj)
    refine ⟨hfin_u, ?_⟩
    have hinj_valG : Function.Injective (Subtype.val ∘ G) := Subtype.val_injective.comp hG_inj
    have hncard_eq : (Set.range (Subtype.val ∘ G)).ncard =
        (Set.range seq ∩ Metric.closedBall z₀ 1).ncard := by
      rw [Set.ncard_range_of_injective hinj_valG, Nat.card_coe_set_eq]
    have hsub_range : Set.range (Subtype.val ∘ G) ⊆
        (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ∩ Metric.closedBall z₀ (1 + κ) := by
      rintro _ ⟨u, rfl⟩
      exact (G u).2
    exact (hncard_eq ▸ Set.ncard_le_ncard hsub_range (hK z₀).1).trans (hK z₀).2
  exact ⟨isFockPhaseRetrievalSet_of_isAngleCondition hγ hliouv ha hb hc hang,
    ((hclose_bd ha).union (hclose_bd hb)).union (hclose_bd hc)⟩

/-- General Fock phase-retrieval density existence theorem: for every `α > 0` and every
`d > 12 * α / π`, there exists a uniformly distributed uniqueness set `U ⊆ ℂ` for the phase
retrieval problem in `BargmannFockSpace α` having finite uniform density `d`. -/
theorem exists_fockPhaseRetrievalSet_of_gt_twelve_mul_div_pi {α d : ℝ} [hα : Fact (0 < α)]
    (hd : 12 * α / Real.pi < d) :
    ∃ U : Set ℂ, IsUniformlyDistributed U d ∧ IsFockPhaseRetrievalSet α U := by
  have hα_pos : 0 < α := hα.out
  have hd_pos : 0 < d := (div_pos (by positivity) Real.pi_pos).trans hd
  let v : ℝ := Real.sqrt (3 / d)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hv_sq_eq : v ^ 2 = 3 / d := Real.sq_sqrt (by positivity)
  have hv_sq_lt : v ^ 2 < Real.pi / (4 * α) := by
    rw [hv_sq_eq, div_lt_div_iff₀ hd_pos (by positivity)]
    have := (div_lt_iff₀ Real.pi_pos).mp hd
    linarith
  let Γ : Set ℂ := (Submodule.span ℤ ({(v : ℂ), Complex.I * (v : ℂ)} : Set ℂ) : Set ℂ)
  have hLiouv : IsFockLiouvilleSet (4 * α) Γ :=
    (isFockLiouvilleSet_squareLattice_of_lt hv_pos hv_sq_lt).1
  let γ : ℝ := 3 * α
  have hγ_gt : 2 * α < γ := by dsimp only [γ]; linarith
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  let U : Set ℂ :=
    Set.range (rightPerturbA Γ) ∪ Set.range (rightPerturbB v γ Γ) ∪
      Set.range (rightPerturbC v γ Γ)
  have hU_pr : IsFockPhaseRetrievalSet α U :=
    isFockPhaseRetrievalSet_of_areUniformlyNoncollinear hγ_gt hLiouv
      (isFClose_rightPerturbA γ Γ)
      (isFClose_rightPerturbB hv_pos γ Γ)
      (isFClose_rightPerturbC hv_pos γ Γ)
      (areUniformlyNoncollinear_rightPerturb hv_pos γ Γ)
  have hU_dist : IsUniformlyDistributed U d := by
    have hΓ_ud : Metric.IsUniformlyDiscreteWith v Γ := isUniformlyDiscreteWith_squareLattice hv_pos
    have hΓ_dist : IsUniformlyDistributed Γ (v⁻¹ ^ 2) := isUniformlyDistributed_squareLattice hv_pos
    obtain ⟨hd_ab, hd_ac, hd_bc⟩ := disjoint_range_rightPerturb hΓ_ud γ
    have ha_d := isUniformlyDistributed_range_of_isFClose_exp hΓ_dist
      (injective_rightPerturbA Γ) hγ_nn (isFClose_rightPerturbA γ Γ)
    have hb_d := isUniformlyDistributed_range_of_isFClose_exp hΓ_dist
      (injective_rightPerturbB hΓ_ud γ) hγ_nn (isFClose_rightPerturbB hv_pos γ Γ)
    have hc_d := isUniformlyDistributed_range_of_isFClose_exp hΓ_dist
      (injective_rightPerturbC hΓ_ud γ) hγ_nn (isFClose_rightPerturbC hv_pos γ Γ)
    have h3 : IsUniformlyDistributed U (v⁻¹ ^ 2 + v⁻¹ ^ 2 + v⁻¹ ^ 2) :=
      isUniformlyDistributed_union_disjoint (hd_ac.union_left hd_bc)
        (isUniformlyDistributed_union_disjoint hd_ab ha_d hb_d) hc_d
    have hd_eq : v⁻¹ ^ 2 + v⁻¹ ^ 2 + v⁻¹ ^ 2 = d := by
      rw [show v⁻¹ ^ 2 + v⁻¹ ^ 2 + v⁻¹ ^ 2 = 3 * v⁻¹ ^ 2 by ring, inv_pow, hv_sq_eq]
      field_simp [hd_pos.ne']
    rwa [hd_eq] at h3
  exact ⟨U, hU_dist, hU_pr⟩

/-- Concrete intended-domain non-vacuity witness: the scaled Gaussian lattice
`(1 / 3) (ℤ + i ℤ) = Complex.realMatrixLattice (rectLatticeMatrix (1 / 3) (1 / 3))` belongs to
`reflectionInvariantLattices`, is uniformly distributed of density `9 > 4`, is a Liouville set for
`BargmannFockSpace (4 * π)`, yet fails Gabor phase retrieval on `realL2` prior to perturbation. -/
theorem thirdGaussianIntegers_mem_reflectionInvariant_and_liouville :
    let Λ := Complex.realMatrixLattice (rectLatticeMatrix (1 / 3) (1 / 3))
    Λ ∈ reflectionInvariantLattices ∧
      IsUniformlyDistributed Λ 9 ∧
      4 < Complex.lowerBeurlingDensity Λ ∧
      IsFockLiouvilleSet (4 * Real.pi) Λ ∧
      ¬ IsGaborPhaseRetrievalSet realL2 Λ := by
  intro Λ
  have hmem : Λ ∈ reflectionInvariantLattices :=
    mem_reflectionInvariantLattices_iff.mpr ⟨1 / 3, 1 / 3, by norm_num, by norm_num, Or.inl rfl⟩
  have hdet : (rectLatticeMatrix (1 / 3) (1 / 3)).det ≠ 0 := by
    rw [det_rectLatticeMatrix]; norm_num
  have hdens : Complex.lowerBeurlingDensity Λ = 9 := by
    rw [Complex.lowerBeurlingDensity_realMatrixLattice hdet, det_rectLatticeMatrix]
    norm_num
  have hdist : IsUniformlyDistributed Λ 9 := by
    have h := isUniformlyDistributed_rectLatticeMatrix (p := 1 / 3) (q := 1 / 3)
      (by norm_num) (by norm_num)
    have h9 : |(1 / 3 : ℝ) * (1 / 3)|⁻¹ = 9 := by norm_num
    rwa [h9] at h
  have h4 : 4 < Complex.lowerBeurlingDensity Λ := by rw [hdens]; norm_num
  exact ⟨hmem, hdist, h4, isFockLiouvilleSet_four_pi_of_mem_reflectionInvariantLattices hmem h4,
    not_isGaborPhaseRetrievalSet_realL2_of_mem_reflectionInvariantLattices hmem⟩

end Papers.arxiv_2308_00385
