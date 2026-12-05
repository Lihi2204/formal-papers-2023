module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Gholamzadeh, Behrooz Khadem, "A
   Hybrid Image Encryption Scheme based on Chaos and a DPA-Resistant Sbox", arXiv:2312.15280,
   https://arxiv.org/abs/2312.15280. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.ChiSquare
public import CslibFrontier.Probability.Entropy
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Image Encryption Security Metrics

This module formalizes the 8-bit grayscale image carrier and the cryptographic evaluation metrics
from Section 2 of `arXiv:2312.15280` (`paper.md:34-103`): empirical pixel histograms, Shannon
information entropy (Eq. (4)), Pearson's chi-square goodness-of-fit statistic (Eq. (3) and Tables
1, 6, 12), differential attack metrics NPCR and UACI (§2-2), and sample pixel correlation
(Eqs. (5)–(8)).

Shannon entropy and Pearson chi-square are built directly on the canonical upstream declarations
`Cslib.Probability.PMF.entropy` and `Cslib.Probability.PMF.chiSquare`.

## Main definitions

* `Papers.arxiv_2312_15280.GrayImage`: an $M \times N$ 8-bit grayscale image over `ZMod 256`.
* `Papers.arxiv_2312_15280.imagePMF`: the empirical pixel histogram as a `PMF (ZMod 256)`.
* `Papers.arxiv_2312_15280.imageEntropy`: Shannon entropy in bits (Eq. (4)).
* `Papers.arxiv_2312_15280.pearsonChiSquare`: Pearson $\chi^2$ uniformity statistic.
* `Papers.arxiv_2312_15280.eq3ChiSquare`: the literal formula printed in Eq. (3) (`paper.md:41`).
* `Papers.arxiv_2312_15280.npcr`, `Papers.arxiv_2312_15280.uaci`: NPCR and UACI metrics.
* `Papers.arxiv_2312_15280.sampleMean`, `sampleVariance`, `sampleCov`, `sampleCorr`: sample
  correlation statistics (Eqs. (5)–(8)).

## Main results

* `Papers.arxiv_2312_15280.imageEntropy_le_eight`, `imageEntropy_const`,
  `imageEntropy_le_logb_card`, `imageEntropy_eq_one_of_balanced_two`.
* `Papers.arxiv_2312_15280.pearsonChiSquare_eq_sum`, `pearsonChiSquare_const`,
  `pearsonChiSquare_balanced_two`, `pearsonChiSquare_ge_of_mem_pair`.
* `Papers.arxiv_2312_15280.eq3ChiSquare_ne_pearsonChiSquare_256`: explicit counterexample
  documenting the scaling discrepancy in printed Eq. (3) relative to Table 1 (`paper.md:41, 141`).
* `Papers.arxiv_2312_15280.abs_sampleCorr_le_one`, `sampleCorr_self`, `sampleCorr_const_sub`.
-/

public section

namespace Papers.arxiv_2312_15280

open Cslib.Probability.PMF
open scoped ENNReal

/-- An $M \times N$ 8-bit grayscale image with pixel intensities in `ZMod 256`. -/
abbrev GrayImage (M N : ℕ) := Fin M × Fin N → ZMod 256

/-- Constant image assigning every coordinate in `ι` the gray level `c : ZMod 256`. -/
def constImage {ι : Type*} (c : ZMod 256) : ι → ZMod 256 := fun _ ↦ c

/-- Evaluation of a constant image at any pixel coordinate. -/
@[simp] theorem constImage_apply {ι : Type*} (c : ZMod 256) (p : ι) :
    constImage c p = c := by rfl

/-- The all-black $M \times N$ grayscale image (every pixel equal to `0`). -/
def blackImage {M N : ℕ} : GrayImage M N := constImage 0

/-- `blackImage` equals `constImage 0`. -/
theorem blackImage_eq_constImage {M N : ℕ} :
    blackImage (M := M) (N := N) = constImage 0 := by rfl

/-- Every pixel of `blackImage` equals `0`. -/
@[simp] theorem blackImage_apply {M N : ℕ} (p : Fin M × Fin N) :
    blackImage p = 0 := by rfl

/-- The all-white $M \times N$ grayscale image (every pixel equal to `255`). -/
def whiteImage {M N : ℕ} : GrayImage M N := constImage 255

/-- `whiteImage` equals `constImage 255`. -/
theorem whiteImage_eq_constImage {M N : ℕ} :
    whiteImage (M := M) (N := N) = constImage 255 := by rfl

/-- Every pixel of `whiteImage` equals `255`. -/
@[simp] theorem whiteImage_apply {M N : ℕ} (p : Fin M × Fin N) :
    whiteImage p = 255 := by rfl

/-- The uniform mid-gray $M \times N$ image (every pixel equal to `128`, Figure 4 / Table 4,
`paper.md:218-237`). -/
def midGrayImage {M N : ℕ} : GrayImage M N := constImage 128

/-- `midGrayImage` equals `constImage 128`. -/
theorem midGrayImage_eq_constImage {M N : ℕ} :
    midGrayImage (M := M) (N := N) = constImage 128 := by rfl

/-- Every pixel of `midGrayImage` equals `128`. -/
@[simp] theorem midGrayImage_apply {M N : ℕ} (p : Fin M × Fin N) :
    midGrayImage p = 128 := by rfl

/-! ### Pixel Histogram and Empirical Distribution -/

/-- Histogram bin count $v_k$: the number of pixels in `img` having intensity `v`. -/
def pixelCount {ι : Type*} [Fintype ι] (img : ι → ZMod 256) (v : ZMod 256) : ℕ :=
  (Finset.univ.filter fun p ↦ img p = v).card

/-- Filter-cardinality characterization of `pixelCount`. -/
theorem pixelCount_eq_card_filter {ι : Type*} [Fintype ι] (img : ι → ZMod 256) (v : ZMod 256) :
    pixelCount img v = (Finset.univ.filter fun p ↦ img p = v).card := by rfl

/-- The histogram bin counts sum to the total number of pixels. -/
theorem sum_pixelCount {ι : Type*} [Fintype ι] (img : ι → ZMod 256) :
    ∑ v : ZMod 256, pixelCount img v = Fintype.card ι := by
  simpa only [pixelCount, Finset.card_univ] using
    (Finset.card_eq_sum_card_fiberwise (f := img) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Pixel counts of a constant image: all pixels fall in bin `c`. -/
theorem pixelCount_const {ι : Type*} [Fintype ι] (c v : ZMod 256) :
    pixelCount (constImage (ι := ι) c) v = if c = v then Fintype.card ι else 0 := by
  simp only [pixelCount, constImage_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Permuting pixel positions leaves every histogram count unchanged. -/
theorem pixelCount_comp_equiv {ι : Type*} [Fintype ι] (img : ι → ZMod 256)
    (σ : Equiv.Perm ι) (v : ZMod 256) :
    pixelCount (img ∘ σ) v = pixelCount img v := by
  simp only [pixelCount, Function.comp_apply]
  refine Finset.card_bij (fun p _ ↦ σ p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact σ.injective h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨σ.symm q, by simp [hq], by simp⟩

/-- Applying a bijective S-box permutes histogram bins without changing their values. -/
theorem pixelCount_comp_sbox {ι : Type*} [Fintype ι] (img : ι → ZMod 256)
    (sbox : Equiv.Perm (ZMod 256)) (v : ZMod 256) :
    pixelCount (sbox ∘ img) v = pixelCount img (sbox.symm v) := by
  simp only [pixelCount, Function.comp_apply]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact sbox.eq_symm_apply.symm

/-- Empirical pixel intensity distribution of an image as a `PMF (ZMod 256)`, obtained by pushing
forward the uniform distribution on pixel coordinates along `img`. -/
noncomputable def imagePMF {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) : PMF (ZMod 256) :=
  (uniformOfFintype ι).map img

/-- Point mass of `imagePMF` in `ℝ≥0∞`: frequency count divided by total pixels. -/
theorem imagePMF_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) (v : ZMod 256) :
    imagePMF img v = (pixelCount img v : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞) := by
  rw [imagePMF, PMF.map_apply, tsum_fintype]
  simp only [uniformOfFintype_apply, pixelCount]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hfilt : (Finset.univ.filter fun p ↦ v = img p) = Finset.univ.filter fun p ↦ img p = v := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  rw [hfilt]

/-- Real-valued probability mass of `imagePMF`: $P(v) = v_k / |\iota|$. -/
theorem imagePMF_apply_toReal {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) (v : ZMod 256) :
    (imagePMF img v).toReal = (pixelCount img v : ℝ) / (Fintype.card ι : ℝ) := by
  rw [imagePMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- The empirical distribution of a constant image is the Dirac point mass `PMF.pure c`. -/
@[simp] theorem imagePMF_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ZMod 256) :
    imagePMF (constImage (ι := ι) c) = PMF.pure c := by
  ext v
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have htop : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [imagePMF_apply, pixelCount_const, PMF.pure_apply]
  by_cases h : c = v
  · subst h
    simp only [ite_true]
    exact ENNReal.div_self hcard htop
  · have h' : v ≠ c := Ne.symm h
    simp [h, h']

/-- Pixel permutation does not change the empirical pixel distribution. -/
@[simp] theorem imagePMF_comp_equiv {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) (σ : Equiv.Perm ι) :
    imagePMF (img ∘ σ) = imagePMF img := by
  ext v
  rw [imagePMF_apply, imagePMF_apply, pixelCount_comp_equiv]

/-- Applying an S-box maps the empirical distribution by `PMF.map`. -/
theorem imagePMF_comp_sbox {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) (sbox : Equiv.Perm (ZMod 256)) :
    imagePMF (sbox ∘ img) = (imagePMF img).map sbox := by
  rw [imagePMF, imagePMF, PMF.map_comp]

/-! ### Shannon Information Entropy (Eq. (4)) -/

/-- Shannon information entropy (in bits) of an 8-bit grayscale image (Eq. (4), `paper.md:48-53`),
directly defined via `Cslib.Probability.PMF.entropy`. -/
noncomputable def imageEntropy {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) : ℝ :=
  Cslib.Probability.PMF.entropy (imagePMF img)

/-- Expansion of `imageEntropy` matching Eq. (4) (`paper.md:51`):
$H = \sum_{v \in \mathbb{Z}/256\mathbb{Z}} P(v) \log_2 (1 / P(v))$ with $0 \log_2(1/0) = 0$. -/
theorem imageEntropy_eq_sum {ι : Type*} [Fintype ι] [Nonempty ι] (img : ι → ZMod 256) :
    imageEntropy img = ∑ v : ZMod 256, (imagePMF img v).toReal *
      Real.logb 2 ((imagePMF img v).toReal)⁻¹ := by
  rw [imageEntropy, entropy_eq_sum_surprisal]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [surprisal, Real.logb_inv]

/-- Shannon entropy of any image is nonnegative. -/
theorem imageEntropy_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (img : ι → ZMod 256) :
    0 ≤ imageEntropy img :=
  entropy_nonneg (imagePMF img)

private theorem logb_two_256 : Real.logb 2 (256 : ℝ) = 8 := by
  have h : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  norm_num

/-- Every 8-bit grayscale image has Shannon entropy at most `8` bits (`paper.md:48`). -/
theorem imageEntropy_le_eight {ι : Type*} [Fintype ι] [Nonempty ι] (img : ι → ZMod 256) :
    imageEntropy img ≤ 8 := by
  have h := entropy_le_log_card (imagePMF img)
  rw [ZMod.card, Nat.cast_ofNat, logb_two_256] at h
  exact h

/-- A perfectly uniform 8-bit image attains the ideal Shannon entropy of `8` bits
(`paper.md:48`). -/
theorem imageEntropy_eq_eight_of_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    {img : ι → ZMod 256} (h : imagePMF img = uniformOfFintype (ZMod 256)) :
    imageEntropy img = 8 := by
  rw [imageEntropy, h, entropy_uniform, ZMod.card, Nat.cast_ofNat, logb_two_256]

/-- Any constant image (in particular black or white) has Shannon entropy `0`
(Table 1, `paper.md:141`). -/
@[simp] theorem imageEntropy_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ZMod 256) :
    imageEntropy (constImage (ι := ι) c) = 0 := by
  rw [imageEntropy, imagePMF_const, entropy_pure]

/-- Permuting pixel coordinates does not alter Shannon entropy. -/
@[simp] theorem imageEntropy_comp_equiv {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) (σ : Equiv.Perm ι) :
    imageEntropy (img ∘ σ) = imageEntropy img := by
  rw [imageEntropy, imagePMF_comp_equiv, imageEntropy]

/-- Applying any bijective S-box pixelwise preserves Shannon entropy. -/
@[simp] theorem imageEntropy_comp_sbox {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) (sbox : Equiv.Perm (ZMod 256)) :
    imageEntropy (sbox ∘ img) = imageEntropy img := by
  rw [imageEntropy, imagePMF_comp_sbox, entropy_map_of_injective _ sbox.injective, imageEntropy]

/-- Support-size upper bound: if every pixel of `img` lies in `S : Finset (ZMod 256)`, then
`imageEntropy img ≤ Real.logb 2 S.card`. -/
theorem imageEntropy_le_logb_card {ι : Type*} [Fintype ι] [Nonempty ι]
    {img : ι → ZMod 256} {S : Finset (ZMod 256)} (hS : ∀ p, img p ∈ S) :
    imageEntropy img ≤ Real.logb 2 (S.card : ℝ) := by
  let f : ι → {v : ZMod 256 // v ∈ S} := fun p ↦ ⟨img p, hS p⟩
  have himg : img = Subtype.val ∘ f := rfl
  rw [imageEntropy, himg, imagePMF, ← PMF.map_comp,
    entropy_map_of_injective _ Subtype.val_injective]
  have h := entropy_le_log_card ((uniformOfFintype ι).map f)
  simpa only [Fintype.card_coe] using h

/-- Exact entropy of a balanced two-value image: if two distinct gray levels `a ≠ b` each occur on
exactly half of the pixels, then `imageEntropy img = 1` bit. -/
theorem imageEntropy_eq_one_of_balanced_two {ι : Type*} [Fintype ι] [Nonempty ι]
    {img : ι → ZMod 256} {a b : ZMod 256} (hab : a ≠ b)
    (ha : 2 * pixelCount img a = Fintype.card ι)
    (hb : 2 * pixelCount img b = Fintype.card ι) :
    imageEntropy img = 1 := by
  let g : Bool → ZMod 256 := fun t ↦ match t with | true => a | false => b
  have hg : Function.Injective g := by
    intro t₁ t₂ h
    cases t₁ <;> cases t₂ <;> simp [g, hab, hab.symm] at h ⊢
  have hzero : ∀ v : ZMod 256, v ≠ a → v ≠ b → pixelCount img v = 0 := by
    intro v hva hvb
    have hsum := sum_pixelCount img
    have hpair : pixelCount img a + pixelCount img b = Fintype.card ι := by omega
    have hle : pixelCount img a + pixelCount img b + pixelCount img v ≤
        ∑ w : ZMod 256, pixelCount img w := by
      have hsub : ({a, b, v} : Finset (ZMod 256)) ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.sum_le_sum_of_subset (f := pixelCount img) hsub
      have hmem1 : a ∉ ({b, v} : Finset (ZMod 256)) := by simp [hab, hva.symm]
      have hmem2 : b ∉ ({v} : Finset (ZMod 256)) := by simp [hvb.symm]
      rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton] at h1
      omega
    omega
  have hpmf : imagePMF img = (uniformOfFintype Bool).map g := by
    ext v
    rw [imagePMF_apply, PMF.map_apply, tsum_fintype]
    simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, g]
    have hcard0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases hva : v = a
    · subst hva
      have hcast : (Fintype.card ι : ℝ≥0∞) = 2 * (pixelCount img v : ℝ≥0∞) := by
        exact_mod_cast ha.symm
      have hne : (pixelCount img v : ℝ≥0∞) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hcast; exact hcard0 hcast
      have htop : (pixelCount img v : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hlhs : (pixelCount img v : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
        rw [hcast, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          mul_assoc, ENNReal.inv_mul_cancel hne htop, mul_one]
      rw [hlhs]
      simp [hab]
    · by_cases hvb : v = b
      · subst hvb
        have hcast : (Fintype.card ι : ℝ≥0∞) = 2 * (pixelCount img v : ℝ≥0∞) := by
          exact_mod_cast hb.symm
        have hne : (pixelCount img v : ℝ≥0∞) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hcast; exact hcard0 hcast
        have htop : (pixelCount img v : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hlhs : (pixelCount img v : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
          rw [hcast, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            mul_assoc, ENNReal.inv_mul_cancel hne htop, mul_one]
        rw [hlhs]
        simp [hab.symm]
      · simp [hzero v hva hvb, hva, hvb]
  rw [imageEntropy, hpmf, entropy_map_of_injective _ hg, entropy_uniform, Fintype.card_bool,
    Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-! ### Pearson's Chi-Square Distribution Analysis (Eq. (3) and Tables 1, 6, 12) -/

private theorem support_subset_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) :
    (imagePMF img).support ⊆ (uniformOfFintype (ZMod 256)).support := by
  intro v _
  simp [PMF.mem_support_iff, uniformOfFintype_apply]

/-- Standard Pearson chi-square goodness-of-fit statistic against the uniform 8-bit histogram,
defined as `|ι| * Cslib.Probability.PMF.chiSquare (imagePMF img) (uniformOfFintype (ZMod 256))`.
This matches the numerical values computed in Tables 1, 6, and 12 of `arXiv:2312.15280`. -/
noncomputable def pearsonChiSquare {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) : ℝ :=
  (Fintype.card ι : ℝ) *
    Cslib.Probability.PMF.chiSquare (imagePMF img) (uniformOfFintype (ZMod 256))

/-- Count-based sum formula for `pearsonChiSquare`:
$\chi^2 = \sum_{k=0}^{255} \frac{(v_k - e)^2}{e}$ with expected count $e = |\iota| / 256$. -/
theorem pearsonChiSquare_eq_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) :
    pearsonChiSquare img =
      ∑ k : ZMod 256,
        ((pixelCount img k : ℝ) - (Fintype.card ι : ℝ) / 256) ^ 2 /
          ((Fintype.card ι : ℝ) / 256) := by
  rw [pearsonChiSquare, chiSquare_eq_sum (support_subset_uniform img), Finset.mul_sum]
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [imagePMF_apply_toReal, uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  field_simp

/-- The Pearson chi-square statistic is nonnegative. -/
theorem pearsonChiSquare_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (img : ι → ZMod 256) :
    0 ≤ pearsonChiSquare img :=
  mul_nonneg (Nat.cast_nonneg _) (chiSquare_nonneg _ _)

/-- The Pearson chi-square statistic vanishes if and only if the histogram is perfectly uniform. -/
theorem pearsonChiSquare_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (img : ι → ZMod 256) :
    pearsonChiSquare img = 0 ↔ imagePMF img = uniformOfFintype (ZMod 256) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pearsonChiSquare, mul_eq_zero, or_iff_right hN,
    chiSquare_eq_zero_iff (support_subset_uniform img)]

/-- Permuting pixel positions preserves the Pearson chi-square statistic. -/
@[simp] theorem pearsonChiSquare_comp_equiv {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) (σ : Equiv.Perm ι) :
    pearsonChiSquare (img ∘ σ) = pearsonChiSquare img := by
  rw [pearsonChiSquare, imagePMF_comp_equiv, pearsonChiSquare]

/-- Applying any bijective S-box pixelwise preserves the Pearson chi-square statistic. -/
@[simp] theorem pearsonChiSquare_comp_sbox {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) (sbox : Equiv.Perm (ZMod 256)) :
    pearsonChiSquare (sbox ∘ img) = pearsonChiSquare img := by
  rw [pearsonChiSquare_eq_sum, pearsonChiSquare_eq_sum]
  refine Fintype.sum_equiv sbox.symm _ _ fun k ↦ ?_
  rw [pixelCount_comp_sbox]

/-- Exact Pearson chi-square value of any constant image: $\chi^2 = 255 \cdot |\iota|$.
For a $256 \times 256$ image ($|\iota| = 65{,}536$), this equals $16{,}711{,}680$
(Table 1, `paper.md:141`; Table 12, `paper.md:533`). -/
theorem pearsonChiSquare_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ZMod 256) :
    pearsonChiSquare (constImage (ι := ι) c) = 255 * (Fintype.card ι : ℝ) := by
  rw [pearsonChiSquare, chiSquare_eq_sum_div_sub_one (support_subset_uniform _), imagePMF_const]
  have hsum : ∑ a : ZMod 256,
      ((PMF.pure c) a).toReal ^ 2 / ((uniformOfFintype (ZMod 256)) a).toReal = 256 := by
    rw [Finset.sum_eq_single c]
    · simp [PMF.pure_apply, uniformOfFintype_apply]
    · intro b _ hbc
      simp [PMF.pure_apply, hbc]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [hsum]
  ring

/-- Exact Pearson chi-square value of a balanced two-value image: $\chi^2 = 127 \cdot |\iota|$.
For a $256 \times 256$ image ($|\iota| = 65{,}536$), this equals $8{,}323{,}072$
(Table 1, Round 1, `paper.md:142`). -/
theorem pearsonChiSquare_balanced_two {ι : Type*} [Fintype ι] [Nonempty ι]
    {img : ι → ZMod 256} {a b : ZMod 256} (hab : a ≠ b)
    (ha : 2 * pixelCount img a = Fintype.card ι)
    (hb : 2 * pixelCount img b = Fintype.card ι) :
    pearsonChiSquare img = 127 * (Fintype.card ι : ℝ) := by
  rw [pearsonChiSquare, chiSquare_eq_sum_div_sub_one (support_subset_uniform _)]
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hzero : ∀ v : ZMod 256, v ≠ a → v ≠ b → pixelCount img v = 0 := by
    intro v hva hvb
    have hsum := sum_pixelCount img
    have hle : pixelCount img a + pixelCount img b + pixelCount img v ≤
        ∑ w : ZMod 256, pixelCount img w := by
      have hsub : ({a, b, v} : Finset (ZMod 256)) ⊆ Finset.univ := Finset.subset_univ _
      have h1 := Finset.sum_le_sum_of_subset (f := pixelCount img) hsub
      have hmem1 : a ∉ ({b, v} : Finset (ZMod 256)) := by simp [hab, hva.symm]
      have hmem2 : b ∉ ({v} : Finset (ZMod 256)) := by simp [hvb.symm]
      rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton] at h1
      omega
    omega
  have hsum : ∑ k : ZMod 256,
      (imagePMF img k).toReal ^ 2 / ((uniformOfFintype (ZMod 256)) k).toReal = 128 := by
    rw [← Finset.sum_subset (s₁ := ({a, b} : Finset (ZMod 256))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hab]
      have hpa : (imagePMF img a).toReal = 1 / 2 := by
        rw [imagePMF_apply_toReal]
        have : (2 : ℝ) * (pixelCount img a : ℝ) = (Fintype.card ι : ℝ) := by exact_mod_cast ha
        field_simp
        linarith
      have hpb : (imagePMF img b).toReal = 1 / 2 := by
        rw [imagePMF_apply_toReal]
        have : (2 : ℝ) * (pixelCount img b : ℝ) = (Fintype.card ι : ℝ) := by exact_mod_cast hb
        field_simp
        linarith
      rw [hpa, hpb]
      simp only [uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      norm_num
    · intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [imagePMF_apply_toReal, hzero v hv.1 hv.2]
      simp
  rw [hsum]
  ring

/-- Lower bound on Pearson chi-square for any image taking values in a two-element set `{a, b}`:
$\chi^2 \ge 127 \cdot |\iota|$. -/
theorem pearsonChiSquare_ge_of_mem_pair {ι : Type*} [Fintype ι] [Nonempty ι]
    {img : ι → ZMod 256} {a b : ZMod 256} (hab : a ≠ b)
    (hmem : ∀ p, img p = a ∨ img p = b) :
    127 * (Fintype.card ι : ℝ) ≤ pearsonChiSquare img := by
  rw [pearsonChiSquare, chiSquare_eq_sum_div_sub_one (support_subset_uniform _)]
  have hzero : ∀ v : ZMod 256, v ≠ a → v ≠ b → pixelCount img v = 0 := by
    intro v hva hvb
    rw [pixelCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    rcases hmem p with h | h
    · rw [h]; exact hva.symm
    · rw [h]; exact hvb.symm
  have hpa_pb : (imagePMF img a).toReal + (imagePMF img b).toReal = 1 := by
    have htot := sum_pixelCount img
    have hsplit : pixelCount img a + pixelCount img b = Fintype.card ι := by
      rw [← htot, ← Finset.sum_subset (s₁ := ({a, b} : Finset (ZMod 256))) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hab]
      · intro v _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        exact hzero v hv.1 hv.2
    have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [imagePMF_apply_toReal, imagePMF_apply_toReal, ← add_div]
    have : (pixelCount img a : ℝ) + (pixelCount img b : ℝ) = (Fintype.card ι : ℝ) := by
      exact_mod_cast hsplit
    rw [this, div_self hN]
  have hsum : ∑ k : ZMod 256,
      (imagePMF img k).toReal ^ 2 / ((uniformOfFintype (ZMod 256)) k).toReal =
      256 * ((imagePMF img a).toReal ^ 2 + (imagePMF img b).toReal ^ 2) := by
    rw [← Finset.sum_subset (s₁ := ({a, b} : Finset (ZMod 256))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hab]
      simp only [uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      ring
    · intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [imagePMF_apply_toReal, hzero v hv.1 hv.2]
      simp
  have hsq : (1 / 2 : ℝ) ≤ (imagePMF img a).toReal ^ 2 + (imagePMF img b).toReal ^ 2 := by
    nlinarith [sq_nonneg ((imagePMF img a).toReal - (imagePMF img b).toReal)]
  have hge : (127 : ℝ) ≤
      (∑ k : ZMod 256,
        (imagePMF img k).toReal ^ 2 / ((uniformOfFintype (ZMod 256)) k).toReal) - 1 := by
    rw [hsum]
    linarith
  have hN_nonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The literal chi-square formula printed in Equation (3) (`paper.md:41`):
$\sum_{k=0}^{255} \left(\frac{v_k - e}{e}\right)^2$, which squares the denominator $e$ as well. -/
noncomputable def eq3ChiSquare {ι : Type*} [Fintype ι] (img : ι → ZMod 256) : ℝ :=
  ∑ k : ZMod 256,
    (((pixelCount img k : ℝ) - (Fintype.card ι : ℝ) / 256) /
      ((Fintype.card ι : ℝ) / 256)) ^ 2

/-- Relation between printed Eq. (3) and standard Pearson chi-square: Eq. (3) divides the standard
statistic by the expected bin count $e = |\iota| / 256$. -/
theorem eq3ChiSquare_eq_mul_pearsonChiSquare {ι : Type*} [Fintype ι] [Nonempty ι]
    (img : ι → ZMod 256) :
    eq3ChiSquare img = (256 / (Fintype.card ι : ℝ)) * pearsonChiSquare img := by
  rw [eq3ChiSquare, pearsonChiSquare_eq_sum, Finset.mul_sum]
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp

/-- Standard Pearson chi-square of the $256 \times 256$ white image equals `16711680`
(exact match with Table 1, `paper.md:141`). -/
theorem pearsonChiSquare_whiteImage_256 :
    pearsonChiSquare (whiteImage (M := 256) (N := 256)) = 16711680 := by
  rw [whiteImage, pearsonChiSquare_const]
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- Literal Eq. (3) evaluated on the $256 \times 256$ white image equals `65280`. -/
theorem eq3ChiSquare_whiteImage_256 :
    eq3ChiSquare (whiteImage (M := 256) (N := 256)) = 65280 := by
  rw [eq3ChiSquare_eq_mul_pearsonChiSquare, pearsonChiSquare_whiteImage_256]
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- Witness documenting the printed-formula discrepancy in Eq. (3) (`paper.md:41`): on the
$256 \times 256$ white image, Eq. (3) yields `65280`, whereas standard Pearson $\chi^2$ yields
`16711680` as reported in Table 1 (`paper.md:141`). -/
theorem eq3ChiSquare_ne_pearsonChiSquare_256 :
    eq3ChiSquare (whiteImage (M := 256) (N := 256)) ≠
      pearsonChiSquare (whiteImage (M := 256) (N := 256)) := by
  rw [eq3ChiSquare_whiteImage_256, pearsonChiSquare_whiteImage_256]
  norm_num

/-! ### Differential Attack Metrics: NPCR and UACI (§2-2, Tables 2, 4, 5, 10) -/

/-- Number of pixel coordinates where two grayscale images differ. -/
def hammingDist {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 256) : ℕ :=
  (Finset.univ.filter fun p ↦ c₁ p ≠ c₂ p).card

/-- Filter-cardinality characterization of `hammingDist`. -/
theorem hammingDist_eq_card_filter {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 256) :
    hammingDist c₁ c₂ = (Finset.univ.filter fun p ↦ c₁ p ≠ c₂ p).card := by rfl

/-- Number of nonzero pixels in a grayscale image. -/
def hammingWeight {ι : Type*} [Fintype ι] (c : ι → ZMod 256) : ℕ :=
  (Finset.univ.filter fun p ↦ c p ≠ 0).card

/-- Filter-cardinality characterization of `hammingWeight`. -/
theorem hammingWeight_eq_card_filter {ι : Type*} [Fintype ι] (c : ι → ZMod 256) :
    hammingWeight c = (Finset.univ.filter fun p ↦ c p ≠ 0).card := by rfl

/-- Hamming distance equals the Hamming weight of the pixelwise difference. -/
theorem hammingDist_eq_hammingWeight_sub {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 256) :
    hammingDist c₁ c₂ = hammingWeight (fun p ↦ c₂ p - c₁ p) := by
  simp only [hammingDist, hammingWeight]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_ne_zero, ne_comm]

/-- Permuting pixel positions preserves Hamming weight. -/
theorem hammingWeight_comp_equiv {ι : Type*} [Fintype ι] (c : ι → ZMod 256)
    (σ : Equiv.Perm ι) :
    hammingWeight (c ∘ σ) = hammingWeight c := by
  simp only [hammingWeight, Function.comp_apply]
  refine Finset.card_bij (fun p _ ↦ σ p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact σ.injective h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨σ.symm q, by simp [hq], by simp⟩

/-- Hamming distance to the all-zero image equals the Hamming weight. -/
theorem hammingDist_const_zero {ι : Type*} [Fintype ι] (c : ι → ZMod 256) :
    hammingDist (constImage 0) c = hammingWeight c := by
  simp only [hammingDist, hammingWeight, constImage_apply]
  congr 1
  ext p
  simp [ne_comm]

/-- Number of Pixels Change Rate (NPCR) as a fraction in $[0, 1]$ (§2-2, `paper.md:34, 75-77`). -/
noncomputable def npcr {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 256) : ℝ :=
  (hammingDist c₁ c₂ : ℝ) / (Fintype.card ι : ℝ)

/-- Ratio characterization of `npcr`. -/
theorem npcr_eq_div {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 256) :
    npcr c₁ c₂ = (hammingDist c₁ c₂ : ℝ) / (Fintype.card ι : ℝ) := by rfl

/-- Unified Average Changing Intensity (UACI) as a fraction in $[0, 1]$ (§2-2,
`paper.md:34, 75-77`). -/
noncomputable def uaci {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 256) : ℝ :=
  (∑ p : ι, |((c₁ p).val : ℝ) - ((c₂ p).val : ℝ)| / 255) / (Fintype.card ι : ℝ)

/-- NPCR is nonnegative. -/
theorem npcr_nonneg {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 256) :
    0 ≤ npcr c₁ c₂ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- NPCR is at most `1`. -/
theorem npcr_le_one {ι : Type*} [Fintype ι] [Nonempty ι] (c₁ c₂ : ι → ZMod 256) :
    npcr c₁ c₂ ≤ 1 := by
  rw [npcr, div_le_one (by exact_mod_cast Fintype.card_pos)]
  exact_mod_cast Finset.card_filter_le Finset.univ _

/-- NPCR between identical images is `0`. -/
@[simp] theorem npcr_self {ι : Type*} [Fintype ι] (c : ι → ZMod 256) :
    npcr c c = 0 := by
  simp [npcr, hammingDist]

/-- NPCR vanishes if and only if the two images are equal. -/
theorem npcr_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (c₁ c₂ : ι → ZMod 256) :
    npcr c₁ c₂ = 0 ↔ c₁ = c₂ := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [npcr, div_eq_zero_iff, or_iff_left hN, Nat.cast_eq_zero, hammingDist,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    ext p
    by_contra hne
    exact h (Finset.mem_univ p) hne
  · rintro rfl p _ hne
    exact hne rfl

/-- UACI is nonnegative. -/
theorem uaci_nonneg {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 256) :
    0 ≤ uaci c₁ c₂ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (by norm_num))
    (Nat.cast_nonneg _)

/-- UACI between identical images is `0`. -/
@[simp] theorem uaci_self {ι : Type*} [Fintype ι] (c : ι → ZMod 256) :
    uaci c c = 0 := by
  simp [uaci]

/-- Pointwise bound: UACI never exceeds NPCR (since $|c_1(p) - c_2(p)| \le 255$ whenever
$c_1(p) \neq c_2(p)$ and equals $0$ otherwise). -/
theorem uaci_le_npcr {ι : Type*} [Fintype ι] (c₁ c₂ : ι → ZMod 256) :
    uaci c₁ c₂ ≤ npcr c₁ c₂ := by
  rw [uaci, npcr]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsum : (hammingDist c₁ c₂ : ℝ) =
      ∑ p : ι, if c₁ p ≠ c₂ p then (1 : ℝ) else 0 := by
    rw [hammingDist, ← Finset.sum_boole]
  rw [hsum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases h : c₁ p = c₂ p
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, ite_true]
    rw [div_le_one (by norm_num : (0 : ℝ) < 255)]
    have h1 : ((c₁ p).val : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ (ZMod.val_lt (c₁ p))
    have h2 : ((c₂ p).val : ℝ) ≤ 255 := by exact_mod_cast Nat.le_of_lt_succ (ZMod.val_lt (c₂ p))
    have h1' : (0 : ℝ) ≤ ((c₁ p).val : ℝ) := Nat.cast_nonneg _
    have h2' : (0 : ℝ) ≤ ((c₂ p).val : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith

/-- UACI is at most `1`. -/
theorem uaci_le_one {ι : Type*} [Fintype ι] [Nonempty ι] (c₁ c₂ : ι → ZMod 256) :
    uaci c₁ c₂ ≤ 1 :=
  (uaci_le_npcr c₁ c₂).trans (npcr_le_one c₁ c₂)

/-! ### Sample Correlation Statistics (Eqs. (5)–(8)) -/

/-- Sample mean $E(x) = \frac{1}{N} \sum_{i=1}^N x_i$ (Eq. (5), `paper.md:86`). -/
noncomputable def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, x i

/-- Sample variance $D(x) = \frac{1}{N} \sum_{i=1}^N (x_i - E(x))^2$ (Eq. (6), `paper.md:91`). -/
noncomputable def sampleVariance {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (x i - sampleMean x) ^ 2

/-- Sample covariance $\mathrm{cov}(x, y) = \frac{1}{N} \sum_{i=1}^N (x_i - E(x))(y_i - E(y))$
(Eq. (7), `paper.md:96`). -/
noncomputable def sampleCov {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)

/-- Sample Pearson correlation coefficient
$r_{xy} = \frac{\mathrm{cov}(x, y)}{\sqrt{D(x) D(y)}}$ (Eq. (8), `paper.md:101`). -/
noncomputable def sampleCorr {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  sampleCov x y / Real.sqrt (sampleVariance x * sampleVariance y)

/-- Sample variance is nonnegative. -/
theorem sampleVariance_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ sampleVariance x :=
  mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Any sample vector taking two distinct real values has strictly positive sample variance. -/
theorem sampleVariance_pos_of_ne {N : ℕ} {x : Fin N → ℝ} {i₀ i₁ : Fin N}
    (hne : x i₀ ≠ x i₁) : 0 < sampleVariance x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Fin.pos i₀)
  rw [sampleVariance]
  refine mul_pos (div_pos one_pos hNpos) ?_
  have hne_mean : x i₀ - sampleMean x ≠ 0 ∨ x i₁ - sampleMean x ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by linarith)
  rcases hne_mean with h0 | h1
  · exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero h0⟩
  · exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₁, Finset.mem_univ _, sq_pos_of_ne_zero h1⟩

/-- Sample covariance of a vector with itself equals its sample variance. -/
theorem sampleCov_self {N : ℕ} (x : Fin N → ℝ) : sampleCov x x = sampleVariance x := by
  simp only [sampleCov, sampleVariance, sq]

/-- Cauchy–Schwarz inequality for sample covariance:
$|\mathrm{cov}(x, y)| \le \sqrt{D(x) D(y)}$. -/
theorem abs_sampleCov_le {N : ℕ} (x y : Fin N → ℝ) :
    |sampleCov x y| ≤ Real.sqrt (sampleVariance x * sampleVariance y) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin N ↦ x i - sampleMean x) (fun i : Fin N ↦ y i - sampleMean y)
  have hsq : sampleCov x y ^ 2 ≤ sampleVariance x * sampleVariance y := by
    rw [sampleCov, sampleVariance, sampleVariance]
    have hinv : (0 : ℝ) ≤ (1 / (N : ℝ)) ^ 2 := sq_nonneg _
    calc ((1 / (N : ℝ)) * ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2
        = (1 / (N : ℝ)) ^ 2 * (∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2 := by
          ring
      _ ≤ (1 / (N : ℝ)) ^ 2 *
            ((∑ i : Fin N, (x i - sampleMean x) ^ 2) *
              (∑ i : Fin N, (y i - sampleMean y) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hinv
      _ = ((1 / (N : ℝ)) * ∑ i : Fin N, (x i - sampleMean x) ^ 2) *
            ((1 / (N : ℝ)) * ∑ i : Fin N, (y i - sampleMean y) ^ 2) := by
          ring
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Correlation bound: whenever both samples have positive variance, $|r_{xy}| \le 1$. -/
theorem abs_sampleCorr_le_one {N : ℕ} {x y : Fin N → ℝ}
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    |sampleCorr x y| ≤ 1 := by
  have hden : 0 < Real.sqrt (sampleVariance x * sampleVariance y) :=
    Real.sqrt_pos.mpr (mul_pos hx hy)
  rw [sampleCorr, abs_div, abs_of_pos hden, div_le_one hden]
  exact abs_sampleCov_le x y

/-- Identical samples with positive variance have correlation coefficient `1`. -/
theorem sampleCorr_self {N : ℕ} {x : Fin N → ℝ} (hx : 0 < sampleVariance x) :
    sampleCorr x x = 1 := by
  rw [sampleCorr, sampleCov_self, Real.sqrt_mul_self hx.le, div_self hx.ne']

/-- Antithetic samples `y i = c - x i` with positive variance have correlation coefficient `-1`. -/
theorem sampleCorr_const_sub {N : ℕ} (hN : 0 < N) (c : ℝ) {x : Fin N → ℝ}
    (hx : 0 < sampleVariance x) :
    sampleCorr x (fun i ↦ c - x i) = -1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmean : sampleMean (fun i ↦ c - x i) = c - sampleMean x := by
    rw [sampleMean, sampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hdiff : ∀ i : Fin N, (c - x i) - sampleMean (fun j ↦ c - x j) = -(x i - sampleMean x) := by
    intro i; rw [hmean]; ring
  have hvar : sampleVariance (fun i ↦ c - x i) = sampleVariance x := by
    simp only [sampleVariance, hdiff, neg_sq]
  have hcov : sampleCov x (fun i ↦ c - x i) = -sampleVariance x := by
    simp only [sampleCov, sampleVariance, hdiff, mul_neg, Finset.sum_neg_distrib, mul_neg, sq]
  rw [sampleCorr, hcov, hvar, Real.sqrt_mul_self hx.le, neg_div, div_self hx.ne']

end Papers.arxiv_2312_15280
