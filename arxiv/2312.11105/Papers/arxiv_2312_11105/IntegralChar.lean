module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Christian Weiß, "Weak
   Poissonian box correlations of higher order", arXiv:2312.11105 (v2),
   https://arxiv.org/abs/2312.11105. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11105.BoxIntegral

import PaperLib.NumberTheory.Equidistribution.Discrepancy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Integral Characterization of Higher-Order Weak Poissonian Box Correlations

Exact Lebesgue volumes of nearest-integer balls and ball intersections on $[0, 1)$, finite-$N$
integral identities for the auxiliary density product $G_\beta \cdot H_\beta$, the unconditional
integral characterization of $(k, \beta)$-Poissonian box correlations for $0 < \beta < 1$ and for
$(k, \beta) = (2, 1)$, the conditional $\beta = 1$ characterization with target `phiTrue`, and the
impossibility of the recursive `phiRec` formula at $(k, \beta) = (3, 1)$ from Fiedler and Weiß,
*"Weak Poissonian box correlations of higher order"* (`arXiv:2312.11105v2`), formalized under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.11105».circleBall_fract`,
  `Papers.«arxiv-2312.11105».volume_real_circleBall`,
  `Papers.«arxiv-2312.11105».setIntegral_Ico_indicator_circleBall_one`,
  `Papers.«arxiv-2312.11105».volume_real_circleBall_inter`: circular-ball invariance mod $1$ and
  exact Lebesgue measures of single balls ($0 \le r < 1/2$) and pairwise intersections
  ($0 \le r < 1/4$).
* `Papers.«arxiv-2312.11105».measurable_boxDensityG`,
  `Papers.«arxiv-2312.11105».measurable_boxDensityH`,
  `Papers.«arxiv-2312.11105».integrableOn_boxDensityG_mul_boxDensityH_pi_Icc`,
  `Papers.«arxiv-2312.11105».integrableOn_boxDensityG_mul_boxDensityH_pi_Ico`,
  `Papers.«arxiv-2312.11105».setIntegral_boxDensityG_mul_boxDensityH_pi_Icc_eq_Ico`:
  measurability, integrability, and equality of $[0, 1)^{k-1}$ and $[0, 1]^{k-1}$ integrals for
  `boxDensityG * boxDensityH`.
* `Papers.«arxiv-2312.11105».setIntegral_boxDensityG_mul_boxDensityH_succ`,
  `Papers.«arxiv-2312.11105».setIntegral_boxDensityG_mul_boxDensityH_two`: exact finite-$N$
  decomposition of $\int_{[0,1]^{k-1}} G_\beta \cdot H_\beta$ into off-diagonal and diagonal box
  correlation integrals.
* `Papers.«arxiv-2312.11105».rpow_mul_boxCorr_const_eq_sum_descFactorial`: anchor-neighborhood
  falling-factorial representation of symmetric `boxCorr`.
* `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_iff_integral_boxDensity_of_lt_one`,
  `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_iff_integral_boxDensity_Ico_of_lt_one`:
  unconditional equivalence for $0 < \beta < 1$ and $k \ge 2$.
* `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_two_one_iff_integral_boxDensity`,
  `Papers.«arxiv-2312.11105».hasPoissonianBoxCorr_iff_integral_boxDensity_one_of_pred`,
  `Papers.«arxiv-2312.11105».forall_le_hasPoissonianBoxCorr_one_iff_integral_boxDensity`,
  `Papers.«arxiv-2312.11105».not_hasPoissonianBoxCorr_and_integral_boxDensity_phiRec_three`:
  unconditional $(2, 1)$ equivalence, conditional single-order and unconditional cumulative
  $(k, 1)$ equivalences with `phiTrue`, and refutation of the recursive `phiRec` formula at
  $(k, \beta) = (3, 1)$.

## Source correspondence

* `main.tex` (`arXiv:2312.11105v2`, Sections 1–2):
  - `\label{thm:poiss_corr_eq_def_fun_G_H}` (lines 143–165, proof lines 371–414):
    `volume_real_circleBall`, `volume_real_circleBall_inter`,
    `setIntegral_boxDensityG_mul_boxDensityH_succ`, `setIntegral_boxDensityG_mul_boxDensityH_two`,
    `hasPoissonianBoxCorr_iff_integral_boxDensity_of_lt_one`,
    `hasPoissonianBoxCorr_two_one_iff_integral_boxDensity`,
    `hasPoissonianBoxCorr_iff_integral_boxDensity_one_of_pred`,
    `forall_le_hasPoissonianBoxCorr_one_iff_integral_boxDensity`,
    `not_hasPoissonianBoxCorr_and_integral_boxDensity_phiRec_three`.

## Formalization Notes

* See `README.md#formalization-notes`. At $\beta = 1$ and $k \ge 3$, the diagonal contribution
  in `\label{thm:poiss_corr_eq_def_fun_G_H}` involves the integrated $(k - 1, 1)$-box correlation
  statistic $R_{k-1,1}$ (with limit $\prod_{l \ne j} s_l^2$ when $(k - 1, 1)$-box correlations
  hold, giving `phiTrue`) rather than $\varphi(s_1, \dots, \hat{s}_j, \dots, s_{k-1})$ (`phiRec`),
  since the integral of $G_1 \cdot H_1$ at order $k - 1$ already contains lower-order diagonal
  terms that do not reappear inside $R_{k-1,1}$. Theorem
  `not_hasPoissonianBoxCorr_and_integral_boxDensity_phiRec_three` proves that for *every* sequence
  $x : \mathbb{N} \to \mathbb{R}$, $(3, 1)$-Poissonian box correlations and convergence of
  $\int_{[0,1]^2} G_1 \cdot H_1$ to `phiRec 2 s` are mutually incompatible.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2312_11105

private lemma mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p (fun _ ↦ Classical.propDecidable _) s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p (fun _ ↦ Classical.propDecidable _) s a

private lemma cfilter_subset {α : Type*} {p : α → Prop} {s : Finset α} :
    @Finset.filter α p (fun _ ↦ Classical.propDecidable _) s ⊆ s :=
  @Finset.filter_subset α p (fun _ ↦ Classical.propDecidable _) s

private lemma card_cfilter_eq_sum {α : Type*} (s : Finset α) (p : α → Prop) (g : α → ℝ)
    (h1 : ∀ a ∈ s, p a → g a = 1) (h0 : ∀ a ∈ s, ¬ p a → g a = 0) :
    ((@Finset.filter α p (fun _ ↦ Classical.propDecidable _) s).card : ℝ) = ∑ a ∈ s, g a := by
  let F := @Finset.filter α p (fun _ ↦ Classical.propDecidable _) s
  calc (F.card : ℝ) = ∑ _ ∈ F, (1 : ℝ) := by simp
    _ = ∑ a ∈ F, g a := Finset.sum_congr rfl fun a ha ↦
          (h1 a (mem_cfilter.mp ha).1 (mem_cfilter.mp ha).2).symm
    _ = ∑ a ∈ s, g a := Finset.sum_subset cfilter_subset fun a ha hnot ↦
          h0 a ha fun hp ↦ hnot (mem_cfilter.mpr ⟨ha, hp⟩)

private lemma eq_self_or_exists_succAbove {m : ℕ} (j l : Fin (m + 1)) :
    l = j ∨ ∃ r : Fin m, l = j.succAbove r :=
  Fin.succAboveCases j (Or.inl rfl) (fun r ↦ Or.inr ⟨r, rfl⟩) l

/-! ### 1. Lebesgue Volume of Nearest-Integer Balls and Intersections -/

private lemma distInt_sub_eq_min_abs {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    Real.distInt (x - y) = min |x - y| (1 - |x - y|) := by
  rcases le_or_gt y x with hle | hlt
  · have hfr : Int.fract (x - y) = x - y :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith [hx.2, hy.1]⟩
    rw [Real.distInt_eq_min_fract, hfr, abs_of_nonneg (by linarith)]
  · have hfr : Int.fract (y - x) = y - x :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith [hy.2, hx.1]⟩
    rw [Real.distInt_sub_comm, Real.distInt_eq_min_fract, hfr,
      abs_sub_comm, abs_of_nonneg (by linarith)]

/-- `circleBall x r` depends only on the fractional part `Int.fract x`. -/
@[simp, grind =]
theorem circleBall_fract (x r : ℝ) : circleBall (Int.fract x) r = circleBall x r := by
  ext y; simp only [mem_circleBall_iff, Int.fract]
  rw [show x - (⌊x⌋ : ℝ) - y = (x - y) - (⌊x⌋ : ℝ) by ring, Real.distInt_sub_intCast]

private lemma volume_real_Icc_union_Ico {a b c d : ℝ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    volume.real (Set.Icc a b ∪ Set.Ico c d) = (b - a) + (d - c) := by
  have hdisj : Disjoint (Set.Icc a b) (Set.Ico c d) :=
    Set.disjoint_left.mpr fun y h1 h2 ↦ by linarith [h1.2, h2.1]
  have hfin1 : volume (Set.Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; simp
  have hfin2 : volume (Set.Ico c d) ≠ ⊤ := by rw [Real.volume_Ico]; simp
  rw [measureReal_union hdisj measurableSet_Ico hfin1 hfin2, measureReal_def, measureReal_def,
    Real.volume_Icc, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]

private lemma volume_real_circleBall_of_mem_Ico {x r : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    volume.real (circleBall x r) = 2 * r := by
  rcases lt_or_ge x r with hxr | hrx
  · have heq : circleBall x r = Set.Icc 0 (x + r) ∪ Set.Ico (x + 1 - r) 1 := by
      ext y; constructor
      · intro hy; obtain ⟨hy0, hy1, hd⟩ := mem_circleBall_iff.mp hy
        rw [distInt_sub_eq_min_abs hx ⟨hy0, hy1⟩, min_le_iff] at hd
        rcases hd with h1 | h2
        · exact Or.inl ⟨hy0, by linarith [(abs_le.mp h1).1]⟩
        · rcases le_or_gt y x with hle | hgt
          · exfalso; rw [abs_of_nonneg (by linarith)] at h2; linarith
          · rw [abs_of_neg (by linarith)] at h2; exact Or.inr ⟨by linarith, hy1⟩
      · intro hy
        have hyIco : y ∈ Set.Ico (0 : ℝ) 1 := by
          rcases hy with h1 | h2
          · exact ⟨h1.1, by linarith [h1.2]⟩
          · exact ⟨by linarith [hx.1, h2.1], h2.2⟩
        refine mem_circleBall_iff.mpr ⟨hyIco.1, hyIco.2, ?_⟩
        rw [distInt_sub_eq_min_abs hx hyIco, min_le_iff]
        rcases hy with h1 | h2
        · exact Or.inl (abs_le.mpr ⟨by linarith [h1.2], by linarith [h1.1]⟩)
        · right; rw [abs_of_neg (by linarith [h2.1])]; linarith [h2.1]
    rw [heq, volume_real_Icc_union_Ico (by linarith [hx.1]) (by linarith) (by linarith)]; ring
  · rcases lt_or_ge (x + r) 1 with hxr1 | h1xr
    · have heq : circleBall x r = Set.Icc (x - r) (x + r) := by
        ext y; constructor
        · intro hy; obtain ⟨hy0, hy1, hd⟩ := mem_circleBall_iff.mp hy
          rw [distInt_sub_eq_min_abs hx ⟨hy0, hy1⟩, min_le_iff] at hd
          rcases hd with h1 | h2
          · exact ⟨by linarith [(abs_le.mp h1).2], by linarith [(abs_le.mp h1).1]⟩
          · exfalso; rcases le_or_gt y x with hle | hgt
            · rw [abs_of_nonneg (by linarith)] at h2; linarith
            · rw [abs_of_neg (by linarith)] at h2; linarith
        · intro hy
          have hyIco : y ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
          refine mem_circleBall_iff.mpr ⟨hyIco.1, hyIco.2, ?_⟩
          rw [distInt_sub_eq_min_abs hx hyIco, min_le_iff]
          exact Or.inl (abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      rw [heq, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    · have heq : circleBall x r = Set.Icc 0 (x + r - 1) ∪ Set.Ico (x - r) 1 := by
        ext y; constructor
        · intro hy; obtain ⟨hy0, hy1, hd⟩ := mem_circleBall_iff.mp hy
          rw [distInt_sub_eq_min_abs hx ⟨hy0, hy1⟩, min_le_iff] at hd
          rcases hd with h1 | h2
          · exact Or.inr ⟨by linarith [(abs_le.mp h1).2], hy1⟩
          · rcases le_or_gt y x with hle | hgt
            · rw [abs_of_nonneg (by linarith)] at h2; exact Or.inl ⟨hy0, by linarith⟩
            · exfalso; rw [abs_of_neg (by linarith)] at h2; linarith
        · intro hy
          have hyIco : y ∈ Set.Ico (0 : ℝ) 1 := by
            rcases hy with h1 | h2
            · exact ⟨h1.1, by linarith [h1.2, hx.2]⟩
            · exact ⟨by linarith [h2.1], h2.2⟩
          refine mem_circleBall_iff.mpr ⟨hyIco.1, hyIco.2, ?_⟩
          rw [distInt_sub_eq_min_abs hx hyIco, min_le_iff]
          rcases hy with h1 | h2
          · right; rw [abs_of_nonneg (by linarith [h1.2, hx.2])]; linarith [h1.2]
          · exact Or.inl (abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1]⟩)
      rw [heq, volume_real_Icc_union_Ico (by linarith) (by linarith) (by linarith [hx.2])]; ring

/-- Every nearest-integer ball `circleBall x r` with `0 ≤ r < 1 / 2` has Lebesgue volume
`2 * r`. -/
theorem volume_real_circleBall (x : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    volume.real (circleBall x r) = 2 * r := by
  rw [← circleBall_fract x r]
  exact volume_real_circleBall_of_mem_Ico ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ hr0 hr

/-- Integrating the indicator of `circleBall x r` over `[0, 1)` gives `2 * r` when
`0 ≤ r < 1 / 2`. -/
theorem setIntegral_Ico_indicator_circleBall_one (x : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1 / 2) :
    ∫ t in Set.Ico (0 : ℝ) 1, (circleBall x r).indicator (1 : ℝ → ℝ) t = 2 * r := by
  rw [setIntegral_indicator (measurableSet_circleBall x r)]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one,
    Set.inter_eq_right.mpr (circleBall_subset_Ico x r)]
  exact volume_real_circleBall x hr0 hr

private lemma volume_real_preimage_fract_sub {A : Set ℝ} (hA_sub : A ⊆ Set.Ico (0 : ℝ) 1)
    (hA_meas : MeasurableSet A) (y : ℝ) :
    volume.real {t ∈ Set.Ico (0 : ℝ) 1 | Int.fract (t - y) ∈ A} = volume.real A := by
  let y₀ := Int.fract y
  have hy0 : 0 ≤ y₀ := Int.fract_nonneg y
  have hy1 : y₀ < 1 := Int.fract_lt_one y
  let S₁ : Set ℝ := (fun t ↦ t + (1 - y₀)) ⁻¹' (A ∩ Set.Ico (1 - y₀) 1)
  let S₂ : Set ℝ := (fun t ↦ t + (-y₀)) ⁻¹' (A ∩ Set.Ico 0 (1 - y₀))
  have hS_eq : {t ∈ Set.Ico (0 : ℝ) 1 | Int.fract (t - y) ∈ A} = S₁ ∪ S₂ := by
    ext t
    have hfr_y : Int.fract (t - y) = Int.fract (t - y₀) := by
      rw [show t - y = (t - y₀) - (⌊y⌋ : ℝ) by dsimp [y₀]; rw [Int.fract]; ring]
      exact Int.fract_sub_intCast (t - y₀) ⌊y⌋
    simp only [Set.mem_ofPred_eq, hfr_y, Set.mem_union, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_Ico, S₁, S₂]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, htA⟩
      rcases lt_or_ge t y₀ with hlt | hge
      · have hfl : ⌊t - y₀⌋ = -1 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hfr : Int.fract (t - y₀) = t + (1 - y₀) := by rw [Int.fract, hfl]; push_cast; ring
        exact Or.inl ⟨hfr ▸ htA, by linarith, by linarith⟩
      · have hfr : Int.fract (t - y₀) = t + (-y₀) := by
          rw [show t + (-y₀) = t - y₀ by ring]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        exact Or.inr ⟨hfr ▸ htA, by linarith, by linarith⟩
    · rintro (⟨htA, h1, h2⟩ | ⟨htA, h1, h2⟩)
      · have hfl : ⌊t - y₀⌋ = -1 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        have hfr : Int.fract (t - y₀) = t + (1 - y₀) := by rw [Int.fract, hfl]; push_cast; ring
        exact ⟨⟨by linarith, by linarith⟩, by rwa [hfr]⟩
      · have hfr : Int.fract (t - y₀) = t + (-y₀) := by
          rw [show t + (-y₀) = t - y₀ by ring]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        exact ⟨⟨by linarith, by linarith⟩, by rwa [hfr]⟩
  have hdisjS : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun t h1 h2 ↦ by
    dsimp [S₁, S₂] at h1 h2; linarith [h1.2.2, h2.2.1]
  have hS₂_meas : MeasurableSet S₂ :=
    (measurable_id.add_const (-y₀)) (hA_meas.inter measurableSet_Ico)
  have hA_eq : A = (A ∩ Set.Ico (1 - y₀) 1) ∪ (A ∩ Set.Ico 0 (1 - y₀)) := by
    ext u; constructor
    · intro hu; have huI := hA_sub hu
      rcases lt_or_ge u (1 - y₀) with hlt | hge
      · exact Or.inr ⟨hu, huI.1, hlt⟩
      · exact Or.inl ⟨hu, hge, huI.2⟩
    · rintro (h | h) <;> exact h.1
  have hdisjA : Disjoint (A ∩ Set.Ico (1 - y₀) 1) (A ∩ Set.Ico 0 (1 - y₀)) :=
    Set.disjoint_left.mpr fun u h1 h2 ↦ by linarith [h1.2.1, h2.2.2]
  have hv1 : volume S₁ = volume (A ∩ Set.Ico (1 - y₀) 1) :=
    measure_preimage_add_right volume (1 - y₀) (A ∩ Set.Ico (1 - y₀) 1)
  have hv2 : volume S₂ = volume (A ∩ Set.Ico 0 (1 - y₀)) :=
    measure_preimage_add_right volume (-y₀) (A ∩ Set.Ico 0 (1 - y₀))
  have hfinI : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ico]; simp
  have hfinA1 : volume (A ∩ Set.Ico (1 - y₀) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinI (measure_mono fun u hu ↦ hA_sub hu.1)
  have hfinA2 : volume (A ∩ Set.Ico 0 (1 - y₀)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinI (measure_mono fun u hu ↦ hA_sub hu.1)
  rw [hS_eq, measureReal_def, measureReal_def, measure_union hdisjS hS₂_meas, hv1, hv2,
    ENNReal.toReal_add hfinA1 hfinA2]
  conv_rhs =>
    rw [hA_eq, measure_union hdisjA (hA_meas.inter measurableSet_Ico),
      ENNReal.toReal_add hfinA1 hfinA2]

private lemma volume_real_circleBall_inter_zero_of_le {z r : ℝ} (hz0 : 0 ≤ z)
    (hzr : z ≤ 2 * r) (hr0 : 0 ≤ r) (hr : r < 1 / 4) :
    volume.real (circleBall z r ∩ circleBall 0 r) = 2 * r - z := by
  have hzIco : z ∈ Set.Ico (0 : ℝ) 1 := ⟨hz0, by linarith⟩
  have h0Ico : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  rcases lt_or_ge z r with hzr1 | hrz
  · have heq : circleBall z r ∩ circleBall 0 r = Set.Icc 0 r ∪ Set.Ico (z + 1 - r) 1 := by
      ext t; constructor
      · rintro ⟨htz, ht0⟩
        rw [mem_circleBall_iff] at htz ht0
        have htIco : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht0.1, ht0.2.1⟩
        have hd0 := ht0.2.2; have hdz := htz.2.2
        rw [distInt_sub_eq_min_abs h0Ico htIco, zero_sub, abs_neg, abs_of_nonneg htIco.1,
          min_le_iff] at hd0
        rw [distInt_sub_eq_min_abs hzIco htIco, min_le_iff] at hdz
        rcases hd0 with htr | h1tr
        · exact Or.inl ⟨htIco.1, htr⟩
        · rcases hdz with h1 | h2
          · exfalso; linarith [(abs_le.mp h1).1]
          · rw [abs_of_neg (by linarith)] at h2; exact Or.inr ⟨by linarith, htIco.2⟩
      · intro ht
        have htIco : t ∈ Set.Ico (0 : ℝ) 1 := by
          rcases ht with h1 | h2
          · exact ⟨h1.1, by linarith [h1.2]⟩
          · exact ⟨by linarith [h2.1], h2.2⟩
        refine ⟨mem_circleBall_iff.mpr ⟨htIco.1, htIco.2, ?_⟩,
          mem_circleBall_iff.mpr ⟨htIco.1, htIco.2, ?_⟩⟩
        · rw [distInt_sub_eq_min_abs hzIco htIco, min_le_iff]
          rcases ht with h1 | h2
          · exact Or.inl (abs_le.mpr ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩)
          · right; rw [abs_of_neg (by linarith [h2.1])]; linarith [h2.1]
        · rw [distInt_sub_eq_min_abs h0Ico htIco, zero_sub, abs_neg, abs_of_nonneg htIco.1,
            min_le_iff]
          rcases ht with h1 | h2
          · exact Or.inl h1.2
          · exact Or.inr (by linarith [h2.1])
    rw [heq, volume_real_Icc_union_Ico hr0 (by linarith) (by linarith)]; ring
  · have heq : circleBall z r ∩ circleBall 0 r = Set.Icc (z - r) r := by
      ext t; constructor
      · rintro ⟨htz, ht0⟩
        rw [mem_circleBall_iff] at htz ht0
        have htIco : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht0.1, ht0.2.1⟩
        have hd0 := ht0.2.2; have hdz := htz.2.2
        rw [distInt_sub_eq_min_abs h0Ico htIco, zero_sub, abs_neg, abs_of_nonneg htIco.1,
          min_le_iff] at hd0
        rw [distInt_sub_eq_min_abs hzIco htIco, min_le_iff] at hdz
        rcases hd0 with htr | h1tr
        · rcases hdz with h1 | h2
          · exact ⟨by linarith [(abs_le.mp h1).2], htr⟩
          · exfalso
            have habs : |z - t| ≤ 2 * r := abs_le.mpr ⟨by linarith [htIco.1], by linarith⟩
            linarith
        · exfalso; rcases hdz with h1 | h2
          · linarith [(abs_le.mp h1).1]
          · rw [abs_of_neg (by linarith)] at h2; linarith [htIco.2]
      · intro ht
        have htIco : t ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        refine ⟨mem_circleBall_iff.mpr ⟨htIco.1, htIco.2, ?_⟩,
          mem_circleBall_iff.mpr ⟨htIco.1, htIco.2, ?_⟩⟩
        · rw [distInt_sub_eq_min_abs hzIco htIco, min_le_iff]
          exact Or.inl (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        · rw [distInt_sub_eq_min_abs h0Ico htIco, zero_sub, abs_neg, abs_of_nonneg htIco.1,
            min_le_iff]
          exact Or.inl ht.2
    rw [heq, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

private lemma circleBall_inter_eq_preimage_fract (x y r : ℝ) :
    circleBall x r ∩ circleBall y r =
      {t ∈ Set.Ico (0 : ℝ) 1 |
        Int.fract (t - y) ∈ circleBall (Int.fract (x - y)) r ∩ circleBall 0 r} := by
  ext t
  have h1 : Real.distInt (Int.fract (x - y) - Int.fract (t - y)) = Real.distInt (x - t) := by
    rw [Int.fract, Int.fract,
      show (x - y - (⌊x - y⌋ : ℝ)) - (t - y - (⌊t - y⌋ : ℝ)) =
        (x - t) - ((⌊x - y⌋ - ⌊t - y⌋ : ℤ) : ℝ) by push_cast; ring,
      Real.distInt_sub_intCast]
  have h2 : Real.distInt (0 - Int.fract (t - y)) = Real.distInt (y - t) := by
    rw [zero_sub, Real.distInt_neg, Real.distInt_fract, Real.distInt_sub_comm]
  simp only [Set.mem_inter_iff, mem_circleBall_iff, Set.mem_ofPred_eq, Set.mem_Ico,
    Int.fract_nonneg, Int.fract_lt_one, true_and, h1, h2]
  tauto

/-- For `0 ≤ r < 1 / 4`, the intersection of two nearest-integer balls `circleBall x r` and
`circleBall y r` has Lebesgue volume `max 0 (2 * r - Real.distInt (x - y))`. -/
theorem volume_real_circleBall_inter (x y : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 4) :
    volume.real (circleBall x r ∩ circleBall y r) =
      max 0 (2 * r - Real.distInt (x - y)) := by
  rcases lt_or_ge (2 * r) (Real.distInt (x - y)) with hgt | hle
  · have hemp : circleBall x r ∩ circleBall y r = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, mem_circleBall_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, _, hxt⟩, ⟨_, _, hyt⟩⟩
      have htri : Real.distInt (x - y) ≤ Real.distInt (x - t) + Real.distInt (t - y) :=
        Real.distInt_sub_le x t y
      rw [Real.distInt_sub_comm t y] at htri; linarith
    rw [hemp, measureReal_empty, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]
    have hd_min : min (Int.fract (x - y)) (1 - Int.fract (x - y)) ≤ 2 * r := by
      rwa [← Real.distInt_eq_min_fract]
    have hsub (z : ℝ) : circleBall z r ∩ circleBall 0 r ⊆ Set.Ico (0 : ℝ) 1 :=
      Set.inter_subset_left.trans (circleBall_subset_Ico z r)
    rcases min_le_iff.mp hd_min with hfr_le | h1fr_le
    · have hd_eq : Real.distInt (x - y) = Int.fract (x - y) := by
        rw [Real.distInt_eq_min_fract, min_eq_left (by linarith)]
      rw [circleBall_inter_eq_preimage_fract, volume_real_preimage_fract_sub (hsub _)
        ((measurableSet_circleBall _ _).inter (measurableSet_circleBall _ _)), hd_eq]
      exact volume_real_circleBall_inter_zero_of_le (Int.fract_nonneg _) hfr_le hr0 hr
    · have hfr_ne : Int.fract (x - y) ≠ 0 := by linarith
      have hfr_swap : Int.fract (y - x) = 1 - Int.fract (x - y) := by
        rw [show y - x = -(x - y) by ring, Int.fract_neg hfr_ne]
      have hd_eq : Real.distInt (x - y) = Int.fract (y - x) := by
        rw [hfr_swap, Real.distInt_eq_min_fract, min_eq_right (by linarith)]
      rw [Set.inter_comm, circleBall_inter_eq_preimage_fract y x r,
        volume_real_preimage_fract_sub (hsub _)
          ((measurableSet_circleBall _ _).inter (measurableSet_circleBall _ _)), hd_eq]
      exact volume_real_circleBall_inter_zero_of_le (Int.fract_nonneg _)
        (hfr_swap ▸ h1fr_le) hr0 hr

/-! ### 2. Measurability, Integrability, and Exact Finite-`N` Integral Identity -/

private lemma boxDensityG_eq_sum_indicator_on_Ico (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (s : Fin (k - 1) → ℝ) {t : Fin (k - 1) → ℝ}
    (ht : t ∈ Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    boxDensityG x k β s t N =
      (∑ i ∈ distinctTupleFinset (k - 1) N,
        ∏ l : Fin (k - 1),
          (circleBall (x (i l)) (s l / (2 * (N : ℝ) ^ β))).indicator (1 : ℝ → ℝ) (t l)) /
        (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := by
  rw [boxDensityG_def]; congr 1
  exact card_cfilter_eq_sum _ _ _
    (fun i _ hp ↦ Finset.prod_eq_one fun l _ ↦ Set.indicator_of_mem
      (mem_circleBall_iff.mpr ⟨(ht l (Set.mem_univ l)).1, (ht l (Set.mem_univ l)).2, hp l⟩) _)
    (fun i _ hnp ↦ by
      simp only [not_forall] at hnp; obtain ⟨l, hl⟩ := hnp
      exact Finset.prod_eq_zero (Finset.mem_univ l)
        (Set.indicator_of_notMem (fun hm ↦ hl (mem_circleBall_iff.mp hm).2.2) _))

private lemma boxDensityH_eq_sum_indicator_on_Ico (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (s : Fin (k - 1) → ℝ) {t : Fin (k - 1) → ℝ}
    (ht : t ∈ Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1) (N : ℕ) :
    boxDensityH x k β s t N =
      (∑ a ∈ Finset.Icc 1 N,
        ∏ l : Fin (k - 1),
          (circleBall (x a) (s l / (2 * (N : ℝ) ^ β))).indicator (1 : ℝ → ℝ) (t l)) /
        (N : ℝ) ^ ((1 : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := by
  rw [boxDensityH_def]; congr 1
  exact card_cfilter_eq_sum _ _ _
    (fun a _ hp ↦ Finset.prod_eq_one fun l _ ↦ Set.indicator_of_mem
      (mem_circleBall_iff.mpr ⟨(ht l (Set.mem_univ l)).1, (ht l (Set.mem_univ l)).2, hp l⟩) _)
    (fun a _ hnp ↦ by
      simp only [not_forall] at hnp; obtain ⟨l, hl⟩ := hnp
      exact Finset.prod_eq_zero (Finset.mem_univ l)
        (Set.indicator_of_notMem (fun hm ↦ hl (mem_circleBall_iff.mp hm).2.2) _))

private lemma measurableSet_distInt_pi {m : ℕ} (z r : Fin m → ℝ) :
    MeasurableSet {t : Fin m → ℝ | ∀ l : Fin m, Real.distInt (z l - t l) ≤ r l} := by
  have heq : {t : Fin m → ℝ | ∀ l : Fin m, Real.distInt (z l - t l) ≤ r l} =
      Set.pi Set.univ fun l : Fin m ↦ {u : ℝ | Real.distInt (z l - u) ≤ r l} := by
    ext t; simp
  rw [heq]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_le
    (Real.continuous_distInt.comp (continuous_const.sub continuous_id)).measurable
    measurable_const

/-- `t ↦ boxDensityG x k β s t N` is measurable on `Fin (k - 1) → ℝ`. -/
@[fun_prop]
theorem measurable_boxDensityG (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    Measurable (fun t ↦ boxDensityG x k β s t N) := by
  have hfun : (fun t ↦ boxDensityG x k β s t N) =
      fun t ↦ (∑ i ∈ distinctTupleFinset (k - 1) N,
        {u : Fin (k - 1) → ℝ | ∀ l, Real.distInt (x (i l) - u l) ≤ s l / (2 * (N : ℝ) ^ β)
          }.indicator (1 : (Fin (k - 1) → ℝ) → ℝ) t) /
        (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := by
    ext t; rw [boxDensityG_def]; congr 1
    exact card_cfilter_eq_sum _ _ _
      (fun _ _ hp ↦ Set.indicator_of_mem hp (1 : (Fin (k - 1) → ℝ) → ℝ))
      (fun _ _ hnp ↦ Set.indicator_of_notMem hnp (1 : (Fin (k - 1) → ℝ) → ℝ))
  rw [hfun]
  exact (Finset.measurable_sum _ fun _ _ ↦
    measurable_const.indicator (measurableSet_distInt_pi _ _)).div_const _

/-- `t ↦ boxDensityH x k β s t N` is measurable on `Fin (k - 1) → ℝ`. -/
@[fun_prop]
theorem measurable_boxDensityH (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    Measurable (fun t ↦ boxDensityH x k β s t N) := by
  have hfun : (fun t ↦ boxDensityH x k β s t N) =
      fun t ↦ (∑ a ∈ Finset.Icc 1 N,
        {u : Fin (k - 1) → ℝ | ∀ l, Real.distInt (x a - u l) ≤ s l / (2 * (N : ℝ) ^ β)
          }.indicator (1 : (Fin (k - 1) → ℝ) → ℝ) t) /
        (N : ℝ) ^ ((1 : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := by
    ext t; rw [boxDensityH_def]; congr 1
    exact card_cfilter_eq_sum _ _ _
      (fun _ _ hp ↦ Set.indicator_of_mem hp (1 : (Fin (k - 1) → ℝ) → ℝ))
      (fun _ _ hnp ↦ Set.indicator_of_notMem hnp (1 : (Fin (k - 1) → ℝ) → ℝ))
  rw [hfun]
  exact (Finset.measurable_sum _ fun _ _ ↦
    measurable_const.indicator (measurableSet_distInt_pi _ _)).div_const _

/-- `boxDensityG * boxDensityH` is integrable on the closed unit cube `[0, 1]^{k-1}`. -/
theorem integrableOn_boxDensityG_mul_boxDensityH_pi_Icc (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (s : Fin (k - 1) → ℝ) (N : ℕ) :
    IntegrableOn (fun t ↦ boxDensityG x k β s t N * boxDensityH x k β s t N)
      (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) := by
  have hfin : volume (Set.pi Set.univ fun _ : Fin (k - 1) ↦ Set.Icc (0 : ℝ) 1) < ⊤ := by
    rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  let BG : ℝ := ((distinctTupleFinset (k - 1) N).card : ℝ) /
    (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) * β)
  let BH : ℝ := ((Finset.Icc 1 N).card : ℝ) / (N : ℝ) ^ ((1 : ℝ) - ((k - 1 : ℕ) : ℝ) * β)
  refine IntegrableOn.of_bound hfin
    ((measurable_boxDensityG x k β s N).mul
      (measurable_boxDensityH x k β s N)).aestronglyMeasurable
    (BG * BH) (Filter.Eventually.of_forall fun t ↦ ?_)
  have hG : boxDensityG x k β s t N ≤ BG := by
    rw [boxDensityG_def]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card cfilter_subset))
      (by positivity)
  have hH : boxDensityH x k β s t N ≤ BH := by
    rw [boxDensityH_def]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card cfilter_subset))
      (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (boxDensityG_nonneg _ _ _ _ _ _)
    (boxDensityH_nonneg _ _ _ _ _ _))]
  exact mul_le_mul hG hH (boxDensityH_nonneg _ _ _ _ _ _) (by positivity)

/-- `boxDensityG * boxDensityH` is integrable on the half-open unit cube `[0, 1)^{k-1}`. -/
theorem integrableOn_boxDensityG_mul_boxDensityH_pi_Ico (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (s : Fin (k - 1) → ℝ) (N : ℕ) :
    IntegrableOn (fun t ↦ boxDensityG x k β s t N * boxDensityH x k β s t N)
      (Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1) :=
  (integrableOn_boxDensityG_mul_boxDensityH_pi_Icc x k β s N).mono_set
    (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)

/-- Equality of `[0, 1]^{k-1}` and `[0, 1)^{k-1}` integrals of `boxDensityG * boxDensityH`. -/
theorem setIntegral_boxDensityG_mul_boxDensityH_pi_Icc_eq_Ico (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (s : Fin (k - 1) → ℝ) (N : ℕ) :
    ∫ t in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
        boxDensityG x k β s t N * boxDensityH x k β s t N =
      ∫ t in Set.pi Set.univ (fun _ ↦ Set.Ico (0 : ℝ) 1),
        boxDensityG x k β s t N * boxDensityH x k β s t N := by
  refine setIntegral_congr_set ?_
  rw [MeasureTheory.volume_pi]
  exact MeasureTheory.Measure.pi_Ico_ae_eq_pi_Icc.symm

private lemma setIntegral_boxDensityG_mul_boxDensityH_eq_raw_sum
    (x : ℕ → ℝ) (m : ℕ) (β : ℝ) {s : Fin (m + 1) → ℝ} (hs : ∀ l, 0 ≤ s l)
    {N : ℕ} (hN : 1 ≤ N) (hsmall : ∀ l, s l / (N : ℝ) ^ β < 1 / 2) :
    ∫ t in Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Ico (0 : ℝ) 1),
        boxDensityG x (m + 2) β s t N * boxDensityH x (m + 2) β s t N =
      (∑ i ∈ distinctTupleFinset (m + 1) N, ∑ a ∈ Finset.Icc 1 N,
        ∏ l : Fin (m + 1),
          max 0 (s l - (N : ℝ) ^ β * Real.distInt (x (i l) - x a))) /
        (N : ℝ) ^ (((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * β) := by
  let U : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hU_fin : volume U < ⊤ := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Ico]; simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNβ_pos : (0 : ℝ) < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  let r : Fin (m + 1) → ℝ := fun l ↦ s l / (2 * (N : ℝ) ^ β)
  have hr0 (l : Fin (m + 1)) : 0 ≤ r l := div_nonneg (hs l) (by positivity)
  have hr_lt (l : Fin (m + 1)) : r l < 1 / 4 := by
    have h1 := hsmall l
    have h2 : r l = (s l / (N : ℝ) ^ β) / 2 := by dsimp [r]; ring
    linarith
  let denom1 : ℝ := (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * β)
  let denom2 : ℝ := (N : ℝ) ^ ((1 : ℝ) - ((m + 1 : ℕ) : ℝ) * β)
  have hcongr : EqOn (fun t ↦ boxDensityG x (m + 2) β s t N * boxDensityH x (m + 2) β s t N)
      (fun t ↦ (denom1 * denom2)⁻¹ •
        ∑ i ∈ distinctTupleFinset (m + 1) N, ∑ a ∈ Finset.Icc 1 N,
          ∏ l : Fin (m + 1),
            (circleBall (x (i l)) (r l) ∩ circleBall (x a) (r l)).indicator
              (1 : ℝ → ℝ) (t l)) U := by
    intro t ht; dsimp only
    rw [boxDensityG_eq_sum_indicator_on_Ico x (m + 2) β s ht N,
      boxDensityH_eq_sum_indicator_on_Ico x (m + 2) β s ht N,
      div_mul_div_comm, smul_eq_mul, inv_mul_eq_div]
    congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_
    change (circleBall (x (i l)) (r l)).indicator (1 : ℝ → ℝ) (t l) *
      (circleBall (x a) (r l)).indicator (1 : ℝ → ℝ) (t l) = _
    by_cases h1 : t l ∈ circleBall (x (i l)) (r l) <;>
      by_cases h2 : t l ∈ circleBall (x a) (r l) <;> simp [h1, h2]
  have hint_prod (i : Fin (m + 1) → ℕ) (a : ℕ) :
      IntegrableOn (fun t : Fin (m + 1) → ℝ ↦ ∏ l : Fin (m + 1),
        (circleBall (x (i l)) (r l) ∩ circleBall (x a) (r l)).indicator
          (1 : ℝ → ℝ) (t l)) U := by
    refine IntegrableOn.of_bound hU_fin (Finset.measurable_prod _ fun l _ ↦
      (measurable_const.indicator ((measurableSet_circleBall _ _).inter
        (measurableSet_circleBall _ _))).comp (measurable_pi_apply l)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ by
      by_cases h : t l ∈ circleBall (x (i l)) (r l) ∩ circleBall (x a) (r l) <;> simp [h]
  rw [setIntegral_congr_fun hU_meas hcongr, integral_smul,
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun a _ ↦ hint_prod i a)]
  have heval (i : Fin (m + 1) → ℕ) (a : ℕ) :
      ∫ t in U, (∏ l : Fin (m + 1),
          (circleBall (x (i l)) (r l) ∩ circleBall (x a) (r l)).indicator
            (1 : ℝ → ℝ) (t l)) =
        (((N : ℝ) ^ β) ^ (m + 1))⁻¹ *
          ∏ l : Fin (m + 1), max 0 (s l - (N : ℝ) ^ β * Real.distInt (x (i l) - x a)) := by
    dsimp [U]
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
    have hcoord (l : Fin (m + 1)) :
        ∫ u in Set.Ico (0 : ℝ) 1,
            (circleBall (x (i l)) (r l) ∩ circleBall (x a) (r l)).indicator (1 : ℝ → ℝ) u =
          ((N : ℝ) ^ β)⁻¹ * max 0 (s l - (N : ℝ) ^ β * Real.distInt (x (i l) - x a)) := by
      have hmeas := (measurableSet_circleBall (x (i l)) (r l)).inter
        (measurableSet_circleBall (x a) (r l))
      have hsub : circleBall (x (i l)) (r l) ∩ circleBall (x a) (r l) ⊆ Set.Ico (0 : ℝ) 1 :=
        Set.inter_subset_left.trans (circleBall_subset_Ico _ _)
      rw [setIntegral_indicator hmeas]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one,
        Set.inter_eq_right.mpr hsub]
      rw [volume_real_circleBall_inter _ _ (hr0 l) (hr_lt l),
        mul_max_of_nonneg _ _ (by positivity), mul_zero]
      congr 1; dsimp [r]; field_simp [hNβ_pos.ne']
    simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, inv_pow]
  have hsum_eval :
      (∑ i ∈ distinctTupleFinset (m + 1) N,
        ∫ t in U, ∑ a ∈ Finset.Icc 1 N, ∏ l : Fin (m + 1),
          (circleBall (x (i l)) (r l) ∩ circleBall (x a) (r l)).indicator
            (1 : ℝ → ℝ) (t l)) =
      (((N : ℝ) ^ β) ^ (m + 1))⁻¹ *
        ∑ i ∈ distinctTupleFinset (m + 1) N, ∑ a ∈ Finset.Icc 1 N,
          ∏ l : Fin (m + 1), max 0 (s l - (N : ℝ) ^ β * Real.distInt (x (i l) - x a)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun a _ ↦ hint_prod i a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ heval i a
  rw [hsum_eval, smul_eq_mul, ← mul_assoc, ← mul_inv, inv_mul_eq_div]
  congr 1; dsimp [denom1, denom2]
  rw [← Real.rpow_natCast ((N : ℝ) ^ β) (m + 1), ← Real.rpow_mul hNpos.le,
    ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
  congr 1; push_cast; ring

private lemma sum_distinctTupleFinset_insertNth {M : Type*} [AddCommMonoid M]
    (m N : ℕ) (j : Fin (m + 1)) (g : (Fin (m + 1) → ℕ) → M) :
    ∑ i ∈ distinctTupleFinset (m + 1) N, g i =
      ∑ t ∈ distinctTupleFinset (m + 1) N,
        g (j.insertNth (t (Fin.last m)) (fun r ↦ t (Fin.castSucc r))) := by
  refine Finset.sum_bij (fun i _ ↦ Fin.snoc (fun r : Fin m ↦ i (j.succAbove r)) (i j))
    ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_distinctTupleFinset] at hi ⊢
    refine ⟨fun r ↦ ?_, fun r₁ r₂ h ↦ ?_⟩
    · induction r using Fin.lastCases with
      | cast r => simpa [Fin.snoc_castSucc] using hi.1 (j.succAbove r)
      | last => simpa [Fin.snoc_last] using hi.1 j
    · induction r₁ using Fin.lastCases with
      | cast r₁ =>
        induction r₂ using Fin.lastCases with
        | cast r₂ =>
          simp only [Fin.snoc_castSucc] at h
          rw [j.succAbove_right_injective (hi.2 h)]
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact absurd (hi.2 h) (j.succAbove_ne r₁)
      | last =>
        induction r₂ using Fin.lastCases with
        | cast r₂ =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact absurd (hi.2 h.symm) (j.succAbove_ne r₂)
        | last => rfl
  · intro i₁ _ i₂ _ h; ext l
    rcases eq_self_or_exists_succAbove j l with rfl | ⟨r, rfl⟩
    · simpa [Fin.snoc_last] using congrFun h (Fin.last m)
    · simpa [Fin.snoc_castSucc] using congrFun h (Fin.castSucc r)
  · intro t ht
    rw [mem_distinctTupleFinset] at ht
    let i : Fin (m + 1) → ℕ := j.insertNth (t (Fin.last m)) (fun r ↦ t (Fin.castSucc r))
    refine ⟨i, mem_distinctTupleFinset.mpr ⟨fun l ↦ ?_, fun l₁ l₂ h ↦ ?_⟩, ?_⟩
    · rcases eq_self_or_exists_succAbove j l with rfl | ⟨r, rfl⟩
      · simpa [i] using ht.1 (Fin.last m)
      · simpa [i] using ht.1 (Fin.castSucc r)
    · rcases eq_self_or_exists_succAbove j l₁ with h1 | ⟨r₁, rfl⟩ <;>
        rcases eq_self_or_exists_succAbove j l₂ with h2 | ⟨r₂, rfl⟩
      · subst l₁; subst l₂; rfl
      · subst l₁
        simp only [i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
        exact absurd (ht.2 h.symm) (Fin.castSucc_lt_last r₂).ne
      · subst l₂
        simp only [i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
        exact absurd (ht.2 h) (Fin.castSucc_lt_last r₁).ne
      · simp only [i, Fin.insertNth_apply_succAbove] at h
        rw [Fin.castSucc_injective m (ht.2 h)]
    · ext r
      induction r using Fin.lastCases with
      | cast r => simp [i, Fin.snoc_castSucc]
      | last => simp [i, Fin.snoc_last]
  · intro i _; congr 1; ext l
    rcases eq_self_or_exists_succAbove j l with rfl | ⟨r, rfl⟩
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]

/-- Exact finite-`N` decomposition of `∫_{[0,1]^{m+1}} G_β · H_β` (`k = m + 2 ≥ 2`) when
`1 ≤ N`, `0 ≤ s_l`, and `s_l / N^β < 1 / 2` for all `l`. -/
theorem setIntegral_boxDensityG_mul_boxDensityH_succ
    (x : ℕ → ℝ) (m : ℕ) (β : ℝ) {s : Fin (m + 1) → ℝ} (hs : ∀ l, 0 ≤ s l)
    {N : ℕ} (hN : 1 ≤ N) (hsmall : ∀ l, s l / (N : ℝ) ^ β < 1 / 2) :
    ∫ t in Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1),
        boxDensityG x (m + 2) β s t N * boxDensityH x (m + 2) β s t N =
      (∫ σ in Set.pi Set.univ (fun l ↦ Set.Icc 0 (s l)), boxCorr x (m + 2) β σ N) +
        (1 / (N : ℝ) ^ (1 - β)) * ∑ j : Fin (m + 1), s j *
          ∫ τ in Set.pi Set.univ (fun r : Fin m ↦ Set.Icc 0 (s (j.succAbove r))),
            boxCorr x (m + 1) β τ N := by
  classical
  refine (setIntegral_boxDensityG_mul_boxDensityH_pi_Icc_eq_Ico x (m + 2) β s N).trans
    ((setIntegral_boxDensityG_mul_boxDensityH_eq_raw_sum x m β hs hN hsmall).trans ?_)
  let term (i : Fin (m + 1) → ℕ) (a : ℕ) : ℝ :=
    ∏ l : Fin (m + 1), max 0 (s l - (N : ℝ) ^ β * Real.distInt (x (i l) - x a))
  have hsplit (i : Fin (m + 1) → ℕ) (hi : i ∈ distinctTupleFinset (m + 1) N) :
      ∑ a ∈ Finset.Icc 1 N, term i a =
        (∑ a ∈ Finset.Icc 1 N with ∀ l : Fin (m + 1), i l ≠ a, term i a) +
          ∑ j : Fin (m + 1), term i (i j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun a ↦ ∀ l, i l ≠ a)]
    congr 1
    have himg : ((Finset.Icc 1 N).filter fun a ↦ ¬ ∀ l : Fin (m + 1), i l ≠ a) =
        Finset.univ.image i := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, not_forall, Decidable.not_not,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, j, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨hj ▸ (mem_distinctTupleFinset.mp hi).1 j,
        j, hj⟩⟩
    rw [himg, Finset.sum_image fun j₁ _ j₂ _ h ↦ (mem_distinctTupleFinset.mp hi).2 h]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, add_div]
  congr 1
  · refine Eq.trans ?_
      (setIntegral_boxCorr_pi_Icc_zero_eq_sum x (by omega : 1 ≤ m + 2) β s hN).symm
    congr 1; exact (sum_distinctTupleFinset_succ (m + 1) N term).symm
  · rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm_diag (i : Fin (m + 1) → ℕ) :
        term i (i j) = s j * ∏ r : Fin m,
          max 0 (s (j.succAbove r) -
            (N : ℝ) ^ β * Real.distInt (x (i (j.succAbove r)) - x (i j))) := by
      dsimp [term]
      rw [Fin.prod_univ_succAbove _ j, sub_self, Real.distInt_zero, mul_zero, sub_zero,
        max_eq_right (hs j)]
    simp_rw [hterm_diag, ← Finset.mul_sum]
    rw [sum_distinctTupleFinset_insertNth m N j]
    have hinner :
        (∑ t ∈ distinctTupleFinset (m + 1) N, ∏ r : Fin m,
            max 0 (s (j.succAbove r) - (N : ℝ) ^ β *
              Real.distInt (x ((j.insertNth (α := fun _ ↦ ℕ) (t (Fin.last m))
                (fun q ↦ t (Fin.castSucc q))) (j.succAbove r)) -
              x ((j.insertNth (α := fun _ ↦ ℕ) (t (Fin.last m))
                (fun q ↦ t (Fin.castSucc q))) j)))) =
          (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (m : ℝ) * β) *
            ∫ τ in Set.pi Set.univ (fun r : Fin m ↦ Set.Icc 0 (s (j.succAbove r))),
              boxCorr x (m + 1) β τ N := by
      have hNpow_ne : (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (m : ℝ) * β) ≠ 0 :=
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).ne'
      have hsum_eq := (setIntegral_boxCorr_pi_Icc_zero_eq_sum x (by omega : 1 ≤ m + 1) β
        (fun r ↦ s (j.succAbove r)) hN).symm
      refine Eq.trans ?_ ((mul_div_cancel₀ _ hNpow_ne).symm.trans
        (congrArg ((N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (m : ℝ) * β) * ·) hsum_eq))
      refine Finset.sum_congr rfl fun t _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]; rfl
    rw [hinner]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hexp : (N : ℝ) ^ (((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * β) =
        (N : ℝ) ^ (1 - β) * (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (m : ℝ) * β) := by
      rw [← Real.rpow_add hNpos]; congr 1; push_cast; ring
    have hNpow_ne : (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (m : ℝ) * β) ≠ 0 :=
      (Real.rpow_pos_of_pos hNpos _).ne'
    have hN1_ne : (N : ℝ) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
    rw [hexp]; field_simp [hNpow_ne, hN1_ne]

/-- Exact finite-`N` decomposition of `∫_{[0,1]} G_β · H_β` at `k = 2`. -/
theorem setIntegral_boxDensityG_mul_boxDensityH_two
    (x : ℕ → ℝ) (β : ℝ) {s : Fin 1 → ℝ} (hs : ∀ l, 0 ≤ s l)
    {N : ℕ} (hN : 1 ≤ N) (hsmall : ∀ l, s l / (N : ℝ) ^ β < 1 / 2) :
    ∫ t in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
        boxDensityG x 2 β s t N * boxDensityH x 2 β s t N =
      (∫ σ in Set.pi Set.univ (fun l ↦ Set.Icc 0 (s l)), boxCorr x 2 β σ N) +
        s 0 / (N : ℝ) ^ (1 - β) := by
  rw [setIntegral_boxDensityG_mul_boxDensityH_succ x 0 β hs hN hsmall]; congr 1
  have h1 : ∫ τ in Set.pi Set.univ (fun r : Fin 0 ↦ Set.Icc 0 (s ((0 : Fin 1).succAbove r))),
      boxCorr x 1 β τ N = 1 := by
    rw [setIntegral_boxCorr_pi_Icc_zero_eq_sum x (by omega : 1 ≤ 1) β _ hN]
    simp [(Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)]
  rw [Fin.sum_univ_one, h1, mul_one, one_div_mul_eq_div]

/-! ### 3. Falling-Factorial Anchor Representation and Unconditional `0 < β < 1` Equivalence -/

private lemma card_injective_piFinset_eq_descFactorial (r : ℕ) (F : Finset ℕ) :
    (@Finset.filter (Fin r → ℕ) Function.Injective (fun _ ↦ Classical.propDecidable _)
      (Fintype.piFinset fun _ : Fin r ↦ F)).card = F.card.descFactorial r := by
  let e : F ≃ Fin F.card := F.equivFin
  have hcard : F.card.descFactorial r = (Finset.univ : Finset (Fin r ↪ Fin F.card)).card := by
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hcard]
  refine Finset.card_bij
    (fun i hi ↦ ⟨fun l ↦ e ⟨i l, Fintype.mem_piFinset.mp (mem_cfilter.mp hi).1 l⟩,
      fun l₁ l₂ h ↦ (mem_cfilter.mp hi).2 (congrArg Subtype.val (e.injective h))⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ h ↦ by
      ext l
      have hv := congrArg (fun emb : Fin r ↪ Fin F.card ↦ emb l) h
      change e ⟨i₁ l, _⟩ = e ⟨i₂ l, _⟩ at hv
      exact congrArg Subtype.val (e.injective hv))
    (fun emb _ ↦ ⟨fun l ↦ (e.symm (emb l)).val, mem_cfilter.mpr
      ⟨Fintype.mem_piFinset.mpr fun l ↦ (e.symm (emb l)).2,
        fun l₁ l₂ h ↦ emb.injective (e.symm.injective (Subtype.ext h))⟩,
      by ext l; simp⟩)

/-- Multiplying `boxCorr x (m + 1) β (fun _ ↦ S) N` by `N^{(m + 1) - m β}` (`1 ≤ N`) gives the
sum over anchors `a ∈ {1, …, N}` of the falling factorials `c_a.descFactorial m` of punctured
`S / N^β`-ball counts around `x a`. -/
theorem rpow_mul_boxCorr_const_eq_sum_descFactorial
    (x : ℕ → ℝ) (m : ℕ) (β S : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (m : ℝ) * β) * boxCorr x (m + 1) β (fun _ ↦ S) N =
      ∑ a ∈ Finset.Icc 1 N,
        (((@Finset.filter ℕ (fun b ↦ Real.distInt (x b - x a) ≤ S / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _)
          ((Finset.Icc 1 N).erase a)).card.descFactorial m : ℕ) : ℝ) := by
  classical
  have hNpow_ne : (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (m : ℝ) * β) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).ne'
  rw [boxCorr_of_pos x (by omega : 1 ≤ m + 1) β (fun _ ↦ S) N]
  rw [show ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) from rfl, mul_div_cancel₀ _ hNpow_ne]
  norm_cast
  let nearSet (a : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 N).erase a).filter fun b ↦ Real.distInt (x b - x a) ≤ S / (N : ℝ) ^ β
  have hdesc (a : ℕ) :
      (@Finset.filter (Fin m → ℕ) Function.Injective (fun _ ↦ Classical.propDecidable _)
        (Fintype.piFinset fun _ : Fin m ↦ nearSet a)).card =
        (nearSet a).card.descFactorial m :=
    card_injective_piFinset_eq_descFactorial m (nearSet a)
  have hconvert : ∀ a : ℕ,
      (@Finset.filter ℕ (fun b ↦ Real.distInt (x b - x a) ≤ S / (N : ℝ) ^ β)
        (fun _ ↦ Classical.propDecidable _) ((Finset.Icc 1 N).erase a)).card =
        (nearSet a).card := fun _ ↦ rfl
  simp_rw [hconvert, ← hdesc]; rw [← Finset.card_sigma]
  refine Finset.card_bij (fun t _ ↦ ⟨t (Fin.last m), fun l ↦ t (Fin.castSucc l)⟩) ?_ ?_ ?_
  · intro t ht
    rw [mem_cfilter, mem_distinctTupleFinset] at ht
    rw [Finset.mem_sigma, Finset.mem_Icc, mem_cfilter, Fintype.mem_piFinset]
    refine ⟨ht.1.1 (Fin.last m), fun l ↦ ?_, fun l₁ l₂ h ↦
      Fin.castSucc_injective m (ht.1.2 h)⟩
    simp only [nearSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
    exact ⟨⟨fun h ↦ (Fin.castSucc_lt_last l).ne (ht.1.2 h), ht.1.1 (Fin.castSucc l)⟩, ht.2 l⟩
  · intro t₁ _ t₂ _ h
    obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp h
    have h2' : (fun l ↦ t₁ (Fin.castSucc l)) = (fun l ↦ t₂ (Fin.castSucc l)) := eq_of_heq h2
    ext r; induction r using Fin.lastCases with
    | cast l => exact congrFun h2' l
    | last => exact h1
  · rintro ⟨a, i⟩ hai
    rw [Finset.mem_sigma, Finset.mem_Icc, mem_cfilter, Fintype.mem_piFinset] at hai
    refine ⟨Fin.snoc i a, mem_cfilter.mpr ⟨mem_distinctTupleFinset.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro r; induction r using Fin.lastCases with
      | cast l =>
        have hl := hai.2.1 l
        simp only [nearSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hl
        simpa [Fin.snoc_castSucc] using hl.1.2
      | last => simpa [Fin.snoc_last] using hai.1
    · intro r₁ r₂ h
      induction r₁ using Fin.lastCases with
      | cast l₁ =>
        induction r₂ using Fin.lastCases with
        | cast l₂ => simp only [Fin.snoc_castSucc] at h; rw [hai.2.2 h]
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          have hl := hai.2.1 l₁; simp only [nearSet, Finset.mem_filter, Finset.mem_erase] at hl
          exact absurd h hl.1.1
      | last =>
        induction r₂ using Fin.lastCases with
        | cast l₂ =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          have hl := hai.2.1 l₂; simp only [nearSet, Finset.mem_filter, Finset.mem_erase] at hl
          exact absurd h.symm hl.1.1
        | last => rfl
    · intro l
      have hl := hai.2.1 l; simp only [nearSet, Finset.mem_filter] at hl
      have hcast : (⟨l.val, by omega⟩ : Fin (m + 1)) = Fin.castSucc l := rfl
      have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hcast, hlast, Fin.snoc_castSucc, Fin.snoc_last]; exact hl.2
    · ext
      · simp [Fin.snoc_last]
      · refine heq_of_eq ?_; ext l; simp [Fin.snoc_castSucc]

private lemma descFactorial_cast_le_split (c m : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (c.descFactorial m : ℝ) ≤
      ((m + K : ℕ) : ℝ) ^ m + (1 / (K : ℝ)) * (c.descFactorial (m + 1) : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rcases lt_or_ge c (m + K) with hlt | hge
  · have h1 : c.descFactorial m ≤ (m + K) ^ m :=
      (Nat.descFactorial_le_pow c m).trans (Nat.pow_le_pow_left hlt.le m)
    have h1R : (c.descFactorial m : ℝ) ≤ ((m + K : ℕ) : ℝ) ^ m := by exact_mod_cast h1
    exact h1R.trans (le_add_of_nonneg_right (by positivity))
  · have hmul : K * c.descFactorial m ≤ c.descFactorial (m + 1) := by
      rw [Nat.descFactorial_succ]; exact Nat.mul_le_mul_right _ (by omega)
    have hmulR : (K : ℝ) * (c.descFactorial m : ℝ) ≤ (c.descFactorial (m + 1) : ℝ) := by
      exact_mod_cast hmul
    have hdiv : (c.descFactorial m : ℝ) ≤ (1 / (K : ℝ)) * (c.descFactorial (m + 1) : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hKpos]; linarith
    exact hdiv.trans (le_add_of_nonneg_left (by positivity))

private lemma boxCorr_pred_div_rpow_le (x : ℕ → ℝ) (m : ℕ) (β S : ℝ)
    {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    boxCorr x (m + 1) β (fun _ ↦ S) N / (N : ℝ) ^ (1 - β) ≤
      ((m + K : ℕ) : ℝ) ^ m / (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 - β)) +
        (1 / (K : ℝ)) * boxCorr x (m + 2) β (fun _ ↦ S) N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let D : ℝ := (N : ℝ) ^ (((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * β)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hNpos _
  have hD_split : D = (N : ℝ) ^ (1 - β) * (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (m : ℝ) * β) := by
    dsimp [D]; rw [← Real.rpow_add hNpos]; congr 1; push_cast; ring
  have hLHS : boxCorr x (m + 1) β (fun _ ↦ S) N / (N : ℝ) ^ (1 - β) =
      ((N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (m : ℝ) * β) * boxCorr x (m + 1) β (fun _ ↦ S) N) / D := by
    rw [hD_split]
    have hne : (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) - (m : ℝ) * β) ≠ 0 :=
      (Real.rpow_pos_of_pos hNpos _).ne'
    field_simp [hne]
  rw [hLHS, rpow_mul_boxCorr_const_eq_sum_descFactorial x m β S hN]
  have hsum_le :
      (∑ a ∈ Finset.Icc 1 N,
        (((@Finset.filter ℕ (fun b ↦ Real.distInt (x b - x a) ≤ S / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _)
          ((Finset.Icc 1 N).erase a)).card.descFactorial m : ℕ) : ℝ)) ≤
      (N : ℝ) * ((m + K : ℕ) : ℝ) ^ m +
        (1 / (K : ℝ)) * (D * boxCorr x (m + 2) β (fun _ ↦ S) N) := by
    have hrw := rpow_mul_boxCorr_const_eq_sum_descFactorial x (m + 1) β S hN
    calc _ ≤ ∑ a ∈ Finset.Icc 1 N, (((m + K : ℕ) : ℝ) ^ m + (1 / (K : ℝ)) *
            (((@Finset.filter ℕ (fun b ↦ Real.distInt (x b - x a) ≤ S / (N : ℝ) ^ β)
              (fun _ ↦ Classical.propDecidable _)
              ((Finset.Icc 1 N).erase a)).card.descFactorial (m + 1) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun a _ ↦ descFactorial_cast_le_split _ m hK
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            show N + 1 - 1 = N by omega, nsmul_eq_mul, ← Finset.mul_sum]
          congr 2
          exact hrw.symm
  calc _ ≤ ((N : ℝ) * ((m + K : ℕ) : ℝ) ^ m +
          (1 / (K : ℝ)) * (D * boxCorr x (m + 2) β (fun _ ↦ S) N)) / D :=
        div_le_div_of_nonneg_right hsum_le hDpos.le
    _ = ((N : ℝ) / D) * ((m + K : ℕ) : ℝ) ^ m +
          (1 / (K : ℝ)) * boxCorr x (m + 2) β (fun _ ↦ S) N := by field_simp [hDpos.ne']
    _ = ((m + K : ℕ) : ℝ) ^ m / (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 - β)) +
          (1 / (K : ℝ)) * boxCorr x (m + 2) β (fun _ ↦ S) N := by
        congr 1
        have hD_div : D = (N : ℝ) * (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 - β)) := calc
          D = (N : ℝ) ^ ((1 : ℝ) + ((m + 1 : ℕ) : ℝ) * (1 - β)) := by
            dsimp [D]; congr 1; push_cast; ring
          _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 - β)) :=
            Real.rpow_add hNpos _ _
          _ = (N : ℝ) * (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 - β)) := by rw [Real.rpow_one]
        rw [hD_div]
        have hne2 : (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 - β)) ≠ 0 :=
          (Real.rpow_pos_of_pos hNpos _).ne'
        field_simp [hNpos.ne', hne2]

private lemma tendsto_diag_zero_of_eventually_bounded
    (x : ℕ → ℝ) (m : ℕ) {β : ℝ} (hβ1 : β < 1) {s : Fin (m + 1) → ℝ} (hs : ∀ l, 0 < s l)
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in Filter.atTop,
      boxCorr x (m + 2) β
        (fun _ ↦ Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ s) N ≤ B) :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ) ^ (1 - β)) * ∑ j : Fin (m + 1), s j *
        ∫ τ in Set.pi Set.univ (fun r : Fin m ↦ Set.Icc 0 (s (j.succAbove r))),
          boxCorr x (m + 1) β τ N)
      Filter.atTop (nhds 0) := by
  let S : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ s
  have hSpos : 0 < S := lt_of_lt_of_le (hs 0) (Finset.le_sup' s (Finset.mem_univ 0))
  obtain ⟨B, hB0, hB_ev⟩ := hB
  have hpred_zero :
      Filter.Tendsto (fun N : ℕ ↦ boxCorr x (m + 1) β (fun _ ↦ S) N / (N : ℝ) ^ (1 - β))
        Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * B / ε)
    let K : ℕ := max K₀ 1
    have hK1 : 1 ≤ K := le_max_right K₀ 1
    have hKR_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
    have hBK : (1 / (K : ℝ)) * B < ε / 2 := by
      have hgt : 2 * B / ε < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_left K₀ 1)
      rw [div_lt_iff₀ hε] at hgt; rw [one_div_mul_eq_div, div_lt_iff₀ hKR_pos]; linarith
    have hexp_pos : 0 < ((m + 1 : ℕ) : ℝ) * (1 - β) :=
      mul_pos (by exact_mod_cast Nat.succ_pos m) (by linarith)
    have htend1 : Filter.Tendsto
        (fun N : ℕ ↦ ((m + K : ℕ) : ℝ) ^ m / (N : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 - β)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((_root_.tendsto_rpow_atTop hexp_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hev1 := htend1.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop 1).and (hB_ev.and hev1))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hN1, hBN, hterm1⟩ := hN₀ N hN
    have hnonneg : 0 ≤ boxCorr x (m + 1) β (fun _ ↦ S) N / (N : ℝ) ^ (1 - β) :=
      div_nonneg (boxCorr_nonneg _ _ _ _ _) (by positivity)
    have hsplit := boxCorr_pred_div_rpow_le x m β S hN1 hK1
    have hmul_le : (1 / (K : ℝ)) * boxCorr x (m + 2) β (fun _ ↦ S) N ≤ (1 / (K : ℝ)) * B :=
      mul_le_mul_of_nonneg_left hBN (div_nonneg zero_le_one hKR_pos.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith
  let C : ℝ := ∑ j : Fin (m + 1), s j * S ^ m
  have hC_tend : Filter.Tendsto
      (fun N : ℕ ↦ C * (boxCorr x (m + 1) β (fun _ ↦ S) N / (N : ℝ) ^ (1 - β)))
      Filter.atTop (nhds 0) := by simpa using hpred_zero.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_tend
    (Filter.Eventually.of_forall fun N ↦ ?_)
    ((Filter.eventually_ge_atTop 1).mono fun N _ ↦ ?_)
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs j).le ?_)
    exact setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun _ _ ↦ boxCorr_nonneg _ _ _ _ _
  · have hdom (j : Fin (m + 1)) :
        ∫ τ in Set.pi Set.univ (fun r : Fin m ↦ Set.Icc 0 (s (j.succAbove r))),
            boxCorr x (m + 1) β τ N ≤
          S ^ m * boxCorr x (m + 1) β (fun _ ↦ S) N := by
      let Bj : Set (Fin m → ℝ) := Set.pi Set.univ fun r : Fin m ↦ Set.Icc 0 (s (j.succAbove r))
      have hBj_fin : volume Bj < ⊤ := by
        dsimp [Bj]; rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
      have hs_le (r : Fin m) : s (j.succAbove r) ≤ S :=
        Finset.le_sup' s (Finset.mem_univ (j.succAbove r))
      calc ∫ τ in Bj, boxCorr x (m + 1) β τ N
          ≤ ∫ _ in Bj, boxCorr x (m + 1) β (fun _ ↦ S) N :=
            setIntegral_mono_on (integrableOn_boxCorr_pi_Icc x (m + 1) β _ _ N)
              (integrableOn_const hBj_fin.ne) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
              fun τ hτ ↦ boxCorr_mono x (m + 1) β
                (fun r ↦ (hτ r (Set.mem_univ r)).2.trans (hs_le r)) N
        _ = volume.real Bj * boxCorr x (m + 1) β (fun _ ↦ S) N := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ S ^ m * boxCorr x (m + 1) β (fun _ ↦ S) N := by
            refine mul_le_mul_of_nonneg_right ?_ (boxCorr_nonneg _ _ _ _ _)
            dsimp [Bj]
            rw [measureReal_def, Set.pi_univ_Icc,
              Real.volume_Icc_pi_toReal (fun r ↦ (hs (j.succAbove r)).le)]
            simp only [sub_zero]
            calc (∏ r : Fin m, s (j.succAbove r))
                ≤ ∏ _ : Fin m, S :=
                  Finset.prod_le_prod₀ (fun r _ ↦ (hs (j.succAbove r)).le) fun r _ ↦ hs_le r
              _ = S ^ m := by simp
    calc (1 / (N : ℝ) ^ (1 - β)) * ∑ j : Fin (m + 1), s j *
            ∫ τ in Set.pi Set.univ (fun r : Fin m ↦ Set.Icc 0 (s (j.succAbove r))),
              boxCorr x (m + 1) β τ N
        ≤ (1 / (N : ℝ) ^ (1 - β)) * ∑ j : Fin (m + 1),
            s j * (S ^ m * boxCorr x (m + 1) β (fun _ ↦ S) N) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hdom j) (hs j).le)
            (by positivity)
      _ = C * (boxCorr x (m + 1) β (fun _ ↦ S) N / (N : ℝ) ^ (1 - β)) := by
          dsimp [C]; simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; ring

private lemma eventually_small_radius {m : ℕ} {β : ℝ} (hβ0 : 0 < β) (s : Fin m → ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ l : Fin m, s l / (N : ℝ) ^ β < 1 / 2 := by
  rw [Filter.eventually_all]; intro l
  have htend : Filter.Tendsto (fun N : ℕ ↦ s l / (N : ℝ) ^ β) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((_root_.tendsto_rpow_atTop hβ0).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact htend.eventually (Iio_mem_nhds (by norm_num))

/-- Unconditional equivalence for `0 < β < 1` and `2 ≤ k`: a sequence `x` has `(k, β)`-Poissonian
box correlations if and only if `∫_{[0,1]^{k-1}} G_β · H_β` converges to `∏ l, s_l^2` for all
positive `s_1, …, s_{k-1}`. -/
theorem hasPoissonianBoxCorr_iff_integral_boxDensity_of_lt_one
    (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasPoissonianBoxCorr x k β ↔
      ∀ s : Fin (k - 1) → ℝ, (∀ l, 0 < s l) →
        Filter.Tendsto
          (fun N : ℕ ↦
            ∫ t in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
              boxDensityG x k β s t N * boxDensityH x k β s t N)
          Filter.atTop (nhds (∏ l : Fin (k - 1), s l ^ 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  rw [hasPoissonianBoxCorr_iff_integral_Icc x (by omega : 2 ≤ m + 2) β]
  change (∀ s : Fin (m + 1) → ℝ, (∀ l, 0 < s l) →
      Filter.Tendsto (fun N : ℕ ↦ ∫ σ in Set.pi Set.univ (fun l : Fin (m + 1) ↦ Set.Icc 0 (s l)),
        boxCorr x (m + 2) β σ N) Filter.atTop (nhds (∏ l : Fin (m + 1), s l ^ 2))) ↔
    ∀ s : Fin (m + 1) → ℝ, (∀ l, 0 < s l) →
      Filter.Tendsto (fun N : ℕ ↦
        ∫ t in Set.pi Set.univ (fun _ : Fin (m + 1) ↦ Set.Icc (0 : ℝ) 1),
          boxDensityG x (m + 2) β s t N * boxDensityH x (m + 2) β s t N)
        Filter.atTop (nhds (∏ l : Fin (m + 1), s l ^ 2))
  constructor
  · intro hint s hs
    let S : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ s
    have hSpos : 0 < S := lt_of_lt_of_le (hs 0) (Finset.le_sup' s (Finset.mem_univ 0))
    have hbox : HasPoissonianBoxCorr x (m + 2) β :=
      (hasPoissonianBoxCorr_iff_integral_Icc x (by omega : 2 ≤ m + 2) β).mpr hint
    have hS_tend := hbox (fun _ ↦ S) (fun _ ↦ hSpos)
    have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in Filter.atTop,
        boxCorr x (m + 2) β (fun _ ↦ S) N ≤ B := by
      refine ⟨(∏ _ : Fin (m + 1), 2 * S) + 1, by positivity, ?_⟩
      exact (hS_tend.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
    have hdiag := tendsto_diag_zero_of_eventually_bounded x m hβ1 hs hB
    have hsum := (hint s hs).add hdiag; rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_small_radius hβ0 s]
      with N hN hsmall
    exact (setIntegral_boxDensityG_mul_boxDensityH_succ x m β
      (fun l ↦ (hs l).le) hN hsmall).symm
  · intro hGH s hs
    let S : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ s
    have hSpos : 0 < S := lt_of_lt_of_le (hs 0) (Finset.le_sup' s (Finset.mem_univ 0))
    have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in Filter.atTop,
        boxCorr x (m + 2) β (fun _ ↦ S) N ≤ B := by
      have h2S := hGH (fun _ ↦ 2 * S) (fun _ ↦ by linarith)
      let L2S : ℝ := ∏ _ : Fin (m + 1), (2 * S) ^ 2
      have hev_hi := h2S.eventually (Iio_mem_nhds (lt_add_one L2S))
      have hSm_pos : 0 < S ^ (m + 1) := pow_pos hSpos (m + 1)
      refine ⟨(L2S + 1) / S ^ (m + 1), by positivity, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1,
        eventually_small_radius hβ0 (fun _ : Fin (m + 1) ↦ 2 * S), hev_hi]
        with N hN hsmall2S hlt
      have hident := setIntegral_boxDensityG_mul_boxDensityH_succ x m β
        (s := fun _ ↦ 2 * S) (fun _ ↦ by positivity) hN hsmall2S
      have hdiag_nonneg : 0 ≤ (1 / (N : ℝ) ^ (1 - β)) * ∑ j : Fin (m + 1), (2 * S) *
          ∫ τ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 (2 * S)),
            boxCorr x (m + 1) β τ N := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (by positivity) ?_)
        exact setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
          fun _ _ ↦ boxCorr_nonneg _ _ _ _ _
      let B1 : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc S (2 * S)
      let B2 : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (2 * S)
      have hB1_fin : volume B1 < ⊤ := by
        dsimp [B1]; rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
      have hB1_vol : volume.real B1 = S ^ (m + 1) := by
        dsimp [B1]
        rw [measureReal_def, Set.pi_univ_Icc,
          Real.volume_Icc_pi_toReal (fun _ ↦ by linarith)]
        simp [show 2 * S - S = S by ring]
      have hlow : S ^ (m + 1) * boxCorr x (m + 2) β (fun _ ↦ S) N ≤
          ∫ σ in B2, boxCorr x (m + 2) β σ N := calc
        S ^ (m + 1) * boxCorr x (m + 2) β (fun _ ↦ S) N
            = ∫ _ in B1, boxCorr x (m + 2) β (fun _ ↦ S) N := by
              rw [setIntegral_const, smul_eq_mul, hB1_vol]
        _ ≤ ∫ σ in B1, boxCorr x (m + 2) β σ N :=
            setIntegral_mono_on (integrableOn_const hB1_fin.ne)
              (integrableOn_boxCorr_pi_Icc x (m + 2) β _ _ N)
              (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
              fun σ hσ ↦ boxCorr_mono x (m + 2) β (fun l ↦ (hσ l (Set.mem_univ l)).1) N
        _ ≤ ∫ σ in B2, boxCorr x (m + 2) β σ N :=
            setIntegral_mono_set (integrableOn_boxCorr_pi_Icc x (m + 2) β _ _ N)
              (Filter.Eventually.of_forall fun _ ↦ boxCorr_nonneg _ _ _ _ _)
              (Filter.Eventually.of_forall fun σ hσ l _ ↦
                ⟨by linarith [(hσ l (Set.mem_univ l)).1], (hσ l (Set.mem_univ l)).2⟩)
      rw [le_div_iff₀ hSm_pos, mul_comm]
      exact (hlow.trans (le_add_of_nonneg_right hdiag_nonneg)).trans
        (hident.symm.le.trans hlt.le)
    have hdiag := tendsto_diag_zero_of_eventually_bounded x m hβ1 hs hB
    have hdiff := (hGH s hs).sub hdiag; rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_small_radius hβ0 s]
      with N hN hsmall
    have hident := setIntegral_boxDensityG_mul_boxDensityH_succ x m β
      (fun l ↦ (hs l).le) hN hsmall
    exact (eq_sub_of_add_eq hident.symm).symm

/-- Half-open unit-cube `[0, 1)^{k-1}` variant of
`hasPoissonianBoxCorr_iff_integral_boxDensity_of_lt_one`. -/
theorem hasPoissonianBoxCorr_iff_integral_boxDensity_Ico_of_lt_one
    (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasPoissonianBoxCorr x k β ↔
      ∀ s : Fin (k - 1) → ℝ, (∀ l, 0 < s l) →
        Filter.Tendsto
          (fun N : ℕ ↦
            ∫ t in Set.pi Set.univ (fun _ ↦ Set.Ico (0 : ℝ) 1),
              boxDensityG x k β s t N * boxDensityH x k β s t N)
          Filter.atTop (nhds (∏ l : Fin (k - 1), s l ^ 2)) := by
  rw [hasPoissonianBoxCorr_iff_integral_boxDensity_of_lt_one x hk hβ0 hβ1]
  refine forall₂_congr fun s _ ↦ ?_
  simp_rw [setIntegral_boxDensityG_mul_boxDensityH_pi_Icc_eq_Ico]

/-! ### 4. The `β = 1` Regime and the `(k, β) = (3, 1)` Obstruction to `phiRec` -/

/-- Unconditional equivalence at `(k, β) = (2, 1)`: `HasPoissonianBoxCorr x 2 1` holds if and only
if `∫_{[0,1]} G_1 · H_1` converges to `phiRec 1 s = (s 0)^2 + s 0` for all `s 0 > 0`. -/
theorem hasPoissonianBoxCorr_two_one_iff_integral_boxDensity (x : ℕ → ℝ) :
    HasPoissonianBoxCorr x 2 1 ↔
      ∀ s : Fin 1 → ℝ, (∀ l, 0 < s l) →
        Filter.Tendsto
          (fun N : ℕ ↦
            ∫ t in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
              boxDensityG x 2 1 s t N * boxDensityH x 2 1 s t N)
          Filter.atTop (nhds (phiRec 1 s)) := by
  rw [hasPoissonianBoxCorr_iff_integral_Icc x (by omega : 2 ≤ 2) 1]
  refine forall₂_congr fun s hs ↦ ?_
  have hprod : (∏ l : Fin 1, s l ^ 2) + s 0 = phiRec 1 s := by simp [phiRec_one]
  constructor
  · intro htend
    have hadd := htend.add (tendsto_const_nhds (x := s 0)); rw [hprod] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_small_radius zero_lt_one s]
      with N hN hsmall
    have h := setIntegral_boxDensityG_mul_boxDensityH_two x 1 (fun l ↦ (hs l).le) hN hsmall
    rw [sub_self, Real.rpow_zero, div_one] at h; exact h.symm
  · intro htend
    have hsub := htend.sub (tendsto_const_nhds (x := s 0))
    rw [← hprod, add_sub_cancel_right] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_small_radius zero_lt_one s]
      with N hN hsmall
    have h := setIntegral_boxDensityG_mul_boxDensityH_two x 1 (fun l ↦ (hs l).le) hN hsmall
    rw [sub_self, Real.rpow_zero, div_one] at h; linarith

private lemma prod_succAbove_eq_prod_erase {m : ℕ} (f : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    (∏ r : Fin m, f (j.succAbove r)) = ∏ l ∈ Finset.univ.erase j, f l := by
  refine Finset.prod_bij (fun r _ ↦ j.succAbove r)
    (fun r _ ↦ Finset.mem_erase.mpr ⟨j.succAbove_ne r, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ j.succAbove_right_injective h)
    (fun l hl ↦ by
      rcases eq_self_or_exists_succAbove j l with rfl | ⟨r, rfl⟩
      · exact absurd rfl (Finset.mem_erase.mp hl).1
      · exact ⟨r, Finset.mem_univ r, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Conditional equivalence at `β = 1` for `2 ≤ k`: assuming `k = 2` or `(k - 1, 1)`-Poissonian
box correlations, `HasPoissonianBoxCorr x k 1` holds if and only if `∫_{[0,1]^{k-1}} G_1 · H_1`
converges to `phiTrue (k - 1) s` for all positive `s_1, …, s_{k-1}`. -/
theorem hasPoissonianBoxCorr_iff_integral_boxDensity_one_of_pred
    (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (hpred : k = 2 ∨ HasPoissonianBoxCorr x (k - 1) 1) :
    HasPoissonianBoxCorr x k 1 ↔
      ∀ s : Fin (k - 1) → ℝ, (∀ l, 0 < s l) →
        Filter.Tendsto
          (fun N : ℕ ↦
            ∫ t in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
              boxDensityG x k 1 s t N * boxDensityH x k 1 s t N)
          Filter.atTop (nhds (phiTrue (k - 1) s)) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact (hasPoissonianBoxCorr_two_one_iff_integral_boxDensity x).trans
      (forall₂_congr fun s _ ↦ by rw [← phiTrue_one s])
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
    have hpred' : HasPoissonianBoxCorr x (m + 2) 1 := hpred.resolve_left (by omega)
    have hpred_int := (hasPoissonianBoxCorr_iff_integral_Icc x (by omega : 2 ≤ m + 2) 1).mp hpred'
    rw [hasPoissonianBoxCorr_iff_integral_Icc x (by omega : 2 ≤ m + 3) 1]
    change (∀ s : Fin (m + 2) → ℝ, (∀ l, 0 < s l) →
        Filter.Tendsto (fun N : ℕ ↦
          ∫ σ in Set.pi Set.univ (fun l : Fin (m + 2) ↦ Set.Icc 0 (s l)),
            boxCorr x (m + 3) 1 σ N) Filter.atTop (nhds (∏ l : Fin (m + 2), s l ^ 2))) ↔
      ∀ s : Fin (m + 2) → ℝ, (∀ l, 0 < s l) →
        Filter.Tendsto (fun N : ℕ ↦
          ∫ t in Set.pi Set.univ (fun _ : Fin (m + 2) ↦ Set.Icc (0 : ℝ) 1),
            boxDensityG x (m + 3) 1 s t N * boxDensityH x (m + 3) 1 s t N)
          Filter.atTop (nhds (phiTrue (m + 2) s))
    refine forall₂_congr fun s hs ↦ ?_
    let diagLim : ℝ := ∑ j : Fin (m + 2), s j * ∏ l ∈ Finset.univ.erase j, s l ^ 2
    have hdiag_tend : Filter.Tendsto
        (fun N : ℕ ↦ ∑ j : Fin (m + 2), s j *
          ∫ τ in Set.pi Set.univ (fun r : Fin (m + 1) ↦ Set.Icc 0 (s (j.succAbove r))),
            boxCorr x (m + 2) 1 τ N)
        Filter.atTop (nhds diagLim) := by
      dsimp [diagLim]; refine tendsto_finsetSum _ fun j _ ↦ ?_
      rw [← prod_succAbove_eq_prod_erase (fun l ↦ s l ^ 2) j]
      exact (hpred_int (fun r ↦ s (j.succAbove r)) (fun r ↦ hs (j.succAbove r))).const_mul (s j)
    have hphi : (∏ l : Fin (m + 2), s l ^ 2) + diagLim = phiTrue (m + 2) s := rfl
    constructor
    · intro htend
      have hadd := htend.add hdiag_tend; rw [hphi] at hadd
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, eventually_small_radius zero_lt_one s]
        with N hN hsmall
      have h := setIntegral_boxDensityG_mul_boxDensityH_succ x (m + 1) 1
        (fun l ↦ (hs l).le) hN hsmall
      rw [sub_self, Real.rpow_zero, div_one, one_mul] at h; exact h.symm
    · intro htend
      have hsub := htend.sub hdiag_tend
      rw [← hphi, add_sub_cancel_right] at hsub
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, eventually_small_radius zero_lt_one s]
        with N hN hsmall
      have h := setIntegral_boxDensityG_mul_boxDensityH_succ x (m + 1) 1
        (fun l ↦ (hs l).le) hN hsmall
      rw [sub_self, Real.rpow_zero, div_one, one_mul] at h
      exact (eq_sub_of_add_eq h.symm).symm

/-- Cumulative equivalence at `β = 1` for `2 ≤ k`: a sequence `x` has `(m, 1)`-Poissonian box
correlations for all `2 ≤ m ≤ k` if and only if for all `2 ≤ m ≤ k` and all positive
`s_1, …, s_{m-1}`, `∫_{[0,1]^{m-1}} G_1 · H_1` converges to `phiTrue (m - 1) s`. -/
theorem forall_le_hasPoissonianBoxCorr_one_iff_integral_boxDensity
    (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (∀ m : ℕ, 2 ≤ m → m ≤ k → HasPoissonianBoxCorr x m 1) ↔
      ∀ m : ℕ, 2 ≤ m → m ≤ k → ∀ s : Fin (m - 1) → ℝ, (∀ l, 0 < s l) →
        Filter.Tendsto
          (fun N : ℕ ↦
            ∫ t in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
              boxDensityG x m 1 s t N * boxDensityH x m 1 s t N)
          Filter.atTop (nhds (phiTrue (m - 1) s)) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 2 := ⟨k - 2, by omega⟩
  induction d with
  | zero =>
    constructor
    · intro h m hm2 hmk
      have rfl_m : m = 2 := by omega
      subst rfl_m
      exact (hasPoissonianBoxCorr_iff_integral_boxDensity_one_of_pred x le_rfl (Or.inl rfl)).mp
        (h 2 le_rfl le_rfl)
    · intro h m hm2 hmk
      have rfl_m : m = 2 := by omega
      subst rfl_m
      exact (hasPoissonianBoxCorr_iff_integral_boxDensity_one_of_pred x le_rfl (Or.inl rfl)).mpr
        (h 2 le_rfl le_rfl)
  | succ d ih =>
    have ih' := ih (by omega)
    constructor
    · intro h m hm2 hmk
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · exact (hasPoissonianBoxCorr_iff_integral_boxDensity_one_of_pred x (by omega)
          (Or.inr (h (d + 2) (by omega) (by omega)))).mp (h (d + 3) (by omega) le_rfl)
      · exact ih'.mp (fun m' h1 h2 ↦ h m' h1 (by omega)) m hm2 (by omega)
    · intro h
      have hprev : ∀ m : ℕ, 2 ≤ m → m ≤ d + 2 → HasPoissonianBoxCorr x m 1 :=
        ih'.mpr fun m' h1 h2 ↦ h m' h1 (by omega)
      intro m hm2 hmk
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · exact (hasPoissonianBoxCorr_iff_integral_boxDensity_one_of_pred x (by omega)
          (Or.inr (hprev (d + 2) (by omega) le_rfl))).mpr (h (d + 3) (by omega) le_rfl)
      · exact hprev m hm2 (by omega)

private lemma sq_sub_self_le_boxCorr_three_one (x : ℕ → ℝ) (S : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    boxCorr x 2 1 (fun _ ↦ S) N ^ 2 - boxCorr x 2 1 (fun _ ↦ S) N ≤
      boxCorr x 3 1 (fun _ ↦ S) N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c (a : ℕ) : ℕ :=
    (@Finset.filter ℕ (fun b ↦ Real.distInt (x b - x a) ≤ S / (N : ℝ))
      (fun _ ↦ Classical.propDecidable _) ((Finset.Icc 1 N).erase a)).card
  have hc1 : (N : ℝ) * boxCorr x 2 1 (fun _ ↦ S) N = ∑ a ∈ Finset.Icc 1 N, (c a : ℝ) := by
    have h := rpow_mul_boxCorr_const_eq_sum_descFactorial x 1 1 S hN
    have hexp : ((1 + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) * (1 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h
    simpa [c, Real.rpow_one, Nat.descFactorial_one] using h
  have hc2 : (N : ℝ) * boxCorr x 3 1 (fun _ ↦ S) N =
      (∑ a ∈ Finset.Icc 1 N, (c a : ℝ) ^ 2) - ∑ a ∈ Finset.Icc 1 N, (c a : ℝ) := by
    have h := rpow_mul_boxCorr_const_eq_sum_descFactorial x 2 1 S hN
    have hexp : ((2 + 1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * (1 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h
    rw [h, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ((c a).descFactorial 2 : ℝ) = (c a : ℝ) ^ 2 - (c a : ℝ)
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    rcases eq_or_ne (c a) 0 with h0 | hne
    · simp [h0]
    · have h1 : 1 ≤ c a := Nat.pos_of_ne_zero hne
      push_cast [Nat.cast_sub h1]; ring
  let r : ℝ := boxCorr x 2 1 (fun _ ↦ S) N
  have hvar : 0 ≤ ∑ a ∈ Finset.Icc 1 N, ((c a : ℝ) - r) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ a ∈ Finset.Icc 1 N, ((c a : ℝ) - r) ^ 2 =
      (∑ a ∈ Finset.Icc 1 N, (c a : ℝ) ^ 2) - (N : ℝ) * r ^ 2 := by
    have hsq (a : ℕ) : ((c a : ℝ) - r) ^ 2 = (c a : ℝ) ^ 2 - 2 * r * (c a : ℝ) + r ^ 2 := by ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hc1,
      Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
    dsimp [r]; ring
  have hmul_ineq : (N : ℝ) * (r ^ 2 - r) ≤ (N : ℝ) * boxCorr x 3 1 (fun _ ↦ S) N := by
    rw [hc2]; dsimp [r] at hvar hexpand ⊢; nlinarith [hc1]
  exact le_of_mul_le_mul_left hmul_ineq hNpos

/-- For *every* sequence `x : ℕ → ℝ`, `(3, 1)`-Poissonian box correlations and convergence of
`∫_{[0,1]^2} G_1 · H_1` to `phiRec 2 s` for all `s_1, s_2 > 0` are mutually incompatible. -/
theorem not_hasPoissonianBoxCorr_and_integral_boxDensity_phiRec_three (x : ℕ → ℝ) :
    ¬ (HasPoissonianBoxCorr x 3 1 ∧
        ∀ s : Fin 2 → ℝ, (∀ l, 0 < s l) →
          Filter.Tendsto
            (fun N : ℕ ↦
              ∫ t in Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1),
                boxDensityG x 3 1 s t N * boxDensityH x 3 1 s t N)
            Filter.atTop (nhds (phiRec 2 s))) := by
  rintro ⟨h3, hphi⟩
  have hI2 : ∀ u : ℝ, 0 < u →
      Filter.Tendsto
        (fun N : ℕ ↦ ∫ τ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc 0 u), boxCorr x 2 1 τ N)
        Filter.atTop (nhds (u ^ 2 + u)) := by
    intro u hu
    have hGH := hphi (fun _ ↦ u) (fun _ ↦ hu)
    have hoff := (hasPoissonianBoxCorr_iff_integral_Icc x (by omega : 2 ≤ 3) 1).mp h3
      (fun _ ↦ u) (fun _ ↦ hu)
    have hphi_val : phiRec 2 (fun _ ↦ u) = u ^ 4 + 2 * u * (u ^ 2 + u) := by
      change (∏ _ : Fin 2, u ^ 2) + ∑ j : Fin 2, u * phiRec 1 ((fun _ ↦ u) ∘ j.succAbove) = _
      simp [phiRec_one]; ring
    have hoff_val : (∏ _ : Fin 2, u ^ 2) = u ^ 4 := by simp; ring
    rw [hphi_val] at hGH; rw [hoff_val] at hoff
    have hdiff := (hGH.sub hoff).const_mul (2 * u)⁻¹
    have hlim : (2 * u)⁻¹ * (u ^ 4 + 2 * u * (u ^ 2 + u) - u ^ 4) = u ^ 2 + u := by
      have hne : 2 * u ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hlim] at hdiff; refine hdiff.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1,
      eventually_small_radius zero_lt_one (fun _ : Fin 2 ↦ u)] with N hN hsmall
    have h := setIntegral_boxDensityG_mul_boxDensityH_succ x 1 1
      (s := fun _ ↦ u) (fun _ ↦ hu.le) hN hsmall
    rw [sub_self, Real.rpow_zero, div_one, one_mul, Fin.sum_univ_two] at h
    have hne : 2 * u ≠ 0 := by positivity
    have h2 : (∫ t in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
          boxDensityG x 3 1 (fun _ ↦ u) t N * boxDensityH x 3 1 (fun _ ↦ u) t N) -
        (∫ σ in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc 0 u), boxCorr x 3 1 σ N) =
        2 * u * ∫ τ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc 0 u), boxCorr x 2 1 τ N := by
      linarith
    rw [h2, inv_mul_cancel_left₀ hne]
  have hslice : Filter.Tendsto
      (fun N : ℕ ↦ (10 : ℝ) *
        ∫ τ in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (9 / 10 : ℝ) 1), boxCorr x 2 1 τ N)
      Filter.atTop (nhds (29 / 10 : ℝ)) := by
    have hdiff := ((hI2 1 one_pos).sub (hI2 (9 / 10) (by norm_num))).const_mul (10 : ℝ)
    have hval : (10 : ℝ) * (((1 : ℝ) ^ 2 + 1) - ((9 / 10 : ℝ) ^ 2 + 9 / 10)) = 29 / 10 := by
      norm_num
    rw [hval] at hdiff; refine hdiff.congr fun N ↦ ?_; congr 1
    rw [setIntegral_boxCorr_pi_Icc x 2 1 (a := fun _ ↦ 9 / 10) (b := fun _ ↦ 1)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) N]
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
      ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ P
      · right; ext i; fin_cases i; simpa using h0
      · left; ext i; fin_cases i; simpa using h0
    rw [huniv, Finset.sum_pair (by decide)]
    have h_emp : (fun l : Fin 1 ↦
        Set.Ioo (0 : ℝ) (if l ∈ (∅ : Finset (Fin 1)) then 9 / 10 else 1)) =
        fun _ ↦ Set.Ioo (0 : ℝ) 1 := by ext l; simp
    have h_sing : (fun l : Fin 1 ↦ Set.Ioo (0 : ℝ) (if l ∈ ({0} : Finset (Fin 1))
        then 9 / 10 else 1)) = fun _ ↦ Set.Ioo (0 : ℝ) (9 / 10) := by
      ext l; fin_cases l; simp
    rw [Finset.card_empty, Finset.card_singleton, h_emp, h_sing,
      ← setIntegral_boxCorr_pi_Icc_zero_eq_Ioo, ← setIntegral_boxCorr_pi_Icc_zero_eq_Ioo]
    ring
  have hev_r2 : ∀ᶠ N : ℕ in Filter.atTop, (14 / 5 : ℝ) ≤ boxCorr x 2 1 (fun _ ↦ 1) N := by
    filter_upwards [hslice.eventually (Ioi_mem_nhds (by norm_num : (14 / 5 : ℝ) < 29 / 10))]
      with N hN
    let B : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (9 / 10 : ℝ) 1
    have hB_fin : volume B < ⊤ := by
      dsimp [B]; rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
    have hB_vol : volume.real B = 1 / 10 := by
      dsimp [B]
      rw [measureReal_def, Set.pi_univ_Icc, Real.volume_Icc_pi_toReal (fun _ ↦ by norm_num)]
      norm_num
    have hmono : ∫ τ in B, boxCorr x 2 1 τ N ≤ (1 / 10 : ℝ) * boxCorr x 2 1 (fun _ ↦ 1) N := by
      calc ∫ τ in B, boxCorr x 2 1 τ N
          ≤ ∫ _ in B, boxCorr x 2 1 (fun _ ↦ 1) N :=
            setIntegral_mono_on (integrableOn_boxCorr_pi_Icc x 2 1 _ _ N)
              (integrableOn_const hB_fin.ne) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
              fun τ hτ ↦ boxCorr_mono x 2 1 (fun l ↦ (hτ l (Set.mem_univ l)).2) N
        _ = (1 / 10 : ℝ) * boxCorr x 2 1 (fun _ ↦ 1) N := by
            rw [setIntegral_const, smul_eq_mul, hB_vol]
    linarith
  have hev_r3 : ∀ᶠ N : ℕ in Filter.atTop, boxCorr x 3 1 (fun _ ↦ 1) N < 5 := by
    have ht := h3 (fun _ ↦ 1) (fun _ ↦ one_pos)
    have hval : (∏ _ : Fin 2, 2 * (1 : ℝ)) = 4 := by simp; norm_num
    rw [hval] at ht; exact ht.eventually (Iio_mem_nhds (by norm_num : (4 : ℝ) < 5))
  obtain ⟨N, hN1, hr2, hr3⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hev_r2.and hev_r3)).exists
  have hcs := sq_sub_self_le_boxCorr_three_one x 1 hN1
  nlinarith

end Papers.arxiv_2312_11105
