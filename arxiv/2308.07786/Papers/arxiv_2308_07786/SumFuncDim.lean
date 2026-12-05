module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions (II)", arXiv:2308.07786 (v2),
   https://arxiv.org/abs/2308.07786, DOI: https://doi.org/10.4171/jfg/165. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07786.Defs
public import Papers.arxiv_2308_07786.FIFExistence
public import Papers.arxiv_2308_07786.BoxDimOsc

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Box Dimension Estimates via the Sum Function $\gamma$

This module formalizes Lemmas 4.3–4.4 and Section 5 of Jiang and Ruan (`arXiv:2308.07786v2`),
establishing the oscillation passing inequalities for generalized affine fractal interpolation
functions (FIFs) with bounded-variation scaling functions $S_i$ and estimating the upper and
lower box dimensions of the graph $\Gamma f$ via $\gamma^* = \max_{x \in I} \gamma(x)$ and
$\gamma_* = \min_{x \in I} \gamma(x)$ where $\gamma(x) = \sum_{i=1}^N |S_i(x)|$. All proofs use
standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2308_07786.GenAffineFIF.maxAbsF`: $M_f = \max_{x \in I} |f(x)|$.
- `Papers.arxiv_2308_07786.GenAffineFIF.osc_LMap_le`,
  `Papers.arxiv_2308_07786.GenAffineFIF.osc_LMap_ge`: Lemma 4.3 (`lem:osci-1`).
- `Papers.arxiv_2308_07786.GenAffineFIF.abs_osc_LMap_sub_le`: Lemma 4.4 (`lem:osci-2`).
- `Papers.arxiv_2308_07786.GenAffineFIF.oscSum_fif_succ_le`,
  `Papers.arxiv_2308_07786.GenAffineFIF.oscSum_fif_succ_ge`: Lemma 5.1 (`lem:Osci-rec-est`).
- `Papers.arxiv_2308_07786.GenAffineFIF.upperBoxDim_graphSet_fif_le_gammaSup`,
  `Papers.arxiv_2308_07786.GenAffineFIF.lowerBoxDim_graphSet_fif_ge_gammaInf`,
  `Papers.arxiv_2308_07786.GenAffineFIF.thm_Bdim_gammaStar`: Theorem 5.2
  (`thm:Bdim-gammaStar`).
- `Papers.arxiv_2308_07786.GenAffineFIF.eVariationOn_fif_eq_top_iff_exists_oscSum_gt`:
  Remark 5.3 (`remark:3-5`).
- `Papers.arxiv_2308_07786.GenAffineFIF.boundedVariationOn_sumFunc`,
  `Papers.arxiv_2308_07786.GenAffineFIF.oscSum_fif_succ_ge_of_same_sign`,
  `Papers.arxiv_2308_07786.GenAffineFIF.eVariationOn_fif_eq_top_iff_of_nonneg_S`:
  Remark 5.4 (`remark:3-6`).
- `Papers.arxiv_2308_07786.GenAffineFIF.hasBoxDim_graphSet_fif_of_const_sumFunc`: Theorem 5.5
  (`thm:Bdim-gamma`).
- `Papers.arxiv_2308_07786.GenAffineFIF.hasBoxDim_graphSet_fif_of_const_sumFunc_sum_q`:
  Corollary 5.6 (`cor:3-8`).
-/

public section

open Set Metric Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2308_07786

private lemma abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma abs_add_four_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  (abs_add_le (a + b + c) d).trans (add_le_add (abs_add_three_le a b c) le_rfl)

private lemma eVariationOn_eq_zero_of_const {g : ℝ → ℝ} {s : Set ℝ} {c : ℝ}
    (hg : ∀ x ∈ s, g x = c) : eVariationOn g s = 0 := by
  rw [eVariationOn]
  refine le_antisymm (iSup_le fun ⟨n, u, _, hu_mem⟩ ↦ ?_) zero_le
  have hzero : ∀ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) = 0 := fun i _ ↦ by
    rw [hg (u (i + 1)) (hu_mem _), hg (u i) (hu_mem _), edist_self]
  rw [Finset.sum_eq_zero hzero]

private lemma eVariationOn_abs_le (g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x ↦ |g x|) s ≤ eVariationOn g s := by
  rw [eVariationOn, eVariationOn]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (le_iSup (fun p : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ s} ↦
      ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i)))
      ⟨n, u, hu_mono, hu_mem⟩)
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal (by rw [Real.dist_eq, Real.dist_eq]; exact abs_abs_sub_abs_le _ _)

private lemma boundedVariationOn_abs {g : ℝ → ℝ} {s : Set ℝ} (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x ↦ |g x|) s :=
  ne_top_of_le_ne_top hg (eVariationOn_abs_le g s)

private lemma boundedVariationOn_add {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x ↦ f x + g x) s := by
  rw [BoundedVariationOn, eVariationOn]
  have hle : (⨆ p : ℕ × {u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s},
      ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1)) + g (p.2.1 (i + 1)))
        (f (p.2.1 i) + g (p.2.1 i))) ≤ eVariationOn f s + eVariationOn g s := by
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
    have hterm : ∀ i ∈ Finset.range n,
        edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i)) ≤
          edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i)) := fun i _ ↦ by
      rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
      have : f (u (i + 1)) + g (u (i + 1)) - (f (u i) + g (u i)) =
          (f (u (i + 1)) - f (u i)) + (g (u (i + 1)) - g (u i)) := by ring
      rw [this]
      exact abs_add_le _ _
    calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i))
        ≤ ∑ i ∈ Finset.range n,
            (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
            ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
      _ ≤ eVariationOn f s + eVariationOn g s :=
          add_le_add
            (le_iSup (fun p : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ s} ↦
              ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i)))
              ⟨n, u, hu_mono, hu_mem⟩)
            (le_iSup (fun p : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ s} ↦
              ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1))) (g (p.2.1 i)))
              ⟨n, u, hu_mono, hu_mem⟩)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) hle

namespace GenAffineFIF

variable (G : GenAffineFIF)

/-! ### Uniform Norm $M_f$ -/

/-- Maximum absolute value $M_f = \max_{x \in I} |f(x)|$. -/
noncomputable def maxAbsF : ℝ :=
  sSup ((fun x ↦ |G.fif x|) '' G.domainI)

lemma maxAbsF_def : G.maxAbsF = sSup ((fun x ↦ |G.fif x|) '' G.domainI) := by rfl

lemma exists_eq_maxAbsF : ∃ x ∈ G.domainI, |G.fif x| = G.maxAbsF := by
  obtain ⟨x, hx, hmax⟩ :=
    G.isCompact_domainI.exists_isMaxOn G.domainI_nonempty G.continuousOn_fif.abs
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · exact le_csSup (G.isCompact_domainI.image_of_continuousOn G.continuousOn_fif.abs).bddAbove
      ⟨x, hx, rfl⟩
  · exact csSup_le (G.domainI_nonempty.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hmax ht)

lemma abs_fif_le_maxAbsF {x : ℝ} (hx : x ∈ G.domainI) : |G.fif x| ≤ G.maxAbsF :=
  le_csSup (G.isCompact_domainI.image_of_continuousOn G.continuousOn_fif.abs).bddAbove ⟨x, hx, rfl⟩

lemma maxAbsF_nonneg : 0 ≤ G.maxAbsF := by
  obtain ⟨x, _, hx⟩ := G.exists_eq_maxAbsF
  rw [← hx]
  exact abs_nonneg _

/-! ### Lemmas 4.3–4.4: Oscillation Passing Estimates (`lem:osci-1`, `lem:osci-2`) -/

private lemma isBounded_image_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g G.domainI)
    {D : Set ℝ} (hD : D ⊆ G.domainI) : Bornology.IsBounded (g '' D) :=
  (G.isCompact_domainI.image_of_continuousOn hg).isBounded.subset (image_mono hD)

private lemma image_LMap_subset_domainI (i : Fin G.N) {D : Set ℝ} (hD : D ⊆ G.domainI) :
    G.LMap i '' D ⊆ G.domainI := by
  rintro _ ⟨x, hx, rfl⟩
  exact G.LMap_mem_domainI i (hD hx)

/-- Upper oscillation passing inequality on any subset $D \subseteq I$:
$O(f, L_i(D)) \le (\sup_{x \in D} |S_i(x)|) O(f, D) + M_f O(S_i, D) + O(q_i, D)$. -/
theorem osc_LMap_le (i : Fin G.N) {D : Set ℝ} (hD : D ⊆ G.domainI) :
    osc G.fif (G.LMap i '' D) ≤
      sSup ((fun x ↦ |G.S i x|) '' D) * osc G.fif D +
        G.maxAbsF * osc (G.S i) D + osc (G.q i) D := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [osc_def]
  have hfD_bdd := G.isBounded_image_of_continuousOn G.continuousOn_fif hD
  have hSD_bdd := G.isBounded_image_of_continuousOn (G.hS_cont i) hD
  have hqD_bdd := G.isBounded_image_of_continuousOn (G.hq_cont i) hD
  have habsS_bddAbove : BddAbove ((fun x ↦ |G.S i x|) '' D) :=
    (G.isCompact_domainI.image_of_continuousOn (G.hS_cont i).abs).bddAbove.mono (image_mono hD)
  have hsup_nonneg : 0 ≤ sSup ((fun x ↦ |G.S i x|) '' D) :=
    (abs_nonneg (G.S i x₀)).trans (le_csSup habsS_bddAbove ⟨x₀, hx₀, rfl⟩)
  have hrhs_nonneg : 0 ≤ sSup ((fun x ↦ |G.S i x|) '' D) * osc G.fif D +
      G.maxAbsF * osc (G.S i) D + osc (G.q i) D :=
    add_nonneg (add_nonneg (mul_nonneg hsup_nonneg (osc_nonneg _ _))
      (mul_nonneg G.maxAbsF_nonneg (osc_nonneg _ _))) (osc_nonneg _ _)
  refine osc_le_of_forall_abs_sub_le hrhs_nonneg ?_
  rintro _ ⟨x', hx', rfl⟩ _ ⟨x'', hx'', rfl⟩
  rw [G.fif_LMap i (hD hx'), G.fif_LMap i (hD hx'')]
  have hdecomp : G.S i x' * G.fif x' + G.q i x' - (G.S i x'' * G.fif x'' + G.q i x'') =
      G.S i x' * (G.fif x' - G.fif x'') + G.fif x'' * (G.S i x' - G.S i x'') +
        (G.q i x' - G.q i x'') := by ring
  rw [hdecomp]
  have h1 : |G.S i x' * (G.fif x' - G.fif x'')| ≤
      sSup ((fun x ↦ |G.S i x|) '' D) * osc G.fif D := by
    rw [abs_mul]
    exact mul_le_mul (le_csSup habsS_bddAbove ⟨x', hx', rfl⟩)
      (abs_sub_le_osc hfD_bdd hx' hx'') (abs_nonneg _) hsup_nonneg
  have h2 : |G.fif x'' * (G.S i x' - G.S i x'')| ≤ G.maxAbsF * osc (G.S i) D := by
    rw [abs_mul]
    exact mul_le_mul (G.abs_fif_le_maxAbsF (hD hx''))
      (abs_sub_le_osc hSD_bdd hx' hx'') (abs_nonneg _) G.maxAbsF_nonneg
  have h3 : |G.q i x' - G.q i x''| ≤ osc (G.q i) D := abs_sub_le_osc hqD_bdd hx' hx''
  have htri := abs_add_three_le (G.S i x' * (G.fif x' - G.fif x''))
    (G.fif x'' * (G.S i x' - G.S i x'')) (G.q i x' - G.q i x'')
  linarith

/-- Lower oscillation passing inequality on any subset $D \subseteq I$:
$(\inf_{x \in D} |S_i(x)|) O(f, D) - M_f O(S_i, D) - O(q_i, D) \le O(f, L_i(D))$. -/
theorem osc_LMap_ge (i : Fin G.N) {D : Set ℝ} (hD : D ⊆ G.domainI) :
    sInf ((fun x ↦ |G.S i x|) '' D) * osc G.fif D -
        G.maxAbsF * osc (G.S i) D - osc (G.q i) D ≤
      osc G.fif (G.LMap i '' D) := by
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp [osc_def]
  have hSD_bdd := G.isBounded_image_of_continuousOn (G.hS_cont i) hD
  have hqD_bdd := G.isBounded_image_of_continuousOn (G.hq_cont i) hD
  have hfLD_bdd :=
    G.isBounded_image_of_continuousOn G.continuousOn_fif (G.image_LMap_subset_domainI i hD)
  have habsS_bddBelow : BddBelow ((fun x ↦ |G.S i x|) '' D) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _⟩
  set m : ℝ := sInf ((fun x ↦ |G.S i x|) '' D)
  have hm_nonneg : 0 ≤ m := le_csInf (hDne.image _) (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)
  set R : ℝ := osc G.fif (G.LMap i '' D) + G.maxAbsF * osc (G.S i) D + osc (G.q i) D
  have hR_nonneg : 0 ≤ R := add_nonneg (add_nonneg (osc_nonneg _ _)
    (mul_nonneg G.maxAbsF_nonneg (osc_nonneg _ _))) (osc_nonneg _ _)
  have hmain : m * osc G.fif D ≤ R := by
    rcases eq_or_lt_of_le hm_nonneg with hm0 | hmpos
    · rw [← hm0, zero_mul]; exact hR_nonneg
    · have hpt : ∀ x' ∈ D, ∀ x'' ∈ D, |G.fif x' - G.fif x''| ≤ R / m :=
          fun x' hx' x'' hx'' ↦ by
        rw [le_div_iff₀ hmpos, mul_comm]
        have hdecomp : G.S i x' * (G.fif x' - G.fif x'') =
            (G.fif (G.LMap i x') - G.fif (G.LMap i x'')) +
              (-(G.fif x'' * (G.S i x' - G.S i x''))) +
              (-(G.q i x' - G.q i x'')) := by
          rw [G.fif_LMap i (hD hx'), G.fif_LMap i (hD hx'')]; ring
        have hLHS : m * |G.fif x' - G.fif x''| ≤ |G.S i x' * (G.fif x' - G.fif x'')| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (csInf_le habsS_bddBelow ⟨x', hx', rfl⟩) (abs_nonneg _)
        have h1 : |G.fif (G.LMap i x') - G.fif (G.LMap i x'')| ≤ osc G.fif (G.LMap i '' D) :=
          abs_sub_le_osc hfLD_bdd (mem_image_of_mem _ hx') (mem_image_of_mem _ hx'')
        have h2 : |-(G.fif x'' * (G.S i x' - G.S i x''))| ≤ G.maxAbsF * osc (G.S i) D := by
          rw [abs_neg, abs_mul]
          exact mul_le_mul (G.abs_fif_le_maxAbsF (hD hx''))
            (abs_sub_le_osc hSD_bdd hx' hx'') (abs_nonneg _) G.maxAbsF_nonneg
        have h3 : |-(G.q i x' - G.q i x'')| ≤ osc (G.q i) D := by
          rw [abs_neg]; exact abs_sub_le_osc hqD_bdd hx' hx''
        have htri := abs_add_three_le (G.fif (G.LMap i x') - G.fif (G.LMap i x''))
          (-(G.fif x'' * (G.S i x' - G.S i x''))) (-(G.q i x' - G.q i x''))
        rw [hdecomp] at hLHS
        dsimp only [R]
        linarith
      exact (le_div_iff₀' hmpos).mp
        (osc_le_of_forall_abs_sub_le (div_nonneg hR_nonneg hmpos.le) hpt)
  dsimp only [R] at hmain
  linarith

/-- Pointwise oscillation passing estimate on any subset $D \subseteq I$ and $t \in D$:
$|O(f, L_i(D)) - |S_i(t)| O(f, D)| \le 2 M_f O(S_i, D) + O(q_i, D)$. -/
theorem abs_osc_LMap_sub_le (i : Fin G.N) {D : Set ℝ} (hD : D ⊆ G.domainI)
    {t : ℝ} (ht : t ∈ D) :
    |osc G.fif (G.LMap i '' D) - |G.S i t| * osc G.fif D| ≤
      2 * G.maxAbsF * osc (G.S i) D + osc (G.q i) D := by
  have hfD_bdd := G.isBounded_image_of_continuousOn G.continuousOn_fif hD
  have hSD_bdd := G.isBounded_image_of_continuousOn (G.hS_cont i) hD
  have hqD_bdd := G.isBounded_image_of_continuousOn (G.hq_cont i) hD
  have hfLD_bdd :=
    G.isBounded_image_of_continuousOn G.continuousOn_fif (G.image_LMap_subset_domainI i hD)
  have herr_nonneg : 0 ≤ 2 * G.maxAbsF * osc (G.S i) D + osc (G.q i) D :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two G.maxAbsF_nonneg) (osc_nonneg _ _))
      (osc_nonneg _ _)
  have hterm_S : ∀ x ∈ D, |(G.S i x - G.S i t) * G.fif x| ≤
      G.maxAbsF * osc (G.S i) D := fun x hx ↦ by
    calc |(G.S i x - G.S i t) * G.fif x|
        = |G.S i x - G.S i t| * |G.fif x| := abs_mul _ _
      _ ≤ osc (G.S i) D * G.maxAbsF :=
          mul_le_mul (abs_sub_le_osc hSD_bdd hx ht) (G.abs_fif_le_maxAbsF (hD hx))
            (abs_nonneg _) (osc_nonneg _ _)
      _ = G.maxAbsF * osc (G.S i) D := mul_comm _ _
  have hupper : osc G.fif (G.LMap i '' D) ≤
      |G.S i t| * osc G.fif D + 2 * G.maxAbsF * osc (G.S i) D + osc (G.q i) D := by
    refine osc_le_of_forall_abs_sub_le
      (by linarith [mul_nonneg (abs_nonneg (G.S i t)) (osc_nonneg G.fif D)]) ?_
    rintro _ ⟨x', hx', rfl⟩ _ ⟨x'', hx'', rfl⟩
    rw [G.fif_LMap i (hD hx'), G.fif_LMap i (hD hx'')]
    have hdecomp : G.S i x' * G.fif x' + G.q i x' - (G.S i x'' * G.fif x'' + G.q i x'') =
        (G.S i x' - G.S i t) * G.fif x' + (-(G.S i x'' - G.S i t) * G.fif x'') +
          G.S i t * (G.fif x' - G.fif x'') + (G.q i x' - G.q i x'') := by ring
    rw [hdecomp]
    have h1 : |(G.S i x' - G.S i t) * G.fif x'| ≤ G.maxAbsF * osc (G.S i) D := hterm_S x' hx'
    have h2 : |-(G.S i x'' - G.S i t) * G.fif x''| ≤ G.maxAbsF * osc (G.S i) D := by
      simpa only [neg_mul, abs_neg] using hterm_S x'' hx''
    have h3 : |G.S i t * (G.fif x' - G.fif x'')| ≤ |G.S i t| * osc G.fif D := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_osc hfD_bdd hx' hx'') (abs_nonneg _)
    have h4 : |G.q i x' - G.q i x''| ≤ osc (G.q i) D := abs_sub_le_osc hqD_bdd hx' hx''
    have htri := abs_add_four_le ((G.S i x' - G.S i t) * G.fif x')
      (-(G.S i x'' - G.S i t) * G.fif x'') (G.S i t * (G.fif x' - G.fif x''))
      (G.q i x' - G.q i x'')
    linarith
  have hlower : |G.S i t| * osc G.fif D ≤
      osc G.fif (G.LMap i '' D) + 2 * G.maxAbsF * osc (G.S i) D + osc (G.q i) D := by
    set R : ℝ := osc G.fif (G.LMap i '' D) + 2 * G.maxAbsF * osc (G.S i) D + osc (G.q i) D
    have hR_nonneg : 0 ≤ R := add_nonneg (add_nonneg (osc_nonneg _ _)
      (mul_nonneg (mul_nonneg zero_le_two G.maxAbsF_nonneg) (osc_nonneg _ _))) (osc_nonneg _ _)
    rcases eq_or_lt_of_le (abs_nonneg (G.S i t)) with hS0 | hSpos
    · rw [← hS0, zero_mul]; exact hR_nonneg
    · have hpt : ∀ x' ∈ D, ∀ x'' ∈ D, |G.fif x' - G.fif x''| ≤ R / |G.S i t| :=
          fun x' hx' x'' hx'' ↦ by
        rw [le_div_iff₀ hSpos, mul_comm]
        have hdecomp : G.S i t * (G.fif x' - G.fif x'') =
            (G.fif (G.LMap i x') - G.fif (G.LMap i x'')) +
              (-(G.S i x' - G.S i t) * G.fif x') +
              ((G.S i x'' - G.S i t) * G.fif x'') + (-(G.q i x' - G.q i x'')) := by
          rw [G.fif_LMap i (hD hx'), G.fif_LMap i (hD hx'')]; ring
        have h0 : |G.S i t| * |G.fif x' - G.fif x''| = |G.S i t * (G.fif x' - G.fif x'')| :=
          (abs_mul _ _).symm
        rw [h0, hdecomp]
        have h1 : |G.fif (G.LMap i x') - G.fif (G.LMap i x'')| ≤ osc G.fif (G.LMap i '' D) :=
          abs_sub_le_osc hfLD_bdd (mem_image_of_mem _ hx') (mem_image_of_mem _ hx'')
        have h2 : |-(G.S i x' - G.S i t) * G.fif x'| ≤ G.maxAbsF * osc (G.S i) D := by
          simpa only [neg_mul, abs_neg] using hterm_S x' hx'
        have h3 : |(G.S i x'' - G.S i t) * G.fif x''| ≤ G.maxAbsF * osc (G.S i) D :=
          hterm_S x'' hx''
        have h4 : |-(G.q i x' - G.q i x'')| ≤ osc (G.q i) D := by
          rw [abs_neg]; exact abs_sub_le_osc hqD_bdd hx' hx''
        have htri := abs_add_four_le (G.fif (G.LMap i x') - G.fif (G.LMap i x''))
          (-(G.S i x' - G.S i t) * G.fif x') ((G.S i x'' - G.S i t) * G.fif x'')
          (-(G.q i x' - G.q i x''))
        dsimp only [R]
        linarith
      exact (le_div_iff₀' hSpos).mp
        (osc_le_of_forall_abs_sub_le (div_nonneg hR_nonneg hSpos.le) hpt)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Lemma 5.1: Recursive Oscillation Estimates (`lem:Osci-rec-est`) -/

private lemma oscSum_succ_eq_sum_LMap (g : ℝ → ℝ) (k : ℕ) :
    oscSum G.N g G.x₀ G.xN (k + 1) =
      ∑ i : Fin G.N, ∑ j : Fin (G.N ^ k), osc g (G.LMap i '' subIcc G.N G.x₀ G.xN k j) := by
  rw [oscSum_def]
  have hpow : G.N ^ (k + 1) = G.N * G.N ^ k := pow_succ' G.N k
  let e : Fin G.N × Fin (G.N ^ k) ≃ Fin (G.N ^ (k + 1)) :=
    finProdFinEquiv.trans (finCongr hpow.symm)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have he : e (i, j) = ⟨i.1 * G.N ^ k + j.1, by
      calc i.1 * G.N ^ k + j.1 < i.1 * G.N ^ k + G.N ^ k := Nat.add_lt_add_left j.isLt _
        _ = (i.1 + 1) * G.N ^ k := by ring
        _ ≤ G.N * G.N ^ k := Nat.mul_le_mul_right (G.N ^ k) i.isLt
        _ = G.N ^ (k + 1) := by rw [pow_succ']⟩ := by
    ext
    simp [e, finProdFinEquiv]
    ring
  rw [he, ← G.image_LMap_subIcc i k j]

/-- Upper recursive estimate on the level-$(k+1)$ total oscillation of `G.fif` in terms of
$\gamma^*$ and the total variations of the forcing functions $q_i$ and scaling functions $S_i$. -/
theorem oscSum_fif_succ_le (k : ℕ) :
    oscSum G.N G.fif G.x₀ G.xN (k + 1) ≤
      G.gammaSup * oscSum G.N G.fif G.x₀ G.xN k +
        ∑ i : Fin G.N, ((eVariationOn (G.q i) G.domainI).toReal +
          2 * G.maxAbsF * (eVariationOn (G.S i) G.domainI).toReal) := by
  have hstep : ∀ j : Fin (G.N ^ k),
      ∑ i : Fin G.N, osc G.fif (G.LMap i '' subIcc G.N G.x₀ G.xN k j) ≤
        G.gammaSup * osc G.fif (subIcc G.N G.x₀ G.xN k j) +
          ∑ i : Fin G.N, (osc (G.q i) (subIcc G.N G.x₀ G.xN k j) +
            2 * G.maxAbsF * osc (G.S i) (subIcc G.N G.x₀ G.xN k j)) := fun j ↦ by
    let D := subIcc G.N G.x₀ G.xN k j
    have hD : D ⊆ G.domainI := subIcc_subset_Icc G.N_pos G.hx.le k j
    let t := subIccLeft G.N G.x₀ G.xN k j
    have ht : t ∈ D := by
      dsimp only [D, t]
      rw [subIcc_eq_Icc]
      exact ⟨le_rfl, subIccLeft_le_subIccRight G.hx.le k j⟩
    have hterm : ∀ i : Fin G.N, osc G.fif (G.LMap i '' D) ≤
        |G.S i t| * osc G.fif D + (osc (G.q i) D + 2 * G.maxAbsF * osc (G.S i) D) := fun i ↦ by
      have hi := (abs_le.mp (G.abs_osc_LMap_sub_le i hD ht)).2
      linarith
    calc ∑ i : Fin G.N, osc G.fif (G.LMap i '' D)
        ≤ ∑ i : Fin G.N,
            (|G.S i t| * osc G.fif D + (osc (G.q i) D + 2 * G.maxAbsF * osc (G.S i) D)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = G.sumFunc t * osc G.fif D +
            ∑ i : Fin G.N, (osc (G.q i) D + 2 * G.maxAbsF * osc (G.S i) D) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, sumFunc_apply]
      _ ≤ G.gammaSup * osc G.fif D +
            ∑ i : Fin G.N, (osc (G.q i) D + 2 * G.maxAbsF * osc (G.S i) D) := by
          gcongr
          · exact osc_nonneg _ _
          · exact G.sumFunc_le_gammaSup (hD ht)
  calc oscSum G.N G.fif G.x₀ G.xN (k + 1)
      = ∑ i : Fin G.N, ∑ j : Fin (G.N ^ k), osc G.fif (G.LMap i '' subIcc G.N G.x₀ G.xN k j) :=
        G.oscSum_succ_eq_sum_LMap G.fif k
    _ = ∑ j : Fin (G.N ^ k), ∑ i : Fin G.N, osc G.fif (G.LMap i '' subIcc G.N G.x₀ G.xN k j) :=
        Finset.sum_comm
    _ ≤ ∑ j : Fin (G.N ^ k), (G.gammaSup * osc G.fif (subIcc G.N G.x₀ G.xN k j) +
          ∑ i : Fin G.N, (osc (G.q i) (subIcc G.N G.x₀ G.xN k j) +
            2 * G.maxAbsF * osc (G.S i) (subIcc G.N G.x₀ G.xN k j))) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = G.gammaSup * oscSum G.N G.fif G.x₀ G.xN k +
          ∑ i : Fin G.N, (oscSum G.N (G.q i) G.x₀ G.xN k +
            2 * G.maxAbsF * oscSum G.N (G.S i) G.x₀ G.xN k) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, oscSum_def,
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun j i ↦ osc (G.q i) (subIcc G.N G.x₀ G.xN k j) +
              2 * G.maxAbsF * osc (G.S i) (subIcc G.N G.x₀ G.xN k j))]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, oscSum_def, oscSum_def]
    _ ≤ G.gammaSup * oscSum G.N G.fif G.x₀ G.xN k +
          ∑ i : Fin G.N, ((eVariationOn (G.q i) G.domainI).toReal +
            2 * G.maxAbsF * (eVariationOn (G.S i) G.domainI).toReal) := by
        gcongr with i
        · exact oscSum_le_toReal_eVariationOn G.N_pos G.hx.le (G.hq_cont i) (G.hq_bv i) k
        · exact mul_nonneg zero_le_two G.maxAbsF_nonneg
        · exact oscSum_le_toReal_eVariationOn G.N_pos G.hx.le (G.hS_cont i) (G.hS_bv i) k

/-- Lower recursive estimate on the level-$(k+1)$ total oscillation of `G.fif` in terms of
$\gamma_*$ and the total variations of the forcing functions $q_i$ and scaling functions $S_i$. -/
theorem oscSum_fif_succ_ge (k : ℕ) :
    G.gammaInf * oscSum G.N G.fif G.x₀ G.xN k -
        ∑ i : Fin G.N, ((eVariationOn (G.q i) G.domainI).toReal +
          2 * G.maxAbsF * (eVariationOn (G.S i) G.domainI).toReal) ≤
      oscSum G.N G.fif G.x₀ G.xN (k + 1) := by
  have hstep : ∀ j : Fin (G.N ^ k),
      G.gammaInf * osc G.fif (subIcc G.N G.x₀ G.xN k j) -
          ∑ i : Fin G.N, (osc (G.q i) (subIcc G.N G.x₀ G.xN k j) +
            2 * G.maxAbsF * osc (G.S i) (subIcc G.N G.x₀ G.xN k j)) ≤
        ∑ i : Fin G.N, osc G.fif (G.LMap i '' subIcc G.N G.x₀ G.xN k j) := fun j ↦ by
    let D := subIcc G.N G.x₀ G.xN k j
    have hD : D ⊆ G.domainI := subIcc_subset_Icc G.N_pos G.hx.le k j
    let t := subIccLeft G.N G.x₀ G.xN k j
    have ht : t ∈ D := by
      dsimp only [D, t]
      rw [subIcc_eq_Icc]
      exact ⟨le_rfl, subIccLeft_le_subIccRight G.hx.le k j⟩
    have hterm : ∀ i : Fin G.N,
        |G.S i t| * osc G.fif D - (osc (G.q i) D + 2 * G.maxAbsF * osc (G.S i) D) ≤
          osc G.fif (G.LMap i '' D) := fun i ↦ by
      have hi := (abs_le.mp (G.abs_osc_LMap_sub_le i hD ht)).1
      linarith
    calc G.gammaInf * osc G.fif D -
            ∑ i : Fin G.N, (osc (G.q i) D + 2 * G.maxAbsF * osc (G.S i) D)
        ≤ G.sumFunc t * osc G.fif D -
            ∑ i : Fin G.N, (osc (G.q i) D + 2 * G.maxAbsF * osc (G.S i) D) := by
          gcongr
          · exact osc_nonneg _ _
          · exact G.gammaInf_le_sumFunc (hD ht)
      _ = ∑ i : Fin G.N,
            (|G.S i t| * osc G.fif D - (osc (G.q i) D + 2 * G.maxAbsF * osc (G.S i) D)) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sumFunc_apply]
      _ ≤ ∑ i : Fin G.N, osc G.fif (G.LMap i '' D) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
  calc G.gammaInf * oscSum G.N G.fif G.x₀ G.xN k -
          ∑ i : Fin G.N, ((eVariationOn (G.q i) G.domainI).toReal +
            2 * G.maxAbsF * (eVariationOn (G.S i) G.domainI).toReal)
      ≤ G.gammaInf * oscSum G.N G.fif G.x₀ G.xN k -
          ∑ i : Fin G.N, (oscSum G.N (G.q i) G.x₀ G.xN k +
            2 * G.maxAbsF * oscSum G.N (G.S i) G.x₀ G.xN k) := by
        gcongr with i
        · exact oscSum_le_toReal_eVariationOn G.N_pos G.hx.le (G.hq_cont i) (G.hq_bv i) k
        · exact mul_nonneg zero_le_two G.maxAbsF_nonneg
        · exact oscSum_le_toReal_eVariationOn G.N_pos G.hx.le (G.hS_cont i) (G.hS_bv i) k
    _ = ∑ j : Fin (G.N ^ k), (G.gammaInf * osc G.fif (subIcc G.N G.x₀ G.xN k j) -
          ∑ i : Fin G.N, (osc (G.q i) (subIcc G.N G.x₀ G.xN k j) +
            2 * G.maxAbsF * osc (G.S i) (subIcc G.N G.x₀ G.xN k j))) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, oscSum_def,
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun j i ↦ osc (G.q i) (subIcc G.N G.x₀ G.xN k j) +
              2 * G.maxAbsF * osc (G.S i) (subIcc G.N G.x₀ G.xN k j))]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, oscSum_def, oscSum_def]
    _ ≤ ∑ j : Fin (G.N ^ k), ∑ i : Fin G.N, osc G.fif (G.LMap i '' subIcc G.N G.x₀ G.xN k j) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = ∑ i : Fin G.N, ∑ j : Fin (G.N ^ k), osc G.fif (G.LMap i '' subIcc G.N G.x₀ G.xN k j) :=
        Finset.sum_comm
    _ = oscSum G.N G.fif G.x₀ G.xN (k + 1) := (G.oscSum_succ_eq_sum_LMap G.fif k).symm

/-! ### Theorem 5.2 and Remarks 5.3–5.4 -/

/-- Upper box dimension bound via $\gamma^*$:
$\overline{\dim}_B(\Gamma f) \le \max\{1, 1 + \log \gamma^* / \log N\}$. -/
theorem upperBoxDim_graphSet_fif_le_gammaSup :
    Metric.upperBoxDim (graphSet G.fif G.x₀ G.xN) ≤
      ENNReal.ofReal (max 1 (1 + Real.log G.gammaSup / Real.log G.N)) := by
  set η : ℝ := ∑ i : Fin G.N, ((eVariationOn (G.q i) G.domainI).toReal +
    2 * G.maxAbsF * (eVariationOn (G.S i) G.domainI).toReal)
  have hη : 0 ≤ η := Finset.sum_nonneg fun _ _ ↦ add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg zero_le_two G.maxAbsF_nonneg) ENNReal.toReal_nonneg)
  have hrec : ∀ k : ℕ, oscSum G.N G.fif G.x₀ G.xN (k + 1) ≤
      G.gammaSup * oscSum G.N G.fif G.x₀ G.xN k + η := fun k ↦ G.oscSum_fif_succ_le k
  by_cases hγ : G.gammaSup ≤ 1
  · have hlog : Real.log G.gammaSup ≤ 0 := Real.log_nonpos G.gammaSup_nonneg hγ
    have hmax : max 1 (1 + Real.log G.gammaSup / Real.log G.N) = 1 :=
      max_eq_left (by linarith [div_nonpos_of_nonpos_of_nonneg hlog G.log_N_pos.le])
    rw [hmax, ENNReal.ofReal_one]
    have hlin : ∀ k : ℕ, oscSum G.N G.fif G.x₀ G.xN k ≤
        η * (k : ℝ) + oscSum G.N G.fif G.x₀ G.xN 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk1 : oscSum G.N G.fif G.x₀ G.xN (k + 1) ≤
            oscSum G.N G.fif G.x₀ G.xN k + η := by
          have := hrec k
          have hmul : G.gammaSup * oscSum G.N G.fif G.x₀ G.xN k ≤
              1 * oscSum G.N G.fif G.x₀ G.xN k :=
            mul_le_mul_of_nonneg_right hγ (oscSum_nonneg _ _ _ _ _)
          linarith
        push_cast
        linarith
    exact upperBoxDim_graphSet_le_one_of_oscSum_le_linear G.hN G.hx G.continuousOn_fif hη
      (oscSum_nonneg _ _ _ _ _) fun k _ ↦ hlin k
  · push Not at hγ
    have hlog_pos : 0 < Real.log G.gammaSup := Real.log_pos hγ
    have hmax : max 1 (1 + Real.log G.gammaSup / Real.log G.N) =
        1 + Real.log G.gammaSup / Real.log G.N :=
      max_eq_right (by linarith [div_pos hlog_pos G.log_N_pos])
    rw [hmax]
    set c : ℝ := η / (G.gammaSup - 1)
    have hc : 0 ≤ c := div_nonneg hη (sub_pos.mpr hγ).le
    have hshift : ∀ k : ℕ, oscSum G.N G.fif G.x₀ G.xN (k + 1) + c ≤
        G.gammaSup * (oscSum G.N G.fif G.x₀ G.xN k + c) := fun k ↦ by
      have h1 := hrec k
      have hc_eq : G.gammaSup * c - c = η := by
        dsimp only [c]
        have hne : G.gammaSup - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
        field_simp [hne]
      linarith
    have hpow : ∀ k : ℕ, oscSum G.N G.fif G.x₀ G.xN k + c ≤
        (oscSum G.N G.fif G.x₀ G.xN 0 + c) * G.gammaSup ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc oscSum G.N G.fif G.x₀ G.xN (k + 1) + c
            ≤ G.gammaSup * (oscSum G.N G.fif G.x₀ G.xN k + c) := hshift k
          _ ≤ G.gammaSup * ((oscSum G.N G.fif G.x₀ G.xN 0 + c) * G.gammaSup ^ k) :=
              mul_le_mul_of_nonneg_left ih G.gammaSup_nonneg
          _ = (oscSum G.N G.fif G.x₀ G.xN 0 + c) * G.gammaSup ^ (k + 1) := by
              rw [pow_succ']; ring
    exact upperBoxDim_graphSet_le_of_oscSum_le_pow G.hN G.hx G.continuousOn_fif hγ.le
      (add_nonneg (oscSum_nonneg _ _ _ _ _) hc) fun k _ ↦ by linarith [hpow k]

private lemma oscSum_ge_pow_of_rec (hγ : 1 < G.gammaInf) {η : ℝ} (hη : 0 ≤ η)
    (hrec : ∀ k : ℕ, G.gammaInf * oscSum G.N G.fif G.x₀ G.xN k - η ≤
      oscSum G.N G.fif G.x₀ G.xN (k + 1))
    (k₀ n : ℕ) :
    (oscSum G.N G.fif G.x₀ G.xN k₀ - η / (G.gammaInf - 1)) * G.gammaInf ^ n ≤
      oscSum G.N G.fif G.x₀ G.xN (k₀ + n) := by
  set c : ℝ := η / (G.gammaInf - 1)
  have hc : 0 ≤ c := div_nonneg hη (sub_pos.mpr hγ).le
  have hshift : ∀ k : ℕ, G.gammaInf * (oscSum G.N G.fif G.x₀ G.xN k - c) ≤
      oscSum G.N G.fif G.x₀ G.xN (k + 1) - c := fun k ↦ by
    have h1 := hrec k
    have hc_eq : G.gammaInf * c - c = η := by
      dsimp only [c]
      have hne : G.gammaInf - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
      field_simp [hne]
    linarith
  have hind : (oscSum G.N G.fif G.x₀ G.xN k₀ - c) * G.gammaInf ^ n ≤
      oscSum G.N G.fif G.x₀ G.xN (k₀ + n) - c := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hshift (k₀ + n)
      calc (oscSum G.N G.fif G.x₀ G.xN k₀ - c) * G.gammaInf ^ (n + 1)
          = G.gammaInf * ((oscSum G.N G.fif G.x₀ G.xN k₀ - c) * G.gammaInf ^ n) := by
            rw [pow_succ']; ring
        _ ≤ G.gammaInf * (oscSum G.N G.fif G.x₀ G.xN (k₀ + n) - c) :=
            mul_le_mul_of_nonneg_left ih G.gammaInf_nonneg
        _ ≤ oscSum G.N G.fif G.x₀ G.xN (k₀ + n + 1) - c := h1
  linarith

private lemma eVariationOn_fif_eq_top_iff_of_rec (hγ : 1 < G.gammaInf) {η : ℝ} (hη : 0 ≤ η)
    (hrec : ∀ k : ℕ, G.gammaInf * oscSum G.N G.fif G.x₀ G.xN k - η ≤
      oscSum G.N G.fif G.x₀ G.xN (k + 1)) :
    eVariationOn G.fif G.domainI = ⊤ ↔
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧ η / (G.gammaInf - 1) < oscSum G.N G.fif G.x₀ G.xN k₀ := by
  constructor
  · intro hvar
    have ht := tendsto_oscSum_atTop_of_eVariationOn_eq_top G.hN G.hx G.continuousOn_fif hvar
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop (η / (G.gammaInf - 1)))
    exact ⟨max K 1, le_max_right K 1, hK (max K 1) (le_max_left K 1)⟩
  · rintro ⟨k₀, _, hk₀⟩
    by_contra hne
    have hbv : BoundedVariationOn G.fif G.domainI := hne
    set d : ℝ := oscSum G.N G.fif G.x₀ G.xN k₀ - η / (G.gammaInf - 1)
    have hd : 0 < d := sub_pos.mpr hk₀
    have ht_pow : Tendsto (fun n : ℕ ↦ d * G.gammaInf ^ n) atTop atTop :=
      Tendsto.const_mul_atTop hd (tendsto_pow_atTop_atTop_of_one_lt hγ)
    obtain ⟨n, hn⟩ := (ht_pow.eventually_gt_atTop (eVariationOn G.fif G.domainI).toReal).exists
    have hge := G.oscSum_ge_pow_of_rec hγ hη hrec k₀ n
    have hle := oscSum_le_toReal_eVariationOn G.N_pos G.hx.le G.continuousOn_fif hbv (k₀ + n)
    linarith

/-- Lower box dimension bound via $\gamma_*$: if $\gamma_* > 1$ and
$\mathrm{Var}(f, I) = \infty$, then
$\underline{\dim}_B(\Gamma f) \ge 1 + \log \gamma_* / \log N$. -/
theorem lowerBoxDim_graphSet_fif_ge_gammaInf (hγ : 1 < G.gammaInf)
    (hvar : eVariationOn G.fif G.domainI = ⊤) :
    ENNReal.ofReal (1 + Real.log G.gammaInf / Real.log G.N) ≤
      Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN) := by
  set η : ℝ := ∑ i : Fin G.N, ((eVariationOn (G.q i) G.domainI).toReal +
    2 * G.maxAbsF * (eVariationOn (G.S i) G.domainI).toReal)
  have hη : 0 ≤ η := Finset.sum_nonneg fun _ _ ↦ add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg zero_le_two G.maxAbsF_nonneg) ENNReal.toReal_nonneg)
  have hrec : ∀ k : ℕ, G.gammaInf * oscSum G.N G.fif G.x₀ G.xN k - η ≤
      oscSum G.N G.fif G.x₀ G.xN (k + 1) := fun k ↦ G.oscSum_fif_succ_ge k
  obtain ⟨k₀, _, hk₀⟩ := (G.eVariationOn_fif_eq_top_iff_of_rec hγ hη hrec).mp hvar
  exact lowerBoxDim_graphSet_ge_of_oscSum_ge_pow G.hN G.hx G.continuousOn_fif hγ.le
    (sub_pos.mpr hk₀) k₀ fun n ↦ G.oscSum_ge_pow_of_rec hγ hη hrec k₀ n

/-- Combined upper and lower box dimension bounds via $\gamma^*$ and $\gamma_*$:
$\overline{\dim}_B(\Gamma f) \le \max\{1, 1 + \log \gamma^* / \log N\}$, and if $\gamma_* > 1$
and $\mathrm{Var}(f, I) = \infty$, then
$\underline{\dim}_B(\Gamma f) \ge 1 + \log \gamma_* / \log N$. -/
theorem thm_Bdim_gammaStar :
    Metric.upperBoxDim (graphSet G.fif G.x₀ G.xN) ≤
        ENNReal.ofReal (max 1 (1 + Real.log G.gammaSup / Real.log G.N)) ∧
      (1 < G.gammaInf → eVariationOn G.fif G.domainI = ⊤ →
        ENNReal.ofReal (1 + Real.log G.gammaInf / Real.log G.N) ≤
          Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN)) :=
  ⟨G.upperBoxDim_graphSet_fif_le_gammaSup,
    fun hγ hvar ↦ G.lowerBoxDim_graphSet_fif_ge_gammaInf hγ hvar⟩

/-- Finite-level criterion for infinite total variation when $\gamma_* > 1$:
$\mathrm{Var}(f, I) = \infty$ if and only if some $O_{k_0}(f, I)$ ($k_0 \ge 1$) exceeds
$(\sum_{i=1}^N (\mathrm{Var}(q_i, I) + 2 M_f \mathrm{Var}(S_i, I))) / (\gamma_* - 1)$. -/
theorem eVariationOn_fif_eq_top_iff_exists_oscSum_gt (hγ : 1 < G.gammaInf) :
    eVariationOn G.fif G.domainI = ⊤ ↔
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧
        (∑ i : Fin G.N, ((eVariationOn (G.q i) G.domainI).toReal +
          2 * G.maxAbsF * (eVariationOn (G.S i) G.domainI).toReal)) / (G.gammaInf - 1) <
          oscSum G.N G.fif G.x₀ G.xN k₀ := by
  set η : ℝ := ∑ i : Fin G.N, ((eVariationOn (G.q i) G.domainI).toReal +
    2 * G.maxAbsF * (eVariationOn (G.S i) G.domainI).toReal)
  have hη : 0 ≤ η := Finset.sum_nonneg fun _ _ ↦ add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (mul_nonneg zero_le_two G.maxAbsF_nonneg) ENNReal.toReal_nonneg)
  have hrec : ∀ k : ℕ, G.gammaInf * oscSum G.N G.fif G.x₀ G.xN k - η ≤
      oscSum G.N G.fif G.x₀ G.xN (k + 1) := fun k ↦ G.oscSum_fif_succ_ge k
  exact G.eVariationOn_fif_eq_top_iff_of_rec hγ hη hrec

private lemma continuousOn_sum_q :
    ContinuousOn (fun x ↦ ∑ i : Fin G.N, G.q i x) G.domainI := by
  have hsum : ∀ s : Finset (Fin G.N),
      ContinuousOn (fun x ↦ ∑ i ∈ s, G.q i x) G.domainI := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const
    | @insert a s ha ih =>
      have : (fun x ↦ ∑ i ∈ insert a s, G.q i x) =
          fun x ↦ G.q a x + ∑ i ∈ s, G.q i x := by
        ext x; exact Finset.sum_insert ha
      rw [this]
      exact (G.hq_cont a).add ih
  exact hsum Finset.univ

private lemma boundedVariationOn_sum_q :
    BoundedVariationOn (fun x ↦ ∑ i : Fin G.N, G.q i x) G.domainI := by
  have hsum : ∀ s : Finset (Fin G.N),
      BoundedVariationOn (fun x ↦ ∑ i ∈ s, G.q i x) G.domainI := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [BoundedVariationOn, eVariationOn_eq_zero_of_const (c := 0) fun _ _ ↦ rfl]
      exact ENNReal.zero_ne_top
    | @insert a s ha ih =>
      have : (fun x ↦ ∑ i ∈ insert a s, G.q i x) =
          fun x ↦ G.q a x + ∑ i ∈ s, G.q i x := by
        ext x; exact Finset.sum_insert ha
      rw [this]
      exact boundedVariationOn_add (G.hq_bv a) ih
  exact hsum Finset.univ

/-- The sum function $\gamma(x) = \sum_{i=1}^N |S_i(x)|$ has bounded variation on $I$. -/
lemma boundedVariationOn_sumFunc : BoundedVariationOn G.sumFunc G.domainI := by
  rw [sumFunc_def]
  have hsum : ∀ s : Finset (Fin G.N),
      BoundedVariationOn (fun x ↦ ∑ i ∈ s, |G.S i x|) G.domainI := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [BoundedVariationOn, eVariationOn_eq_zero_of_const (c := 0) fun _ _ ↦ rfl]
      exact ENNReal.zero_ne_top
    | @insert a s ha ih =>
      have : (fun x ↦ ∑ i ∈ insert a s, |G.S i x|) =
          fun x ↦ |G.S a x| + ∑ i ∈ s, |G.S i x| := by
        ext x; exact Finset.sum_insert ha
      rw [this]
      exact boundedVariationOn_add (boundedVariationOn_abs (G.hS_bv a)) ih
  exact hsum Finset.univ

/-- Sharp lower oscillation recurrence under a common-sign assumption on the vertical scaling
functions $S_i$ on $I$, depending only on the total variations of $\gamma$ and $\sum_i q_i$. -/
theorem oscSum_fif_succ_ge_of_same_sign
    (hsign : (∀ i : Fin G.N, ∀ x ∈ G.domainI, 0 ≤ G.S i x) ∨
      (∀ i : Fin G.N, ∀ x ∈ G.domainI, G.S i x ≤ 0))
    (k : ℕ) :
    G.gammaInf * oscSum G.N G.fif G.x₀ G.xN k -
        G.maxAbsF * (eVariationOn G.sumFunc G.domainI).toReal -
        (eVariationOn (fun x ↦ ∑ i : Fin G.N, G.q i x) G.domainI).toReal ≤
      oscSum G.N G.fif G.x₀ G.xN (k + 1) := by
  let Q : ℝ → ℝ := fun x ↦ ∑ i : Fin G.N, G.q i x
  have hσ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ x ∈ G.domainI,
      ∑ i : Fin G.N, G.fif (G.LMap i x) = σ * G.sumFunc x * G.fif x + Q x := by
    rcases hsign with hpos | hneg
    · refine ⟨1, abs_one, fun x hx ↦ ?_⟩
      simp only [one_mul, Q, sumFunc_apply]
      calc ∑ i : Fin G.N, G.fif (G.LMap i x)
          = ∑ i : Fin G.N, (G.S i x * G.fif x + G.q i x) :=
            Finset.sum_congr rfl fun i _ ↦ G.fif_LMap i hx
        _ = (∑ i : Fin G.N, G.S i x) * G.fif x + ∑ i : Fin G.N, G.q i x := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = (∑ i : Fin G.N, |G.S i x|) * G.fif x + ∑ i : Fin G.N, G.q i x := by
            congr 2; exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (hpos i x hx)).symm
    · refine ⟨-1, by norm_num, fun x hx ↦ ?_⟩
      simp only [Q, sumFunc_apply]
      calc ∑ i : Fin G.N, G.fif (G.LMap i x)
          = ∑ i : Fin G.N, (G.S i x * G.fif x + G.q i x) :=
            Finset.sum_congr rfl fun i _ ↦ G.fif_LMap i hx
        _ = (∑ i : Fin G.N, G.S i x) * G.fif x + ∑ i : Fin G.N, G.q i x := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = (-1 * ∑ i : Fin G.N, |G.S i x|) * G.fif x + ∑ i : Fin G.N, G.q i x := by
            congr 2
            rw [neg_one_mul, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonpos (hneg i x hx), neg_neg]
  obtain ⟨σ, hσ_abs, hsum_eq⟩ := hσ
  have hQ_bdd_I : Bornology.IsBounded (Q '' G.domainI) :=
    (G.isCompact_domainI.image_of_continuousOn G.continuousOn_sum_q).isBounded
  have hγ_bdd_I : Bornology.IsBounded (G.sumFunc '' G.domainI) :=
    (G.isCompact_domainI.image_of_continuousOn G.continuousOn_sumFunc).isBounded
  have hf_bdd_I : Bornology.IsBounded (G.fif '' G.domainI) :=
    (G.isCompact_domainI.image_of_continuousOn G.continuousOn_fif).isBounded
  have hstep : ∀ j : Fin (G.N ^ k),
      G.gammaInf * osc G.fif (subIcc G.N G.x₀ G.xN k j) ≤
        (∑ i : Fin G.N, osc G.fif (G.LMap i '' subIcc G.N G.x₀ G.xN k j)) +
          G.maxAbsF * osc G.sumFunc (subIcc G.N G.x₀ G.xN k j) +
          osc Q (subIcc G.N G.x₀ G.xN k j) := fun j ↦ by
    let D := subIcc G.N G.x₀ G.xN k j
    have hD : D ⊆ G.domainI := subIcc_subset_Icc G.N_pos G.hx.le k j
    have hQD_bdd : Bornology.IsBounded (Q '' D) := hQ_bdd_I.subset (image_mono hD)
    have hγD_bdd : Bornology.IsBounded (G.sumFunc '' D) := hγ_bdd_I.subset (image_mono hD)
    set R : ℝ := (∑ i : Fin G.N, osc G.fif (G.LMap i '' D)) +
      G.maxAbsF * osc G.sumFunc D + osc Q D
    have hR_nonneg : 0 ≤ R := add_nonneg
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ osc_nonneg _ _)
        (mul_nonneg G.maxAbsF_nonneg (osc_nonneg _ _)))
      (osc_nonneg _ _)
    rcases eq_or_lt_of_le G.gammaInf_nonneg with hγ0 | hγpos
    · rw [← hγ0, zero_mul]; exact hR_nonneg
    · have hpt : ∀ x' ∈ D, ∀ x'' ∈ D, |G.fif x' - G.fif x''| ≤ R / G.gammaInf :=
          fun x' hx' x'' hx'' ↦ by
        rw [le_div_iff₀ hγpos, mul_comm]
        have hdecomp : σ * G.sumFunc x' * (G.fif x' - G.fif x'') =
            (∑ i : Fin G.N, (G.fif (G.LMap i x') - G.fif (G.LMap i x''))) +
              (-(σ * (G.sumFunc x' - G.sumFunc x'') * G.fif x'')) +
              (-(Q x' - Q x'')) := by
          rw [Finset.sum_sub_distrib, hsum_eq x' (hD hx'), hsum_eq x'' (hD hx'')]
          ring
        have hLHS : G.gammaInf * |G.fif x' - G.fif x''| ≤
            |σ * G.sumFunc x' * (G.fif x' - G.fif x'')| := by
          rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg (G.sumFunc_nonneg x')]
          exact mul_le_mul_of_nonneg_right (G.gammaInf_le_sumFunc (hD hx')) (abs_nonneg _)
        have h1 : |∑ i : Fin G.N, (G.fif (G.LMap i x') - G.fif (G.LMap i x''))| ≤
            ∑ i : Fin G.N, osc G.fif (G.LMap i '' D) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          have hLD_sub : G.LMap i '' D ⊆ G.domainI := by
            rintro _ ⟨x, hx, rfl⟩; exact G.LMap_mem_domainI i (hD hx)
          exact abs_sub_le_osc (hf_bdd_I.subset (image_mono hLD_sub))
            (mem_image_of_mem _ hx') (mem_image_of_mem _ hx'')
        have h2 : |-(σ * (G.sumFunc x' - G.sumFunc x'') * G.fif x'')| ≤
            G.maxAbsF * osc G.sumFunc D := by
          rw [abs_neg, abs_mul, abs_mul, hσ_abs, one_mul]
          calc |G.sumFunc x' - G.sumFunc x''| * |G.fif x''|
              ≤ osc G.sumFunc D * G.maxAbsF :=
                mul_le_mul (abs_sub_le_osc hγD_bdd hx' hx'')
                  (G.abs_fif_le_maxAbsF (hD hx'')) (abs_nonneg _) (osc_nonneg _ _)
            _ = G.maxAbsF * osc G.sumFunc D := mul_comm _ _
        have h3 : |-(Q x' - Q x'')| ≤ osc Q D := by
          rw [abs_neg]; exact abs_sub_le_osc hQD_bdd hx' hx''
        have htri := abs_add_three_le
          (∑ i : Fin G.N, (G.fif (G.LMap i x') - G.fif (G.LMap i x'')))
          (-(σ * (G.sumFunc x' - G.sumFunc x'') * G.fif x'')) (-(Q x' - Q x''))
        rw [hdecomp] at hLHS
        dsimp only [R]
        linarith
      exact (le_div_iff₀' hγpos).mp
        (osc_le_of_forall_abs_sub_le (div_nonneg hR_nonneg hγpos.le) hpt)
  have hsum_step : G.gammaInf * oscSum G.N G.fif G.x₀ G.xN k ≤
      oscSum G.N G.fif G.x₀ G.xN (k + 1) +
        G.maxAbsF * oscSum G.N G.sumFunc G.x₀ G.xN k + oscSum G.N Q G.x₀ G.xN k := by
    calc G.gammaInf * oscSum G.N G.fif G.x₀ G.xN k
        = ∑ j : Fin (G.N ^ k), G.gammaInf * osc G.fif (subIcc G.N G.x₀ G.xN k j) := by
          rw [oscSum_def, Finset.mul_sum]
      _ ≤ ∑ j : Fin (G.N ^ k),
            ((∑ i : Fin G.N, osc G.fif (G.LMap i '' subIcc G.N G.x₀ G.xN k j)) +
              G.maxAbsF * osc G.sumFunc (subIcc G.N G.x₀ G.xN k j) +
              osc Q (subIcc G.N G.x₀ G.xN k j)) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = (∑ j : Fin (G.N ^ k), ∑ i : Fin G.N,
              osc G.fif (G.LMap i '' subIcc G.N G.x₀ G.xN k j)) +
            G.maxAbsF * oscSum G.N G.sumFunc G.x₀ G.xN k +
            oscSum G.N Q G.x₀ G.xN k := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, oscSum_def]
      _ = oscSum G.N G.fif G.x₀ G.xN (k + 1) +
            G.maxAbsF * oscSum G.N G.sumFunc G.x₀ G.xN k + oscSum G.N Q G.x₀ G.xN k := by
          rw [Finset.sum_comm, ← G.oscSum_succ_eq_sum_LMap G.fif k]
  have hγ_var : oscSum G.N G.sumFunc G.x₀ G.xN k ≤ (eVariationOn G.sumFunc G.domainI).toReal :=
    oscSum_le_toReal_eVariationOn G.N_pos G.hx.le G.continuousOn_sumFunc
      G.boundedVariationOn_sumFunc k
  have hQ_var : oscSum G.N Q G.x₀ G.xN k ≤ (eVariationOn Q G.domainI).toReal :=
    oscSum_le_toReal_eVariationOn G.N_pos G.hx.le G.continuousOn_sum_q G.boundedVariationOn_sum_q k
  have hMγ : G.maxAbsF * oscSum G.N G.sumFunc G.x₀ G.xN k ≤
      G.maxAbsF * (eVariationOn G.sumFunc G.domainI).toReal :=
    mul_le_mul_of_nonneg_left hγ_var G.maxAbsF_nonneg
  linarith

/-- Finite-level criterion for infinite total variation when $\gamma_* > 1$ and all $S_i$ share
a common sign on $I$: $\mathrm{Var}(f, I) = \infty$ if and only if some $O_{k_0}(f, I)$
($k_0 \ge 1$) exceeds $(M_f \mathrm{Var}(\gamma, I) +
  \mathrm{Var}(\sum_i q_i, I)) / (\gamma_* - 1)$. -/
theorem eVariationOn_fif_eq_top_iff_of_nonneg_S (hγ : 1 < G.gammaInf)
    (hsign : (∀ i : Fin G.N, ∀ x ∈ G.domainI, 0 ≤ G.S i x) ∨
      (∀ i : Fin G.N, ∀ x ∈ G.domainI, G.S i x ≤ 0)) :
    eVariationOn G.fif G.domainI = ⊤ ↔
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧
        (G.maxAbsF * (eVariationOn G.sumFunc G.domainI).toReal +
          (eVariationOn (fun x ↦ ∑ i : Fin G.N, G.q i x) G.domainI).toReal) / (G.gammaInf - 1) <
          oscSum G.N G.fif G.x₀ G.xN k₀ := by
  set η : ℝ := G.maxAbsF * (eVariationOn G.sumFunc G.domainI).toReal +
    (eVariationOn (fun x ↦ ∑ i : Fin G.N, G.q i x) G.domainI).toReal
  have hη : 0 ≤ η := add_nonneg (mul_nonneg G.maxAbsF_nonneg ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg
  have hrec : ∀ k : ℕ, G.gammaInf * oscSum G.N G.fif G.x₀ G.xN k - η ≤
      oscSum G.N G.fif G.x₀ G.xN (k + 1) := fun k ↦ by
    have h := G.oscSum_fif_succ_ge_of_same_sign hsign k
    dsimp only [η]
    linarith
  exact G.eVariationOn_fif_eq_top_iff_of_rec hγ hη hrec

/-! ### Theorem 5.5: Constant Sum Function (`thm:Bdim-gamma`) -/

private lemma gammaSup_eq_of_const_sumFunc {γ₀ : ℝ} (hγ : ∀ x ∈ G.domainI, G.sumFunc x = γ₀) :
    G.gammaSup = γ₀ := by
  obtain ⟨x, hx, hEq⟩ := G.exists_eq_gammaSup
  rw [← hEq, hγ x hx]

private lemma gammaInf_eq_of_const_sumFunc {γ₀ : ℝ} (hγ : ∀ x ∈ G.domainI, G.sumFunc x = γ₀) :
    G.gammaInf = γ₀ := by
  obtain ⟨x, hx, hEq⟩ := G.exists_eq_gammaInf
  rw [← hEq, hγ x hx]

/-- Exact box dimension for constant sum function $\gamma \equiv \gamma_0 > 1$ with infinite
total variation: $\dim_B(\Gamma f) = 1 + \log \gamma_0 / \log N$. -/
theorem hasBoxDim_graphSet_fif_of_const_sumFunc_of_inf_var {γ₀ : ℝ}
    (hγ : ∀ x ∈ G.domainI, G.sumFunc x = γ₀) (hγ1 : 1 < γ₀)
    (hvar : eVariationOn G.fif G.domainI = ⊤) :
    HasBoxDim (graphSet G.fif G.x₀ G.xN) (ENNReal.ofReal (1 + Real.log γ₀ / Real.log G.N)) := by
  have hsup : G.gammaSup = γ₀ := G.gammaSup_eq_of_const_sumFunc hγ
  have hinf : G.gammaInf = γ₀ := G.gammaInf_eq_of_const_sumFunc hγ
  have hup := G.upperBoxDim_graphSet_fif_le_gammaSup
  rw [hsup, max_eq_right (by linarith [div_pos (Real.log_pos hγ1) G.log_N_pos])] at hup
  have hlo := G.lowerBoxDim_graphSet_fif_ge_gammaInf (hinf.symm ▸ hγ1) hvar
  rw [hinf] at hlo
  rw [hasBoxDim_iff]
  exact ⟨le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans hup) hlo,
    le_antisymm hup (hlo.trans (Metric.lowerBoxDim_le_upperBoxDim _))⟩

/-- Exact box dimension $1$ for constant sum function $\gamma \equiv \gamma_0$ when either
$\gamma_0 \le 1$ or $\mathrm{Var}(f, I) < \infty$. -/
theorem hasBoxDim_graphSet_fif_of_const_sumFunc_eq_one {γ₀ : ℝ}
    (hγ : ∀ x ∈ G.domainI, G.sumFunc x = γ₀)
    (hcase : ¬ (1 < γ₀ ∧ eVariationOn G.fif G.domainI = ⊤)) :
    HasBoxDim (graphSet G.fif G.x₀ G.xN) 1 := by
  by_cases hγ1 : 1 < γ₀
  · have hbv : BoundedVariationOn G.fif G.domainI := fun htop ↦ hcase ⟨hγ1, htop⟩
    exact hasBoxDim_one_of_boundedVariationOn G.hx G.continuousOn_fif hbv
  · push Not at hγ1
    have hsup : G.gammaSup = γ₀ := G.gammaSup_eq_of_const_sumFunc hγ
    have hγ0 : 0 ≤ γ₀ := hsup ▸ G.gammaSup_nonneg
    have hdiv : Real.log γ₀ / Real.log G.N ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hγ0 hγ1) G.log_N_pos.le
    have hup := G.upperBoxDim_graphSet_fif_le_gammaSup
    rw [hsup, max_eq_left (by linarith), ENNReal.ofReal_one] at hup
    have hlo : (1 : ℝ≥0∞) ≤ Metric.lowerBoxDim (graphSet G.fif G.x₀ G.xN) :=
      lowerBoxDim_graphSet_ge_one G.hx
    rw [hasBoxDim_iff]
    exact ⟨le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans hup) hlo,
      le_antisymm hup (hlo.trans (Metric.lowerBoxDim_le_upperBoxDim _))⟩

/-- Exact box dimension dichotomy when $\gamma \equiv \gamma_0$ on $I$: $\dim_B(\Gamma f)$
equals $1 + \log \gamma_0 / \log N$ if $\gamma_0 > 1$ and $\mathrm{Var}(f, I) = \infty$, and $1$
otherwise. -/
theorem hasBoxDim_graphSet_fif_of_const_sumFunc {γ₀ : ℝ}
    (hγ : ∀ x ∈ G.domainI, G.sumFunc x = γ₀) :
    HasBoxDim (graphSet G.fif G.x₀ G.xN)
      (if 1 < γ₀ ∧ eVariationOn G.fif G.domainI = ⊤ then
        ENNReal.ofReal (1 + Real.log γ₀ / Real.log G.N)
      else 1) := by
  split_ifs with h
  · exact G.hasBoxDim_graphSet_fif_of_const_sumFunc_of_inf_var hγ h.1 h.2
  · exact G.hasBoxDim_graphSet_fif_of_const_sumFunc_eq_one hγ h

/-! ### Corollary 5.6: Constant $\gamma$ and $\sum_i q_i$ under Common Sign (`cor:3-8`) -/

/-- Exact box dimension when all $S_i$ share a common sign on $I$ and both
$\gamma \equiv \gamma_0$ and $\sum_i q_i \equiv q_0$ are constant on $I$:
$\dim_B(\Gamma f) = 1 + \log \gamma_0 / \log N$ when $\gamma_0 > 1$ and $f$ is non-constant on
$I$, and $\dim_B(\Gamma f) = 1$ otherwise. -/
theorem hasBoxDim_graphSet_fif_of_const_sumFunc_sum_q {γ₀ q₀ : ℝ}
    (hsign : (∀ i : Fin G.N, ∀ x ∈ G.domainI, 0 ≤ G.S i x) ∨
      (∀ i : Fin G.N, ∀ x ∈ G.domainI, G.S i x ≤ 0))
    (hγ : ∀ x ∈ G.domainI, G.sumFunc x = γ₀)
    (hq : ∀ x ∈ G.domainI, ∑ i : Fin G.N, G.q i x = q₀) :
    ((1 < γ₀ ∧ ∃ x ∈ G.domainI, ∃ y ∈ G.domainI, G.fif x ≠ G.fif y) →
      HasBoxDim (graphSet G.fif G.x₀ G.xN)
        (ENNReal.ofReal (1 + Real.log γ₀ / Real.log G.N))) ∧
    (¬ (1 < γ₀ ∧ ∃ x ∈ G.domainI, ∃ y ∈ G.domainI, G.fif x ≠ G.fif y) →
      HasBoxDim (graphSet G.fif G.x₀ G.xN) 1) := by
  have hinf : G.gammaInf = γ₀ := G.gammaInf_eq_of_const_sumFunc hγ
  constructor
  · rintro ⟨hγ1, x, hx, y, hy, hxy⟩
    have hvarγ : eVariationOn G.sumFunc G.domainI = 0 := eVariationOn_eq_zero_of_const hγ
    have hvarQ : eVariationOn (fun z ↦ ∑ i : Fin G.N, G.q i z) G.domainI = 0 :=
      eVariationOn_eq_zero_of_const hq
    have hosc0_pos : 0 < oscSum G.N G.fif G.x₀ G.xN 0 := by
      rw [oscSum_zero]
      have hbdd : Bornology.IsBounded (G.fif '' G.domainI) :=
        (G.isCompact_domainI.image_of_continuousOn G.continuousOn_fif).isBounded
      exact (abs_pos.mpr (sub_ne_zero.mpr hxy)).trans_le (abs_sub_le_osc hbdd hx hy)
    have hosc1_pos : 0 < oscSum G.N G.fif G.x₀ G.xN 1 :=
      hosc0_pos.trans_le (oscSum_mono G.N_pos G.hx.le G.continuousOn_fif (Nat.zero_le 1))
    have hvar_top : eVariationOn G.fif G.domainI = ⊤ := by
      rw [G.eVariationOn_fif_eq_top_iff_of_nonneg_S (hinf.symm ▸ hγ1) hsign]
      refine ⟨1, le_rfl, ?_⟩
      rw [hvarγ, hvarQ]
      simpa using hosc1_pos
    exact G.hasBoxDim_graphSet_fif_of_const_sumFunc_of_inf_var hγ hγ1 hvar_top
  · intro h
    refine G.hasBoxDim_graphSet_fif_of_const_sumFunc_eq_one hγ ?_
    rintro ⟨hγ1, hvar_top⟩
    have hconst : ∀ x ∈ G.domainI, G.fif x = G.fif G.x₀ := fun x hx ↦ by
      by_contra hne
      exact h ⟨hγ1, x, hx, G.x₀, ⟨le_rfl, G.hx.le⟩, hne⟩
    have hvar0 : eVariationOn G.fif G.domainI = 0 := eVariationOn_eq_zero_of_const hconst
    rw [hvar0] at hvar_top
    exact ENNReal.zero_ne_top hvar_top

end GenAffineFIF

end Papers.arxiv_2308_07786
