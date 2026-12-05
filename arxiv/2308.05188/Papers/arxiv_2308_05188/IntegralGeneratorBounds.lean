/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Child, Martin Widmer, "On Mahler's
   inequality and small integral generators of totally complex number fields", arXiv:2308.05188,
   https://arxiv.org/abs/2308.05188, DOI: https://doi.org/10.4064/aa230601-18-9. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2308_05188.MixedSpaceBox
public import Papers.arxiv_2308_05188.RealEmbeddingGeneratorBounds
public import TauCeti.Analysis.Polynomial.L1Norm
public import TauCeti.NumberTheory.Height.MahlerMeasure

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic.GCongr
import Papers.arxiv_2308_05188.ComplexPolynomials
import TauCeti.NumberTheory.NumberField.Minpoly

/-!
# Upper Bounds for the Mahler Measure of Minimal Polynomials of Integral Generators

This module formalizes Section 3 (Proposition 1 / Proposition 2, and the
$\ell^1$-norm generator bound from Section 1) of Murray Child and Martin Widmer, *On Mahler's
inequality and small integral generators of totally complex number fields* (`arXiv:2308.05188`,
`main.tex`), while re-exporting the Minkowski mixed-space box lemma
(`Papers.arxiv_2308_05188.MixedSpaceBox`) and the real-embedding companion theorem
(`Papers.arxiv_2308_05188.RealEmbeddingGeneratorBounds`).

## Main declarations

* `IntegralGenBounds.exists_infinite_integral_generators_mahlerMeasure_pow_le_discr`,
  `IntegralGenBounds.exists_infinite_integral_generators_mahlerMeasure_pow_le_discr_of_nrComplex`,
  `IntegralGenBounds.exists_infinite_integral_generators_of_not_isTotallyReal`:
  Proposition 1 / Proposition 2: for any number field $K$ of degree $d$ with a
  non-real embedding ($s \ge 1$), there exists $c_K > 0$ and infinitely many
  $\alpha \in \mathcal{O}_K$ with $K = \mathbb{Q}(\alpha)$,
  $M(f_{\alpha,\mathbb{Z}})^{2d - 3} \le c_K |\Delta_{f_{\alpha,\mathbb{Z}}}|$, and all roots of
  $f_{\alpha,\mathbb{Z}}$ except one complex-conjugate pair having modulus at most $c_K$.
* `IntegralGenBounds.exists_infinite_integral_generators_l1Norm_pow_le_discr`:
  the $\ell^1$-norm bound $\|f_{\alpha,\mathbb{Z}}\|_1^{2d - 3} \le C_K
  |\Delta_{f_{\alpha,\mathbb{Z}}}|$ (`main.tex`, lines 479–485).

## Source correspondence

* `main.tex`, Section 1 & Section 3:
  * Proposition:
    `IntegralGenBounds.exists_infinite_integral_generators_mahlerMeasure_pow_le_discr`,
    `IntegralGenBounds.exists_infinite_integral_generators_mahlerMeasure_pow_le_discr_of_nrComplex`,
    `IntegralGenBounds.exists_infinite_integral_generators_of_not_isTotallyReal`.
  * Coefficient $\ell^1$-norm remark (`main.tex`, lines 479–485):
    `IntegralGenBounds.exists_infinite_integral_generators_l1Norm_pow_le_discr`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_05188

namespace IntegralGenBounds

open Polynomial NumberField NumberField.InfinitePlace Module
open scoped NumberField IntermediateField ComplexConjugate

section NonRealEmbeddingProposition

private lemma fin2_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨_ | _ | _, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma card_subtype_ne {α : Type*} [Fintype α] (x₀ : α) [DecidablePred (· ≠ x₀)] :
    Fintype.card {x : α // x ≠ x₀} = Fintype.card α - 1 := by
  classical
  calc Fintype.card {x : α // x ≠ x₀}
      = Fintype.card {x : α // x ∈ (Finset.univ : Finset α).erase x₀} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
    _ = ((Finset.univ : Finset α).erase x₀).card := Fintype.card_coe _
    _ = Fintype.card α - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]

private lemma indexEquiv_re_im_isReal {K : Type*} [Field K] [NumberField K]
    (w : {w : InfinitePlace K // IsReal w}) (x : K) :
    ((mixedEmbedding.indexEquiv K (Sum.inl w)) x).re =
        (mixedEmbedding.stdBasis K).repr (mixedEmbedding K x) (Sum.inl w) ∧
      ((mixedEmbedding.indexEquiv K (Sum.inl w)) x).im = 0 := by
  rw [mixedEmbedding.indexEquiv_apply_isReal, mixedEmbedding.stdBasis_apply_isReal,
    mixedEmbedding.mixedEmbedding_apply_isReal]
  have hcoe : ((embedding_of_isReal w.prop x : ℝ) : ℂ) = w.val.embedding x :=
    embedding_of_isReal_apply w.prop x
  rw [← hcoe, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨rfl, rfl⟩

private lemma indexEquiv_re_im_isComplex_zero {K : Type*} [Field K] [NumberField K]
    (w : {w : InfinitePlace K // IsComplex w}) (x : K) :
    ((mixedEmbedding.indexEquiv K (Sum.inr (w, 0))) x).re =
        (mixedEmbedding.stdBasis K).repr (mixedEmbedding K x) (Sum.inr (w, 0)) ∧
      ((mixedEmbedding.indexEquiv K (Sum.inr (w, 0))) x).im =
        (mixedEmbedding.stdBasis K).repr (mixedEmbedding K x) (Sum.inr (w, 1)) := by
  rw [mixedEmbedding.indexEquiv_apply_isComplex_fst, mixedEmbedding.stdBasis_apply_isComplex_fst,
    mixedEmbedding.stdBasis_apply_isComplex_snd, mixedEmbedding.mixedEmbedding_apply_isComplex]
  exact ⟨rfl, rfl⟩

private lemma indexEquiv_eq_star_isComplex_one {K : Type*} [Field K] [NumberField K]
    (w : {w : InfinitePlace K // IsComplex w}) (x : K) :
    (mixedEmbedding.indexEquiv K (Sum.inr (w, 1))) x =
      star ((mixedEmbedding.indexEquiv K (Sum.inr (w, 0))) x) := by
  rw [mixedEmbedding.indexEquiv_apply_isComplex_snd, mixedEmbedding.indexEquiv_apply_isComplex_fst,
    ComplexEmbedding.conjugate_coe_eq, RCLike.star_def]

private lemma primitiveMinpoly_coe_ringOfIntegers {K : Type*} [Field K] [NumberField K] (α : 𝓞 K) :
    TauCeti.primitiveMinpoly (α : K) = minpoly ℤ α := by
  rw [TauCeti.primitiveMinpoly_eq_minpoly_int α.isIntegral_coe, RingOfIntegers.minpoly_coe]

private lemma rootSet_primitiveMinpoly_eq_range_complexEmbedding
    {K : Type*} [Field K] [NumberField K] (α : K) :
    (TauCeti.primitiveMinpoly α).rootSet ℂ = Set.range (fun φ : K →+* ℂ ↦ φ α) := by
  rw [TauCeti.rootSet_primitiveMinpoly α ℂ, ← Embeddings.range_eval_eq_rootSet_minpoly K ℂ α]

private lemma prod_offDiag_pair_lower_bound {ι : Type*} [Fintype ι]
    {a b : ι} (hab : a ≠ b) (hd : 2 ≤ Fintype.card ι)
    {c T : ℝ} (hc : 1 ≤ c) (hT : 0 ≤ T) (z : ι → ℂ)
    (h_all : ∀ i j, i ≠ j → c ≤ ‖z i - z j‖)
    (h_large_a : ∀ j, j ≠ a → T ≤ ‖z a - z j‖)
    (h_large_b : ∀ j, j ≠ a → j ≠ b → T ≤ ‖z b - z j‖) :
    T ^ (2 * (2 * Fintype.card ι - 3)) ≤
      ∏ p ∈ (Finset.univ : Finset ι).offDiag, ‖z p.1 - z p.2‖ := by
  classical
  let U : Finset ι := Finset.univ
  let R : Finset ι := (U.erase a).erase b
  let S : Finset (ι × ι) := U.offDiag \ R.offDiag
  have hsub : R.offDiag ⊆ U.offDiag := Finset.offDiag_mono (Finset.subset_univ R)
  have hunion : U.offDiag = S ∪ R.offDiag := (Finset.sdiff_union_of_subset hsub).symm
  have hdisj : Disjoint S R.offDiag := Finset.sdiff_disjoint
  have hcard_R : R.card = Fintype.card ι - 2 := by
    have hb_mem : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ]
    omega
  have hcard_S : S.card = 2 * (2 * Fintype.card ι - 3) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.offDiag_card,
      Finset.offDiag_card, Finset.card_univ, hcard_R]
    set d := Fintype.card ι
    have hsq (n : ℕ) : (n + 1) * (n + 1) - (n + 1) = n * n + n :=
      Nat.sub_eq_of_eq_add (by ring)
    rcases d with _ | _ | _ | m
    · omega
    · omega
    · rfl
    · change (m + 3) * (m + 3) - (m + 3) - ((m + 1) * (m + 1) - (m + 1)) =
        2 * (2 * (m + 3) - 3)
      have hsub3 : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
      rw [hsq (m + 2), hsq m, hsub3]
      exact Nat.sub_eq_of_eq_add (by ring)
  have hS_bound : ∀ p ∈ S, T ≤ ‖z p.1 - z p.2‖ := by
    intro p hp
    have hpU : p ∈ U.offDiag := (Finset.mem_sdiff.mp hp).1
    have hpR : p ∉ R.offDiag := (Finset.mem_sdiff.mp hp).2
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hpU).2.2
    by_cases hp1a : p.1 = a
    · rw [hp1a]; exact h_large_a p.2 (hp1a ▸ hne).symm
    · by_cases hp2a : p.2 = a
      · rw [hp2a, norm_sub_rev]; exact h_large_a p.1 hp1a
      · by_cases hp1b : p.1 = b
        · rw [hp1b]; exact h_large_b p.2 hp2a (hp1b ▸ hne).symm
        · by_cases hp2b : p.2 = b
          · rw [hp2b, norm_sub_rev]; exact h_large_b p.1 hp1a hp1b
          · exfalso
            apply hpR
            rw [Finset.mem_offDiag]
            exact ⟨Finset.mem_erase.mpr ⟨hp1b, Finset.mem_erase.mpr ⟨hp1a, Finset.mem_univ _⟩⟩,
              Finset.mem_erase.mpr ⟨hp2b, Finset.mem_erase.mpr ⟨hp2a, Finset.mem_univ _⟩⟩, hne⟩
  have hR_bound : 1 ≤ ∏ p ∈ R.offDiag, ‖z p.1 - z p.2‖ := by
    refine Finset.one_le_prod₀ fun p hp ↦ ?_
    exact hc.trans (h_all p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)
  rw [hunion, Finset.prod_union hdisj]
  calc T ^ (2 * (2 * Fintype.card ι - 3))
      = (∏ _p ∈ S, T) * 1 := by rw [Finset.prod_const, hcard_S, mul_one]
    _ ≤ (∏ p ∈ S, ‖z p.1 - z p.2‖) * (∏ p ∈ R.offDiag, ‖z p.1 - z p.2‖) :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ hT) hS_bound) hR_bound zero_le_one
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- **Proposition 1 & Proposition 2 (`thm:kcomplementtomahlerresult`,
`thm:kcomplementtomahlerresultver2`)**: let `K` be a number field of degree `d` possessing a
non-real complex embedding. Then there exists $c_K > 0$ depending only on `K` such that there are
infinitely many $\alpha \in \mathcal{O}_K$ satisfying $\mathbb{Q}(\alpha) = K$,
$M(f_{\alpha,\mathbb{Z}})^{2d - 3} \le c_K |\Delta_{f_{\alpha,\mathbb{Z}}}|$, and all complex roots
of $f_{\alpha,\mathbb{Z}}$ except one complex-conjugate pair have modulus at most $c_K$. -/
theorem exists_infinite_integral_generators_mahlerMeasure_pow_le_discr
    (K : Type*) [Field K] [NumberField K]
    (hNR : ∃ φ : K →+* ℂ, ¬ ComplexEmbedding.IsReal φ) :
    ∃ c_K : ℝ, 0 < c_K ∧
      {α : 𝓞 K |
        ℚ⟮(α : K)⟯ = ⊤ ∧
        TauCeti.mahlerMeasure (α : K) ^ (2 * finrank ℚ K - 3) ≤
          c_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| ∧
        ∃ z₀ ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
          star z₀ ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ ∧
          star z₀ ≠ z₀ ∧
          ∀ z ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
            z ≠ z₀ → z ≠ star z₀ → ‖z‖ ≤ c_K}.Infinite := by
  classical
  obtain ⟨φ₀, hφ₀⟩ := hNR
  let w₀ : {w : InfinitePlace K // IsComplex w} :=
    ⟨InfinitePlace.mk φ₀, InfinitePlace.isComplex_mk_iff.mpr hφ₀⟩
  let d : ℕ := finrank ℚ K
  have hs_pos : 1 ≤ nrComplexPlaces K :=
    Fintype.card_pos_iff.mpr ⟨w₀⟩
  have hrank_eq : nrRealPlaces K + 2 * nrComplexPlaces K = d :=
    card_add_two_mul_card_eq_rank K
  have hd2 : 2 ≤ d := by omega
  let OtherPlace :=
    {w : InfinitePlace K // IsReal w} ⊕ {w : {w : InfinitePlace K // IsComplex w} // w ≠ w₀}
  let n₀ : ℕ := Fintype.card OtherPlace
  have hn₀_eq : n₀ = nrRealPlaces K + (nrComplexPlaces K - 1) := by
    dsimp only [n₀, OtherPlace]
    rw [Fintype.card_sum, card_subtype_ne]
  obtain ⟨idxOf⟩ : Nonempty (OtherPlace ≃ Fin n₀) := ⟨Fintype.equivFin OtherPlace⟩
  obtain ⟨c, hc1, hbox⟩ := exists_ringOfIntegers_in_mixedSpace_box K
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have h2dc_ge4 : (4 : ℝ) ≤ 2 * (d : ℝ) * c := by
    calc (4 : ℝ) = 2 * 2 * 1 := by norm_num
      _ ≤ 2 * (d : ℝ) * c := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hd_r (by norm_num)) hc1 zero_le_one
            (by positivity)
  obtain ⟨c_K, hc_K_def⟩ : ∃ x : ℝ, x = (2 * (d : ℝ) * c) ^ (d * (2 * d - 3)) := ⟨_, rfl⟩
  have hc_K_pos : 0 < c_K := by rw [hc_K_def]; positivity
  have h2dc_le_cK : 2 * (d : ℝ) * c ≤ c_K := by
    have hexp_ge1 : 1 ≤ d * (2 * d - 3) := by
      have : 1 ≤ 2 * d - 3 := by omega
      exact Nat.mul_pos (by omega) this
    rw [hc_K_def]
    simpa using pow_le_pow_right₀ (by linarith only [h2dc_ge4] : (1 : ℝ) ≤ 2 * (d : ℝ) * c)
      hexp_ge1
  obtain ⟨φPos, hφPos⟩ : ∃ φ : K →+* ℂ, φ = mixedEmbedding.indexEquiv K (Sum.inr (w₀, 0)) :=
    ⟨_, rfl⟩
  obtain ⟨φNeg, hφNeg⟩ : ∃ φ : K →+* ℂ, φ = mixedEmbedding.indexEquiv K (Sum.inr (w₀, 1)) :=
    ⟨_, rfl⟩
  have hφ_ne : φPos ≠ φNeg := fun h ↦ by
    rw [hφPos, hφNeg] at h
    have hinj := (mixedEmbedding.indexEquiv K).injective h
    simp at hinj
  have hbox_T : ∀ T : ℝ, 5 * c ≤ T →
      ∃ α : 𝓞 K,
        (T < (φPos (α : K)).re ∧ (φPos (α : K)).re < T + c) ∧
        ℚ⟮(α : K)⟯ = ⊤ ∧
        TauCeti.mahlerMeasure (α : K) ^ (2 * d - 3) ≤
          c_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| ∧
        ∃ z₀ ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
          star z₀ ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ ∧
          star z₀ ≠ z₀ ∧
          ∀ z ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
            z ≠ z₀ → z ≠ star z₀ → ‖z‖ ≤ c_K := by
    intro T hT
    obtain ⟨α, hbox_inl, hbox_inr0_eq, hbox_inr0_ne, hbox_inr1_eq, hbox_inr1_ne⟩ :
        ∃ α : 𝓞 K,
          (∀ w : {w : InfinitePlace K // IsReal w},
            (2 * (idxOf (Sum.inl w) : ℝ)) * c <
                (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inl w) ∧
              (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inl w) <
                (2 * (idxOf (Sum.inl w) : ℝ)) * c + c) ∧
          (T < (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w₀, 0)) ∧
            (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w₀, 0)) <
              T + c) ∧
          (∀ {w : {w : InfinitePlace K // IsComplex w}} (hw : w ≠ w₀),
            (2 * (idxOf (Sum.inr ⟨w, hw⟩) : ℝ)) * c <
                (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w, 0)) ∧
              (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w, 0)) <
                (2 * (idxOf (Sum.inr ⟨w, hw⟩) : ℝ)) * c + c) ∧
          (3 * c + T <
              (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w₀, 1)) ∧
            (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w₀, 1)) <
              3 * c + T + c) ∧
          (∀ {w : {w : InfinitePlace K // IsComplex w}}, w ≠ w₀ →
            c < (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w, 1)) ∧
              (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w, 1)) <
                c + c) := by
      let low : mixedEmbedding.index K → ℝ := fun κ ↦ match κ with
        | Sum.inl w => (2 * (idxOf (Sum.inl w) : ℝ)) * c
        | Sum.inr (w, j) =>
            if (j : ℕ) = 0 then
              if hw : w = w₀ then T else (2 * (idxOf (Sum.inr ⟨w, hw⟩) : ℝ)) * c
            else
              if w = w₀ then 3 * c + T else c
      obtain ⟨α, hα⟩ := hbox le_rfl low
      refine ⟨α, fun w ↦ hα (Sum.inl w), ?_, fun {w} hw ↦ ?_, ?_, fun {w} hw ↦ ?_⟩
      · simpa [low] using hα (Sum.inr (w₀, 0))
      · simpa [low, hw] using hα (Sum.inr (w, 0))
      · simpa [low] using hα (Sum.inr (w₀, 1))
      · simpa [low, hw] using hα (Sum.inr (w, 1))
    have hφPos_re : T < (φPos (α : K)).re ∧ (φPos (α : K)).re < T + c := by
      rw [hφPos, (indexEquiv_re_im_isComplex_zero w₀ (α : K)).1]
      exact hbox_inr0_eq
    have hφPos_im : 3 * c + T < (φPos (α : K)).im ∧ (φPos (α : K)).im < 3 * c + T + c := by
      rw [hφPos, (indexEquiv_re_im_isComplex_zero w₀ (α : K)).2]
      exact hbox_inr1_eq
    have hφNeg_conj : φNeg (α : K) = star (φPos (α : K)) := by
      rw [hφPos, hφNeg]
      exact indexEquiv_eq_star_isComplex_one w₀ (α : K)
    have hpos_im_nonneg : ∀ κ : mixedEmbedding.index K,
        (∀ w, κ ≠ Sum.inr (w, 1)) → 0 ≤ ((mixedEmbedding.indexEquiv K κ) (α : K)).im := by
      intro κ hκ
      rcases κ with w | ⟨w, b⟩
      · rw [(indexEquiv_re_im_isReal w (α : K)).2]
      · rcases fin2_eq_zero_or_one b with rfl | rfl
        · rw [(indexEquiv_re_im_isComplex_zero w (α : K)).2]
          by_cases hw : w = w₀
          · subst hw; linarith only [hbox_inr1_eq.1, hT, hc_pos]
          · linarith only [(hbox_inr1_ne hw).1, hc_pos]
        · exact False.elim (hκ w rfl)
    have hneg_im_lt : ∀ w : {w : InfinitePlace K // IsComplex w},
        ((mixedEmbedding.indexEquiv K (Sum.inr (w, 1))) (α : K)).im < -c := by
      intro w
      rw [indexEquiv_eq_star_isComplex_one, RCLike.star_def, Complex.conj_im,
        (indexEquiv_re_im_isComplex_zero w (α : K)).2]
      by_cases hw : w = w₀
      · subst hw; linarith only [hbox_inr1_eq.1, hT, hc_pos]
      · linarith only [(hbox_inr1_ne hw).1]
    have hother_im_abs : ∀ φ : K →+* ℂ, φ ≠ φPos → φ ≠ φNeg →
        |(φ (α : K)).im| < 2 * c := by
      intro φ hne1 hne2
      rcases hκ : (mixedEmbedding.indexEquiv K).symm φ with w | ⟨w, b⟩
      · have hφ_eq : φ = mixedEmbedding.indexEquiv K (Sum.inl w) :=
          ((mixedEmbedding.indexEquiv K).apply_symm_apply φ).symm.trans (congrArg _ hκ)
        rw [hφ_eq, (indexEquiv_re_im_isReal w (α : K)).2, abs_zero]
        linarith only [hc_pos]
      · have hφ_eq : φ = mixedEmbedding.indexEquiv K (Sum.inr (w, b)) :=
          ((mixedEmbedding.indexEquiv K).apply_symm_apply φ).symm.trans (congrArg _ hκ)
        have hw : w ≠ w₀ := by
          intro hweq
          subst hweq
          rcases fin2_eq_zero_or_one b with rfl | rfl
          · exact hne1 (hφ_eq.trans hφPos.symm)
          · exact hne2 (hφ_eq.trans hφNeg.symm)
        have hb1 := hbox_inr1_ne hw
        rcases fin2_eq_zero_or_one b with rfl | rfl
        · rw [hφ_eq, (indexEquiv_re_im_isComplex_zero w (α : K)).2, abs_lt]
          exact ⟨by linarith only [hb1.1, hc_pos], by linarith only [hb1.2]⟩
        · rw [hφ_eq, indexEquiv_eq_star_isComplex_one, RCLike.star_def, Complex.conj_im, abs_neg,
            (indexEquiv_re_im_isComplex_zero w (α : K)).2, abs_lt]
          exact ⟨by linarith only [hb1.1, hc_pos], by linarith only [hb1.2]⟩
    have hpos_sep : ∀ κ₁ κ₂ : mixedEmbedding.index K,
        (∀ w, κ₁ ≠ Sum.inr (w, 1)) → (∀ w, κ₂ ≠ Sum.inr (w, 1)) → κ₁ ≠ κ₂ →
        c < ‖(mixedEmbedding.indexEquiv K κ₁) (α : K) -
          (mixedEmbedding.indexEquiv K κ₂) (α : K)‖ := by
      intro κ₁ κ₂ h1 h2 hne
      let toOther : ∀ κ : mixedEmbedding.index K,
          (∀ w, κ ≠ Sum.inr (w, 1)) → κ ≠ Sum.inr (w₀, 0) → OtherPlace :=
        fun κ hk hnw₀ ↦ match κ with
          | Sum.inl w => Sum.inl w
          | Sum.inr (w, j) =>
              Sum.inr ⟨w, fun h ↦ by
                subst h
                rcases fin2_eq_zero_or_one j with rfl | rfl
                · exact hnw₀ rfl
                · exact hk w₀ rfl⟩
      by_cases hk1 : κ₁ = Sum.inr (w₀, 0)
      · subst hk1
        have hne_p : mixedEmbedding.indexEquiv K κ₂ ≠ φPos :=
          fun h ↦ hne ((mixedEmbedding.indexEquiv K).injective (hφPos.symm.trans h.symm))
        have hne_m : mixedEmbedding.indexEquiv K κ₂ ≠ φNeg :=
          fun h ↦ h2 w₀ ((mixedEmbedding.indexEquiv K).injective (h.trans hφNeg))
        have him2 := (abs_lt.mp (hother_im_abs _ hne_p hne_m)).2
        have him_diff : c < ((mixedEmbedding.indexEquiv K (Sum.inr (w₀, 0))) (α : K) -
            (mixedEmbedding.indexEquiv K κ₂) (α : K)).im := by
          rw [← hφPos, Complex.sub_im]; linarith only [hφPos_im.1, him2, hT, hc_pos]
        exact him_diff.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      · by_cases hk2 : κ₂ = Sum.inr (w₀, 0)
        · subst hk2
          have hne_p : mixedEmbedding.indexEquiv K κ₁ ≠ φPos :=
            fun h ↦ hne ((mixedEmbedding.indexEquiv K).injective (h.trans hφPos))
          have hne_m : mixedEmbedding.indexEquiv K κ₁ ≠ φNeg :=
            fun h ↦ h1 w₀ ((mixedEmbedding.indexEquiv K).injective (h.trans hφNeg))
          have him1 := (abs_lt.mp (hother_im_abs _ hne_p hne_m)).2
          have him_diff : c < ((mixedEmbedding.indexEquiv K (Sum.inr (w₀, 0))) (α : K) -
              (mixedEmbedding.indexEquiv K κ₁) (α : K)).im := by
            rw [← hφPos, Complex.sub_im]; linarith only [hφPos_im.1, him1, hT, hc_pos]
          rw [norm_sub_rev]
          exact him_diff.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        · let o₁ := toOther κ₁ h1 hk1
          let o₂ := toOther κ₂ h2 hk2
          have ho_ne : o₁ ≠ o₂ := by
            rcases κ₁ with w₁ | ⟨w₁, b₁⟩ <;> rcases κ₂ with w₂ | ⟨w₂, b₂⟩
            · intro h; exact hne (congrArg Sum.inl (Sum.inl.inj h))
            · simp [o₁, o₂, toOther]
            · simp [o₁, o₂, toOther]
            · rcases fin2_eq_zero_or_one b₁ with rfl | rfl
              · rcases fin2_eq_zero_or_one b₂ with rfl | rfl
                · intro h
                  exact hne (congrArg (fun w ↦ Sum.inr (w, 0))
                    (Subtype.ext_iff.mp (Sum.inr.inj h)))
                · exact False.elim (h2 w₂ rfl)
              · exact False.elim (h1 w₁ rfl)
          have hm_ne : (idxOf o₁ : ℕ) ≠ (idxOf o₂ : ℕ) :=
            fun h ↦ ho_ne (idxOf.injective (Fin.ext h))
          have hre_bounds : ∀ (κ : mixedEmbedding.index K) (hk : ∀ w, κ ≠ Sum.inr (w, 1))
              (hnw : κ ≠ Sum.inr (w₀, 0)),
              (2 * (idxOf (toOther κ hk hnw) : ℝ)) * c <
                  ((mixedEmbedding.indexEquiv K κ) (α : K)).re ∧
                ((mixedEmbedding.indexEquiv K κ) (α : K)).re <
                  (2 * (idxOf (toOther κ hk hnw) : ℝ) + 1) * c := by
            intro κ hk hnw
            rcases κ with w | ⟨w, b⟩
            · have hb := hbox_inl w
              rw [(indexEquiv_re_im_isReal w (α : K)).1]
              dsimp only [toOther]
              exact ⟨hb.1, by linarith only [hb.2]⟩
            · rcases fin2_eq_zero_or_one b with rfl | rfl
              · have hw : w ≠ w₀ := fun h ↦ hnw (by subst h; rfl)
                have hb := hbox_inr0_ne hw
                rw [(indexEquiv_re_im_isComplex_zero w (α : K)).1]
                dsimp only [toOther]
                exact ⟨hb.1, by linarith only [hb.2]⟩
              · exact False.elim (hk w rfl)
          have hr1 := hre_bounds κ₁ h1 hk1
          have hr2 := hre_bounds κ₂ h2 hk2
          have hre_diff : c < |((mixedEmbedding.indexEquiv K κ₁) (α : K) -
              (mixedEmbedding.indexEquiv K κ₂) (α : K)).re| := by
            rw [Complex.sub_re]
            rcases lt_or_gt_of_ne hm_ne with hlt | hgt
            · have hle_m : (idxOf o₁ : ℝ) + 1 ≤ (idxOf o₂ : ℝ) := by exact_mod_cast hlt
              have hmid : (2 * (idxOf o₁ : ℝ) + 1) * c + c ≤ (2 * (idxOf o₂ : ℝ)) * c := by
                rw [show (2 * (idxOf o₁ : ℝ) + 1) * c + c = (2 * ((idxOf o₁ : ℝ) + 1)) * c by ring]
                exact mul_le_mul_of_nonneg_right (by linarith only [hle_m]) hc_pos.le
              have hdiff : c < ((mixedEmbedding.indexEquiv K κ₂) (α : K)).re -
                  ((mixedEmbedding.indexEquiv K κ₁) (α : K)).re := by
                linarith only [hr1.2, hr2.1, hmid]
              rw [abs_sub_comm]
              exact hdiff.trans_le (le_abs_self _)
            · have hle_m : (idxOf o₂ : ℝ) + 1 ≤ (idxOf o₁ : ℝ) := by exact_mod_cast hgt
              have hmid : (2 * (idxOf o₂ : ℝ) + 1) * c + c ≤ (2 * (idxOf o₁ : ℝ)) * c := by
                rw [show (2 * (idxOf o₂ : ℝ) + 1) * c + c = (2 * ((idxOf o₂ : ℝ) + 1)) * c by ring]
                exact mul_le_mul_of_nonneg_right (by linarith only [hle_m]) hc_pos.le
              have hdiff : c < ((mixedEmbedding.indexEquiv K κ₁) (α : K)).re -
                  ((mixedEmbedding.indexEquiv K κ₂) (α : K)).re := by
                linarith only [hr2.2, hr1.1, hmid]
              exact hdiff.trans_le (le_abs_self _)
          exact hre_diff.trans_le (Complex.abs_re_le_norm _)
    have hsep_all : ∀ φ ψ : K →+* ℂ, φ ≠ ψ → c < ‖φ (α : K) - ψ (α : K)‖ := by
      intro φ ψ hne
      let κ₁ := (mixedEmbedding.indexEquiv K).symm φ
      let κ₂ := (mixedEmbedding.indexEquiv K).symm ψ
      have hφ_eq : φ = mixedEmbedding.indexEquiv K κ₁ :=
        ((mixedEmbedding.indexEquiv K).apply_symm_apply φ).symm
      have hψ_eq : ψ = mixedEmbedding.indexEquiv K κ₂ :=
        ((mixedEmbedding.indexEquiv K).apply_symm_apply ψ).symm
      have hκ_ne : κ₁ ≠ κ₂ := fun h ↦ hne (by rw [hφ_eq, hψ_eq, h])
      rw [hφ_eq, hψ_eq]
      by_cases hn1 : ∃ w, κ₁ = Sum.inr (w, 1)
      · obtain ⟨w₁, hw₁⟩ := hn1
        by_cases hn2 : ∃ w, κ₂ = Sum.inr (w, 1)
        · obtain ⟨w₂, hw₂⟩ := hn2
          have hw_ne : (Sum.inr (w₁, 0) : mixedEmbedding.index K) ≠ Sum.inr (w₂, 0) :=
            fun h ↦ hκ_ne (by rw [hw₁, hw₂]; simp at h; simp [h])
          rw [hw₁, hw₂, indexEquiv_eq_star_isComplex_one, indexEquiv_eq_star_isComplex_one,
            ← star_sub, norm_star]
          exact hpos_sep (Sum.inr (w₁, 0)) (Sum.inr (w₂, 0)) (by simp) (by simp) hw_ne
        · push Not at hn2
          have him1 := hneg_im_lt w₁
          have him2 := hpos_im_nonneg κ₂ hn2
          rw [hw₁, norm_sub_rev]
          have him_diff : c < ((mixedEmbedding.indexEquiv K κ₂) (α : K) -
              (mixedEmbedding.indexEquiv K (Sum.inr (w₁, 1))) (α : K)).im := by
            rw [Complex.sub_im]; linarith only [him1, him2]
          exact him_diff.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      · push Not at hn1
        by_cases hn2 : ∃ w, κ₂ = Sum.inr (w, 1)
        · obtain ⟨w₂, hw₂⟩ := hn2
          have him1 := hpos_im_nonneg κ₁ hn1
          have him2 := hneg_im_lt w₂
          rw [hw₂]
          have him_diff : c < ((mixedEmbedding.indexEquiv K κ₁) (α : K) -
              (mixedEmbedding.indexEquiv K (Sum.inr (w₂, 1))) (α : K)).im := by
            rw [Complex.sub_im]; linarith only [him1, him2]
          exact him_diff.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        · push Not at hn2
          exact hpos_sep κ₁ κ₂ hn1 hn2 hκ_ne
    have hgen : ℚ⟮(α : K)⟯ = ⊤ :=
      adjoin_eq_top_of_pairwise_complexEmbedding_ne fun φ ψ hne ↦
        sub_ne_zero.mp (norm_pos_iff.mp (hc_pos.trans (hsep_all φ ψ hne)))
    have hlarge_p : ∀ ψ : K →+* ℂ, ψ ≠ φPos → T ≤ ‖φPos (α : K) - ψ (α : K)‖ := by
      intro ψ hne1
      by_cases hne2 : ψ = φNeg
      · rw [hne2, hφNeg_conj]
        have him_diff : T ≤ (φPos (α : K) - star (φPos (α : K))).im := by
          rw [Complex.sub_im, RCLike.star_def, Complex.conj_im]
          linarith only [hφPos_im.1, hT, hc_pos]
        exact him_diff.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      · have him_ψ := (abs_lt.mp (hother_im_abs ψ hne1 hne2)).2
        have him_diff : T ≤ (φPos (α : K) - ψ (α : K)).im := by
          rw [Complex.sub_im]; linarith only [hφPos_im.1, him_ψ, hc_pos]
        exact him_diff.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hlarge_m : ∀ ψ : K →+* ℂ, ψ ≠ φPos → ψ ≠ φNeg → T ≤ ‖φNeg (α : K) - ψ (α : K)‖ := by
      intro ψ hne1 hne2
      have him_ψ := (abs_lt.mp (hother_im_abs ψ hne1 hne2)).1
      rw [hφNeg_conj, norm_sub_rev]
      have him_diff : T ≤ (ψ (α : K) - star (φPos (α : K))).im := by
        rw [Complex.sub_im, RCLike.star_def, Complex.conj_im]
        linarith only [hφPos_im.1, him_ψ, hc_pos]
      exact him_diff.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have hdiscr_lb : T ^ (2 * (2 * d - 3)) ≤ |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| := by
      rw [abs_discr_primitiveMinpoly_eq_prod_offDiag hgen]
      have hcard_emb : Fintype.card (K →+* ℂ) = d := Embeddings.card K ℂ
      have hb := prod_offDiag_pair_lower_bound hφ_ne (hcard_emb ▸ hd2) hc1
        (by linarith only [hT, hc_pos]) (fun φ : K →+* ℂ ↦ φ (α : K))
        (fun φ ψ hne ↦ (hsep_all φ ψ hne).le) hlarge_p hlarge_m
      rwa [hcard_emb] at hb
    have hsmall_norm : ∀ φ : K →+* ℂ, φ ≠ φPos → φ ≠ φNeg → ‖φ (α : K)‖ ≤ 2 * (d : ℝ) * c := by
      intro φ hne1 hne2
      have him_lt : |(φ (α : K)).im| < 2 * c := hother_im_abs φ hne1 hne2
      have hre_lt : |(φ (α : K)).re| < (2 * (n₀ : ℝ)) * c := by
        rcases hκ : (mixedEmbedding.indexEquiv K).symm φ with w | ⟨w, b⟩
        · have hφ_eq : φ = mixedEmbedding.indexEquiv K (Sum.inl w) :=
            ((mixedEmbedding.indexEquiv K).apply_symm_apply φ).symm.trans (congrArg _ hκ)
          have hb := hbox_inl w
          have hm_lt : (idxOf (Sum.inl w) : ℝ) + 1 ≤ (n₀ : ℝ) := by
            exact_mod_cast (idxOf (Sum.inl w)).isLt
          have h0 : 0 ≤ (2 * (idxOf (Sum.inl w) : ℝ)) * c := by positivity
          have hub : (2 * (idxOf (Sum.inl w) : ℝ)) * c + c ≤ (2 * (n₀ : ℝ)) * c := by
            rw [show (2 * (idxOf (Sum.inl w) : ℝ)) * c + c =
              (2 * (idxOf (Sum.inl w) : ℝ) + 1) * c by ring]
            exact mul_le_mul_of_nonneg_right (by linarith only [hm_lt]) hc_pos.le
          rw [hφ_eq, (indexEquiv_re_im_isReal w (α : K)).1,
            abs_of_pos (by linarith only [hb.1, h0])]
          linarith only [hb.2, hub]
        · have hφ_eq : φ = mixedEmbedding.indexEquiv K (Sum.inr (w, b)) :=
            ((mixedEmbedding.indexEquiv K).apply_symm_apply φ).symm.trans (congrArg _ hκ)
          have hw : w ≠ w₀ := by
            intro hweq; subst hweq
            rcases fin2_eq_zero_or_one b with rfl | rfl
            · exact hne1 (hφ_eq.trans hφPos.symm)
            · exact hne2 (hφ_eq.trans hφNeg.symm)
          have hb := hbox_inr0_ne hw
          have hm_lt : (idxOf (Sum.inr ⟨w, hw⟩) : ℝ) + 1 ≤ (n₀ : ℝ) := by
            exact_mod_cast (idxOf (Sum.inr ⟨w, hw⟩)).isLt
          have h0 : 0 ≤ (2 * (idxOf (Sum.inr ⟨w, hw⟩) : ℝ)) * c := by positivity
          have hub : (2 * (idxOf (Sum.inr ⟨w, hw⟩) : ℝ)) * c + c ≤ (2 * (n₀ : ℝ)) * c := by
            rw [show (2 * (idxOf (Sum.inr ⟨w, hw⟩) : ℝ)) * c + c =
              (2 * (idxOf (Sum.inr ⟨w, hw⟩) : ℝ) + 1) * c by ring]
            exact mul_le_mul_of_nonneg_right (by linarith only [hm_lt]) hc_pos.le
          have hre_eq : (φ (α : K)).re =
              (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w, 0)) := by
            rcases fin2_eq_zero_or_one b with rfl | rfl
            · rw [hφ_eq, (indexEquiv_re_im_isComplex_zero w (α : K)).1]
            · rw [hφ_eq, indexEquiv_eq_star_isComplex_one, RCLike.star_def, Complex.conj_re,
                (indexEquiv_re_im_isComplex_zero w (α : K)).1]
          rw [hre_eq, abs_of_pos (by linarith only [hb.1, h0])]
          linarith only [hb.2, hub]
      have hn₀_d : 2 * n₀ + 2 ≤ 2 * d := by omega
      have hn₀_r : 2 * (n₀ : ℝ) + 2 ≤ 2 * (d : ℝ) := by exact_mod_cast hn₀_d
      calc ‖φ (α : K)‖
          ≤ |(φ (α : K)).re| + |(φ (α : K)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (2 * (n₀ : ℝ)) * c + 2 * c := by linarith only [hre_lt, him_lt]
        _ = (2 * (n₀ : ℝ) + 2) * c := by ring
        _ ≤ (2 * (d : ℝ)) * c := mul_le_mul_of_nonneg_right hn₀_r hc_pos.le
        _ = 2 * (d : ℝ) * c := by ring
    have hbig_norm : ‖φPos (α : K)‖ ≤ 3 * T := by
      have hre_abs : |(φPos (α : K)).re| ≤ T + c := by
        rw [abs_of_pos (by linarith only [hφPos_re.1, hT, hc_pos])]
        linarith only [hφPos_re.2]
      have him_abs : |(φPos (α : K)).im| ≤ T + 4 * c := by
        rw [abs_of_pos (by linarith only [hφPos_im.1, hT, hc_pos])]
        linarith only [hφPos_im.2]
      calc ‖φPos (α : K)‖
          ≤ |(φPos (α : K)).re| + |(φPos (α : K)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (T + c) + (T + 4 * c) := add_le_add hre_abs him_abs
        _ ≤ 3 * T := by linarith only [hT]
    have hmahl_ub : TauCeti.mahlerMeasure (α : K) ≤ (2 * (d : ℝ) * c) ^ d * T ^ 2 := by
      rw [mahlerMeasure_eq_prod_complexEmbedding hgen]
      let R_emb : Finset (K →+* ℂ) := (Finset.univ.erase φPos).erase φNeg
      have hφNeg_mem : φNeg ∈ Finset.univ.erase φPos :=
        Finset.mem_erase.mpr ⟨hφ_ne.symm, Finset.mem_univ φNeg⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ φPos),
        ← Finset.mul_prod_erase (Finset.univ.erase φPos) _ hφNeg_mem]
      have hcard_R : R_emb.card = d - 2 := by
        rw [Finset.card_erase_of_mem hφNeg_mem, Finset.card_erase_of_mem (Finset.mem_univ φPos),
          Finset.card_univ, Embeddings.card K ℂ]
        omega
      have hm1 : max 1 ‖φPos (α : K)‖ ≤ 3 * T :=
        max_le (by linarith only [hT, hc1]) hbig_norm
      have hm2 : max 1 ‖φNeg (α : K)‖ ≤ 3 * T := by
        rw [hφNeg_conj, norm_star]; exact hm1
      have hR_prod : (∏ φ ∈ R_emb, max 1 ‖φ (α : K)‖) ≤ (2 * (d : ℝ) * c) ^ (d - 2) := by
        calc ∏ φ ∈ R_emb, max 1 ‖φ (α : K)‖
            ≤ ∏ _φ ∈ R_emb, (2 * (d : ℝ) * c) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun φ hφ ↦ ?_
              have hne2 : φ ≠ φNeg := (Finset.mem_erase.mp hφ).1
              have hne1 : φ ≠ φPos := (Finset.mem_erase.mp (Finset.mem_erase.mp hφ).2).1
              exact max_le (by linarith only [h2dc_ge4]) (hsmall_norm φ hne1 hne2)
          _ = (2 * (d : ℝ) * c) ^ (d - 2) := by rw [Finset.prod_const, hcard_R]
      have h9 : (9 : ℝ) ≤ (2 * (d : ℝ) * c) ^ 2 := by
        calc (9 : ℝ) ≤ 4 ^ 2 := by norm_num
          _ ≤ (2 * (d : ℝ) * c) ^ 2 := pow_le_pow_left₀ (by norm_num) h2dc_ge4 2
      have h3T_nn : 0 ≤ 3 * T := by linarith only [hT, hc_pos]
      calc max 1 ‖φPos (α : K)‖ * (max 1 ‖φNeg (α : K)‖ * ∏ φ ∈ R_emb, max 1 ‖φ (α : K)‖)
          ≤ (3 * T) * ((3 * T) * (2 * (d : ℝ) * c) ^ (d - 2)) :=
            mul_le_mul hm1
              (mul_le_mul hm2 hR_prod (Finset.prod_nonneg fun _ _ ↦ by positivity) h3T_nn)
              (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)) h3T_nn
        _ = 9 * ((2 * (d : ℝ) * c) ^ (d - 2) * T ^ 2) := by ring
        _ ≤ (2 * (d : ℝ) * c) ^ 2 * ((2 * (d : ℝ) * c) ^ (d - 2) * T ^ 2) :=
            mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = (2 * (d : ℝ) * c) ^ (2 + (d - 2)) * T ^ 2 := by rw [pow_add, ← mul_assoc]
        _ = (2 * (d : ℝ) * c) ^ d * T ^ 2 := by rw [show 2 + (d - 2) = d by omega]
    have hmahl_pow : TauCeti.mahlerMeasure (α : K) ^ (2 * d - 3) ≤
        c_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| := by
      calc TauCeti.mahlerMeasure (α : K) ^ (2 * d - 3)
          ≤ ((2 * (d : ℝ) * c) ^ d * T ^ 2) ^ (2 * d - 3) :=
            pow_le_pow_left₀ (zero_le_one.trans (TauCeti.one_le_mahlerMeasure _)) hmahl_ub _
        _ = c_K * T ^ (2 * (2 * d - 3)) := by
            rw [hc_K_def, mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ c_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| :=
            mul_le_mul_of_nonneg_left hdiscr_lb hc_K_pos.le
    refine ⟨α, hφPos_re, hgen, hmahl_pow, φPos (α : K), ?_, ?_, ?_, ?_⟩
    · rw [rootSet_primitiveMinpoly_eq_range_complexEmbedding]
      exact ⟨φPos, rfl⟩
    · rw [rootSet_primitiveMinpoly_eq_range_complexEmbedding, ← hφNeg_conj]
      exact ⟨φNeg, rfl⟩
    · intro hst
      have him0 : (φPos (α : K)).im = 0 := Complex.conj_eq_iff_im.mp hst
      linarith only [him0, hφPos_im.1, hT, hc_pos]
    · intro z hz hne_z0 hne_conj
      rw [rootSet_primitiveMinpoly_eq_range_complexEmbedding] at hz
      obtain ⟨φ, rfl⟩ := hz
      have hne1 : φ ≠ φPos := fun h ↦ hne_z0 (congrArg (fun f : K →+* ℂ ↦ f (α : K)) h)
      have hne2 : φ ≠ φNeg := fun h ↦ hne_conj (by dsimp only; rw [h, hφNeg_conj])
      exact (hsmall_norm φ hne1 hne2).trans h2dc_le_cK
  refine ⟨c_K, hc_K_pos, ?_⟩
  let Tseq : ℕ → ℝ := fun n ↦ 5 * c + (n : ℝ) * (c + 1)
  have hTseq : ∀ n, 5 * c ≤ Tseq n := fun n ↦ le_add_of_nonneg_right (by positivity)
  choose αseq hα_re hα_gen hα_mahl hα_roots using fun n ↦ hbox_T (Tseq n) (hTseq n)
  refine Set.infinite_of_injective_forall_mem (f := αseq) (fun i j hij ↦ ?_)
    (fun n ↦ ⟨hα_gen n, hα_mahl n, hα_roots n⟩)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle_n : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    have hstep : ((i : ℝ) + 1) * (c + 1) ≤ (j : ℝ) * (c + 1) :=
      mul_le_mul_of_nonneg_right hle_n (by positivity)
    have h1 := (hα_re i).2
    have h2 := (hα_re j).1
    rw [hij] at h1
    dsimp [Tseq] at h1 h2
    linarith only [h1, h2, hstep, show ((i : ℝ) + 1) * (c + 1) = (i : ℝ) * (c + 1) + c + 1 by ring]
  · have hle_n : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
    have hstep : ((j : ℝ) + 1) * (c + 1) ≤ (i : ℝ) * (c + 1) :=
      mul_le_mul_of_nonneg_right hle_n (by positivity)
    have h1 := (hα_re j).2
    have h2 := (hα_re i).1
    rw [hij] at h2
    dsimp [Tseq] at h1 h2
    linarith only [h1, h2, hstep, show ((j : ℝ) + 1) * (c + 1) = (j : ℝ) * (c + 1) + c + 1 by ring]

/-- **Proposition 2 (`thm:kcomplementtomahlerresultver2`, `1 ≤ nrComplexPlaces K` form)**:
equivalent entry point phrased in terms of $s = \mathrm{nrComplexPlaces}(K) \ge 1$. -/
theorem exists_infinite_integral_generators_mahlerMeasure_pow_le_discr_of_nrComplex
    (K : Type*) [Field K] [NumberField K] (hs : 1 ≤ nrComplexPlaces K) :
    ∃ c_K : ℝ, 0 < c_K ∧
      {α : 𝓞 K |
        ℚ⟮(α : K)⟯ = ⊤ ∧
        TauCeti.mahlerMeasure (α : K) ^ (2 * finrank ℚ K - 3) ≤
          c_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| ∧
        ∃ z₀ ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
          star z₀ ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ ∧
          star z₀ ≠ z₀ ∧
          ∀ z ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
            z ≠ z₀ → z ≠ star z₀ → ‖z‖ ≤ c_K}.Infinite := by
  classical
  obtain ⟨⟨w, hw⟩⟩ := Fintype.card_pos_iff.mp hs
  exact exists_infinite_integral_generators_mahlerMeasure_pow_le_discr K
    ⟨w.embedding, InfinitePlace.isComplex_iff.mp hw⟩

/-- **Proposition 1 (`thm:kcomplementtomahlerresult`, not-totally-real form)**: equivalent entry
point under `¬ IsTotallyReal K` (`main.tex`, line 479). -/
theorem exists_infinite_integral_generators_of_not_isTotallyReal
    (K : Type*) [Field K] [NumberField K] (hNR : ¬ IsTotallyReal K) :
    ∃ c_K : ℝ, 0 < c_K ∧
      {α : 𝓞 K |
        ℚ⟮(α : K)⟯ = ⊤ ∧
        TauCeti.mahlerMeasure (α : K) ^ (2 * finrank ℚ K - 3) ≤
          c_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| ∧
        ∃ z₀ ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
          star z₀ ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ ∧
          star z₀ ≠ z₀ ∧
          ∀ z ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
            z ≠ z₀ → z ≠ star z₀ → ‖z‖ ≤ c_K}.Infinite := by
  have hs : 1 ≤ nrComplexPlaces K := by
    by_contra h0
    have hz : nrComplexPlaces K = 0 := by omega
    exact hNR (nrComplexPlaces_eq_zero_iff.mp hz)
  exact exists_infinite_integral_generators_mahlerMeasure_pow_le_discr_of_nrComplex K hs

/-- **Coefficient $\ell^1$-norm upper bound for minimal polynomials of integral generators
(`main.tex`, lines 479–485)**: for any not-totally-real number field `K` of degree `d`, there
exists $C_K > 0$ and infinitely many $\alpha \in \mathcal{O}_K$ with $\mathbb{Q}(\alpha) = K$ and
$\|f_{\alpha,\mathbb{Z}}\|_1^{2d - 3} \le C_K |\Delta_{f_{\alpha,\mathbb{Z}}}|$. -/
theorem exists_infinite_integral_generators_l1Norm_pow_le_discr
    (K : Type*) [Field K] [NumberField K] (hNR : ¬ IsTotallyReal K) :
    ∃ C_K : ℝ, 0 < C_K ∧
      {α : 𝓞 K |
        ℚ⟮(α : K)⟯ = ⊤ ∧
        ((TauCeti.primitiveMinpoly (α : K)).map (Int.castRingHom ℂ)).l1Norm ^
            (2 * finrank ℚ K - 3) ≤
          C_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)|}.Infinite := by
  obtain ⟨c_K, hc_K, hinf⟩ := exists_infinite_integral_generators_of_not_isTotallyReal K hNR
  let d : ℕ := finrank ℚ K
  refine ⟨(2 : ℝ) ^ (d * (2 * d - 3)) * c_K, by positivity, hinf.mono fun α hα ↦ ?_⟩
  rcases hα with ⟨hgen, hmahl, _⟩
  refine ⟨hgen, ?_⟩
  let fC : ℂ[X] := (TauCeti.primitiveMinpoly (α : K)).map (Int.castRingHom ℂ)
  have hpZ_mon : (TauCeti.primitiveMinpoly (α : K)).Monic := by
    rw [primitiveMinpoly_coe_ringOfIntegers]
    exact minpoly.monic α.isIntegral
  have hdeg : fC.natDegree = d := by
    rw [hpZ_mon.natDegree_map, TauCeti.natDegree_primitiveMinpoly,
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (α : K)).mp hgen]
  have hl1 : fC.l1Norm ≤ (2 : ℝ) ^ d * TauCeti.mahlerMeasure (α : K) := by
    simpa [fC, hdeg, ← TauCeti.mahlerMeasure_def (α : K)] using
      ComplexPoly.l1Norm_le_two_pow_mul_mahlerMeasure fC
  calc fC.l1Norm ^ (2 * d - 3)
      ≤ ((2 : ℝ) ^ d * TauCeti.mahlerMeasure (α : K)) ^ (2 * d - 3) :=
        pow_le_pow_left₀ fC.l1Norm_nonneg hl1 _
    _ = (2 : ℝ) ^ (d * (2 * d - 3)) * TauCeti.mahlerMeasure (α : K) ^ (2 * d - 3) := by
        rw [mul_pow, ← pow_mul]
    _ ≤ (2 : ℝ) ^ (d * (2 * d - 3)) * (c_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)|) :=
        mul_le_mul_of_nonneg_left hmahl (by positivity)
    _ = ((2 : ℝ) ^ (d * (2 * d - 3)) * c_K) *
          |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| := by ring

end NonRealEmbeddingProposition

end IntegralGenBounds

end Papers.arxiv_2308_05188
