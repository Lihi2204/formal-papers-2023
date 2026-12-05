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
public import TauCeti.NumberTheory.Height.MahlerMeasure

import Mathlib.Tactic.GCongr
import Papers.arxiv_2308_05188.MixedSpaceBox

/-!
# Real-Embedding Companion Bound for Minimal Polynomials of Integral Generators

This module formalizes the real-embedding companion theorem (`main.tex`, lines 378–380 and
731–736) of Murray Child and Martin Widmer, *On Mahler's inequality and small integral generators
of totally complex number fields* (`arXiv:2308.05188`, `main.tex`).

## Main declarations

* `IntegralGenBounds.exists_infinite_integral_generators_mahlerMeasure_pow_le_discr_of_real`:
  for any number field $K$ of degree $d \ge 2$ possessing at least one real embedding, there exists
  $c_K > 0$ depending only on $K$ and infinitely many $\alpha \in \mathcal{O}_K$ with
  $K = \mathbb{Q}(\alpha)$, $M(f_{\alpha,\mathbb{Z}})^{2d - 2} \le c_K
  |\Delta_{f_{\alpha,\mathbb{Z}}}|$, and all roots of $f_{\alpha,\mathbb{Z}}$ except one having
  modulus at most $c_K$.
-/

public section

namespace Papers.arxiv_2308_05188

namespace IntegralGenBounds

open Polynomial NumberField NumberField.InfinitePlace Module
open scoped NumberField IntermediateField ComplexConjugate

section RealEmbeddingCompanion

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

private lemma rootSet_primitiveMinpoly_eq_range_complexEmbedding
    {K : Type*} [Field K] [NumberField K] (α : K) :
    (TauCeti.primitiveMinpoly α).rootSet ℂ = Set.range (fun φ : K →+* ℂ ↦ φ α) := by
  rw [TauCeti.rootSet_primitiveMinpoly α ℂ, ← Embeddings.range_eval_eq_rootSet_minpoly K ℂ α]

private lemma prod_offDiag_single_lower_bound {ι : Type*} [Fintype ι]
    (a : ι) (hd : 2 ≤ Fintype.card ι)
    {c T : ℝ} (hc : 1 ≤ c) (hT : 0 ≤ T) (z : ι → ℂ)
    (h_all : ∀ i j, i ≠ j → c ≤ ‖z i - z j‖)
    (h_large_a : ∀ j, j ≠ a → T ≤ ‖z a - z j‖) :
    T ^ (2 * Fintype.card ι - 2) ≤
      ∏ p ∈ (Finset.univ : Finset ι).offDiag, ‖z p.1 - z p.2‖ := by
  classical
  let U : Finset ι := Finset.univ
  let R : Finset ι := U.erase a
  let S : Finset (ι × ι) := U.offDiag \ R.offDiag
  have hsub : R.offDiag ⊆ U.offDiag := Finset.offDiag_mono (Finset.subset_univ R)
  have hunion : U.offDiag = S ∪ R.offDiag := (Finset.sdiff_union_of_subset hsub).symm
  have hdisj : Disjoint S R.offDiag := Finset.sdiff_disjoint
  have hcard_R : R.card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have hcard_S : S.card = 2 * Fintype.card ι - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.offDiag_card,
      Finset.offDiag_card, Finset.card_univ, hcard_R]
    set d := Fintype.card ι
    have hsq (n : ℕ) : (n + 1) * (n + 1) - (n + 1) = n * n + n :=
      Nat.sub_eq_of_eq_add (by ring)
    rcases d with _ | _ | m
    · omega
    · omega
    · change (m + 2) * (m + 2) - (m + 2) - ((m + 1) * (m + 1) - (m + 1)) =
        2 * (m + 2) - 2
      have hsub2 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
      rw [hsq (m + 1), hsq m, hsub2]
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
      · exfalso
        apply hpR
        rw [Finset.mem_offDiag]
        exact ⟨Finset.mem_erase.mpr ⟨hp1a, Finset.mem_univ _⟩,
          Finset.mem_erase.mpr ⟨hp2a, Finset.mem_univ _⟩, hne⟩
  have hR_bound : 1 ≤ ∏ p ∈ R.offDiag, ‖z p.1 - z p.2‖ :=
    Finset.one_le_prod₀ fun p hp ↦ hc.trans (h_all p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)
  rw [hunion, Finset.prod_union hdisj]
  calc T ^ (2 * Fintype.card ι - 2)
      = (∏ _p ∈ S, T) * 1 := by rw [Finset.prod_const, hcard_S, mul_one]
    _ ≤ (∏ p ∈ S, ‖z p.1 - z p.2‖) * (∏ p ∈ R.offDiag, ‖z p.1 - z p.2‖) :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ hT) hS_bound) hR_bound zero_le_one
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- **Real-embedding companion theorem (`main.tex`, lines 378–380 and 731–736)**: for any number
field `K` of degree `d ≥ 2` possessing at least one real embedding, there exists $c_K > 0$
depending only on `K` such that there are infinitely many $\alpha \in \mathcal{O}_K$ satisfying
$\mathbb{Q}(\alpha) = K$, $M(f_{\alpha,\mathbb{Z}})^{2d - 2} \le c_K
|\Delta_{f_{\alpha,\mathbb{Z}}}|$, and all complex roots of $f_{\alpha,\mathbb{Z}}$ except one have
modulus at most $c_K$. -/
theorem exists_infinite_integral_generators_mahlerMeasure_pow_le_discr_of_real
    (K : Type*) [Field K] [NumberField K] (hd : 2 ≤ finrank ℚ K)
    (hR : ∃ φ : K →+* ℂ, ComplexEmbedding.IsReal φ) :
    ∃ c_K : ℝ, 0 < c_K ∧
      {α : 𝓞 K |
        ℚ⟮(α : K)⟯ = ⊤ ∧
        TauCeti.mahlerMeasure (α : K) ^ (2 * finrank ℚ K - 2) ≤
          c_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| ∧
        ∃ z₀ ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
          ∀ z ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
            z ≠ z₀ → ‖z‖ ≤ c_K}.Infinite := by
  classical
  obtain ⟨φ₀, hφ₀⟩ := hR
  let w₀ : {w : InfinitePlace K // IsReal w} := InfinitePlace.mkReal ⟨φ₀, hφ₀⟩
  let d : ℕ := finrank ℚ K
  have hrank_eq : nrRealPlaces K + 2 * nrComplexPlaces K = d :=
    card_add_two_mul_card_eq_rank K
  let OtherPlace :=
    {w : {w : InfinitePlace K // IsReal w} // w ≠ w₀} ⊕ {w : InfinitePlace K // IsComplex w}
  let n₀ : ℕ := Fintype.card OtherPlace
  have hn₀_le : n₀ ≤ d - 1 := by
    have hr_pos : 1 ≤ nrRealPlaces K := Fintype.card_pos_iff.mpr ⟨w₀⟩
    have hcard : n₀ = (nrRealPlaces K - 1) + nrComplexPlaces K := by
      dsimp only [n₀, OtherPlace]
      rw [Fintype.card_sum, card_subtype_ne]
    omega
  obtain ⟨idxOf⟩ : Nonempty (OtherPlace ≃ Fin n₀) := ⟨Fintype.equivFin OtherPlace⟩
  obtain ⟨c, hc1, hbox⟩ := exists_ringOfIntegers_in_mixedSpace_box K
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = 3 * (d : ℝ) * c := ⟨_, rfl⟩
  have hB_ge6 : (6 : ℝ) ≤ B := by
    rw [hB_def]
    calc (6 : ℝ) = 3 * 2 * 1 := by norm_num
      _ ≤ 3 * (d : ℝ) * c :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd_r (by norm_num)) hc1 zero_le_one (by positivity)
  have hB_pos : 0 < B := by linarith only [hB_ge6]
  obtain ⟨c_K, hc_K_def⟩ : ∃ x : ℝ, x = (2 * B ^ (d - 1)) ^ (2 * d - 2) := ⟨_, rfl⟩
  have hc_K_pos : 0 < c_K := by rw [hc_K_def]; positivity
  have hB_le_cK : B ≤ c_K := by
    have h1 : B ≤ 2 * B ^ (d - 1) := by
      have hd1 : 1 ≤ d - 1 := by omega
      have hpow : B ≤ B ^ (d - 1) := by
        simpa using pow_le_pow_right₀ (by linarith only [hB_ge6] : (1 : ℝ) ≤ B) hd1
      linarith only [hpow, hB_ge6]
    have hexp_ge1 : 1 ≤ 2 * d - 2 := by omega
    rw [hc_K_def]
    exact h1.trans (by simpa using
      pow_le_pow_right₀ (by linarith only [h1, hB_ge6] : (1 : ℝ) ≤ 2 * B ^ (d - 1)) hexp_ge1)
  obtain ⟨φPos, hφPos⟩ : ∃ φ : K →+* ℂ, φ = mixedEmbedding.indexEquiv K (Sum.inl w₀) :=
    ⟨_, rfl⟩
  have hbox_T : ∀ T : ℝ, 4 * (d : ℝ) * c ≤ T →
      ∃ α : 𝓞 K,
        (3 * (d : ℝ) * c + T < (φPos (α : K)).re ∧
          (φPos (α : K)).re < 3 * (d : ℝ) * c + T + c) ∧
        ℚ⟮(α : K)⟯ = ⊤ ∧
        TauCeti.mahlerMeasure (α : K) ^ (2 * d - 2) ≤
          c_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| ∧
        ∃ z₀ ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
          ∀ z ∈ (TauCeti.primitiveMinpoly (α : K)).rootSet ℂ,
            z ≠ z₀ → ‖z‖ ≤ c_K := by
    intro T hT
    have h4dc_ge8 : (8 : ℝ) ≤ 4 * (d : ℝ) * c := by
      calc (8 : ℝ) = 4 * 2 * 1 := by norm_num
        _ ≤ 4 * (d : ℝ) * c :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_r (by norm_num)) hc1 zero_le_one (by positivity)
    have hT_pos : 0 < T := by linarith only [hT, h4dc_ge8]
    obtain ⟨α, hbox_inl_eq, hbox_inl_ne, hbox_inr0, hbox_inr1⟩ :
        ∃ α : 𝓞 K,
          (3 * (d : ℝ) * c + T <
              (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inl w₀) ∧
            (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inl w₀) <
              3 * (d : ℝ) * c + T + c) ∧
          (∀ {w : {w : InfinitePlace K // IsReal w}} (hw : w ≠ w₀),
            (2 * (idxOf (Sum.inl ⟨w, hw⟩) : ℝ)) * c <
                (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inl w) ∧
              (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inl w) <
                (2 * (idxOf (Sum.inl ⟨w, hw⟩) : ℝ)) * c + c) ∧
          (∀ w : {w : InfinitePlace K // IsComplex w},
            (2 * (idxOf (Sum.inr w) : ℝ)) * c <
                (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w, 0)) ∧
              (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w, 0)) <
                (2 * (idxOf (Sum.inr w) : ℝ)) * c + c) ∧
          (∀ w : {w : InfinitePlace K // IsComplex w},
            c < (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w, 1)) ∧
              (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) (Sum.inr (w, 1)) <
                c + c) := by
      let low : mixedEmbedding.index K → ℝ := fun κ ↦ match κ with
        | Sum.inl w =>
            if hw : w = w₀ then 3 * (d : ℝ) * c + T
            else (2 * (idxOf (Sum.inl ⟨w, hw⟩) : ℝ)) * c
        | Sum.inr (w, j) =>
            if (j : ℕ) = 0 then (2 * (idxOf (Sum.inr w) : ℝ)) * c else c
      obtain ⟨α, hα⟩ := hbox le_rfl low
      refine ⟨α, ?_, fun {w} hw ↦ ?_, fun w ↦ hα (Sum.inr (w, 0)),
        fun w ↦ hα (Sum.inr (w, 1))⟩
      · simpa [low] using hα (Sum.inl w₀)
      · simpa [low, hw] using hα (Sum.inl w)
    have hφPos_re : 3 * (d : ℝ) * c + T < (φPos (α : K)).re ∧
        (φPos (α : K)).re < 3 * (d : ℝ) * c + T + c := by
      rw [hφPos, (indexEquiv_re_im_isReal w₀ (α : K)).1]
      exact hbox_inl_eq
    have hφPos_im : (φPos (α : K)).im = 0 := by
      rw [hφPos]
      exact (indexEquiv_re_im_isReal w₀ (α : K)).2
    have hother_re_im : ∀ φ : K →+* ℂ, φ ≠ φPos →
        0 ≤ (φ (α : K)).re ∧ (φ (α : K)).re < (2 * (d : ℝ)) * c ∧
          |(φ (α : K)).im| < 2 * c := by
      intro φ hne
      have hn₀_d : (n₀ : ℝ) ≤ (d : ℝ) - 1 := by
        have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [← h1]
        exact_mod_cast hn₀_le
      rcases hκ : (mixedEmbedding.indexEquiv K).symm φ with w | ⟨w, b⟩
      · have hφ_eq : φ = mixedEmbedding.indexEquiv K (Sum.inl w) :=
          ((mixedEmbedding.indexEquiv K).apply_symm_apply φ).symm.trans (congrArg _ hκ)
        have hw : w ≠ w₀ := fun h ↦ hne (by subst h; exact hφ_eq.trans hφPos.symm)
        have hb := hbox_inl_ne hw
        have hm_lt : (idxOf (Sum.inl ⟨w, hw⟩) : ℝ) + 1 ≤ (n₀ : ℝ) := by
          exact_mod_cast (idxOf (Sum.inl ⟨w, hw⟩)).isLt
        have h0 : 0 ≤ (2 * (idxOf (Sum.inl ⟨w, hw⟩) : ℝ)) * c := by positivity
        have hub : (2 * (idxOf (Sum.inl ⟨w, hw⟩) : ℝ)) * c + c < (2 * (d : ℝ)) * c := by
          rw [show (2 * (idxOf (Sum.inl ⟨w, hw⟩) : ℝ)) * c + c =
            (2 * (idxOf (Sum.inl ⟨w, hw⟩) : ℝ) + 1) * c by ring]
          exact mul_lt_mul_of_pos_right (by linarith only [hm_lt, hn₀_d]) hc_pos
        rw [hφ_eq, (indexEquiv_re_im_isReal w (α : K)).1,
          (indexEquiv_re_im_isReal w (α : K)).2, abs_zero]
        exact ⟨by linarith only [hb.1, h0], by linarith only [hb.2, hub], by linarith only [hc_pos]⟩
      · have hφ_eq : φ = mixedEmbedding.indexEquiv K (Sum.inr (w, b)) :=
          ((mixedEmbedding.indexEquiv K).apply_symm_apply φ).symm.trans (congrArg _ hκ)
        have hb0 := hbox_inr0 w
        have hb1 := hbox_inr1 w
        have hm_lt : (idxOf (Sum.inr w) : ℝ) + 1 ≤ (n₀ : ℝ) := by
          exact_mod_cast (idxOf (Sum.inr w)).isLt
        have h0 : 0 ≤ (2 * (idxOf (Sum.inr w) : ℝ)) * c := by positivity
        have hub : (2 * (idxOf (Sum.inr w) : ℝ)) * c + c < (2 * (d : ℝ)) * c := by
          rw [show (2 * (idxOf (Sum.inr w) : ℝ)) * c + c =
            (2 * (idxOf (Sum.inr w) : ℝ) + 1) * c by ring]
          exact mul_lt_mul_of_pos_right (by linarith only [hm_lt, hn₀_d]) hc_pos
        rcases fin2_eq_zero_or_one b with rfl | rfl
        · rw [hφ_eq, (indexEquiv_re_im_isComplex_zero w (α : K)).1,
            (indexEquiv_re_im_isComplex_zero w (α : K)).2]
          exact ⟨by linarith only [hb0.1, h0], by linarith only [hb0.2, hub],
            abs_lt.mpr ⟨by linarith only [hb1.1, hc_pos], by linarith only [hb1.2]⟩⟩
        · rw [hφ_eq, indexEquiv_eq_star_isComplex_one, RCLike.star_def, Complex.conj_re,
            Complex.conj_im, abs_neg, (indexEquiv_re_im_isComplex_zero w (α : K)).1,
            (indexEquiv_re_im_isComplex_zero w (α : K)).2]
          exact ⟨by linarith only [hb0.1, h0], by linarith only [hb0.2, hub],
            abs_lt.mpr ⟨by linarith only [hb1.1, hc_pos], by linarith only [hb1.2]⟩⟩
    have hlarge_p : ∀ ψ : K →+* ℂ, ψ ≠ φPos →
        c < ‖φPos (α : K) - ψ (α : K)‖ ∧ T ≤ ‖φPos (α : K) - ψ (α : K)‖ := by
      intro ψ hne
      have hψ := hother_re_im ψ hne
      have hre_diff : (d : ℝ) * c + T < (φPos (α : K) - ψ (α : K)).re := by
        rw [Complex.sub_re]; linarith only [hφPos_re.1, hψ.2.1]
      have hdc : c ≤ (d : ℝ) * c :=
        le_mul_of_one_le_left hc_pos.le (by linarith only [hd_r])
      have hnorm_gt : (d : ℝ) * c + T < ‖φPos (α : K) - ψ (α : K)‖ :=
        hre_diff.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      exact ⟨by linarith only [hnorm_gt, hdc, hT_pos],
        by linarith only [hnorm_gt, hdc, hc_pos]⟩
    have hpos_sep : ∀ κ₁ κ₂ : mixedEmbedding.index K,
        (∀ w, κ₁ ≠ Sum.inr (w, 1)) → (∀ w, κ₂ ≠ Sum.inr (w, 1)) →
        κ₁ ≠ Sum.inl w₀ → κ₂ ≠ Sum.inl w₀ → κ₁ ≠ κ₂ →
        c < ‖(mixedEmbedding.indexEquiv K κ₁) (α : K) -
          (mixedEmbedding.indexEquiv K κ₂) (α : K)‖ := by
      intro κ₁ κ₂ h1 h2 hnw1 hnw2 hne
      let toOther : ∀ κ : mixedEmbedding.index K,
          κ ≠ Sum.inl w₀ → OtherPlace :=
        fun κ hnw ↦ match κ with
          | Sum.inl w => Sum.inl ⟨w, fun h ↦ hnw (by subst h; rfl)⟩
          | Sum.inr (w, _) => Sum.inr w
      let o₁ := toOther κ₁ hnw1
      let o₂ := toOther κ₂ hnw2
      have ho_ne : o₁ ≠ o₂ := by
        rcases κ₁ with w₁ | ⟨w₁, b₁⟩ <;> rcases κ₂ with w₂ | ⟨w₂, b₂⟩
        · intro h
          exact hne (congrArg Sum.inl (Subtype.ext_iff.mp (Sum.inl.inj h)))
        · simp [o₁, o₂, toOther]
        · simp [o₁, o₂, toOther]
        · rcases fin2_eq_zero_or_one b₁ with rfl | rfl
          · rcases fin2_eq_zero_or_one b₂ with rfl | rfl
            · intro h
              exact hne (congrArg (fun w ↦ Sum.inr (w, 0)) (Sum.inr.inj h))
            · exact False.elim (h2 w₂ rfl)
          · exact False.elim (h1 w₁ rfl)
      have hm_ne : (idxOf o₁ : ℕ) ≠ (idxOf o₂ : ℕ) :=
        fun h ↦ ho_ne (idxOf.injective (Fin.ext h))
      have hre_bounds : ∀ (κ : mixedEmbedding.index K) (hk : ∀ w, κ ≠ Sum.inr (w, 1))
          (hnw : κ ≠ Sum.inl w₀),
          (2 * (idxOf (toOther κ hnw) : ℝ)) * c <
              ((mixedEmbedding.indexEquiv K κ) (α : K)).re ∧
            ((mixedEmbedding.indexEquiv K κ) (α : K)).re <
              (2 * (idxOf (toOther κ hnw) : ℝ) + 1) * c := by
        intro κ hk hnw
        rcases κ with w | ⟨w, b⟩
        · have hw : w ≠ w₀ := fun h ↦ hnw (by subst h; rfl)
          have hb := hbox_inl_ne hw
          rw [(indexEquiv_re_im_isReal w (α : K)).1]
          dsimp only [toOther]
          exact ⟨hb.1, by linarith only [hb.2]⟩
        · rcases fin2_eq_zero_or_one b with rfl | rfl
          · have hb := hbox_inr0 w
            rw [(indexEquiv_re_im_isComplex_zero w (α : K)).1]
            dsimp only [toOther]
            exact ⟨hb.1, by linarith only [hb.2]⟩
          · exact False.elim (hk w rfl)
      have hr1 := hre_bounds κ₁ h1 hnw1
      have hr2 := hre_bounds κ₂ h2 hnw2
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
      by_cases hp1 : φ = φPos
      · rw [hp1]; exact (hlarge_p ψ (hp1 ▸ hne).symm).1
      · by_cases hp2 : ψ = φPos
        · rw [hp2, norm_sub_rev]; exact (hlarge_p φ hp1).1
        · let κ₁ := (mixedEmbedding.indexEquiv K).symm φ
          let κ₂ := (mixedEmbedding.indexEquiv K).symm ψ
          have hφ_eq : φ = mixedEmbedding.indexEquiv K κ₁ :=
            ((mixedEmbedding.indexEquiv K).apply_symm_apply φ).symm
          have hψ_eq : ψ = mixedEmbedding.indexEquiv K κ₂ :=
            ((mixedEmbedding.indexEquiv K).apply_symm_apply ψ).symm
          have hκ_ne : κ₁ ≠ κ₂ := fun h ↦ hne (by rw [hφ_eq, hψ_eq, h])
          have hnw1 : κ₁ ≠ Sum.inl w₀ := fun h ↦ hp1 (by rw [hφ_eq, h, hφPos])
          have hnw2 : κ₂ ≠ Sum.inl w₀ := fun h ↦ hp2 (by rw [hψ_eq, h, hφPos])
          have hpos_im : ∀ κ : mixedEmbedding.index K, (∀ w, κ ≠ Sum.inr (w, 1)) →
              0 ≤ ((mixedEmbedding.indexEquiv K κ) (α : K)).im := by
            intro κ hk
            rcases κ with w | ⟨w, b⟩
            · rw [(indexEquiv_re_im_isReal w (α : K)).2]
            · rcases fin2_eq_zero_or_one b with rfl | rfl
              · rw [(indexEquiv_re_im_isComplex_zero w (α : K)).2]
                linarith only [(hbox_inr1 w).1, hc_pos]
              · exact False.elim (hk w rfl)
          have hneg_im : ∀ w : {w : InfinitePlace K // IsComplex w},
              ((mixedEmbedding.indexEquiv K (Sum.inr (w, 1))) (α : K)).im < -c := by
            intro w
            rw [indexEquiv_eq_star_isComplex_one, RCLike.star_def, Complex.conj_im,
              (indexEquiv_re_im_isComplex_zero w (α : K)).2]
            linarith only [(hbox_inr1 w).1]
          rw [hφ_eq, hψ_eq]
          by_cases hn1 : ∃ w, κ₁ = Sum.inr (w, 1)
          · obtain ⟨w₁, hw₁⟩ := hn1
            by_cases hn2 : ∃ w, κ₂ = Sum.inr (w, 1)
            · obtain ⟨w₂, hw₂⟩ := hn2
              have hw_ne : (Sum.inr (w₁, 0) : mixedEmbedding.index K) ≠ Sum.inr (w₂, 0) :=
                fun h ↦ hκ_ne (by rw [hw₁, hw₂]; simp at h; simp [h])
              rw [hw₁, hw₂, indexEquiv_eq_star_isComplex_one, indexEquiv_eq_star_isComplex_one,
                ← star_sub, norm_star]
              exact hpos_sep (Sum.inr (w₁, 0)) (Sum.inr (w₂, 0))
                (by simp) (by simp) (by simp) (by simp) hw_ne
            · push Not at hn2
              rw [hw₁, norm_sub_rev]
              have him_diff : c < ((mixedEmbedding.indexEquiv K κ₂) (α : K) -
                  (mixedEmbedding.indexEquiv K (Sum.inr (w₁, 1))) (α : K)).im := by
                rw [Complex.sub_im]; linarith only [hpos_im κ₂ hn2, hneg_im w₁]
              exact him_diff.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
          · push Not at hn1
            by_cases hn2 : ∃ w, κ₂ = Sum.inr (w, 1)
            · obtain ⟨w₂, hw₂⟩ := hn2
              rw [hw₂]
              have him_diff : c < ((mixedEmbedding.indexEquiv K κ₁) (α : K) -
                  (mixedEmbedding.indexEquiv K (Sum.inr (w₂, 1))) (α : K)).im := by
                rw [Complex.sub_im]; linarith only [hpos_im κ₁ hn1, hneg_im w₂]
              exact him_diff.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
            · push Not at hn2
              exact hpos_sep κ₁ κ₂ hn1 hn2 hnw1 hnw2 hκ_ne
    have hgen : ℚ⟮(α : K)⟯ = ⊤ :=
      adjoin_eq_top_of_pairwise_complexEmbedding_ne fun φ ψ hne ↦
        sub_ne_zero.mp (norm_pos_iff.mp (hc_pos.trans (hsep_all φ ψ hne)))
    have hdiscr_lb : T ^ (2 * d - 2) ≤ |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| := by
      rw [abs_discr_primitiveMinpoly_eq_prod_offDiag hgen]
      have hcard_emb : Fintype.card (K →+* ℂ) = d := Embeddings.card K ℂ
      have hb := prod_offDiag_single_lower_bound φPos (hcard_emb ▸ hd) hc1 hT_pos.le
        (fun φ : K →+* ℂ ↦ φ (α : K)) (fun φ ψ hne ↦ (hsep_all φ ψ hne).le)
        (fun ψ hne ↦ (hlarge_p ψ hne).2)
      rwa [hcard_emb] at hb
    have hsmall_norm : ∀ φ : K →+* ℂ, φ ≠ φPos → ‖φ (α : K)‖ ≤ B := by
      intro φ hne
      obtain ⟨hre0, hre_ub, him_ub⟩ := hother_re_im φ hne
      have hdc : 2 * c ≤ (d : ℝ) * c := mul_le_mul_of_nonneg_right hd_r hc_pos.le
      calc ‖φ (α : K)‖
          ≤ |(φ (α : K)).re| + |(φ (α : K)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (2 * (d : ℝ)) * c + 2 * c := by
            rw [abs_of_nonneg hre0]; linarith only [hre_ub, him_ub]
        _ ≤ B := by rw [hB_def]; linarith only [hdc]
    have hbig_norm : ‖φPos (α : K)‖ ≤ 2 * T := by
      have hdc : c ≤ (d : ℝ) * c :=
        le_mul_of_one_le_left hc_pos.le (by linarith only [hd_r])
      have hpos_re : 0 < (φPos (α : K)).re := by
        rw [← hB_def] at hφPos_re
        linarith only [hφPos_re.1, hB_ge6, hT_pos]
      calc ‖φPos (α : K)‖
          ≤ |(φPos (α : K)).re| + |(φPos (α : K)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = (φPos (α : K)).re := by
            rw [hφPos_im, abs_zero, add_zero, abs_of_pos hpos_re]
        _ ≤ 3 * (d : ℝ) * c + T + c := hφPos_re.2.le
        _ ≤ 4 * (d : ℝ) * c + T := by linarith only [hdc]
        _ ≤ 2 * T := by linarith only [hT]
    have hmahl_ub : TauCeti.mahlerMeasure (α : K) ≤ (2 * B ^ (d - 1)) * T := by
      rw [mahlerMeasure_eq_prod_complexEmbedding hgen,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ φPos)]
      have hcard_R : (Finset.univ.erase φPos).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ φPos), Finset.card_univ, Embeddings.card K ℂ]
      have hm1 : max 1 ‖φPos (α : K)‖ ≤ 2 * T :=
        max_le (by linarith only [hT, h4dc_ge8]) hbig_norm
      have hR_prod : (∏ φ ∈ Finset.univ.erase φPos, max 1 ‖φ (α : K)‖) ≤ B ^ (d - 1) := by
        calc ∏ φ ∈ Finset.univ.erase φPos, max 1 ‖φ (α : K)‖
            ≤ ∏ _φ ∈ Finset.univ.erase φPos, B := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun φ hφ ↦ ?_
              exact max_le (by linarith only [hB_ge6])
                (hsmall_norm φ (Finset.mem_erase.mp hφ).1)
          _ = B ^ (d - 1) := by rw [Finset.prod_const, hcard_R]
      calc max 1 ‖φPos (α : K)‖ * ∏ φ ∈ Finset.univ.erase φPos, max 1 ‖φ (α : K)‖
          ≤ (2 * T) * B ^ (d - 1) :=
            mul_le_mul hm1 hR_prod (Finset.prod_nonneg fun _ _ ↦ by positivity)
              (by linarith only [hT_pos])
        _ = (2 * B ^ (d - 1)) * T := by ring
    have hmahl_pow : TauCeti.mahlerMeasure (α : K) ^ (2 * d - 2) ≤
        c_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| := by
      calc TauCeti.mahlerMeasure (α : K) ^ (2 * d - 2)
          ≤ ((2 * B ^ (d - 1)) * T) ^ (2 * d - 2) :=
            pow_le_pow_left₀ (zero_le_one.trans (TauCeti.one_le_mahlerMeasure _)) hmahl_ub _
        _ = c_K * T ^ (2 * d - 2) := by rw [hc_K_def, mul_pow]
        _ ≤ c_K * |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| :=
            mul_le_mul_of_nonneg_left hdiscr_lb hc_K_pos.le
    refine ⟨α, hφPos_re, hgen, hmahl_pow, φPos (α : K), ?_, ?_⟩
    · rw [rootSet_primitiveMinpoly_eq_range_complexEmbedding]
      exact ⟨φPos, rfl⟩
    · intro z hz hne_z0
      rw [rootSet_primitiveMinpoly_eq_range_complexEmbedding] at hz
      obtain ⟨φ, rfl⟩ := hz
      have hne : φ ≠ φPos := fun h ↦ hne_z0 (congrArg (fun f : K →+* ℂ ↦ f (α : K)) h)
      exact (hsmall_norm φ hne).trans hB_le_cK
  refine ⟨c_K, hc_K_pos, ?_⟩
  let Tseq : ℕ → ℝ := fun n ↦ 4 * (d : ℝ) * c + (n : ℝ) * (c + 1)
  have hTseq : ∀ n, 4 * (d : ℝ) * c ≤ Tseq n := fun n ↦ le_add_of_nonneg_right (by positivity)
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

end RealEmbeddingCompanion

end IntegralGenBounds

end Papers.arxiv_2308_05188
