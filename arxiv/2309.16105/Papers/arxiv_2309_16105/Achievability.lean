module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viveck R. Cadambe, Ateet Devulapalli,
   Haewon Jeong, Flavio P. Calmon, "Differentially Private Secure Multiplication: Hiding
   Information in the Rubble of Noise", arXiv:2309.16105 (v1), https://arxiv.org/abs/2309.16105.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2309_16105.Defs
public import Papers.arxiv_2309_16105.SNR
public import Papers.arxiv_2309_16105.LayeredScheme

import Mathlib.Topology.Order.IntermediateValue

/-!
# Achievability: Privacy and Accuracy SNR Bounds and Theorem 2.1

Formalization of the privacy SNR bound (`sec:privacy_analysis`), accuracy SNR bound
(`sec:accuracy`), and Theorem 2.1 (`thm:main_achievability`) for `arXiv:2309.16105v1`
under standard Lean axioms.

## Source correspondence

* `model.tex`: Theorem 2.1 (`thm:main_achievability`).
* `achievable.tex`: Sections 3.2 and 3.3.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology Papers.arxiv_2309_16105

namespace Papers.arxiv_2309_16105

/-! ### 4. Privacy & Accuracy SNR Bounds and Theorem 2.1 (`thm:main_achievability`) -/

section SNRAnalysis

lemma mmseQuad_ge_of_quad_ge {ι : Type*} [Fintype ι] {ν : ι → ℝ}
    {K₂ : Matrix ι ι ℝ} {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (hbound : ∀ w : ι → ℝ, s * (w ⬝ᵥ ν) ^ 2 ≤ w ⬝ᵥ (K₂ *ᵥ w)) :
    η / (1 + η / s) ≤ mmseQuad ν K₂ η := by
  rw [mmseQuad_def]; refine le_csInf ⟨η, ⟨0, by simp⟩⟩ ?_
  rintro v ⟨w, rfl⟩; have hq := hbound w; set l := w ⬝ᵥ ν
  have hsq : 0 ≤ ((η + s) * l - η) ^ 2 / (η + s) := div_nonneg (sq_nonneg _) (by linarith)
  have hid : (l - 1) ^ 2 * η + s * l ^ 2 - η / (1 + η / s) = ((η + s) * l - η) ^ 2 / (η + s) := by
    have h1 : 1 + η / s ≠ 0 := by positivity
    have h2 : η + s ≠ 0 := by linarith
    field_simp [hs.ne', h1, h2]; ring
  linarith

private lemma accSNR_nonneg_of_posDef {N : ℕ} {C : CodingScheme N} {η : ℝ}
    (hPos : (C.accNoiseCov η).PosDef) : 0 ≤ C.accSNR η := by
  have hK1 : C.accFullCov η = C.accNoiseCov η +
      η ^ 2 • Matrix.vecMulVec (fun i ↦ C.a i * C.b i) (fun i ↦ C.a i * C.b i) := by
    ext i j; simp [Matrix.vecMulVec_apply, add_comm]
  rw [CodingScheme.accSNR_def, hK1, snr_posDef_eq hPos]
  exact mul_nonneg (sq_nonneg η) (hPos.inv.posSemidef.dotProduct_mulVec_nonneg _)

lemma privSNRA_eq_snr {N : ℕ} (C : CodingScheme N) (T : Finset (Fin N)) (η : ℝ) :
    C.privSNRA T η = (C.subNoiseCovR T + η • Matrix.vecMulVec (fun i : T ↦ C.a i.1)
      (fun i : T ↦ C.a i.1)).det / (C.subNoiseCovR T).det - 1 := by
  rw [CodingScheme.privSNRA_def, add_comm]; congr 3
  ext i j; simp [Matrix.vecMulVec_apply]

lemma privSNRB_eq_privSNRA_of_symm {N : ℕ} {C : CodingScheme N}
    (hμ : C.μS = C.μR) (hab : C.b = C.a) (T : Finset (Fin N)) (η : ℝ) :
    C.privSNRB T η = C.privSNRA T η := by
  rw [CodingScheme.privSNRA_def, CodingScheme.privSNRB_def]
  have hK : C.subNoiseCovS T = C.subNoiseCovR T := by ext i j; simp [hμ]
  have hS : C.subSigCovB T η = C.subSigCovA T η := by ext i j; simp [hab]
  rw [hK, hS]

lemma exists_finset_card_with_t {N t : ℕ} (ht : 0 < t) (htN : t < N) :
    ∃ T : Finset (Fin N), T.card = t ∧ (⟨t, htN⟩ : Fin N) ∈ T := by
  let emb : Fin (t - 1) ↪ Fin N := ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦
    Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hnt : (⟨t, htN⟩ : Fin N) ∉ Finset.univ.map emb := fun hm ↦ by
    rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩
    have hval : j.1 = t := congrArg Fin.val hj
    omega
  refine ⟨insert ⟨t, htN⟩ (Finset.univ.map emb), ?_, Finset.mem_insert_self _ _⟩
  rw [Finset.card_insert_of_notMem hnt, Finset.card_map, Finset.card_fin]; omega

/-- Explicit privacy SNR lower bound `η / x² ≤ privSNR` for `layeredScheme`
(`achievable.tex:80-120`). -/
lemma layeredScheme_privSNR_ge {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {x α₁ α₂ η : ℝ} (hx : 0 < x) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hη : 0 < η)
    {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁)
    (hZero : ∫ y, y ∂μ₁ = 0) (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) :
    η / x ^ 2 ≤ (layeredScheme N t x α₁ α₂ μ₁).privSNR t η := by
  let C := layeredScheme N t x α₁ α₂ μ₁
  obtain ⟨T, hT, hmem⟩ := exists_finset_card_with_t ht htN
  have hPos := layeredScheme_posDef_subNoiseCovR ht htN hx hα₁ hα₂ hMem hZero hSq hT
  let aT : T → ℝ := fun i ↦ C.a i.1
  let w : T → ℝ := fun i ↦ if i.1 = ⟨t, htN⟩ then η / (η + x ^ 2) else 0
  have hwa : w ⬝ᵥ aT = η / (η + x ^ 2) := by
    simp only [dotProduct, w, aT]; rw [Finset.sum_eq_single ⟨⟨t, htN⟩, hmem⟩]
    · simp [C]
    · intro i _ hne; simp [show i.1 ≠ ⟨t, htN⟩ from fun h ↦ hne (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hwK : w ⬝ᵥ (C.subNoiseCovR T *ᵥ w) = (η / (η + x ^ 2)) ^ 2 * x ^ 2 := by
    rw [subNoiseCovR_quad_eq hMem hZero hSq T w, Finset.sum_eq_single ⟨0, lt_trans ht htN⟩]
    · rw [Finset.sum_eq_single ⟨⟨t, htN⟩, hmem⟩]
      · simp only [w, ↓reduceIte]
        rw [layeredMatrix_apply_eq x α₁ α₂ (i := ⟨t, htN⟩) rfl]; simp; ring
      · intro i _ hne; simp [w, show i.1 ≠ ⟨t, htN⟩ from fun h ↦ hne (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk0
      have hk0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have h0 : ∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 k = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
        by_cases hit : i.1 = ⟨t, htN⟩
        · rw [hit, layeredMatrix_apply_eq x α₁ α₂ (i := ⟨t, htN⟩) rfl]; simp [hk0']
        · simp [w, hit]
      rw [h0, zero_pow two_ne_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmm_le : mmseQuad aT (C.subNoiseCovR T) η ≤ η / (1 + η / x ^ 2) := by
    have h1 := mmseQuad_le aT hη.le hPos.posSemidef w; rw [hwa, hwK] at h1
    have hid : (η / (η + x ^ 2) - 1) ^ 2 * η + (η / (η + x ^ 2)) ^ 2 * x ^ 2 =
        η / (1 + η / x ^ 2) := by
      have hd1 : η + x ^ 2 ≠ 0 := by positivity
      have hd2 : 1 + η / x ^ 2 ≠ 0 := by positivity
      field_simp [hx.ne', hd1, hd2]; ring
    linarith
  have hmm_eq := mmseQuad_eq_of_posDef aT hPos hη.le
  dsimp only at hmm_eq; rw [← privSNRA_eq_snr] at hmm_eq; rw [hmm_eq] at hmm_le
  have hsnr_nn : 0 ≤ C.privSNRA T η := by
    rw [privSNRA_eq_snr, snr_posDef_eq hPos aT]
    exact mul_nonneg hη.le (hPos.inv.posSemidef.dotProduct_mulVec_nonneg aT)
  have hle_T : η / x ^ 2 ≤ C.privSNRA T η := by
    have h1 := (div_le_div_iff₀ (by positivity : 0 < 1 + C.privSNRA T η)
      (by positivity : 0 < 1 + η / x ^ 2)).mp hmm_le
    nlinarith [hη]
  rw [CodingScheme.privSNR_def]
  have hbdd : BddAbove { r : ℝ | ∃ S : Finset (Fin N), S.card = t ∧
      r = max (C.privSNRA S η) (C.privSNRB S η) } :=
    (Finset.univ.image fun S : Finset (Fin N) ↦
      max (C.privSNRA S η) (C.privSNRB S η)).bddAbove.mono
      (by rintro r ⟨S, _, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ S))
  exact le_trans hle_T (le_trans (le_max_left _ _) (le_csSup hbdd ⟨T, hT, rfl⟩))

/-- Explicit uniform upper bound on `privSNR` of `layeredScheme` (`achievable.tex:85-121`). -/
theorem layeredScheme_privSNR_le_explicit {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {x α₁ α₂ η ρ : ℝ} (hx : 0 < x) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hη : 0 < η) (hρ : 0 < ρ)
    (hG : ∀ (k : Fin t) (v : Fin (t - 1) → ℝ),
      ρ ^ 2 * ∑ j : Fin (t - 1), (v j) ^ 2 ≤
        ∑ r : Fin (t - 1), ((vandermondeG_sub ht k) *ᵥ v) r ^ 2)
    {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁)
    (hZero : ∫ y, y ∂μ₁ = 0) (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) :
    (layeredScheme N t x α₁ α₂ μ₁).privSNR t η ≤
      (η / x ^ 2) * (1 + (t : ℝ) / ρ ^ 2 * (α₁ / α₂) ^ 2) := by
  let C := layeredScheme N t x α₁ α₂ μ₁
  let B : ℝ := α₁ ^ 2 + α₂ ^ 2 * ρ ^ 2 / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hB_pos : 0 < B := by positivity
  let s : ℝ := x ^ 2 * (α₂ ^ 2 * ρ ^ 2 / (t : ℝ)) / B
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ x ^ 2 := by
    dsimp only [s, B]; rw [div_le_iff₀ hB_pos]; nlinarith [sq_nonneg x, sq_nonneg α₁]
  have heta_s : η / s = (η / x ^ 2) * (1 + (t : ℝ) / ρ ^ 2 * (α₁ / α₂) ^ 2) := by
    dsimp only [s, B]; field_simp [hx.ne', hα₂.ne', hρ.ne', ht_pos.ne', hB_pos.ne']; ring
  have hT_bound (T : Finset (Fin N)) (hT : T.card = t) : C.privSNRA T η ≤ η / s := by
    have hPos := layeredScheme_posDef_subNoiseCovR ht htN hx hα₁ hα₂ hMem hZero hSq hT
    let aT : T → ℝ := fun i ↦ C.a i.1
    have hquad_le (w : T → ℝ) : s * (w ⬝ᵥ aT) ^ 2 ≤ w ⬝ᵥ (C.subNoiseCovR T *ᵥ w) := by
      rw [subNoiseCovR_quad_eq hMem hZero hSq T w]
      let S₀ : ℝ := ∑ i : T, if i.1.1 < t then w i else 0
      let wt : ℝ := ∑ i : T, if i.1.1 = t then w i else 0
      have hdot : w ⬝ᵥ aT = S₀ + wt := by
        simp only [dotProduct, aT, S₀, wt, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : i.1.1 < t
        · simp [C, h1, h1.le, show i.1.1 ≠ t by omega]
        · by_cases h2 : i.1.1 = t
          · simp [C, h2]
          · simp [C, h1, h2, show ¬ i.1.1 ≤ t by omega]
      have hk0_eq : ∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 ⟨0, lt_trans ht htN⟩ =
          x * (S₀ + wt) + α₁ * S₀ := by
        rw [show x * (S₀ + wt) + α₁ * S₀ = (x + α₁) * S₀ + x * wt by ring]
        dsimp only [S₀, wt]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi1 : i.1.1 < t
        · rw [layeredMatrix_apply_lt x α₁ α₂ hi1]; simp [hi1, show i.1.1 ≠ t by omega]; ring
        · by_cases hi2 : i.1.1 = t
          · rw [layeredMatrix_apply_eq x α₁ α₂ hi2]; simp [hi2]; ring
          · rw [layeredMatrix_apply_gt x α₁ α₂ (by omega)]
            simp [hi1, hi2, show i.1 ≠ ⟨0, lt_trans ht htN⟩ from fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega]
      by_cases hmemt : (⟨t, htN⟩ : Fin N) ∈ T
      · have hcard_lt : (T.filter fun i : Fin N ↦ i.1 < t).card < t := by
          have hle := Finset.card_le_card (show T.filter (fun i : Fin N ↦ i.1 < t) ⊆
              T.erase ⟨t, htN⟩ from fun i hi ↦ by
                rcases Finset.mem_filter.mp hi with ⟨hiT, hilt⟩
                exact Finset.mem_erase.mpr ⟨fun h ↦ by
                  have := congrArg Fin.val h; dsimp at this; omega, hiT⟩)
          rw [Finset.card_erase_of_mem hmemt, hT] at hle; omega
        obtain ⟨k₀, hk₀⟩ := exists_missing_lt_of_card_lt htN hcard_lt
        let u : Fin (t - 1) → ℝ := fun j ↦
          if hmem : (⟨(colSkip ht k₀ j).1, lt_trans (colSkip ht k₀ j).2 htN⟩ : Fin N) ∈ T then
            w ⟨⟨(colSkip ht k₀ j).1, lt_trans (colSkip ht k₀ j).2 htN⟩, hmem⟩ else 0
        have hcs : S₀ ^ 2 ≤ (t : ℝ) * ∑ j : Fin (t - 1), (u j) ^ 2 := by
          rw [show S₀ = ∑ j : Fin (t - 1), u j by
            simpa [S₀, u] using sum_sub_lt_eq_colSkip ht htN hk₀ w (fun _ ↦ 1)]
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (t - 1)))
            (fun _ ↦ (1 : ℝ)) u
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le t 1))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hmid_eq (r : Fin (t - 1)) :
            ∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 ⟨r.1 + 1, by omega⟩ =
              α₂ * ((vandermondeG_sub ht k₀) *ᵥ u) r := by
          rw [sum_T_layeredMatrix_mid htN x α₁ α₂ T w r,
            sum_sub_lt_eq_colSkip ht htN hk₀ w (fun j ↦ vandermondeG t r j)]
          congr 1; simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp [vandermondeG_sub_apply, vandermondeG_apply, u, mul_comm]
        let f_k : Fin N → ℝ := fun k ↦ (∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 k) ^ 2
        let emb_m : Fin (t - 1) ↪ Fin N := ⟨fun r ↦ ⟨r.1 + 1, by omega⟩, fun _ _ h ↦
          Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
        have h0_nm : (⟨0, lt_trans ht htN⟩ : Fin N) ∉ Finset.univ.map emb_m := fun hm ↦ by
          rcases Finset.mem_map.mp hm with ⟨r, _, hr⟩
          have := congrArg Fin.val hr; simp [emb_m] at this
        have hsub_le : f_k ⟨0, lt_trans ht htN⟩ + ∑ r : Fin (t - 1), f_k (emb_m r) ≤
            ∑ k : Fin N, f_k k := by
          rw [← Finset.sum_map Finset.univ emb_m, ← Finset.sum_insert h0_nm]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        have hmid_sum : α₂ ^ 2 * ρ ^ 2 / (t : ℝ) * S₀ ^ 2 ≤ ∑ r : Fin (t - 1), f_k (emb_m r) := by
          have hrew : ∑ r : Fin (t - 1), f_k (emb_m r) =
              α₂ ^ 2 * ∑ r : Fin (t - 1), ((vandermondeG_sub ht k₀) *ᵥ u) r ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            change (∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 ⟨r.1 + 1, by omega⟩) ^ 2 = _
            rw [hmid_eq r]; ring
          rw [hrew]
          have h2 := mul_le_mul_of_nonneg_left (hG k₀ u) (sq_nonneg α₂)
          have h3 : α₂ ^ 2 * ρ ^ 2 / (t : ℝ) * S₀ ^ 2 ≤
              α₂ ^ 2 * (ρ ^ 2 * ∑ j : Fin (t - 1), (u j) ^ 2) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ ht_pos]
            calc α₂ ^ 2 * ρ ^ 2 * S₀ ^ 2
                ≤ α₂ ^ 2 * ρ ^ 2 * ((t : ℝ) * ∑ j : Fin (t - 1), (u j) ^ 2) :=
                  mul_le_mul_of_nonneg_left hcs (by positivity)
              _ = α₂ ^ 2 * (ρ ^ 2 * ∑ j : Fin (t - 1), (u j) ^ 2) * (t : ℝ) := by ring
          linarith
        have hcomp : s * (S₀ + wt) ^ 2 ≤ (x * (S₀ + wt) + α₁ * S₀) ^ 2 +
            α₂ ^ 2 * ρ ^ 2 / (t : ℝ) * S₀ ^ 2 := by
          have hsq : 0 ≤ (B * S₀ + x * α₁ * (S₀ + wt)) ^ 2 / B := div_nonneg (sq_nonneg _) hB_pos.le
          have hid : (x * (S₀ + wt) + α₁ * S₀) ^ 2 + α₂ ^ 2 * ρ ^ 2 / (t : ℝ) * S₀ ^ 2 -
              s * (S₀ + wt) ^ 2 = (B * S₀ + x * α₁ * (S₀ + wt)) ^ 2 / B := by
            dsimp only [s, B]; field_simp [hB_pos.ne', ht_pos.ne']; ring
          linarith
        have hf0 : f_k ⟨0, lt_trans ht htN⟩ = (x * (S₀ + wt) + α₁ * S₀) ^ 2 := by
          dsimp only [f_k]; rw [hk0_eq]
        rw [hdot]; linarith
      · have hwt0 : wt = 0 := Finset.sum_eq_zero fun i _ ↦ by
          simp [show i.1.1 ≠ t from fun h ↦
            hmemt ((Fin.ext h.symm : (⟨t, htN⟩ : Fin N) = i.1) ▸ i.2)]
        have hk0_le : (∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 ⟨0, lt_trans ht htN⟩) ^ 2 ≤
            ∑ k : Fin N, (∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 k) ^ 2 :=
          Finset.single_le_sum
            (f := fun k : Fin N ↦ (∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 k) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
        rw [hk0_eq, hwt0, add_zero] at hk0_le; rw [hdot, hwt0, add_zero]
        have h1 : x ^ 2 * S₀ ^ 2 ≤ (x * S₀ + α₁ * S₀) ^ 2 := by
          rw [show (x * S₀ + α₁ * S₀) ^ 2 = (x + α₁) ^ 2 * S₀ ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg S₀)
        exact le_trans (mul_le_mul_of_nonneg_right hs_le (sq_nonneg S₀)) (le_trans h1 hk0_le)
    have hmm_ge := mmseQuad_ge_of_quad_ge hη hs_pos hquad_le
    have hmm_eq := mmseQuad_eq_of_posDef aT hPos hη.le
    dsimp only at hmm_eq; rw [← privSNRA_eq_snr] at hmm_eq; rw [hmm_eq] at hmm_ge
    have hsnr_nn : 0 ≤ C.privSNRA T η := by
      rw [privSNRA_eq_snr, snr_posDef_eq hPos aT]
      exact mul_nonneg hη.le (hPos.inv.posSemidef.dotProduct_mulVec_nonneg aT)
    have h1 := (div_le_div_iff₀ (by positivity : 0 < 1 + η / s)
      (by positivity : 0 < 1 + C.privSNRA T η)).mp hmm_ge
    nlinarith [hη]
  rw [← heta_s, CodingScheme.privSNR_def]
  obtain ⟨T₀, hT₀, _⟩ := exists_finset_card_with_t ht htN
  refine csSup_le ⟨_, ⟨T₀, hT₀, rfl⟩⟩ ?_
  rintro r ⟨T, hT, rfl⟩
  rw [privSNRB_eq_privSNRA_of_symm (by simp) (by ext i; simp) T η, max_self]
  exact hT_bound T hT

/-- Asymptotic privacy SNR upper bound (`achievable.tex:81`): for large `n`,
`privSNR ≤ η / x² + δ`. -/
theorem layeredScheme_privSNR_le {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {x η δ : ℝ} (hx : 0 < x) (hη : 0 < η) (hδ : 0 < δ) {μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁) (hZero : ∫ y, y ∂μ₁ = 0)
    (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) :
    ∃ n : ℕ, (layeredScheme N t x (seqAlpha1 n) (seqAlpha2 n) μ₁).privSNR t η ≤ η / x ^ 2 + δ := by
  obtain ⟨ρ, hρ, hG⟩ := exists_vandermondeG_sub_lower_bound ht
  have h0 : Tendsto (fun n ↦ (seqAlpha1 n / seqAlpha2 n) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_seqAlpha1_div_seqAlpha2.pow 2
  have htend : Tendsto (fun n ↦ (η / x ^ 2) * (1 + (t : ℝ) / ρ ^ 2 *
      (seqAlpha1 n / seqAlpha2 n) ^ 2)) atTop (𝓝 (η / x ^ 2)) := by
    simpa using (tendsto_const_nhds (x := η / x ^ 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (t : ℝ) / ρ ^ 2)).mul h0))
  obtain ⟨n, hn⟩ :=
    (htend.eventually (Iio_mem_nhds (by linarith : η / x ^ 2 < η / x ^ 2 + δ))).exists
  exact ⟨n, le_trans (layeredScheme_privSNR_le_explicit ht htN hx (seqAlpha1_pos n)
    (seqAlpha2_pos n) hη hρ hG hMem hZero hSq) hn.le⟩

/-- Frobenius norm squared of the quadratic second-layer residual vector
`∑ j, γ_j * g_{m₁, j} * g_{m₂, j}` entering the accuracy SNR bound (`achievable.tex:161-166`). -/
noncomputable def accConstG {t : ℕ} (ht : 0 < t) : ℝ :=
  ∑ m₁ : Fin (t - 1), ∑ m₂ : Fin (t - 1),
    (∑ j : Fin t, vandermondeGamma ht j * vandermondeG t m₁ j * vandermondeG t m₂ j) ^ 2

lemma accConstG_nonneg {t : ℕ} (ht : 0 < t) : 0 ≤ accConstG ht :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma layeredScheme_inv_one_add_accSNR_le {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {x α₁ α₂ η : ℝ} (hx : 0 < x) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hη : 0 < η)
    {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁)
    (hZero : ∫ y, y ∂μ₁ = 0) (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) :
    (1 + (layeredScheme N t x α₁ α₂ μ₁).accSNR η)⁻¹ ≤
      x ^ 4 / (η + x ^ 2) ^ 2 + 2 * α₁ * η * x ^ 3 / (η + x ^ 2) ^ 3 +
        α₁ ^ 2 * x ^ 2 / (η + x ^ 2) ^ 2 +
        x ^ 2 / (η + x ^ 2) ^ 2 * (α₂ ^ 2 / α₁) ^ 2 * accConstG ht := by
  let C := layeredScheme N t x α₁ α₂ μ₁; let L := layeredMatrix N t x α₁ α₂
  have hPos := layeredScheme_posDef_accNoiseCov ht htN hx hα₁ hα₂ hη hMem hZero hSq
  let s : ℝ := η * (η + 2 * x ^ 2) / (η + x ^ 2) ^ 2
  let d : ℝ := -(η * x) / (η + x ^ 2); let q : ℝ := d / α₁; let p : ℝ := s - q
  let w : Fin N → ℝ := fun i ↦
    if hi : i.1 < t then q * vandermondeGamma ht ⟨i.1, hi⟩ else if i.1 = t then p else 0
  have hw_gt (i : Fin N) (hi : t < i.1) : w i = 0 := by
    simp [w, show ¬ i.1 < t by omega, show i.1 ≠ t by omega]
  have hw_lt (j : Fin t) : w ⟨j.1, lt_trans j.2 htN⟩ = q * vandermondeGamma ht j := by simp [w, j.2]
  have hw_t : w ⟨t, htN⟩ = p := by simp [w]
  have ha_lt (j : Fin t) : C.a ⟨j.1, lt_trans j.2 htN⟩ = 1 := by simp [C, j.2.le]
  have ha_t : C.a ⟨t, htN⟩ = 1 := by simp [C]
  have hL_t0 : L ⟨t, htN⟩ ⟨0, lt_trans ht htN⟩ = x := by
    dsimp only [L]; rw [layeredMatrix_apply_eq (N := N) (t := t) x α₁ α₂ (i := ⟨t, htN⟩) rfl]; simp
  have hL_tm (m : Fin (t - 1)) :
      L ⟨t, htN⟩ ⟨m.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m.2) htN⟩ = 0 := by
    have h := layeredMatrix_apply_eq (N := N) (t := t) x α₁ α₂
      (i := ⟨t, htN⟩) (k := ⟨m.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m.2) htN⟩) rfl
    simpa [L] using h
  let ν : Fin N → ℝ := fun i ↦ C.a i * C.b i
  have hwa : w ⬝ᵥ ν = s := by
    have hba : C.b = C.a := funext fun i ↦ by simp [C]
    dsimp only [dotProduct, ν]; rw [hba]
    rw [sum_finN_le_t htN (fun i hi ↦ by rw [hw_gt i hi, zero_mul])]
    simp only [hw_lt, hw_t, ha_lt, ha_t, mul_one, ← Finset.mul_sum, sum_vandermondeGamma ht]
    dsimp only [p]; ring
  have hlin_ge (k : Fin N) (hk : t ≤ k.1) : ∑ i : Fin N, w i * C.a i * L i k = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i.1 ≤ t
      · dsimp only [L]; rw [layeredMatrix_le_ge ht x α₁ α₂ hi hk, mul_zero]
      · rw [hw_gt i (by omega)]; ring
  have hsum1 : ∑ k : Fin N, (∑ i : Fin N, w i * C.a i * L i k) ^ 2 = (s * x + d) ^ 2 := by
    rw [sum_finN_zero_mid ht htN (fun k hk ↦ by rw [hlin_ge k hk, zero_pow two_ne_zero])]
    have h0 : ∑ i : Fin N, w i * C.a i * L i ⟨0, lt_trans ht htN⟩ = s * x + d := by
      rw [sum_finN_le_t htN (fun i hi ↦ by rw [hw_gt i hi]; ring)]
      simp only [hw_lt, hw_t, ha_lt, ha_t, mul_one, hL_t0]
      simp only [L, layeredMatrix_lt_zero ht htN]
      have h1 : ∑ j : Fin t, q * vandermondeGamma ht j * (x + α₁) = q * (x + α₁) := by
        rw [show ∑ j : Fin t, q * vandermondeGamma ht j * (x + α₁) =
            (q * (x + α₁)) * ∑ j : Fin t, vandermondeGamma ht j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          sum_vandermondeGamma ht, mul_one]
      rw [h1]; dsimp only [p, q]; field_simp [hα₁.ne']; ring
    have hm (m : Fin (t - 1)) :
        ∑ i : Fin N, w i * C.a i * L i ⟨m.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m.2) htN⟩ = 0 := by
      rw [sum_finN_le_t htN (fun i hi ↦ by rw [hw_gt i hi]; ring)]
      simp only [hw_lt, hw_t, ha_lt, ha_t, mul_one, hL_tm, mul_zero, add_zero]
      simp only [L, layeredMatrix_lt_mid htN]
      calc _ = (q * α₂) * ∑ j : Fin t, vandermondeGamma ht j * vandermondeG t m j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [sum_vandermondeGamma_mul_vandermondeG ht m, mul_zero]
    rw [h0, Finset.sum_eq_zero fun m _ ↦ by rw [hm m, zero_pow two_ne_zero], add_zero]
  have hpq_ge {k₁ k₂ : Fin N} (h : t ≤ k₁.1 ∨ t ≤ k₂.1) : ∑ i : Fin N, w i * L i k₁ * L i k₂ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i.1 ≤ t
      · rcases h with h1 | h2
        · dsimp only [L]; rw [layeredMatrix_le_ge ht x α₁ α₂ hi h1]; ring
        · dsimp only [L]; rw [layeredMatrix_le_ge ht x α₁ α₂ hi h2]; ring
      · rw [hw_gt i (by omega)]; ring
  have h0m (m : Fin (t - 1)) :
      ∑ i : Fin N, w i * L i ⟨0, lt_trans ht htN⟩ *
        L i ⟨m.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m.2) htN⟩ = 0 := by
    rw [sum_finN_le_t htN (fun i hi ↦ by rw [hw_gt i hi]; ring)]
    simp only [hw_lt, hw_t, hL_t0, hL_tm, mul_zero, add_zero]
    simp only [L, layeredMatrix_lt_zero ht htN, layeredMatrix_lt_mid htN]
    calc _ = (q * (x + α₁) * α₂) * ∑ j : Fin t, vandermondeGamma ht j * vandermondeG t m j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [sum_vandermondeGamma_mul_vandermondeG ht m, mul_zero]
  have hsum2 : ∑ k₁ : Fin N, ∑ k₂ : Fin N, (∑ i : Fin N, w i * L i k₁ * L i k₂) ^ 2 =
      (s * x ^ 2 + (2 * x + α₁) * d) ^ 2 + (q * α₂ ^ 2) ^ 2 * accConstG ht := by
    rw [sum_finN_zero_mid ht htN (fun k₁ hk₁ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by
      rw [hpq_ge (Or.inl hk₁), zero_pow two_ne_zero])]
    have h0_row : ∑ k₂ : Fin N, (∑ i : Fin N, w i * L i ⟨0, lt_trans ht htN⟩ * L i k₂) ^ 2 =
        (s * x ^ 2 + (2 * x + α₁) * d) ^ 2 := by
      rw [sum_finN_zero_mid ht htN (fun k₂ hk₂ ↦ by rw [hpq_ge (Or.inr hk₂), zero_pow two_ne_zero])]
      have h0m_sum : ∑ m : Fin (t - 1),
          (∑ i : Fin N, w i * L i ⟨0, lt_trans ht htN⟩ *
            L i ⟨m.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m.2) htN⟩) ^ 2 = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [h0m m, zero_pow two_ne_zero]
      rw [h0m_sum, add_zero]; congr 1
      rw [sum_finN_le_t htN (fun i hi ↦ by rw [hw_gt i hi]; ring)]
      simp only [hw_lt, hw_t, hL_t0]
      simp only [L, layeredMatrix_lt_zero ht htN]
      have h1 : ∑ j : Fin t, q * vandermondeGamma ht j * (x + α₁) * (x + α₁) =
          q * (x + α₁) ^ 2 := by
        rw [show ∑ j : Fin t, q * vandermondeGamma ht j * (x + α₁) * (x + α₁) =
            (q * (x + α₁) ^ 2) * ∑ j : Fin t, vandermondeGamma ht j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          sum_vandermondeGamma ht, mul_one]
      rw [h1]; dsimp only [p, q]; field_simp [hα₁.ne']; ring
    have hm_row (m₁ : Fin (t - 1)) :
        ∑ k₂ : Fin N,
          (∑ i : Fin N, w i * L i ⟨m₁.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₁.2) htN⟩ *
            L i k₂) ^ 2 =
          (q * α₂ ^ 2) ^ 2 * ∑ m₂ : Fin (t - 1),
            (∑ j : Fin t, vandermondeGamma ht j *
              vandermondeG t m₁ j * vandermondeG t m₂ j) ^ 2 := by
      rw [sum_finN_zero_mid ht htN (fun k₂ hk₂ ↦ by rw [hpq_ge (Or.inr hk₂), zero_pow two_ne_zero])]
      have hm0 : ∑ i : Fin N, w i * L i ⟨m₁.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₁.2) htN⟩ *
          L i ⟨0, lt_trans ht htN⟩ = 0 := by
        rw [show ∑ i : Fin N, w i * L i ⟨m₁.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₁.2) htN⟩ *
              L i ⟨0, lt_trans ht htN⟩ =
            ∑ i : Fin N, w i * L i ⟨0, lt_trans ht htN⟩ *
              L i ⟨m₁.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₁.2) htN⟩ from
          Finset.sum_congr rfl fun _ _ ↦ by ring, h0m m₁]
      rw [hm0, zero_pow two_ne_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      have hmm : ∑ i : Fin N, w i * L i ⟨m₁.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₁.2) htN⟩ *
          L i ⟨m₂.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₂.2) htN⟩ =
          (q * α₂ ^ 2) * ∑ j : Fin t,
            vandermondeGamma ht j * vandermondeG t m₁ j * vandermondeG t m₂ j := by
        rw [sum_finN_le_t htN (fun i hi ↦ by rw [hw_gt i hi]; ring)]
        simp only [hw_lt, hw_t, hL_tm, mul_zero, add_zero]
        simp only [L, layeredMatrix_lt_mid htN]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmm, mul_pow]
    rw [h0_row]; simp_rw [hm_row]; rw [← Finset.mul_sum]; rfl
  have hmm_le := mmseQuad_le ν (sq_nonneg η) hPos.posSemidef w
  have hmm_eq := mmseQuad_eq_of_posDef ν hPos (sq_nonneg η); dsimp only at hmm_eq
  have hK1 : C.accFullCov η = C.accNoiseCov η + η ^ 2 • Matrix.vecMulVec ν ν := by
    ext i j; simp [ν, Matrix.vecMulVec_apply, add_comm]
  rw [← hK1, ← CodingScheme.accSNR_def] at hmm_eq
  rw [hmm_eq, hwa, accNoiseCov_quad_eq hMem hZero hSq w, hsum1, hsum2] at hmm_le
  have hden : η + x ^ 2 ≠ 0 := by positivity
  have hid : (s - 1) ^ 2 * η ^ 2 + (2 * η * (s * x + d) ^ 2 +
      ((s * x ^ 2 + (2 * x + α₁) * d) ^ 2 + (q * α₂ ^ 2) ^ 2 * accConstG ht)) =
      η ^ 2 * (x ^ 4 / (η + x ^ 2) ^ 2 + 2 * α₁ * η * x ^ 3 / (η + x ^ 2) ^ 3 +
        α₁ ^ 2 * x ^ 2 / (η + x ^ 2) ^ 2 +
        x ^ 2 / (η + x ^ 2) ^ 2 * (α₂ ^ 2 / α₁) ^ 2 * accConstG ht) := by
    dsimp only [s, d, q]; field_simp [hden, hα₁.ne']; ring
  rw [hid, div_eq_mul_inv] at hmm_le
  exact le_of_mul_le_mul_left hmm_le (sq_pos_of_pos hη)

/-- Asymptotic accuracy SNR lower bound (`achievable.tex:134,170`): for large `n`,
`1 + accSNR ≥ ((x² + η) / x²)² - δ`. -/
theorem layeredScheme_accSNR_ge {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {x η δ : ℝ} (hx : 0 < x) (hη : 0 < η) (hδ : 0 < δ) {μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁) (hZero : ∫ y, y ∂μ₁ = 0)
    (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) :
    ∃ n : ℕ, ((x ^ 2 + η) / x ^ 2) ^ 2 - δ ≤
      1 + (layeredScheme N t x (seqAlpha1 n) (seqAlpha2 n) μ₁).accSNR η := by
  let L : ℝ := ((x ^ 2 + η) / x ^ 2) ^ 2
  have hL_pos : 0 < L := by positivity
  have hinv_L : x ^ 4 / (η + x ^ 2) ^ 2 = L⁻¹ := by
    dsimp only [L]; field_simp [hx.ne', (by positivity : η + x ^ 2 ≠ 0)]; ring
  let rhs : ℕ → ℝ := fun n ↦
    x ^ 4 / (η + x ^ 2) ^ 2 + 2 * seqAlpha1 n * η * x ^ 3 / (η + x ^ 2) ^ 3 +
      seqAlpha1 n ^ 2 * x ^ 2 / (η + x ^ 2) ^ 2 +
      x ^ 2 / (η + x ^ 2) ^ 2 * (seqAlpha2 n ^ 2 / seqAlpha1 n) ^ 2 * accConstG ht
  have hrhs_tend : Tendsto rhs atTop (𝓝 L⁻¹) := by
    have h1 : Tendsto (fun n ↦ 2 * seqAlpha1 n * η * x ^ 3 / (η + x ^ 2) ^ 3) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds.mul tendsto_seqAlpha1).mul tendsto_const_nhds).mul
        tendsto_const_nhds).div_const _
    have h2 : Tendsto (fun n ↦ seqAlpha1 n ^ 2 * x ^ 2 / (η + x ^ 2) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_seqAlpha1.pow 2).mul tendsto_const_nhds).div_const _
    have h3 : Tendsto (fun n ↦ x ^ 2 / (η + x ^ 2) ^ 2 *
        (seqAlpha2 n ^ 2 / seqAlpha1 n) ^ 2 * accConstG ht) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul (tendsto_seqAlpha2_sq_div_seqAlpha1.pow 2)).mul
        tendsto_const_nhds)
    simpa [rhs, hinv_L] using ((tendsto_const_nhds (x := L⁻¹)).add h1).add h2 |>.add h3
  have hinv_tend : Tendsto (fun n ↦ (rhs n)⁻¹) atTop (𝓝 L) := by
    simpa [inv_inv] using hrhs_tend.inv₀ (inv_ne_zero hL_pos.ne')
  obtain ⟨n, hn⟩ := (hinv_tend.eventually (Ioi_mem_nhds (by linarith : L - δ < L))).exists
  refine ⟨n, ?_⟩
  have hle := layeredScheme_inv_one_add_accSNR_le ht htN hx (seqAlpha1_pos n) (seqAlpha2_pos n)
    hη hMem hZero hSq
  have hacc_nn := accSNR_nonneg_of_posDef (layeredScheme_posDef_accNoiseCov ht htN hx
    (seqAlpha1_pos n) (seqAlpha2_pos n) hη hMem hZero hSq)
  have hinv_pos : 0 < (1 + (layeredScheme N t x (seqAlpha1 n) (seqAlpha2 n) μ₁).accSNR η)⁻¹ :=
    inv_pos.mpr (by linarith)
  have hge := (inv_le_inv₀ (lt_of_lt_of_le hinv_pos hle) hinv_pos).mpr hle
  rw [inv_inv] at hge; exact le_trans hn.le hge

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ k ∈ s, Continuous (f k)) : Continuous fun x ↦ ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ k ∈ insert a s, f k x) = fun x ↦ f a x + ∑ k ∈ s, f k x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma continuousOn_layeredScheme_privSNR {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {α₁ α₂ η : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ContinuousOn (fun x : ℝ ↦ (layeredScheme N t x α₁ α₂ unitLaplace).privSNR t η)
      (Set.Ioi 0) := by
  have hL_cont (i k : Fin N) : Continuous (fun x : ℝ ↦ layeredMatrix N t x α₁ α₂ i k) := by
    by_cases hi1 : i.1 < t
    · have heq : (fun x : ℝ ↦ layeredMatrix N t x α₁ α₂ i k) =
          if k.1 = 0 then fun x ↦ x + α₁
          else if hk : 1 ≤ k.1 ∧ k.1 < t then
            fun _ ↦ α₂ * vandermondeG t ⟨k.1 - 1, by omega⟩ ⟨i.1, hi1⟩
          else fun _ ↦ 0 := funext fun x ↦ by
        rw [layeredMatrix_apply_lt (N := N) (t := t) x α₁ α₂ hi1]; split_ifs <;> rfl
      rw [heq]; split_ifs
      · exact continuous_id.add continuous_const
      · exact continuous_const
      · exact continuous_const
    · by_cases hi2 : i.1 = t
      · have heq : (fun x : ℝ ↦ layeredMatrix N t x α₁ α₂ i k) =
            if k.1 = 0 then id else fun _ ↦ 0 := funext fun x ↦ by
          rw [layeredMatrix_apply_eq (N := N) (t := t) x α₁ α₂ hi2]; split_ifs <;> rfl
        rw [heq]; split_ifs; exacts [continuous_id, continuous_const]
      · have heq : (fun x : ℝ ↦ layeredMatrix N t x α₁ α₂ i k) = fun _ ↦ if i = k then 1 else 0 :=
          funext fun x ↦ layeredMatrix_apply_gt (N := N) (t := t) x α₁ α₂ (by omega)
        rw [heq]; exact continuous_const
  have hT_cont (T : Finset (Fin N)) (hT : T.card = t) :
      ContinuousOn (fun x : ℝ ↦ (layeredScheme N t x α₁ α₂ unitLaplace).privSNRA T η)
        (Set.Ioi 0) := by
    have hK_cont :
        Continuous (fun x : ℝ ↦ (layeredScheme N t x α₁ α₂ unitLaplace).subNoiseCovR T) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      have heq : (fun x : ℝ ↦ (layeredScheme N t x α₁ α₂ unitLaplace).subNoiseCovR T i j) =
          fun x ↦ ∑ k : Fin N,
            layeredMatrix N t x α₁ α₂ i.1 k * layeredMatrix N t x α₁ α₂ j.1 k := by
        ext x
        rw [CodingScheme.subNoiseCovR_apply, layeredScheme_noiseCovR_eq memLp_id_unitLaplace
          integral_id_unitLaplace integral_sq_unitLaplace, Matrix.mul_apply]; rfl
      rw [heq]
      exact continuous_finset_sum_real Finset.univ fun k _ ↦ (hL_cont i.1 k).mul (hL_cont j.1 k)
    have hsig_eq : (fun x : ℝ ↦ (layeredScheme N t x α₁ α₂ unitLaplace).subSigCovA T η) =
        fun _ ↦ η • Matrix.vecMulVec (fun i : T ↦ if i.1.1 ≤ t then (1 : ℝ) else 0)
          (fun i : T ↦ if i.1.1 ≤ t then (1 : ℝ) else 0) := funext fun _ ↦ by
      ext i j; simp [Matrix.vecMulVec_apply]
    have hA_cont : Continuous (fun x : ℝ ↦
        (layeredScheme N t x α₁ α₂ unitLaplace).subSigCovA T η +
          (layeredScheme N t x α₁ α₂ unitLaplace).subNoiseCovR T) := by
      have hc :
          Continuous (fun x : ℝ ↦ (layeredScheme N t x α₁ α₂ unitLaplace).subSigCovA T η) := by
        rw [hsig_eq]; exact continuous_const
      exact hc.add hK_cont
    have heq : (fun x : ℝ ↦ (layeredScheme N t x α₁ α₂ unitLaplace).privSNRA T η) =
        fun x ↦ ((layeredScheme N t x α₁ α₂ unitLaplace).subSigCovA T η +
          (layeredScheme N t x α₁ α₂ unitLaplace).subNoiseCovR T).det /
          ((layeredScheme N t x α₁ α₂ unitLaplace).subNoiseCovR T).det - 1 :=
      funext fun x ↦ CodingScheme.privSNRA_def _ T η
    rw [heq]
    exact ((Continuous.matrix_det hA_cont).continuousOn.div
      (Continuous.matrix_det hK_cont).continuousOn fun x hx ↦
        (layeredScheme_posDef_subNoiseCovR ht htN hx hα₁ hα₂ memLp_id_unitLaplace
          integral_id_unitLaplace integral_sq_unitLaplace hT).det_pos.ne').sub continuousOn_const
  obtain ⟨T₀, hT₀, _⟩ := exists_finset_card_with_t ht htN
  let S : Finset { T : Finset (Fin N) // T.card = t } := Finset.univ
  have hS_ne : S.Nonempty := ⟨⟨T₀, hT₀⟩, Finset.mem_univ _⟩
  have hsup_eq : (fun x : ℝ ↦ (layeredScheme N t x α₁ α₂ unitLaplace).privSNR t η) =
      S.sup' hS_ne fun T (x : ℝ) ↦ (layeredScheme N t x α₁ α₂ unitLaplace).privSNRA T.1 η := by
    ext x; rw [CodingScheme.privSNR_def, Finset.sup'_apply]; apply le_antisymm
    · refine csSup_le ⟨_, ⟨T₀, hT₀, rfl⟩⟩ ?_
      rintro r ⟨T, hT, rfl⟩
      rw [privSNRB_eq_privSNRA_of_symm (by simp) (by ext i; simp) T η, max_self]
      exact Finset.le_sup' (fun T : { T : Finset (Fin N) // T.card = t } ↦
        (layeredScheme N t x α₁ α₂ unitLaplace).privSNRA T.1 η) (Finset.mem_univ ⟨T, hT⟩)
    · have hbdd : BddAbove { r : ℝ | ∃ T : Finset (Fin N), T.card = t ∧
          r = max ((layeredScheme N t x α₁ α₂ unitLaplace).privSNRA T η)
            ((layeredScheme N t x α₁ α₂ unitLaplace).privSNRB T η) } :=
        (S.image fun T ↦ max ((layeredScheme N t x α₁ α₂ unitLaplace).privSNRA T.1 η)
          ((layeredScheme N t x α₁ α₂ unitLaplace).privSNRB T.1 η)).bddAbove.mono
          (by
            rintro r ⟨T, hT, rfl⟩
            exact Finset.mem_image_of_mem _
              (Finset.mem_univ (⟨T, hT⟩ : { T : Finset (Fin N) // T.card = t })))
      exact Finset.sup'_le hS_ne _ fun T _ ↦ le_csSup hbdd ⟨T.1, T.2, by
        rw [privSNRB_eq_privSNRA_of_symm (by simp) (by ext i; simp) T.1 η, max_self]⟩
  rw [hsup_eq]
  have hcont_sup : ∀ (U : Finset { T : Finset (Fin N) // T.card = t }) (hU : U.Nonempty),
      ContinuousOn (U.sup' hU fun T (x : ℝ) ↦
        (layeredScheme N t x α₁ α₂ unitLaplace).privSNRA T.1 η) (Set.Ioi 0) := by
    intro U hU
    induction hU using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hT_cont a.1 a.2
    | cons a s ha hs ih =>
      rw [Finset.sup'_cons hs]
      exact (hT_cont a.1 a.2).sup ih
  exact hcont_sup S hS_ne

/-- **Theorem 2.1 (`thm:main_achievability`, `model.tex:179-183`)**: for `0 < t < N`, `η > 0`,
`snrp > 0`, and `δ > 0`, there exists an `N`-node zero-mean finite-second-moment coding scheme
with positive-definite privacy and accuracy noise covariances, exact `t`-node privacy SNR
`C.privSNR t η = snrp`, and accuracy SNR `C.accSNR η ≥ 2 * snrp + snrp² - δ`. -/
theorem thm_main_achievability {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {η snrp δ : ℝ} (hη : 0 < η) (hsnrp : 0 < snrp) (hδ : 0 < δ) :
    ∃ C : CodingScheme N, C.IsZeroMean ∧ C.HasFiniteSecondMoment ∧
      (∀ T : Finset (Fin N), T.card = t →
        (C.subNoiseCovR T).PosDef ∧ (C.subNoiseCovS T).PosDef) ∧
      (C.accNoiseCov η).PosDef ∧ C.privSNR t η = snrp ∧ 2 * snrp + snrp ^ 2 - δ ≤ C.accSNR η := by
  obtain ⟨ρ, hρ, hG⟩ := exists_vandermondeG_sub_lower_bound ht
  let x₀ : ℝ := Real.sqrt (η / snrp)
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr (div_pos hη hsnrp)
  have hx₀_sq : x₀ ^ 2 = η / snrp := Real.sq_sqrt (div_pos hη hsnrp).le
  let c : ℕ → ℝ := fun n ↦ 1 + (t : ℝ) / ρ ^ 2 * (seqAlpha1 n / seqAlpha2 n) ^ 2
  have hc_ge (n : ℕ) : 1 ≤ c n := by
    dsimp only [c]; linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg t) (sq_nonneg ρ))
      (sq_nonneg (seqAlpha1 n / seqAlpha2 n))]
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ (seqAlpha1 n / seqAlpha2 n) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_seqAlpha1_div_seqAlpha2.pow 2
    simpa [c] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (t : ℝ) / ρ ^ 2)).mul h0)
  let L : ℝ := (1 + snrp) ^ 2
  have hL_pos : 0 < L := by positivity
  have hL_inv : x₀ ^ 4 / (η + x₀ ^ 2) ^ 2 = L⁻¹ := by
    rw [show x₀ ^ 4 = (x₀ ^ 2) ^ 2 by ring, hx₀_sq]; dsimp only [L]
    field_simp [hsnrp.ne', (by positivity : η + η / snrp ≠ 0)]; ring
  let xmax : ℝ := 2 * x₀; have hxmax_pos : 0 < xmax := by positivity
  let err : ℕ → ℝ := fun n ↦
    (x₀ ^ 2 * c n) ^ 2 / (η + x₀ ^ 2 * c n) ^ 2 + 2 * seqAlpha1 n * η * xmax ^ 3 / η ^ 3 +
      seqAlpha1 n ^ 2 * xmax ^ 2 / η ^ 2 +
      xmax ^ 2 / η ^ 2 * (seqAlpha2 n ^ 2 / seqAlpha1 n) ^ 2 * accConstG ht
  have herr_tend : Tendsto err atTop (𝓝 L⁻¹) := by
    have hmain : Tendsto (fun n ↦ (x₀ ^ 2 * c n) ^ 2 / (η + x₀ ^ 2 * c n) ^ 2) atTop (𝓝 L⁻¹) := by
      have ht1 : Tendsto (fun n ↦ x₀ ^ 2 * c n) atTop (𝓝 (x₀ ^ 2)) := by
        simpa using (tendsto_const_nhds (x := x₀ ^ 2)).mul hc_tend
      have ht2 := (ht1.pow 2).div (((tendsto_const_nhds (x := η)).add ht1).pow 2) (by positivity)
      simpa only [Pi.div_def, ← hL_inv, show (x₀ ^ 2) ^ 2 = x₀ ^ 4 by ring] using ht2
    have h1 : Tendsto (fun n ↦ 2 * seqAlpha1 n * η * xmax ^ 3 / η ^ 3) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds.mul tendsto_seqAlpha1).mul tendsto_const_nhds).mul
        tendsto_const_nhds).div_const _
    have h2 : Tendsto (fun n ↦ seqAlpha1 n ^ 2 * xmax ^ 2 / η ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_seqAlpha1.pow 2).mul tendsto_const_nhds).div_const _
    have h3 : Tendsto (fun n ↦ xmax ^ 2 / η ^ 2 *
        (seqAlpha2 n ^ 2 / seqAlpha1 n) ^ 2 * accConstG ht) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul (tendsto_seqAlpha2_sq_div_seqAlpha1.pow 2)).mul
        tendsto_const_nhds)
    simpa [err] using ((hmain.add h1).add h2).add h3
  have hinv_tend : Tendsto (fun n ↦ (err n)⁻¹) atTop (𝓝 L) := by
    simpa [inv_inv] using herr_tend.inv₀ (inv_ne_zero hL_pos.ne')
  obtain ⟨n, hn_acc, hn_c⟩ := ((hinv_tend.eventually (Ioi_mem_nhds (by linarith : L - δ < L))).and
    (hc_tend.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 4)))).exists
  let xhi : ℝ := x₀ * Real.sqrt (c n); have hcn_pos : 0 < c n := by linarith [hc_ge n]
  have hxhi_sq : xhi ^ 2 = x₀ ^ 2 * c n := by
    dsimp only [xhi]; rw [mul_pow, Real.sq_sqrt hcn_pos.le]
  have hx_le : x₀ ≤ xhi := le_mul_of_one_le_right hx₀_pos.le (Real.one_le_sqrt.mpr (hc_ge n))
  have hcont := (continuousOn_layeredScheme_privSNR ht htN (seqAlpha1_pos n) (seqAlpha2_pos n)
    (η := η)).mono fun x (hx : x ∈ Set.Icc x₀ xhi) ↦ lt_of_lt_of_le hx₀_pos hx.1
  have hlow :
      snrp ≤ (layeredScheme N t x₀ (seqAlpha1 n) (seqAlpha2 n) unitLaplace).privSNR t η := by
    have h := layeredScheme_privSNR_ge ht htN hx₀_pos (seqAlpha1_pos n) (seqAlpha2_pos n) hη
      memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace
    rwa [hx₀_sq, div_div_cancel₀ hη.ne'] at h
  have hhigh :
      (layeredScheme N t xhi (seqAlpha1 n) (seqAlpha2 n) unitLaplace).privSNR t η ≤ snrp := by
    have h := layeredScheme_privSNR_le_explicit ht htN (lt_of_lt_of_le hx₀_pos hx_le)
      (seqAlpha1_pos n) (seqAlpha2_pos n) hη hρ hG
      memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace
    have heq : (η / xhi ^ 2) * c n = snrp := by
      rw [hxhi_sq, hx₀_sq]; field_simp [hsnrp.ne', hcn_pos.ne']
    simpa [c, heq] using h
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hx_le hcont ⟨hhigh, hlow⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx_mem.1
  have hx_sq_le : x ^ 2 ≤ x₀ ^ 2 * c n := hxhi_sq ▸ sq_le_sq' (by linarith) hx_mem.2
  have hx_le_max : x ≤ xmax := le_trans hx_mem.2 (by
    have hsq : Real.sqrt (c n) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith [hn_c]
    dsimp only [xhi, xmax]; nlinarith [hx₀_pos, hsq])
  let C := layeredScheme N t x (seqAlpha1 n) (seqAlpha2 n) unitLaplace
  have hAccPos := layeredScheme_posDef_accNoiseCov ht htN hx_pos (seqAlpha1_pos n) (seqAlpha2_pos n)
    hη memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace
  refine ⟨C,
    layeredScheme_isZeroMean memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace,
    layeredScheme_hasFiniteSecondMoment memLp_id_unitLaplace integral_id_unitLaplace
      integral_sq_unitLaplace,
    fun T hT ↦ ⟨layeredScheme_posDef_subNoiseCovR ht htN hx_pos (seqAlpha1_pos n) (seqAlpha2_pos n)
        memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace hT,
      layeredScheme_posDef_subNoiseCovS ht htN hx_pos (seqAlpha1_pos n) (seqAlpha2_pos n)
        memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace hT⟩,
    hAccPos, hx_eq, ?_⟩
  have hinv := layeredScheme_inv_one_add_accSNR_le ht htN hx_pos (seqAlpha1_pos n) (seqAlpha2_pos n)
    hη memLp_id_unitLaplace integral_id_unitLaplace integral_sq_unitLaplace
  have h1_le : x ^ 4 / (η + x ^ 2) ^ 2 ≤ (x₀ ^ 2 * c n) ^ 2 / (η + x₀ ^ 2 * c n) ^ 2 := by
    have ha : x ^ 2 / (η + x ^ 2) ≤ (x₀ ^ 2 * c n) / (η + x₀ ^ 2 * c n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hx_sq_le hη.le, mul_comm (x ^ 2) (x₀ ^ 2 * c n)]
    simpa [div_pow, show (x ^ 2) ^ 2 = x ^ 4 by ring] using
      sq_le_sq' (by linarith [div_nonneg (sq_nonneg x) (by positivity : 0 ≤ η + x ^ 2)]) ha
  have h2_le : 2 * seqAlpha1 n * η * x ^ 3 / (η + x ^ 2) ^ 3 ≤
      2 * seqAlpha1 n * η * xmax ^ 3 / η ^ 3 :=
    div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (seqAlpha1_pos n).le) hη.le)
      (pow_nonneg hxmax_pos.le 3))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx_le_max 3)
        (mul_nonneg (mul_nonneg zero_le_two (seqAlpha1_pos n).le) hη.le))
      (by positivity) (pow_le_pow_left₀ hη.le (by linarith [sq_nonneg x]) 3)
  have h3_le : seqAlpha1 n ^ 2 * x ^ 2 / (η + x ^ 2) ^ 2 ≤ seqAlpha1 n ^ 2 * xmax ^ 2 / η ^ 2 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx_le_max 2)
      (sq_nonneg _)) (by positivity) (pow_le_pow_left₀ hη.le (by linarith [sq_nonneg x]) 2)
  have h4_le : x ^ 2 / (η + x ^ 2) ^ 2 * (seqAlpha2 n ^ 2 / seqAlpha1 n) ^ 2 * accConstG ht ≤
      xmax ^ 2 / η ^ 2 * (seqAlpha2 n ^ 2 / seqAlpha1 n) ^ 2 * accConstG ht :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) (pow_le_pow_left₀ hx_pos.le hx_le_max 2)
        (by positivity) (pow_le_pow_left₀ hη.le (by linarith [sq_nonneg x]) 2))
      (sq_nonneg _)) (accConstG_nonneg ht)
  have herr_le : (1 + C.accSNR η)⁻¹ ≤ err n := by dsimp only [C, err]; linarith
  have hacc_nn : 0 ≤ C.accSNR η := accSNR_nonneg_of_posDef hAccPos
  have hinv_pos : 0 < (1 + C.accSNR η)⁻¹ := inv_pos.mpr (by linarith)
  have hge := (inv_le_inv₀ (lt_of_lt_of_le hinv_pos herr_le) hinv_pos).mpr herr_le
  rw [inv_inv] at hge
  have hL_eq : L = 1 + (2 * snrp + snrp ^ 2) := by dsimp only [L]; ring
  linarith

/-- Helper version of Theorem 2.1 with `C.privSNR t η ≤ snrp`. -/
theorem thm_main_achievability_le {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {η snrp δ : ℝ} (hη : 0 < η) (hsnrp : 0 < snrp) (hδ : 0 < δ) :
    ∃ C : CodingScheme N, C.IsZeroMean ∧ C.HasFiniteSecondMoment ∧
      (∀ T : Finset (Fin N), T.card = t →
        (C.subNoiseCovR T).PosDef ∧ (C.subNoiseCovS T).PosDef) ∧
      (C.accNoiseCov η).PosDef ∧ C.privSNR t η ≤ snrp ∧ 2 * snrp + snrp ^ 2 - δ ≤ C.accSNR η := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := thm_main_achievability ht htN hη hsnrp hδ
  exact ⟨C, h1, h2, h3, h4, le_of_eq h5, h6⟩

end SNRAnalysis


end Papers.arxiv_2309_16105
