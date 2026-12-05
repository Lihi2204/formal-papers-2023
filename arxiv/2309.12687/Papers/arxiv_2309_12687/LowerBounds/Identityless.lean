module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12687.LowerBounds.Common

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Identityless Sample-Complexity Lower Bound (`lemma:lb_indentity-less`)

This module formalizes the information-theoretic sample-complexity lower bound for fixed-confidence
`δ`-PC mode estimation under identityless sampling (`lb_identityless`, `lb_identityless_ennreal`).

## Main declarations

- `lb_identityless`: `E_d[τ_δ] ≥ log (1 / (2.4 * δ)) / g*(p)` for any `δ`-PC identityless
  algorithm with finite expected stopping time.
- `lb_identityless_ennreal`: unconditional `ℝ≥0∞` form without assuming finite expectation.

## Source correspondence

From `revised_identityless.tex` (`arXiv:2309.12687v1`):

- `\label{lemma:lb_indentity-less}`: `lb_identityless`, `lb_identityless_ennreal`.

## Formalization notes

None.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_12687

section IdentitylessLowerBound

private def altIdlessSizes {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K) (M : ℕ)
    (j : Fin K) : ℕ :=
  if j = ⟨0, by omega⟩ then M * (d.sizes ⟨0, by omega⟩ + d.sizes ⟨1, by omega⟩) - 1
  else if j = ⟨1, by omega⟩ then M * (d.sizes ⟨0, by omega⟩ + d.sizes ⟨1, by omega⟩) + 1
  else 2 * M * d.sizes j

private def altIdlessPartition {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K)
    (hd : IsOrdered d) {M : ℕ} (hM : 1 ≤ M) : CommunityPartition K where
  sizes := altIdlessSizes hK d M
  pos j := by
    dsimp only [altIdlessSizes]
    have h0 : 0 < d.sizes ⟨0, by omega⟩ := d.pos _
    have h1 : 0 < d.sizes ⟨1, by omega⟩ := d.pos _
    have hj : 0 < d.sizes j := d.pos j
    split_ifs
    · have hsum2 : 2 ≤ d.sizes ⟨0, by omega⟩ + d.sizes ⟨1, by omega⟩ := by omega
      have hmul2 : 2 ≤ M * (d.sizes ⟨0, by omega⟩ + d.sizes ⟨1, by omega⟩) :=
        le_trans (by omega : 2 ≤ 1 * 2) (Nat.mul_le_mul hM hsum2)
      omega
    · omega
    · exact Nat.mul_pos (Nat.mul_pos two_pos hM) hj
  mode := ⟨1, by omega⟩
  mode_strict j hj := by
    have h01_ne : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hrhs : altIdlessSizes hK d M ⟨1, by omega⟩ =
        M * (d.sizes ⟨0, by omega⟩ + d.sizes ⟨1, by omega⟩) + 1 := by
      simp [altIdlessSizes, h01_ne.symm]
    rw [hrhs]
    dsimp only [altIdlessSizes]
    by_cases hj0 : j = ⟨0, by omega⟩
    · simp only [hj0, ↓reduceIte]
      have h0 : 0 < d.sizes ⟨0, by omega⟩ := d.pos _
      have h1 : 0 < d.sizes ⟨1, by omega⟩ := d.pos _
      have hsum2 : 2 ≤ d.sizes ⟨0, by omega⟩ + d.sizes ⟨1, by omega⟩ := by omega
      have hmul2 : 1 ≤ M * (d.sizes ⟨0, by omega⟩ + d.sizes ⟨1, by omega⟩) :=
        le_trans (by omega : 1 ≤ 1 * 2) (Nat.mul_le_mul hM hsum2)
      omega
    · simp only [hj0, hj, ↓reduceIte]
      have hj_val : j.val ≠ 0 := fun hval ↦ hj0 (Fin.ext hval)
      have hj_le : d.sizes j ≤ d.sizes ⟨1, by omega⟩ := hd.sizes_le_one hK hj_val
      have hlt : d.sizes ⟨1, by omega⟩ < d.sizes ⟨0, by omega⟩ := hd.sizes_one_lt_zero hK
      have hmul : 2 * d.sizes j < d.sizes ⟨0, by omega⟩ + d.sizes ⟨1, by omega⟩ := by omega
      have hrew : 2 * M * d.sizes j = M * (2 * d.sizes j) := by ring
      rw [hrew]
      exact Nat.lt_succ_of_lt (Nat.mul_lt_mul_of_pos_left hmul hM)

private lemma altIdlessPartition_totalSize {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K)
    (hd : IsOrdered d) {M : ℕ} (hM : 1 ≤ M) :
    (altIdlessPartition hK d hd hM).totalSize = 2 * M * d.totalSize := by
  let i0 : Fin K := ⟨0, by omega⟩
  let i1 : Fin K := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
  have h0_pos : 0 < d.sizes i0 := d.pos i0
  have h1_pos : 0 < d.sizes i1 := d.pos i1
  set s := d.sizes i0 + d.sizes i1
  have hs2 : 2 ≤ s := by omega
  have hsum_ge : 1 ≤ M * s := le_trans (by omega : 1 ≤ 1 * 2) (Nat.mul_le_mul hM hs2)
  have halt_sum : (altIdlessPartition hK d hd hM).totalSize =
      (M * s - 1) + (M * s + 1) +
        ∑ j ∈ (Finset.univ.erase i0).erase i1, 2 * M * d.sizes j := by
    rw [CommunityPartition.totalSize_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ hmem1]
    dsimp only [altIdlessPartition]
    have hi0_val : altIdlessSizes hK d M i0 = M * s - 1 := by
      simp [altIdlessSizes, i0, i1, s]
    have hi1_val : altIdlessSizes hK d M i1 = M * s + 1 := by
      simp [altIdlessSizes, i0, i1, h01.symm, s]
    change altIdlessSizes hK d M i0 + (altIdlessSizes hK d M i1 +
      ∑ j ∈ (Finset.univ.erase i0).erase i1, altIdlessSizes hK d M j) = _
    rw [hi0_val, hi1_val]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, altIdlessSizes hK d M j =
        ∑ j ∈ (Finset.univ.erase i0).erase i1, 2 * M * d.sizes j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj1' : j ≠ ⟨1, by omega⟩ := hj1
      have hj0' : j ≠ ⟨0, by omega⟩ := hj0
      dsimp only [altIdlessSizes]
      simp only [hj0', hj1', ↓reduceIte]
    rw [hrest]; ring
  have hd_sum : 2 * M * d.totalSize =
      2 * M * d.sizes i0 + 2 * M * d.sizes i1 +
        ∑ j ∈ (Finset.univ.erase i0).erase i1, 2 * M * d.sizes j := by
    rw [CommunityPartition.totalSize_def, Finset.mul_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ hmem1]
    ring
  have hcancel : (M * s - 1) + (M * s + 1) = 2 * M * s := by rw [mul_assoc]; omega
  have h2s : 2 * M * d.sizes i0 + 2 * M * d.sizes i1 = 2 * M * s := by
    simp only [s]; ring
  rw [halt_sum, hd_sum, hcancel, h2s]

private lemma altIdlessPartition_prob {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K)
    (hd : IsOrdered d) {M : ℕ} (hM : 1 ≤ M) :
    let d' := altIdlessPartition hK d hd hM
    let p₀ := d.prob ⟨0, by omega⟩
    let p₁ := d.prob ⟨1, by omega⟩
    d'.prob ⟨0, by omega⟩ = (p₀ + p₁) / 2 - 1 / (2 * (M : ℝ) * (d.totalSize : ℝ)) ∧
      d'.prob ⟨1, by omega⟩ = (p₀ + p₁) / 2 + 1 / (2 * (M : ℝ) * (d.totalSize : ℝ)) ∧
      ∀ j : Fin K, j ≠ ⟨0, by omega⟩ → j ≠ ⟨1, by omega⟩ → d'.prob j = d.prob j := by
  have : NeZero K := ⟨by omega⟩
  have hN : (d.totalSize : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.totalSize_pos.ne'
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h01 : (⟨1, by omega⟩ : Fin K) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have hge : 1 ≤ M * (d.sizes ⟨0, by omega⟩ + d.sizes ⟨1, by omega⟩) :=
    Nat.mul_pos hM (by have := d.pos ⟨0, by omega⟩; omega)
  have htot := altIdlessPartition_totalSize hK d hd hM
  refine ⟨?_, ?_, fun j hj0 hj1 ↦ ?_⟩
  · rw [CommunityPartition.prob_def, CommunityPartition.prob_def, CommunityPartition.prob_def,
      htot]
    dsimp only [altIdlessPartition, altIdlessSizes]
    simp only [↓reduceIte, Nat.cast_sub hge, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    field_simp [hN, hM0]
  · rw [CommunityPartition.prob_def, CommunityPartition.prob_def, CommunityPartition.prob_def,
      htot]
    dsimp only [altIdlessPartition, altIdlessSizes]
    simp only [h01, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    field_simp [hN, hM0]
  · rw [CommunityPartition.prob_def, CommunityPartition.prob_def, htot]
    dsimp only [altIdlessPartition, altIdlessSizes]
    simp only [hj0, hj1, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hN, hM0]

private lemma identitylessMeasure_prefix_pos {K : ℕ} [NeZero K] (d : CommunityPartition K)
    (t : ℕ) (x : Fin t → Fin K) :
    0 < identitylessMeasure d {ω | (fun s : Fin t ↦ ω s.1) = x} := by
  have hpi : {ω : ℕ → Fin K | (fun s : Fin t ↦ ω s.1) = x} =
      Set.pi (Finset.range t : Set ℕ) (fun k ↦ if hk : k < t then {x ⟨k, hk⟩} else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h k hk ↦ by simpa [hk] using congrFun h ⟨k, hk⟩,
      fun h ↦ funext fun s ↦ by simpa [s.2] using h s.1 s.2⟩
  rw [identitylessMeasure_def, hpi, Measure.infinitePi_pi _ fun _ _ ↦ by
    split_ifs <;> exact MeasurableSet.of_discrete, pos_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
  have hk' : k < t := Finset.mem_range.mp hk
  simp only [hk', ↓reduceDIte, TauCeti.Probability.categoricalMeasure_singleton,
    ENNReal.coe_ne_zero]
  exact NNReal.coe_ne_zero.mp (by simpa using (d.prob_pos (x ⟨k, hk'⟩)).ne')

private lemma identityless_stopped_null_transfer {K : ℕ} [NeZero K] (d d' : CommunityPartition K)
    {t : ℕ} {A : Set (ℕ → Fin K)} (hA : MeasurableSet[sampleFiltration K t] A)
    (hzero : identitylessMeasure d' A = 0) :
    identitylessMeasure d A = 0 := by
  rw [sampleFiltration_def] at hA
  obtain ⟨S, -, rfl⟩ := prefixFiltration_le_comap_prefix t A hA
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx⟩ := hS
    have hsub : {ω : ℕ → Fin K | (fun s : Fin t ↦ ω s.1) = x} ⊆
        (fun ω (s : Fin t) ↦ ω s.1) ⁻¹' S := fun ω hω ↦ by
      rw [Set.mem_preimage, show (fun s : Fin t ↦ ω s.1) = x from hω]; exact hx
    exact absurd (hzero ▸ measure_mono hsub) (not_le_of_gt (identitylessMeasure_prefix_pos d' t x))
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.preimage_empty, measure_empty]

private lemma toReal_klDiv_categorical_altIdless {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K)
    (hd : IsOrdered d) {M : ℕ} (hM : 1 ≤ M) :
    let _ : NeZero K := ⟨by omega⟩
    let d' := altIdlessPartition hK d hd hM
    let μ₀ := TauCeti.Probability.categoricalMeasure d.popSimplex
    let μ₁ := TauCeti.Probability.categoricalMeasure d'.popSimplex
    klDiv μ₀ μ₁ ≠ ⊤ ∧
      (klDiv μ₀ μ₁).toReal =
        d.prob ⟨0, by omega⟩ * Real.log (d.prob ⟨0, by omega⟩ / d'.prob ⟨0, by omega⟩) +
          d.prob ⟨1, by omega⟩ * Real.log (d.prob ⟨1, by omega⟩ / d'.prob ⟨1, by omega⟩) := by
  have : NeZero K := ⟨by omega⟩
  let d' := altIdlessPartition hK d hd hM
  let μ₀ := TauCeti.Probability.categoricalMeasure d.popSimplex
  let μ₁ := TauCeti.Probability.categoricalMeasure d'.popSimplex
  have hμ₁_ne : ∀ j : Fin K, μ₁ {j} ≠ 0 := fun j ↦ by
    rw [TauCeti.Probability.categoricalMeasure_singleton, ENNReal.coe_ne_zero]
    exact NNReal.coe_ne_zero.mp (by simpa using (d'.prob_pos j).ne')
  have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := μ₀) (ν := μ₁) hμ₁_ne
  have hsum_nn : 0 ≤ ∑ j : Fin K, d.prob j * Real.log (d.prob j / d'.prob j) := by
    have hle : ∑ j : Fin K, d.prob j * Real.log (d'.prob j / d.prob j) ≤ 0 := by
      calc ∑ j : Fin K, d.prob j * Real.log (d'.prob j / d.prob j)
          ≤ ∑ j : Fin K, d.prob j * (d'.prob j / d.prob j - 1) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (d'.prob_pos j) (d.prob_pos j)))
              (d.prob_pos j).le
        _ = ∑ j : Fin K, (d'.prob j - d.prob j) := Finset.sum_congr rfl fun j _ ↦ by
            have hpj : d.prob j ≠ 0 := (d.prob_pos j).ne'
            field_simp [hpj]
        _ = 0 := by rw [Finset.sum_sub_distrib, d'.sum_prob, d.sum_prob, sub_self]
    have hneg : ∑ j : Fin K, d.prob j * Real.log (d.prob j / d'.prob j) =
        - ∑ j : Fin K, d.prob j * Real.log (d'.prob j / d.prob j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← inv_div (d'.prob j) (d.prob j), Real.log_inv, mul_neg]
    linarith
  have hsum_eq' : ∑ j : Fin K, d.prob j * Real.log (d.prob j / d'.prob j) =
      d.prob ⟨0, by omega⟩ * Real.log (d.prob ⟨0, by omega⟩ / d'.prob ⟨0, by omega⟩) +
        d.prob ⟨1, by omega⟩ * Real.log (d.prob ⟨1, by omega⟩ / d'.prob ⟨1, by omega⟩) := by
    let i0 : Fin K := ⟨0, by omega⟩
    let i1 : Fin K := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase _ _ hmem1]
    have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1,
        d.prob j * Real.log (d.prob j / d'.prob j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hprob_eq := (altIdlessPartition_prob hK d hd hM).2.2 j hj0 hj1
      rw [hprob_eq, div_self (d.prob_pos j).ne', Real.log_one, mul_zero]
    rw [hrest, add_zero]
  have hμ₀_real : ∀ j : Fin K, μ₀.real {j} = d.prob j := fun j ↦ by
    simp [μ₀, TauCeti.Probability.categoricalMeasure_real_singleton]
  have hμ₁_real : ∀ j : Fin K, μ₁.real {j} = d'.prob j := fun j ↦ by
    simp [μ₁, TauCeti.Probability.categoricalMeasure_real_singleton]
  have hsum_eq : (∑ j : Fin K, μ₀.real {j} * Real.log (μ₀.real {j} / μ₁.real {j})) +
      μ₁.real Set.univ - μ₀.real Set.univ =
      d.prob ⟨0, by omega⟩ * Real.log (d.prob ⟨0, by omega⟩ / d'.prob ⟨0, by omega⟩) +
        d.prob ⟨1, by omega⟩ * Real.log (d.prob ⟨1, by omega⟩ / d'.prob ⟨1, by omega⟩) := by
    simp_rw [hμ₀_real, hμ₁_real, probReal_univ, add_sub_cancel_right]
    exact hsum_eq'
  change klDiv μ₀ μ₁ ≠ ⊤ ∧ (klDiv μ₀ μ₁).toReal = _
  rw [hkl, hsum_eq]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hsum_eq' ▸ hsum_nn)⟩

/-- **Identityless sample-complexity lower bound (`ℝ` form, Lemma `lemma:lb_indentity-less`).**
For any ordered partition `d` with `2 ≤ K`, `δ ∈ (0, 1)`, and `δ`-PC identityless algorithm `alg`
with finite expected stopping time, `Real.log (1 / (2.4 * δ)) / gStar hK d.prob ≤ E_d[τ_δ]`. -/
theorem lb_identityless {K : ℕ} [NeZero K] (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (alg : IdentitylessAlg K)
    (halg : IsDeltaPCIdentityless K alg δ)
    (hτ : ∫⁻ ω, ENat.toENNReal (alg.stop ω) ∂identitylessMeasure d ≠ ⊤) :
    Real.log (1 / (2.4 * δ)) / gStar hK d.prob ≤
      (∫⁻ ω, ENat.toENNReal (alg.stop ω) ∂identitylessMeasure d).toReal := by
  have hg_pos : 0 < gStar hK d.prob := gStar_pos hK hd
  by_cases hbig : 5 / 12 ≤ δ
  · have hle_one : 1 / (2.4 * δ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by positivity) hle_one)
      hg_pos.le).trans ENNReal.toReal_nonneg
  · push Not at hbig
    have hδ12 : δ < 1 / 2 := by linarith
    let P₀ : Measure (ℕ → Fin K) := identitylessMeasure d
    let E : Set (ℕ → Fin K) := {ω | alg.stop ω ≠ ⊤ ∧ alg.est ω = ⟨0, by omega⟩}
    have hE_meas : MeasurableSet[alg.isStoppingTime.measurableSpace] E := by
      have hstop_ne : MeasurableSet[alg.isStoppingTime.measurableSpace] {ω | alg.stop ω ≠ ⊤} := by
        have hunion : {ω | alg.stop ω ≠ ⊤} = ⋃ n : ℕ, {ω | alg.stop ω ≤ (n : WithTop ℕ)} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          constructor
          · intro h; lift alg.stop ω to ℕ using h with n; exact ⟨n, le_rfl⟩
          · rintro ⟨n, hn⟩; exact ne_top_of_le_ne_top WithTop.coe_ne_top hn
        rw [hunion]
        exact MeasurableSet.iUnion fun n ↦ alg.isStoppingTime.measurableSet_le' n
      have hest_eq : MeasurableSet[alg.isStoppingTime.measurableSpace]
          {ω | alg.est ω = ⟨0, by omega⟩} :=
        alg.est_measurable (MeasurableSet.singleton _)
      exact hstop_ne.inter hest_eq
    have hP0_top : P₀ {ω | alg.stop ω = ⊤} = 0 := by
      simpa only [not_ne_iff] using
        ae_iff.mp (alg.isStoppingTime.ae_ne_top_of_lintegral_toENNReal_ne_top hτ)
    have hP0_E : 1 - δ ≤ P₀.real E := by
      have herr := halg d
      rw [hd.mode_eq] at herr
      have hsub : {ω : ℕ → Fin K | alg.stop ω ≠ ⊤} ⊆
          E ∪ {ω | alg.stop ω ≠ ⊤ ∧ alg.est ω ≠ 0} := by
        intro ω hω
        by_cases he : alg.est ω = 0
        · exact Or.inl ⟨hω, he⟩
        · exact Or.inr ⟨hω, he⟩
      have hfin_real : P₀.real {ω | alg.stop ω ≠ ⊤} = 1 := by
        have huniv : P₀ {ω | alg.stop ω ≠ ⊤} = 1 := by
          have h1 : (1 : ℝ≥0∞) = P₀ Set.univ := measure_univ.symm
          have hcov : Set.univ ⊆ {ω | alg.stop ω ≠ ⊤} ∪ {ω | alg.stop ω = ⊤} := fun ω _ ↦
            by by_cases ht : alg.stop ω = ⊤ <;> [exact Or.inr ht; exact Or.inl ht]
          have hle : 1 ≤ P₀ {ω | alg.stop ω ≠ ⊤} := by
            calc (1 : ℝ≥0∞) = P₀ Set.univ := h1
              _ ≤ P₀ ({ω | alg.stop ω ≠ ⊤} ∪ {ω | alg.stop ω = ⊤}) := measure_mono hcov
              _ ≤ P₀ {ω | alg.stop ω ≠ ⊤} + P₀ {ω | alg.stop ω = ⊤} := measure_union_le _ _
              _ = P₀ {ω | alg.stop ω ≠ ⊤} := by rw [hP0_top, add_zero]
          exact le_antisymm prob_le_one hle
        rw [measureReal_def, huniv, ENNReal.toReal_one]
      have hle_sum : P₀.real {ω | alg.stop ω ≠ ⊤} ≤
          P₀.real E + P₀.real {ω | alg.stop ω ≠ ⊤ ∧ alg.est ω ≠ 0} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      linarith
    have hE_bound : ∀ {M : ℕ} (hM : 1 ≤ M),
        Real.log (1 / (2.4 * δ)) ≤
          (∫⁻ ω, ENat.toENNReal (alg.stop ω) ∂P₀).toReal *
            (d.prob ⟨0, by omega⟩ *
                Real.log (d.prob ⟨0, by omega⟩ /
                  (altIdlessPartition hK d hd hM).prob ⟨0, by omega⟩) +
              d.prob ⟨1, by omega⟩ *
                Real.log (d.prob ⟨1, by omega⟩ /
                  (altIdlessPartition hK d hd hM).prob ⟨1, by omega⟩)) := by
      intro M hM
      let d' := altIdlessPartition hK d hd hM
      let P₁ : Measure (ℕ → Fin K) := identitylessMeasure d'
      let μ₀ := TauCeti.Probability.categoricalMeasure d.popSimplex
      let μ₁ := TauCeti.Probability.categoricalMeasure d'.popSimplex
      have hP1_E_le : P₁.real E ≤ δ := by
        have herr := halg d'
        have hmode : d'.mode = ⟨1, by omega⟩ := rfl
        have hne01 : (⟨0, by omega⟩ : Fin K) ≠ d'.mode := by
          rw [hmode]; simp [Fin.ext_iff]
        have hsub : E ⊆ {ω | alg.stop ω ≠ ⊤ ∧ alg.est ω ≠ d'.mode} :=
          fun ω hω ↦ ⟨hω.1, hω.2 ▸ hne01⟩
        exact (measureReal_mono hsub).trans herr
      have hP1_E_pos : 0 < P₁.real E := by
        by_contra! hle0
        have hr0 : P₁.real E = 0 := le_antisymm hle0 measureReal_nonneg
        have hm0 : P₁ E = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp hr0).resolve_right (measure_ne_top P₁ E)
        have hE_eq : E = ⋃ t : ℕ, (E ∩ {ω | alg.stop ω = (t : WithTop ℕ)}) := by
          ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, E]
          constructor
          · rintro ⟨hfin, hest⟩
            lift alg.stop ω to ℕ using hfin with t ht
            exact ⟨t, ⟨WithTop.coe_ne_top, hest⟩, rfl⟩
          · rintro ⟨t, ⟨hfin, hest⟩, _⟩; exact ⟨hfin, hest⟩
        have hP0_E0 : P₀ E = 0 := by
          rw [hE_eq]
          refine measure_iUnion_null fun t ↦ ?_
          have ht_meas :
              MeasurableSet[sampleFiltration K t] (E ∩ {ω | alg.stop ω = (t : WithTop ℕ)}) :=
            (alg.isStoppingTime.measurableSet_inter_eq_iff E t).mp
              (hE_meas.inter (alg.isStoppingTime.measurableSet_eq' t))
          have hP1_t0 : P₁ (E ∩ {ω | alg.stop ω = (t : WithTop ℕ)}) = 0 :=
            measure_mono_null Set.inter_subset_left hm0
          exact identityless_stopped_null_transfer d d' ht_meas hP1_t0
        have hP0_r0 : P₀.real E = 0 := by simp [measureReal_def, hP0_E0]
        linarith
      have hq_mem : P₁.real E ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨hP1_E_pos, hP1_E_le.trans_lt hδ12 |>.trans (by norm_num)⟩
      let X : ℕ → (ℕ → Fin K) → Fin K := fun k ω ↦ ω k
      have hX : ∀ k, Measurable (X k) := measurable_pi_apply
      have hindep₀ : iIndepFun X P₀ :=
        iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₀) (X := fun _ : ℕ ↦ id) (fun _ ↦ measurable_id)
      have hindep₁ : iIndepFun X P₁ :=
        iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₁) (X := fun _ : ℕ ↦ id) (fun _ ↦ measurable_id)
      have hmap₀ : ∀ k, P₀.map (X k) = μ₀ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀)
      have hmap₁ : ∀ k, P₁.map (X k) = μ₁ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₁)
      obtain ⟨hkl_ne_top, hkl_eq⟩ := toReal_klDiv_categorical_altIdless hK d hd hM
      have hbound := ProbabilityTheory.binaryKLDiv_le_toReal_lintegral_mul_toReal_klDiv
        hkl_ne_top hX hindep₀ hmap₀ hindep₁ hmap₁ alg.isStoppingTime hτ hE_meas hq_mem
      have hkl_low := (binaryKLDiv_ge_log_one_div_24 hδ).trans
        (binaryKLDiv_ge_of_le_ge hδ.1 hδ12 hP0_E measureReal_le_one hP1_E_pos hP1_E_le)
      rw [hkl_eq] at hbound
      exact hkl_low.trans hbound
    set p₀ := d.prob ⟨0, by omega⟩
    set p₁ := d.prob ⟨1, by omega⟩
    have hp0 : 0 < p₀ := d.prob_pos _
    have hp1 : 0 < p₁ := d.prob_pos _
    have hsum_pos : 0 < p₀ + p₁ := add_pos hp0 hp1
    have hhalf_pos : 0 < (p₀ + p₁) / 2 := half_pos hsum_pos
    have hN_pos : (0 : ℝ) < (d.totalSize : ℝ) := Nat.cast_pos.mpr d.totalSize_pos
    let a : ℕ → ℝ := fun M ↦ 1 / (2 * (M : ℝ) * (d.totalSize : ℝ))
    have hlim_inv : Tendsto a atTop (𝓝 0) := by
      have hmul : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ) * (d.totalSize : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_mul_const hN_pos
      exact tendsto_const_nhds.div_atTop hmul
    have hlim0 : Tendsto (fun M ↦ (p₀ + p₁) / 2 - a M) atTop (𝓝 ((p₀ + p₁) / 2)) := by
      simpa using tendsto_const_nhds.sub hlim_inv
    have hlim1 : Tendsto (fun M ↦ (p₀ + p₁) / 2 + a M) atTop (𝓝 ((p₀ + p₁) / 2)) := by
      simpa using tendsto_const_nhds.add hlim_inv
    let F : ℕ → ℝ := fun M ↦
      p₀ * Real.log (p₀ / ((p₀ + p₁) / 2 - a M)) + p₁ * Real.log (p₁ / ((p₀ + p₁) / 2 + a M))
    have hlim_F : Tendsto F atTop (𝓝 (gStar hK d.prob)) := by
      have h0 : Tendsto (fun M ↦ p₀ * Real.log (p₀ / ((p₀ + p₁) / 2 - a M)))
          atTop (𝓝 (p₀ * Real.log (p₀ / ((p₀ + p₁) / 2)))) :=
        tendsto_const_nhds.mul ((Real.continuousAt_log (div_pos hp0 hhalf_pos).ne').tendsto.comp
          (tendsto_const_nhds.div hlim0 hhalf_pos.ne'))
      have h1 : Tendsto (fun M ↦ p₁ * Real.log (p₁ / ((p₀ + p₁) / 2 + a M)))
          atTop (𝓝 (p₁ * Real.log (p₁ / ((p₀ + p₁) / 2)))) :=
        tendsto_const_nhds.mul ((Real.continuousAt_log (div_pos hp1 hhalf_pos).ne').tendsto.comp
          (tendsto_const_nhds.div hlim1 hhalf_pos.ne'))
      rw [gStar_eq_sum_log hK d]
      exact h0.add h1
    have hev : ∀ᶠ M in atTop,
        Real.log (1 / (2.4 * δ)) ≤ (∫⁻ ω, ENat.toENNReal (alg.stop ω) ∂P₀).toReal * F M := by
      filter_upwards [eventually_ge_atTop 1] with M hM
      obtain ⟨hq0, hq1, _⟩ := altIdlessPartition_prob hK d hd hM
      have hb := hE_bound hM
      rw [hq0, hq1] at hb
      exact hb
    have hle_lim : Real.log (1 / (2.4 * δ)) ≤
        (∫⁻ ω, ENat.toENNReal (alg.stop ω) ∂P₀).toReal * gStar hK d.prob :=
      ge_of_tendsto (tendsto_const_nhds.mul hlim_F) hev
    exact (div_le_iff₀ hg_pos).mpr hle_lim

/-- **Identityless sample-complexity lower bound (`ℝ≥0∞` form, Lemma `lemma:lb_indentity-less`).**
Without assuming finite expectation, `ENNReal.ofReal (Real.log (1 / (2.4 * δ)) / gStar hK d.prob)`
is bounded above by `∫⁻ ω, ENat.toENNReal (alg.stop ω) ∂identitylessMeasure d`. -/
theorem lb_identityless_ennreal {K : ℕ} [NeZero K] (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (alg : IdentitylessAlg K)
    (halg : IsDeltaPCIdentityless K alg δ) :
    ENNReal.ofReal (Real.log (1 / (2.4 * δ)) / gStar hK d.prob) ≤
      ∫⁻ ω, ENat.toENNReal (alg.stop ω) ∂identitylessMeasure d := by
  by_cases hτ : ∫⁻ ω, ENat.toENNReal (alg.stop ω) ∂identitylessMeasure d = ⊤
  · rw [hτ]; exact le_top
  · exact (ENNReal.ofReal_le_iff_le_toReal hτ).mpr (lb_identityless hK hd hδ alg halg hτ)

end IdentitylessLowerBound

end Papers.arxiv_2309_12687
