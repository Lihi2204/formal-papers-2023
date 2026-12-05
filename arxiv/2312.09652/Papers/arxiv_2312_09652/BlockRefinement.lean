module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira W. Herbst, Jesper Møller, Anne Marie Svane,
"The asymptotic distribution of the remainder in a certain base-β expansion",
arXiv:2312.09652, https://arxiv.org/abs/2312.09652.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_09652.Contraction

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Block Refinement Decomposition and Pointwise Convergence Bounds

Formalization of the block refinement decomposition in Section 3.1 (`\label{s:main}`,
lines 303–335) of Herbst, Møller, and Svane (2023):

- **Equation `\eqref{gn1}` (`main.tex:304-319`)**:
  `remainderPdf_sub_goldenDensity_le_of_lt_inv`, bounding $|g_n(x) - f_\varphi(x)|$ on
  $[0, \varphi^{-1})$ for $g \in CD([0, 1])$ and $n = n_1 + n_2$ ($n_1, n_2 \ge 1$).
- **Equation `\eqref{gn2}` (`main.tex:321-330`)**:
  `remainderPdf_sub_goldenDensity_le_of_inv_le`, bounding $|g_n(x) - f_\varphi(x)|$ on
  $[\varphi^{-1}, 1)$ for $g \in CD([0, 1])$ and $n = n_1 + n_2$ ($n_1, n_2 \ge 1$).
- **Equation `\eqref{gn-fT}` (`main.tex:333-335`)**:
  `remainderPdf_sub_goldenDensity_le`, combining `\eqref{gn1}` and `\eqref{gn2}` into a uniform
  bound on $[0, 1)$.

## Source correspondence (`main.tex`)

- `\eqref{gn1}`: `remainderPdf_sub_goldenDensity_le_of_lt_inv`.
- `\eqref{gn2}`: `remainderPdf_sub_goldenDensity_le_of_inv_le`.
- `\eqref{gn-fT}`: `remainderPdf_sub_goldenDensity_le`.

## Formalization Notes

None in Section 3.1 (`main.tex:257-346`).
-/

public section

namespace Papers.arxiv_2312_09652

open MeasureTheory Set
open scoped BigOperators

section Helpers

private lemma goldenRatio_inv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos

private lemma goldenRatio_inv_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma goldenRatio_inv_eq_sub_one : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
  inv_eq_of_mul_eq_one_right <| by
    calc Real.goldenRatio * (Real.goldenRatio - 1)
        = Real.goldenRatio ^ 2 - Real.goldenRatio := by ring
      _ = 1 := by rw [Real.goldenRatio_sq]; ring

private noncomputable def blockLen {n : ℕ} (hn : 1 ≤ n) (J : Fin n → ℕ) : ℝ :=
  let jn : ℝ := (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)
  jn * Real.goldenRatio⁻¹ ^ (n + 1) + (1 - jn) * Real.goldenRatio⁻¹ ^ n

private lemma blockInterval_eq_Ico_add_blockLen {n : ℕ} (hn : 1 ≤ n) (J : Fin n → ℕ) :
    blockInterval n J = Ico (blockEndpoint n J) (blockEndpoint n J + blockLen hn J) := by
  rw [blockInterval_def, dite_eq_left (Nat.zero_lt_of_lt hn), blockLen]
  ring_nf

private lemma blockLen_ge {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n) :
    Real.goldenRatio⁻¹ ^ (n + 1) ≤ blockLen hn J := by
  rw [blockLen]
  rcases (mem_omegaFinset_iff.mp hJ).1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ with h0 | h1
  · simp only [h0, Nat.cast_zero, zero_mul, sub_zero, one_mul, zero_add]
    exact pow_le_pow_of_le_one goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le (Nat.le_succ n)
  · simp [h1]

private lemma blockLen_le_pow {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n) :
    blockLen hn J ≤ Real.goldenRatio⁻¹ ^ n := by
  rw [blockLen]
  rcases (mem_omegaFinset_iff.mp hJ).1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ with h0 | h1
  · simp [h0]
  · simp only [h1, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact pow_le_pow_of_le_one goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le (Nat.le_succ n)

private lemma volume_real_blockInterval_last_zero {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (hlast : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0) :
    volume.real (blockInterval n J) = Real.goldenRatio⁻¹ ^ n := by
  rw [blockInterval_eq_Ico_add_blockLen hn, blockLen]
  simp only [hlast, Nat.cast_zero, zero_mul, sub_zero, one_mul, zero_add]
  rw [Real.volume_real_Ico, max_eq_left (by linarith [pow_nonneg goldenRatio_inv_pos.le n])]
  ring

private lemma volume_real_blockInterval_last_one {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (hlast : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1) :
    volume.real (blockInterval n J) = Real.goldenRatio⁻¹ ^ (n + 1) := by
  rw [blockInterval_eq_Ico_add_blockLen hn, blockLen]
  simp only [hlast, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
  rw [Real.volume_real_Ico, max_eq_left (by linarith [pow_nonneg goldenRatio_inv_pos.le (n + 1)])]
  ring

private lemma volume_real_blockInterval_pos {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (hJ : J ∈ omegaFinset n) : 0 < volume.real (blockInterval n J) := by
  rcases (mem_omegaFinset_iff.mp hJ).1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ with h0 | h1
  · rw [volume_real_blockInterval_last_zero hn h0]; exact pow_pos goldenRatio_inv_pos n
  · rw [volume_real_blockInterval_last_one hn h1]; exact pow_pos goldenRatio_inv_pos (n + 1)

private lemma integrableOn_biUnion_finset {ι : Type*} (s : Finset ι) {T : ι → Set ℝ}
    {f : ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn f (T i) volume) :
    IntegrableOn f (⋃ i ∈ s, T i) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_biUnion_finset {ι : Type*} (s : Finset ι) {T : ι → Set ℝ}
    (hT : ∀ i ∈ s, MeasurableSet (T i))
    (hdisj : (s : Set ι).PairwiseDisjoint T)
    {f : ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn f (T i) volume) :
    (∫ x in ⋃ i ∈ s, T i, f x) = ∑ i ∈ s, ∫ x in T i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (T a) (⋃ i ∈ s, T i) :=
      disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
          (fun h ↦ ha (h ▸ hi))
    have hmeas_rest : MeasurableSet (⋃ i ∈ s, T i) :=
      s.measurableSet_biUnion fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
    rw [setIntegral_union hdisj_a hmeas_rest (hf a (Finset.mem_insert_self a s))
      (integrableOn_biUnion_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma integrableOn_abs_sub_of {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IntegrableOn f S volume) (hg : IntegrableOn g S volume) :
    IntegrableOn (fun x ↦ |f x - g x|) S volume := by
  have hi : IntegrableOn (fun x ↦ |(f - g) x|) S volume := (hf.sub hg).norm
  simpa only [Pi.sub_apply] using hi

end Helpers

section ConcatenationAndExtensions

private def concatBlock {m k : ℕ} (J : Fin m → ℕ) (K : Fin k → ℕ) : Fin (m + k) → ℕ :=
  fun i ↦ if h : i.1 < m then J ⟨i.1, h⟩ else K ⟨i.1 - m, by omega⟩

private lemma concatBlock_of_lt {m k : ℕ} (J : Fin m → ℕ) (K : Fin k → ℕ)
    (i : Fin (m + k)) (hi : i.1 < m) : concatBlock J K i = J ⟨i.1, hi⟩ :=
  dite_eq_left hi

private lemma concatBlock_of_ge {m k : ℕ} (J : Fin m → ℕ) (K : Fin k → ℕ)
    (i : Fin (m + k)) (hi : ¬ i.1 < m) : concatBlock J K i = K ⟨i.1 - m, by omega⟩ :=
  dite_eq_right hi

private lemma concatBlock_left {m k : ℕ} (J : Fin m → ℕ) (K : Fin k → ℕ) (i : Fin m) :
    concatBlock J K ⟨i.1, by omega⟩ = J i :=
  concatBlock_of_lt J K _ i.2

private lemma concatBlock_right {m k : ℕ} (J : Fin m → ℕ) (K : Fin k → ℕ) (j : Fin k) :
    concatBlock J K ⟨m + j.1, by omega⟩ = K j := by
  have hnot : ¬ (m + j.1 < m) := by omega
  rw [concatBlock_of_ge J K _ hnot]
  congr 1; ext; dsimp only; omega

private lemma concatBlock_mem_omegaFinset_iff {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (J : Fin m → ℕ) (K : Fin k → ℕ) :
    concatBlock J K ∈ omegaFinset (m + k) ↔
      J ∈ omegaFinset m ∧ K ∈ omegaFinset k ∧
        J ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ * K ⟨0, hk⟩ = 0 := by
  simp only [mem_omegaFinset_iff, isGoldenBlock_iff]
  refine ⟨fun ⟨hbit, hadj⟩ ↦ ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩,
    fun ⟨⟨hJbit, hJadj⟩, ⟨hKbit, hKadj⟩, hseam⟩ ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · simpa [concatBlock_left] using hbit ⟨i.1, by omega⟩
  · have h := hadj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij
    simpa [concatBlock_left] using h
  · simpa [concatBlock_right] using hbit ⟨m + j.1, by omega⟩
  · have h := hadj ⟨m + i.1, by omega⟩ ⟨m + j.1, by omega⟩ (by dsimp; omega)
    simpa [concatBlock_right] using h
  · have h := hadj ⟨m - 1, by omega⟩ ⟨m + 0, by omega⟩ (by dsimp; omega)
    have hnot : ¬ (m + 0 < m) := by omega
    rw [concatBlock_of_lt J K _ (by dsimp only; omega), concatBlock_of_ge J K _ hnot] at h
    simpa using h
  · by_cases hi : i.1 < m
    · simp [concatBlock, hi, hJbit ⟨i.1, hi⟩]
    · simp [concatBlock, hi, hKbit ⟨i.1 - m, by omega⟩]
  · by_cases hj : j.1 < m
    · have hi : i.1 < m := by omega
      simp only [concatBlock, dite_eq_left hi, dite_eq_left hj]
      exact hJadj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
    · by_cases hi : i.1 < m
      · have hi_eq : (⟨i.1, hi⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
          Fin.ext (by dsimp; omega)
        have hj_eq : (⟨j.1 - m, by omega⟩ : Fin k) = ⟨0, hk⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [concatBlock, dite_eq_left hi, dite_eq_right hj, hi_eq, hj_eq]
        exact hseam
      · simp only [concatBlock, dite_eq_right hi, dite_eq_right hj]
        exact hKadj ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ (by dsimp; omega)

private lemma blockEndpoint_concatBlock {m k : ℕ} (J : Fin m → ℕ) (K : Fin k → ℕ) :
    blockEndpoint (m + k) (concatBlock J K) =
      blockEndpoint m J + Real.goldenRatio⁻¹ ^ m * blockEndpoint k K := by
  rw [blockEndpoint_def, Fin.sum_univ_add, blockEndpoint_def, blockEndpoint_def, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : Fin.castAdd k i = (⟨i.1, by omega⟩ : Fin (m + k)) := rfl
    rw [hidx, concatBlock_left]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (m + j.1 < m) := by omega
    have hidx : Fin.natAdd m j = (⟨m + j.1, by omega⟩ : Fin (m + k)) := rfl
    rw [hidx, concatBlock_right]
    dsimp only
    have hexp : m + j.1 + 1 = m + (j.1 + 1) := by omega
    rw [hexp, pow_add]
    ring

private lemma blockInterval_concatBlock_subset {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {J : Fin m → ℕ} {K : Fin k → ℕ} (hJK : concatBlock J K ∈ omegaFinset (m + k)) :
    blockInterval (m + k) (concatBlock J K) ⊆ blockInterval m J := by
  obtain ⟨hJ, hK, hseam⟩ := (concatBlock_mem_omegaFinset_iff hm hk J K).mp hJK
  rw [blockInterval_eq_Ico_add_blockLen (by omega : 1 ≤ m + k),
    blockInterval_eq_Ico_add_blockLen hm, blockEndpoint_concatBlock]
  refine Ico_subset_Ico (le_add_of_nonneg_right
    (mul_nonneg (pow_nonneg goldenRatio_inv_pos.le m) (blockEndpoint_nonneg k K))) ?_
  have hK_right : blockEndpoint k K + blockLen hk K ≤ 1 := by
    have hKsub := blockInterval_subset_Ico hK
    rw [blockInterval_eq_Ico_add_blockLen hk] at hKsub
    have hlt : blockEndpoint k K < blockEndpoint k K + blockLen hk K :=
      lt_add_of_pos_right _
        (lt_of_lt_of_le (pow_pos goldenRatio_inv_pos (k + 1)) (blockLen_ge hk hK))
    exact ((Ico_subset_Ico_iff hlt).mp hKsub).2
  have hlen_le : blockLen (by omega : 1 ≤ m + k) (concatBlock J K) =
      Real.goldenRatio⁻¹ ^ m * blockLen hk K := by
    rw [blockLen, blockLen]
    have hnot : ¬ (m + k - 1 < m) := by omega
    rw [concatBlock_of_ge J K _ hnot]
    have hk_eq : (⟨m + k - 1 - m, by omega⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hk_eq]
    have hexp1 : m + k + 1 = m + (k + 1) := by omega
    rw [hexp1, pow_add, pow_add]
    ring
  rw [hlen_le]
  rcases (mem_omegaFinset_iff.mp hJ).1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ with hm0 | hm1
  · have hlenm : blockLen hm J = Real.goldenRatio⁻¹ ^ m := by
      rw [blockLen]; simp [hm0]
    rw [hlenm]
    nlinarith [pow_nonneg goldenRatio_inv_pos.le m]
  · rw [hm1, one_mul] at hseam
    have hK0_right : blockEndpoint k K + blockLen hk K ≤ Real.goldenRatio⁻¹ := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · have hK0' : K 0 = 0 := hseam
        rw [blockEndpoint_def, Fin.sum_univ_one, blockLen]
        have hidx0 : (⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩ : Fin 1) = 0 := rfl
        rw [hidx0, hK0']
        simp only [Fin.val_zero, zero_add, Nat.cast_zero, zero_mul, pow_one, sub_zero, one_mul]
        exact le_rfl
      · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        have hK_tail : blockEndpoint (r + 1) K =
            ∑ j : Fin r, (K ⟨j.1 + 1, by omega⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (j.1 + 2) := by
          rw [blockEndpoint_def, Fin.sum_univ_succ]
          have h0 : K 0 = 0 := hseam
          rw [h0]
          simp only [Fin.val_zero, zero_add, Nat.cast_zero, zero_mul, pow_one, Fin.val_succ]
          rfl
        let K' : Fin r → ℕ := fun j ↦ K ⟨j.1 + 1, by omega⟩
        have hK' : K' ∈ omegaFinset r := by
          rw [mem_omegaFinset_iff, isGoldenBlock_iff] at hK ⊢
          exact ⟨fun j ↦ hK.1 ⟨j.1 + 1, by omega⟩, fun a b hab ↦
            hK.2 ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ (by dsimp; omega)⟩
        have hK'sub := blockInterval_subset_Ico hK'
        rw [blockInterval_eq_Ico_add_blockLen (by omega : 1 ≤ r)] at hK'sub
        have hlt' : blockEndpoint r K' <
            blockEndpoint r K' + blockLen (by omega : 1 ≤ r) K' :=
          lt_add_of_pos_right _ (lt_of_lt_of_le
            (pow_pos goldenRatio_inv_pos (r + 1)) (blockLen_ge (by omega) hK'))
        have hK'1 : blockEndpoint r K' + blockLen (by omega : 1 ≤ r) K' ≤ 1 :=
          ((Ico_subset_Ico_iff hlt').mp hK'sub).2
        have hscale_eq : blockEndpoint (r + 1) K + blockLen hk K =
            Real.goldenRatio⁻¹ *
              (blockEndpoint r K' + blockLen (by omega : 1 ≤ r) K') := by
          rw [hK_tail, blockEndpoint_def, blockLen, blockLen]
          dsimp only [K']
          have hidx_eq : (⟨(r - 1) + 1, by omega⟩ : Fin (r + 1)) =
              ⟨r + 1 - 1, Nat.sub_lt hk zero_lt_one⟩ := by ext; dsimp; omega
          rw [hidx_eq, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hexp : j.1 + 2 = 1 + (j.1 + 1) := by omega
            rw [hexp, pow_add, pow_one]; ring
          · have hexp1 : r + 1 + 1 = 1 + (r + 1) := by omega
            rw [hexp1, pow_add, pow_one]; ring
        rw [hscale_eq]
        nlinarith [goldenRatio_inv_pos]
    have hlenm : blockLen hm J = Real.goldenRatio⁻¹ ^ (m + 1) := by
      rw [blockLen]; simp [hm1]
    rw [hlenm, pow_succ']
    nlinarith [pow_nonneg goldenRatio_inv_pos.le m]

private noncomputable def omegaExt (n₁ n₂ : ℕ) (J : Fin n₁ → ℕ) :
    Finset (Fin (n₁ + n₂) → ℕ) :=
  (omegaFinset (n₁ + n₂)).filter fun J' ↦ (fun i : Fin n₁ ↦ J' ⟨i.1, by omega⟩) = J

private noncomputable def omegaExtZero (n₁ n₂ : ℕ) (J : Fin n₁ → ℕ) :
    Finset (Fin (n₁ + n₂) → ℕ) :=
  (omegaSubFinset (n₁ + n₂) 0).filter fun J' ↦ (fun i : Fin n₁ ↦ J' ⟨i.1, by omega⟩) = J

private lemma sum_omegaExt {n₁ n₂ : ℕ} (f : (Fin (n₁ + n₂) → ℕ) → ℝ) :
    (∑ J ∈ omegaFinset n₁, ∑ J' ∈ omegaExt n₁ n₂ J, f J') =
      ∑ J' ∈ omegaFinset (n₁ + n₂), f J' := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext J'
    simp only [Finset.mem_biUnion, omegaExt, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hJ', _⟩ ↦ hJ', fun hJ' ↦ ⟨fun i : Fin n₁ ↦ J' ⟨i.1, by omega⟩, ?_, hJ', rfl⟩⟩
    rw [mem_omegaFinset_iff, isGoldenBlock_iff] at hJ' ⊢
    exact ⟨fun i ↦ hJ'.1 ⟨i.1, by omega⟩, fun i j hij ↦
      hJ'.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij⟩
  · intro J₁ _ J₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro J' h1 h2
    rw [omegaExt, Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

private lemma sum_omegaExtZero {n₁ n₂ : ℕ} (f : (Fin (n₁ + n₂) → ℕ) → ℝ) :
    (∑ J ∈ omegaFinset n₁, ∑ J' ∈ omegaExtZero n₁ n₂ J, f J') =
      ∑ J' ∈ omegaSubFinset (n₁ + n₂) 0, f J' := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext J'
    simp only [Finset.mem_biUnion, omegaExtZero, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hJ', _⟩ ↦ hJ', fun hJ' ↦ ⟨fun i : Fin n₁ ↦ J' ⟨i.1, by omega⟩, ?_, hJ', rfl⟩⟩
    have hJ'_mem : J' ∈ omegaFinset (n₁ + n₂) := (Finset.mem_filter.mp hJ').1
    rw [mem_omegaFinset_iff, isGoldenBlock_iff] at hJ'_mem ⊢
    exact ⟨fun i ↦ hJ'_mem.1 ⟨i.1, by omega⟩, fun i j hij ↦
      hJ'_mem.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij⟩
  · intro J₁ _ J₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro J' h1 h2
    rw [omegaExtZero, Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

private lemma card_omegaExt_of_last_zero {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {J : Fin n₁ → ℕ} (hJ : J ∈ omegaSubFinset n₁ 0) :
    (omegaExt n₁ n₂ J).card = omegaCount n₂ := by
  rw [mem_omegaSubFinset_iff hn₁] at hJ
  rw [omegaCount_def]
  refine Finset.card_bij (fun (J' : Fin (n₁ + n₂) → ℕ) _ (j : Fin n₂) ↦ J' ⟨n₁ + j.1, by omega⟩)
    (fun J' hJ' ↦ ?_) (fun J₁ hJ₁ J₂ hJ₂ heq ↦ ?_) (fun K hK ↦ ?_)
  · rw [omegaExt, Finset.mem_filter, mem_omegaFinset_iff, isGoldenBlock_iff] at hJ'
    rw [mem_omegaFinset_iff, isGoldenBlock_iff]
    exact ⟨fun j ↦ hJ'.1.1 ⟨n₁ + j.1, by omega⟩, fun i j hij ↦
      hJ'.1.2 ⟨n₁ + i.1, by omega⟩ ⟨n₁ + j.1, by omega⟩ (by dsimp; omega)⟩
  · rw [omegaExt, Finset.mem_filter] at hJ₁ hJ₂
    ext idx
    by_cases hi : idx.1 < n₁
    · exact congrFun (hJ₁.2.trans hJ₂.2.symm) ⟨idx.1, hi⟩
    · have hidx : idx = ⟨n₁ + (idx.1 - n₁), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact congrFun heq ⟨idx.1 - n₁, by omega⟩
  · refine ⟨concatBlock J K, ?_, funext fun j ↦ concatBlock_right J K j⟩
    rw [omegaExt, Finset.mem_filter, concatBlock_mem_omegaFinset_iff hn₁ hn₂]
    refine ⟨⟨hJ.1, hK, by rw [hJ.2, zero_mul]⟩, funext fun i ↦ concatBlock_left J K i⟩

private lemma card_omegaExt_of_last_one {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {J : Fin n₁ → ℕ} (hJ : J ∈ omegaSubFinset n₁ 1) :
    (omegaExt n₁ n₂ J).card = omegaCount (n₂ - 1) := by
  rw [mem_omegaSubFinset_iff hn₁] at hJ
  rw [omegaCount_def]
  refine Finset.card_bij
    (fun (J' : Fin (n₁ + n₂) → ℕ) _ (j : Fin (n₂ - 1)) ↦ J' ⟨n₁ + 1 + j.1, by omega⟩)
    (fun J' hJ' ↦ ?_) (fun J₁ hJ₁ J₂ hJ₂ heq ↦ ?_) (fun K hK ↦ ?_)
  · rw [omegaExt, Finset.mem_filter, mem_omegaFinset_iff, isGoldenBlock_iff] at hJ'
    rw [mem_omegaFinset_iff, isGoldenBlock_iff]
    exact ⟨fun j ↦ hJ'.1.1 ⟨n₁ + 1 + j.1, by omega⟩, fun i j hij ↦
      hJ'.1.2 ⟨n₁ + 1 + i.1, by omega⟩ ⟨n₁ + 1 + j.1, by omega⟩ (by dsimp; omega)⟩
  · rw [omegaExt, Finset.mem_filter] at hJ₁ hJ₂
    ext idx
    by_cases hi : idx.1 < n₁
    · exact congrFun (hJ₁.2.trans hJ₂.2.symm) ⟨idx.1, hi⟩
    · by_cases hi0 : idx.1 = n₁
      · have h0_1 : J₁ ⟨n₁, by omega⟩ = 0 := by
          have hadj := (mem_omegaFinset_iff.mp hJ₁.1).2 ⟨n₁ - 1, by omega⟩ ⟨n₁, by omega⟩
            (by dsimp; omega)
          have hprev : J₁ ⟨n₁ - 1, by omega⟩ = 1 :=
            (congrFun hJ₁.2 ⟨n₁ - 1, Nat.sub_lt hn₁ zero_lt_one⟩).trans hJ.2
          rw [hprev, one_mul] at hadj; exact hadj
        have h0_2 : J₂ ⟨n₁, by omega⟩ = 0 := by
          have hadj := (mem_omegaFinset_iff.mp hJ₂.1).2 ⟨n₁ - 1, by omega⟩ ⟨n₁, by omega⟩
            (by dsimp; omega)
          have hprev : J₂ ⟨n₁ - 1, by omega⟩ = 1 :=
            (congrFun hJ₂.2 ⟨n₁ - 1, Nat.sub_lt hn₁ zero_lt_one⟩).trans hJ.2
          rw [hprev, one_mul] at hadj; exact hadj
        have hidx : idx = ⟨n₁, by omega⟩ := Fin.ext hi0
        rw [hidx]
        exact h0_1.trans h0_2.symm
      · have hidx : idx = ⟨n₁ + 1 + (idx.1 - (n₁ + 1)), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact congrFun heq ⟨idx.1 - (n₁ + 1), by omega⟩
  · let K' : Fin n₂ → ℕ := fun j ↦ if hj : j.1 = 0 then 0 else K ⟨j.1 - 1, by omega⟩
    have hK' : K' ∈ omegaFinset n₂ := by
      rw [mem_omegaFinset_iff, isGoldenBlock_iff] at hK ⊢
      refine ⟨fun j ↦ ?_, fun a b hab ↦ ?_⟩
      · by_cases hj : j.1 = 0 <;> simp [K', hj, hK.1]
      · by_cases ha : a.1 = 0
        · simp [K', ha]
        · have hb : b.1 ≠ 0 := by omega
          simp only [K', dite_eq_right ha, dite_eq_right hb]
          exact hK.2 ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩ (by dsimp only; omega)
    refine ⟨concatBlock J K', ?_, ?_⟩
    · rw [omegaExt, Finset.mem_filter, concatBlock_mem_omegaFinset_iff hn₁ hn₂]
      refine ⟨⟨hJ.1, hK', by simp [K']⟩, funext fun i ↦ concatBlock_left J K' i⟩
    · ext j
      rw [concatBlock_of_ge J K' _ (by dsimp only; omega)]
      simp only [K', dite_eq_right (show ¬ (n₁ + 1 + j.1 - n₁ = 0) by omega)]
      congr 1; ext; dsimp only; omega

private lemma card_omegaExtZero_of_last_zero {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {J : Fin n₁ → ℕ} (hJ : J ∈ omegaSubFinset n₁ 0) :
    (omegaExtZero n₁ n₂ J).card = omegaSubCount n₂ 0 := by
  rw [mem_omegaSubFinset_iff hn₁] at hJ
  rw [omegaSubCount_def]
  refine Finset.card_bij
    (fun (J' : Fin (n₁ + n₂) → ℕ) _ (j : Fin n₂) ↦ J' ⟨n₁ + j.1, by omega⟩)
    (fun J' hJ' ↦ ?_) (fun J₁ hJ₁ J₂ hJ₂ heq ↦ ?_) (fun K hK ↦ ?_)
  · rw [omegaExtZero, Finset.mem_filter, mem_omegaSubFinset_iff (by omega),
      mem_omegaFinset_iff, isGoldenBlock_iff] at hJ'
    rw [mem_omegaSubFinset_iff hn₂, mem_omegaFinset_iff, isGoldenBlock_iff]
    refine ⟨⟨fun j ↦ hJ'.1.1.1 ⟨n₁ + j.1, by omega⟩, fun i j hij ↦
      hJ'.1.1.2 ⟨n₁ + i.1, by omega⟩ ⟨n₁ + j.1, by omega⟩ (by dsimp; omega)⟩, ?_⟩
    convert hJ'.1.2 using 2; ext; dsimp; omega
  · rw [omegaExtZero, Finset.mem_filter] at hJ₁ hJ₂
    ext idx
    by_cases hi : idx.1 < n₁
    · exact congrFun (hJ₁.2.trans hJ₂.2.symm) ⟨idx.1, hi⟩
    · have hidx : idx = ⟨n₁ + (idx.1 - n₁), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact congrFun heq ⟨idx.1 - n₁, by omega⟩
  · rw [mem_omegaSubFinset_iff hn₂] at hK
    refine ⟨concatBlock J K, ?_, funext fun j ↦ concatBlock_right J K j⟩
    rw [omegaExtZero, Finset.mem_filter, mem_omegaSubFinset_iff (by omega),
      concatBlock_mem_omegaFinset_iff hn₁ hn₂]
    refine ⟨⟨⟨hJ.1, hK.1, by rw [hJ.2, zero_mul]⟩, ?_⟩, funext fun i ↦ concatBlock_left J K i⟩
    rw [concatBlock_of_ge J K _ (by dsimp only; omega)]
    convert hK.2 using 2; ext; dsimp only; omega

private lemma card_omegaExtZero_of_last_one_eq_one {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    {J : Fin n₁ → ℕ} (hJ : J ∈ omegaSubFinset n₁ 1) :
    (omegaExtZero n₁ 1 J).card = 1 := by
  rw [mem_omegaSubFinset_iff hn₁] at hJ
  have heq : omegaExtZero n₁ 1 J = {concatBlock J (fun _ : Fin 1 ↦ 0)} := by
    ext J'
    rw [omegaExtZero, Finset.mem_filter, mem_omegaSubFinset_iff (by omega), Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, hlast⟩, hpref⟩ ↦ ?_, fun hJ' ↦ ?_⟩
    · ext idx
      by_cases hi : idx.1 < n₁
      · rw [concatBlock_of_lt J _ idx hi]
        exact congrFun hpref ⟨idx.1, hi⟩
      · have hidx : idx = ⟨n₁ + 1 - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
          ext; dsimp; omega
        rw [hidx, hlast, concatBlock_of_ge J _ _ (by dsimp only; omega)]
    · subst hJ'
      rw [concatBlock_mem_omegaFinset_iff hn₁ Nat.zero_lt_one]
      refine ⟨⟨⟨hJ.1, ?_, by simp⟩, ?_⟩, funext fun i ↦ concatBlock_left J _ i⟩
      · rw [mem_omegaFinset_iff, isGoldenBlock_iff]
        exact ⟨fun _ ↦ .inl rfl, fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab⟩
      · rw [concatBlock_of_ge J _ _ (by dsimp only; omega)]
  rw [heq, Finset.card_singleton]

private lemma card_omegaExtZero_of_last_one_ge_two {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 2 ≤ n₂)
    {J : Fin n₁ → ℕ} (hJ : J ∈ omegaSubFinset n₁ 1) :
    (omegaExtZero n₁ n₂ J).card = omegaSubCount (n₂ - 1) 0 := by
  rw [mem_omegaSubFinset_iff hn₁] at hJ
  rw [omegaSubCount_def]
  refine Finset.card_bij
    (fun (J' : Fin (n₁ + n₂) → ℕ) _ (j : Fin (n₂ - 1)) ↦ J' ⟨n₁ + 1 + j.1, by omega⟩)
    (fun J' hJ' ↦ ?_) (fun J₁ hJ₁ J₂ hJ₂ heq ↦ ?_) (fun K hK ↦ ?_)
  · rw [omegaExtZero, Finset.mem_filter, mem_omegaSubFinset_iff (by omega),
      mem_omegaFinset_iff, isGoldenBlock_iff] at hJ'
    rw [mem_omegaSubFinset_iff (by omega), mem_omegaFinset_iff, isGoldenBlock_iff]
    refine ⟨⟨fun j ↦ hJ'.1.1.1 ⟨n₁ + 1 + j.1, by omega⟩, fun i j hij ↦
      hJ'.1.1.2 ⟨n₁ + 1 + i.1, by omega⟩ ⟨n₁ + 1 + j.1, by omega⟩ (by dsimp; omega)⟩, ?_⟩
    convert hJ'.1.2 using 2; ext; dsimp; omega
  · rw [omegaExtZero, Finset.mem_filter] at hJ₁ hJ₂
    ext idx
    by_cases hi : idx.1 < n₁
    · exact congrFun (hJ₁.2.trans hJ₂.2.symm) ⟨idx.1, hi⟩
    · by_cases hi0 : idx.1 = n₁
      · have h0_1 : J₁ ⟨n₁, by omega⟩ = 0 := by
          have hadj := (mem_omegaFinset_iff.mp (Finset.mem_filter.mp hJ₁.1).1).2
            ⟨n₁ - 1, by omega⟩ ⟨n₁, by omega⟩ (by dsimp; omega)
          have hprev : J₁ ⟨n₁ - 1, by omega⟩ = 1 :=
            (congrFun hJ₁.2 ⟨n₁ - 1, Nat.sub_lt hn₁ zero_lt_one⟩).trans hJ.2
          rw [hprev, one_mul] at hadj; exact hadj
        have h0_2 : J₂ ⟨n₁, by omega⟩ = 0 := by
          have hadj := (mem_omegaFinset_iff.mp (Finset.mem_filter.mp hJ₂.1).1).2
            ⟨n₁ - 1, by omega⟩ ⟨n₁, by omega⟩ (by dsimp; omega)
          have hprev : J₂ ⟨n₁ - 1, by omega⟩ = 1 :=
            (congrFun hJ₂.2 ⟨n₁ - 1, Nat.sub_lt hn₁ zero_lt_one⟩).trans hJ.2
          rw [hprev, one_mul] at hadj; exact hadj
        have hidx : idx = ⟨n₁, by omega⟩ := Fin.ext hi0
        rw [hidx]
        exact h0_1.trans h0_2.symm
      · have hidx : idx = ⟨n₁ + 1 + (idx.1 - (n₁ + 1)), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact congrFun heq ⟨idx.1 - (n₁ + 1), by omega⟩
  · rw [mem_omegaSubFinset_iff (by omega)] at hK
    let K' : Fin n₂ → ℕ := fun j ↦ if hj : j.1 = 0 then 0 else K ⟨j.1 - 1, by omega⟩
    have hK' : K' ∈ omegaFinset n₂ := by
      rw [mem_omegaFinset_iff, isGoldenBlock_iff] at hK ⊢
      refine ⟨fun j ↦ ?_, fun a b hab ↦ ?_⟩
      · by_cases hj : j.1 = 0 <;> simp [K', hj, hK.1.1]
      · by_cases ha : a.1 = 0
        · simp [K', ha]
        · have hb : b.1 ≠ 0 := by omega
          simp only [K', dite_eq_right ha, dite_eq_right hb]
          exact hK.1.2 ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩ (by dsimp only; omega)
    refine ⟨concatBlock J K', ?_, ?_⟩
    · rw [omegaExtZero, Finset.mem_filter, mem_omegaSubFinset_iff (by omega),
        concatBlock_mem_omegaFinset_iff hn₁ (by omega)]
      refine ⟨⟨⟨hJ.1, hK', by simp [K']⟩, ?_⟩, funext fun i ↦ concatBlock_left J K' i⟩
      rw [concatBlock_of_ge J K' _ (by dsimp only; omega)]
      simp only [K', dite_eq_right (show ¬ (n₁ + n₂ - 1 - n₁ = 0) by omega)]
      convert hK.2 using 2; ext; dsimp only; omega
    · ext j
      rw [concatBlock_of_ge J K' _ (by dsimp only; omega)]
      simp only [K', dite_eq_right (show ¬ (n₁ + 1 + j.1 - n₁ = 0) by omega)]
      congr 1; ext; dsimp only; omega

private lemma eval_point_mem_blockInterval {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {J : Fin n₁ → ℕ} {J' : Fin (n₁ + n₂) → ℕ} (hJ' : J' ∈ omegaExt n₁ n₂ J)
    {x : ℝ} (hx0 : 0 ≤ x)
    (hx_bound : x * Real.goldenRatio⁻¹ ^ (n₁ + n₂) < blockLen (by omega : 1 ≤ n₁ + n₂) J') :
    blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂) ∈ blockInterval n₁ J := by
  rw [omegaExt, Finset.mem_filter] at hJ'
  let K : Fin n₂ → ℕ := fun j ↦ J' ⟨n₁ + j.1, by omega⟩
  have hJ'_eq : J' = concatBlock J K := by
    ext idx
    by_cases hi : idx.1 < n₁
    · rw [concatBlock_of_lt J K idx hi]
      exact congrFun hJ'.2 ⟨idx.1, hi⟩
    · rw [concatBlock_of_ge J K idx hi]
      dsimp only [K]
      congr 1; ext; dsimp only; omega
  refine blockInterval_concatBlock_subset hn₁ hn₂ (hJ'_eq ▸ hJ'.1) ?_
  rw [← hJ'_eq, blockInterval_eq_Ico_add_blockLen (by omega : 1 ≤ n₁ + n₂)]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hx0 (pow_nonneg goldenRatio_inv_pos.le _)), ?_⟩
  linarith

private lemma inv_pow_mul_omegaCount_le_sq (k : ℕ) :
    Real.goldenRatio⁻¹ ^ k * (omegaCount k : ℝ) ≤ Real.goldenRatio ^ 2 := by
  have hb := (abs_sub_le_iff.mp (abs_inv_pow_mul_omegaCount_sub k)).1
  have hpow : Real.goldenRatio⁻¹ ^ (2 * k + 2) ≤ 1 :=
    pow_le_one₀ goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le
  have hsq5 : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnum : Real.goldenRatio + 1 + 1 < Real.goldenRatio ^ 2 * √5 := by
    rw [Real.goldenRatio_sq]
    nlinarith [Real.one_lt_goldenRatio]
  have hdiv : (Real.goldenRatio + 1) / √5 + 1 / √5 ≤ Real.goldenRatio ^ 2 := by
    rw [← add_div, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    exact hnum.le
  have hdiv2 : Real.goldenRatio⁻¹ ^ (2 * k + 2) / √5 ≤ 1 / √5 :=
    div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg _)
  linarith

private lemma inv_pow_mul_omegaSubCount_zero_le {k : ℕ} (hk : 1 ≤ k) :
    Real.goldenRatio⁻¹ ^ k * (omegaSubCount k 0 : ℝ) ≤ Real.goldenRatio := by
  have hb := (abs_sub_le_iff.mp (abs_inv_pow_mul_omegaSubCount_zero_sub hk)).1
  have hpow : Real.goldenRatio⁻¹ ^ (2 * k + 1) ≤ 1 :=
    pow_le_one₀ goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le
  have hsq5 : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnum : Real.goldenRatio + 1 ≤ Real.goldenRatio * √5 := by
    nlinarith [Real.one_lt_goldenRatio]
  have hdiv : Real.goldenRatio / √5 + 1 / √5 ≤ Real.goldenRatio := by
    rw [← add_div, div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    exact hnum
  have hdiv2 : Real.goldenRatio⁻¹ ^ (2 * k + 1) / √5 ≤ 1 / √5 :=
    div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg _)
  linarith

private lemma abs_one_sub_goldenRatio_div_sqrt5 :
    |1 - Real.goldenRatio / √5| ≤ Real.goldenRatio⁻¹ := by
  have hsq5 : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : Real.goldenRatio < √5 := by linarith [Real.goldenRatio_lt_two]
  rw [abs_of_pos (sub_pos.mpr ((div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr hlt))]
  rw [goldenRatio_inv_eq_sub_one, sub_le_iff_le_add]
  have hsum : (2 : ℝ) ≤ Real.goldenRatio + Real.goldenRatio / √5 := by
    have hgt : (1.5 : ℝ) < Real.goldenRatio := by
      rw [Real.goldenRatio]
      linarith
    have hdiv : (0.5 : ℝ) ≤ Real.goldenRatio / √5 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq5_hi : √5 < 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    linarith
  linarith

end ConcatenationAndExtensions

section PointwiseBounds

/-- Equation `\eqref{gn1}` (`main.tex:304-319`): for $g \in CD([0, 1])$, $n = n_1 + n_2$ with
$n_1, n_2 \ge 1$, and $x \in [0, \varphi^{-1})$,
$|g_n(x) - f_\varphi(x)| \le \varphi^2 \|g'\|_\infty \varphi^{-n_1} + \varphi^{-2n_2}$. -/
theorem remainderPdf_sub_goldenDensity_le_of_lt_inv {g : ℝ → ℝ} (hg : IsSmoothUnitPdf g)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < Real.goldenRatio⁻¹) :
    |remainderPdf g (n₁ + n₂) x - goldenDensity x| ≤
      Real.goldenRatio ^ 2 * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ +
        Real.goldenRatio⁻¹ ^ (2 * n₂) := by
  let avg (J : Fin n₁ → ℕ) : ℝ :=
    (volume.real (blockInterval n₁ J))⁻¹ * ∫ t in blockInterval n₁ J, g t
  have h_sum_avg : ∑ J ∈ omegaFinset n₁, volume.real (blockInterval n₁ J) * avg J = 1 := by
    have h1 : ∀ J ∈ omegaFinset n₁, volume.real (blockInterval n₁ J) * avg J =
        ∫ t in blockInterval n₁ J, g t := fun J hJ ↦ by
      dsimp only [avg]
      rw [mul_inv_cancel_left₀ (volume_real_blockInterval_pos hn₁ hJ).ne']
    rw [Finset.sum_congr rfl h1,
      ← setIntegral_biUnion_finset (omegaFinset n₁) (fun J _ ↦ measurableSet_blockInterval n₁ J)
        (pairwiseDisjoint_blockInterval n₁)
        (fun J hJ ↦ hg.1.2.1.mono_set (blockInterval_subset_Ico hJ)),
      biUnion_blockInterval_eq_Ico, hg.1.2.2]
  have h_avg_nonneg : ∀ J ∈ omegaFinset n₁, 0 ≤ avg J := fun J hJ ↦
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg (measurableSet_blockInterval n₁ J)
        fun t ht ↦ hg.1.1 t (blockInterval_subset_Ico hJ ht))
  rw [remainderPdf_of_lt_inv g (n₁ + n₂) hx0 hx1, goldenDensity_of_lt_inv hx0 hx1, ← sum_omegaExt]
  let S₁ : ℝ := ∑ J ∈ omegaFinset n₁,
    ∑ _J' ∈ omegaExt n₁ n₂ J, Real.goldenRatio⁻¹ ^ (n₁ + n₂) * avg J
  have h_diff1 : |((∑ J ∈ omegaFinset n₁, ∑ J' ∈ omegaExt n₁ n₂ J,
      Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
        g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂))) - S₁)| ≤
      Real.goldenRatio ^ 2 * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ := by
    dsimp only [S₁]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_inner : ∀ J ∈ omegaFinset n₁,
        |∑ J' ∈ omegaExt n₁ n₂ J,
          (Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
              g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) -
            Real.goldenRatio⁻¹ ^ (n₁ + n₂) * avg J)| ≤
        ∑ _J' ∈ omegaExt n₁ n₂ J,
          Real.goldenRatio⁻¹ ^ (n₁ + n₂) * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) := by
      intro J hJ
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J' hJ' ↦ ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg goldenRatio_inv_pos.le _)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg goldenRatio_inv_pos.le _)
      have hJ'_mem : J' ∈ omegaFinset (n₁ + n₂) := (Finset.mem_filter.mp hJ').1
      have hy_mem := eval_point_mem_blockInterval hn₁ hn₂ hJ' hx0
        (lt_of_lt_of_le
          (by simpa only [← pow_succ'] using
            mul_lt_mul_of_pos_right hx1 (pow_pos goldenRatio_inv_pos _))
          (blockLen_ge (by omega) hJ'_mem))
      have hy_ico : blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂) ∈ Ico 0 1 :=
        blockInterval_subset_Ico hJ hy_mem
      have hy_cc : blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂) ∈ Icc 0 1 :=
        Ico_subset_Icc_self hy_ico
      have hv_pos := volume_real_blockInterval_pos hn₁ hJ
      have h_eq : g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - avg J =
          (volume.real (blockInterval n₁ J))⁻¹ *
            ∫ t in blockInterval n₁ J,
              (g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - g t) := by
        dsimp only [avg]
        rw [integral_sub (integrableOn_const (hs := ne_top_of_le_ne_top measure_Ico_lt_top.ne
              (measure_mono (blockInterval_subset_Ico hJ))))
            (hg.1.2.1.mono_set (blockInterval_subset_Ico hJ)),
          setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hv_pos.ne']
      rw [h_eq, abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
      have h_int_bound : |∫ t in blockInterval n₁ J,
          (g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - g t)| ≤
          volume.real (blockInterval n₁ J) * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) := by
        calc |∫ t in blockInterval n₁ J,
              (g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - g t)|
            ≤ ∫ t in blockInterval n₁ J,
                |g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - g t| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _t in blockInterval n₁ J, derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ := by
              refine setIntegral_mono_on
                (integrableOn_abs_sub_of
                  (integrableOn_const (hs := ne_top_of_le_ne_top measure_Ico_lt_top.ne
                    (measure_mono (blockInterval_subset_Ico hJ))))
                  (hg.1.2.1.mono_set (blockInterval_subset_Ico hJ)))
                (integrableOn_const (hs := ne_top_of_le_ne_top measure_Ico_lt_top.ne
                  (measure_mono (blockInterval_subset_Ico hJ))))
                (measurableSet_blockInterval n₁ J) fun t ht ↦ ?_
              have ht_cc : t ∈ Icc 0 1 := Ico_subset_Icc_self (blockInterval_subset_Ico hJ ht)
              refine (hg.abs_sub_le_derivSupNormUnit_mul hy_cc ht_cc).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (derivSupNormUnit_nonneg g)
              have hsubI : t ∈ Ico (blockEndpoint n₁ J) (blockEndpoint n₁ J + blockLen hn₁ J) :=
                blockInterval_eq_Ico_add_blockLen hn₁ J ▸ ht
              have hyI : blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂) ∈
                  Ico (blockEndpoint n₁ J) (blockEndpoint n₁ J + blockLen hn₁ J) :=
                blockInterval_eq_Ico_add_blockLen hn₁ J ▸ hy_mem
              have hlen := blockLen_le_pow hn₁ hJ
              rw [abs_le]
              constructor <;> linarith [hyI.1, hyI.2, hsubI.1, hsubI.2]
          _ = volume.real (blockInterval n₁ J) *
                (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) := by
              rw [setIntegral_const, smul_eq_mul]
      calc (volume.real (blockInterval n₁ J))⁻¹ *
            |∫ t in blockInterval n₁ J,
              (g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - g t)|
          ≤ (volume.real (blockInterval n₁ J))⁻¹ *
              (volume.real (blockInterval n₁ J) * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁)) :=
            mul_le_mul_of_nonneg_left h_int_bound (inv_nonneg.mpr hv_pos.le)
        _ = derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ :=
            inv_mul_cancel_left₀ hv_pos.ne' _
    have h_step : ∑ J ∈ omegaFinset n₁,
          |∑ J' ∈ omegaExt n₁ n₂ J,
            (Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
                g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) -
              Real.goldenRatio⁻¹ ^ (n₁ + n₂) * avg J)| ≤
        ∑ J ∈ omegaFinset n₁, ∑ _J' ∈ omegaExt n₁ n₂ J,
          Real.goldenRatio⁻¹ ^ (n₁ + n₂) * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) :=
      Finset.sum_le_sum fun J hJ ↦ h_inner J hJ
    calc ∑ J ∈ omegaFinset n₁,
          |∑ J' ∈ omegaExt n₁ n₂ J,
              Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
                g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) -
            ∑ _J' ∈ omegaExt n₁ n₂ J, Real.goldenRatio⁻¹ ^ (n₁ + n₂) * avg J|
        ≤ ∑ J ∈ omegaFinset n₁, ∑ _J' ∈ omegaExt n₁ n₂ J,
            Real.goldenRatio⁻¹ ^ (n₁ + n₂) * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) := by
          simpa only [← Finset.sum_sub_distrib] using h_step
      _ = (Real.goldenRatio⁻¹ ^ (n₁ + n₂) * (omegaCount (n₁ + n₂) : ℝ)) *
            (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) := by
          rw [sum_omegaExt, Finset.sum_const, omegaCount_def, nsmul_eq_mul]
          ring
      _ ≤ Real.goldenRatio ^ 2 * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) :=
          mul_le_mul_of_nonneg_right (inv_pow_mul_omegaCount_le_sq (n₁ + n₂))
            (mul_nonneg (derivSupNormUnit_nonneg g) (pow_nonneg goldenRatio_inv_pos.le n₁))
      _ = Real.goldenRatio ^ 2 * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ := by ring
  have h_diff2 : |S₁ - (Real.goldenRatio + 1) / √5| ≤ Real.goldenRatio⁻¹ ^ (2 * n₂) := by
    have hS1_eq : S₁ = ∑ J ∈ omegaFinset n₁,
        (Real.goldenRatio⁻¹ ^ (n₁ + n₂) * ((omegaExt n₁ n₂ J).card : ℝ) *
          (volume.real (blockInterval n₁ J))⁻¹) *
        (volume.real (blockInterval n₁ J) * avg J) := by
      dsimp only [S₁]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul,
        show ((omegaExt n₁ n₂ J).card : ℝ) * (Real.goldenRatio⁻¹ ^ (n₁ + n₂) * avg J) =
          Real.goldenRatio⁻¹ ^ (n₁ + n₂) * ((omegaExt n₁ n₂ J).card : ℝ) *
            ((volume.real (blockInterval n₁ J))⁻¹ *
              (volume.real (blockInterval n₁ J) * avg J)) by
          rw [inv_mul_cancel_left₀ (volume_real_blockInterval_pos hn₁ hJ).ne']; ring]
      ring
    have h_target : (Real.goldenRatio + 1) / √5 =
        ∑ J ∈ omegaFinset n₁,
          ((Real.goldenRatio + 1) / √5) * (volume.real (blockInterval n₁ J) * avg J) := by
      rw [← Finset.mul_sum, h_sum_avg, mul_one]
    rw [hS1_eq, h_target, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_term : ∀ J ∈ omegaFinset n₁,
        |(Real.goldenRatio⁻¹ ^ (n₁ + n₂) * ((omegaExt n₁ n₂ J).card : ℝ) *
            (volume.real (blockInterval n₁ J))⁻¹) *
          (volume.real (blockInterval n₁ J) * avg J) -
          ((Real.goldenRatio + 1) / √5) * (volume.real (blockInterval n₁ J) * avg J)| ≤
        Real.goldenRatio⁻¹ ^ (2 * n₂) * (volume.real (blockInterval n₁ J) * avg J) := by
      intro J hJ
      have hwt : 0 ≤ volume.real (blockInterval n₁ J) * avg J :=
        mul_nonneg ENNReal.toReal_nonneg (h_avg_nonneg J hJ)
      rw [← sub_mul, abs_mul, abs_of_nonneg hwt]
      refine mul_le_mul_of_nonneg_right ?_ hwt
      have hsq5_ge1 : (1 : ℝ) ≤ √5 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      rcases (mem_omegaFinset_iff.mp hJ).1 ⟨n₁ - 1, Nat.sub_lt hn₁ zero_lt_one⟩ with h0 | h1
      · have hJ0 : J ∈ omegaSubFinset n₁ 0 := (mem_omegaSubFinset_iff hn₁).mpr ⟨hJ, h0⟩
        rw [card_omegaExt_of_last_zero hn₁ hn₂ hJ0, volume_real_blockInterval_last_zero hn₁ h0,
          pow_add, mul_assoc (Real.goldenRatio⁻¹ ^ n₁), mul_comm (Real.goldenRatio⁻¹ ^ n₁),
          mul_assoc, mul_inv_cancel₀ (pow_ne_zero n₁ goldenRatio_inv_pos.ne'), mul_one]
        refine (abs_inv_pow_mul_omegaCount_sub n₂).trans ?_
        calc Real.goldenRatio⁻¹ ^ (2 * n₂ + 2) / √5
            ≤ Real.goldenRatio⁻¹ ^ (2 * n₂ + 2) / 1 :=
              div_le_div_of_nonneg_left (pow_nonneg goldenRatio_inv_pos.le _) zero_lt_one hsq5_ge1
          _ = Real.goldenRatio⁻¹ ^ (2 * n₂ + 2) := div_one _
          _ ≤ Real.goldenRatio⁻¹ ^ (2 * n₂) :=
              pow_le_pow_of_le_one goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le (by omega)
      · have hJ1 : J ∈ omegaSubFinset n₁ 1 := (mem_omegaSubFinset_iff hn₁).mpr ⟨hJ, h1⟩
        rw [card_omegaExt_of_last_one hn₁ hn₂ hJ1, volume_real_blockInterval_last_one hn₁ h1]
        have hcoeff : Real.goldenRatio⁻¹ ^ (n₁ + n₂) * (omegaCount (n₂ - 1) : ℝ) *
            (Real.goldenRatio⁻¹ ^ (n₁ + 1))⁻¹ =
            Real.goldenRatio⁻¹ ^ (n₂ - 1) * (omegaCount (n₂ - 1) : ℝ) := by
          have hexp : n₁ + n₂ = (n₁ + 1) + (n₂ - 1) := by omega
          rw [hexp, pow_add, mul_assoc (Real.goldenRatio⁻¹ ^ (n₁ + 1)),
            mul_comm (Real.goldenRatio⁻¹ ^ (n₁ + 1)), mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero (n₁ + 1) goldenRatio_inv_pos.ne'), mul_one]
        rw [hcoeff]
        refine (abs_inv_pow_mul_omegaCount_sub (n₂ - 1)).trans ?_
        have hexp2 : 2 * (n₂ - 1) + 2 = 2 * n₂ := by omega
        rw [hexp2]
        exact div_le_self (pow_nonneg goldenRatio_inv_pos.le _) hsq5_ge1
    calc ∑ J ∈ omegaFinset n₁,
          |(Real.goldenRatio⁻¹ ^ (n₁ + n₂) * ((omegaExt n₁ n₂ J).card : ℝ) *
              (volume.real (blockInterval n₁ J))⁻¹) *
            (volume.real (blockInterval n₁ J) * avg J) -
            ((Real.goldenRatio + 1) / √5) * (volume.real (blockInterval n₁ J) * avg J)|
        ≤ ∑ J ∈ omegaFinset n₁,
            Real.goldenRatio⁻¹ ^ (2 * n₂) * (volume.real (blockInterval n₁ J) * avg J) :=
          Finset.sum_le_sum h_term
      _ = Real.goldenRatio⁻¹ ^ (2 * n₂) := by rw [← Finset.mul_sum, h_sum_avg, mul_one]
  rw [add_comm (1 : ℝ) Real.goldenRatio]
  calc |(∑ J ∈ omegaFinset n₁, ∑ J' ∈ omegaExt n₁ n₂ J,
          Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
            g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂))) -
        (Real.goldenRatio + 1) / √5|
      ≤ |((∑ J ∈ omegaFinset n₁, ∑ J' ∈ omegaExt n₁ n₂ J,
          Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
            g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂))) - S₁)| +
        |S₁ - (Real.goldenRatio + 1) / √5| := abs_sub_le _ _ _
    _ ≤ Real.goldenRatio ^ 2 * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ +
          Real.goldenRatio⁻¹ ^ (2 * n₂) := add_le_add h_diff1 h_diff2

/-- Equation `\eqref{gn2}` (`main.tex:321-330`): for $g \in CD([0, 1])$, $n = n_1 + n_2$ with
$n_1, n_2 \ge 1$, and $x \in [\varphi^{-1}, 1)$,
$|g_n(x) - f_\varphi(x)| \le \varphi \|g'\|_\infty \varphi^{-n_1} + \varphi^{-(2n_2 - 1)}$. -/
theorem remainderPdf_sub_goldenDensity_le_of_inv_le {g : ℝ → ℝ} (hg : IsSmoothUnitPdf g)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {x : ℝ}
    (hx0 : Real.goldenRatio⁻¹ ≤ x) (hx1 : x < 1) :
    |remainderPdf g (n₁ + n₂) x - goldenDensity x| ≤
      Real.goldenRatio * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ +
        Real.goldenRatio⁻¹ ^ (2 * n₂ - 1) := by
  let avg (J : Fin n₁ → ℕ) : ℝ :=
    (volume.real (blockInterval n₁ J))⁻¹ * ∫ t in blockInterval n₁ J, g t
  have h_sum_avg : ∑ J ∈ omegaFinset n₁, volume.real (blockInterval n₁ J) * avg J = 1 := by
    have h1 : ∀ J ∈ omegaFinset n₁, volume.real (blockInterval n₁ J) * avg J =
        ∫ t in blockInterval n₁ J, g t := fun J hJ ↦ by
      dsimp only [avg]
      rw [mul_inv_cancel_left₀ (volume_real_blockInterval_pos hn₁ hJ).ne']
    rw [Finset.sum_congr rfl h1,
      ← setIntegral_biUnion_finset (omegaFinset n₁) (fun J _ ↦ measurableSet_blockInterval n₁ J)
        (pairwiseDisjoint_blockInterval n₁)
        (fun J hJ ↦ hg.1.2.1.mono_set (blockInterval_subset_Ico hJ)),
      biUnion_blockInterval_eq_Ico, hg.1.2.2]
  have h_avg_nonneg : ∀ J ∈ omegaFinset n₁, 0 ≤ avg J := fun J hJ ↦
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg (measurableSet_blockInterval n₁ J)
        fun t ht ↦ hg.1.1 t (blockInterval_subset_Ico hJ ht))
  rw [remainderPdf_of_inv_le g (n₁ + n₂) hx0 hx1, goldenDensity_of_inv_le hx0 hx1,
    ← sum_omegaExtZero]
  let S₁ : ℝ := ∑ J ∈ omegaFinset n₁,
    ∑ _J' ∈ omegaExtZero n₁ n₂ J, Real.goldenRatio⁻¹ ^ (n₁ + n₂) * avg J
  have h_diff1 : |((∑ J ∈ omegaFinset n₁, ∑ J' ∈ omegaExtZero n₁ n₂ J,
      Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
        g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂))) - S₁)| ≤
      Real.goldenRatio * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ := by
    dsimp only [S₁]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_inner : ∀ J ∈ omegaFinset n₁,
        |∑ J' ∈ omegaExtZero n₁ n₂ J,
          (Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
              g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) -
            Real.goldenRatio⁻¹ ^ (n₁ + n₂) * avg J)| ≤
        ∑ _J' ∈ omegaExtZero n₁ n₂ J,
          Real.goldenRatio⁻¹ ^ (n₁ + n₂) * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) := by
      intro J hJ
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J' hJ' ↦ ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg goldenRatio_inv_pos.le _)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg goldenRatio_inv_pos.le _)
      have hJ'_ext : J' ∈ omegaExt n₁ n₂ J := by
        rw [omegaExtZero, Finset.mem_filter, mem_omegaSubFinset_iff (by omega)] at hJ'
        rw [omegaExt, Finset.mem_filter]
        exact ⟨hJ'.1.1, hJ'.2⟩
      have hJ'_last : J' ⟨n₁ + n₂ - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 0 :=
        ((mem_omegaSubFinset_iff (by omega)).mp (Finset.mem_filter.mp hJ').1).2
      have hlen_eq : blockLen (by omega : 1 ≤ n₁ + n₂) J' = Real.goldenRatio⁻¹ ^ (n₁ + n₂) := by
        rw [blockLen, hJ'_last]
        simp
      have hx_bound :
          x * Real.goldenRatio⁻¹ ^ (n₁ + n₂) < blockLen (by omega : 1 ≤ n₁ + n₂) J' := by
        rw [hlen_eq]
        simpa only [one_mul] using mul_lt_mul_of_pos_right hx1 (pow_pos goldenRatio_inv_pos _)
      have hy_mem := eval_point_mem_blockInterval hn₁ hn₂ hJ'_ext
        (goldenRatio_inv_pos.le.trans hx0) hx_bound
      have hy_ico : blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂) ∈ Ico 0 1 :=
        blockInterval_subset_Ico hJ hy_mem
      have hy_cc : blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂) ∈ Icc 0 1 :=
        Ico_subset_Icc_self hy_ico
      have hv_pos := volume_real_blockInterval_pos hn₁ hJ
      have h_eq : g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - avg J =
          (volume.real (blockInterval n₁ J))⁻¹ *
            ∫ t in blockInterval n₁ J,
              (g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - g t) := by
        dsimp only [avg]
        rw [integral_sub (integrableOn_const (hs := ne_top_of_le_ne_top measure_Ico_lt_top.ne
              (measure_mono (blockInterval_subset_Ico hJ))))
            (hg.1.2.1.mono_set (blockInterval_subset_Ico hJ)),
          setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hv_pos.ne']
      rw [h_eq, abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
      have h_int_bound : |∫ t in blockInterval n₁ J,
          (g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - g t)| ≤
          volume.real (blockInterval n₁ J) * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) := by
        calc |∫ t in blockInterval n₁ J,
              (g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - g t)|
            ≤ ∫ t in blockInterval n₁ J,
                |g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - g t| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _t in blockInterval n₁ J, derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ := by
              refine setIntegral_mono_on
                (integrableOn_abs_sub_of
                  (integrableOn_const (hs := ne_top_of_le_ne_top measure_Ico_lt_top.ne
                    (measure_mono (blockInterval_subset_Ico hJ))))
                  (hg.1.2.1.mono_set (blockInterval_subset_Ico hJ)))
                (integrableOn_const (hs := ne_top_of_le_ne_top measure_Ico_lt_top.ne
                  (measure_mono (blockInterval_subset_Ico hJ))))
                (measurableSet_blockInterval n₁ J) fun t ht ↦ ?_
              have ht_cc : t ∈ Icc 0 1 := Ico_subset_Icc_self (blockInterval_subset_Ico hJ ht)
              refine (hg.abs_sub_le_derivSupNormUnit_mul hy_cc ht_cc).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (derivSupNormUnit_nonneg g)
              have hsubI : t ∈ Ico (blockEndpoint n₁ J) (blockEndpoint n₁ J + blockLen hn₁ J) :=
                blockInterval_eq_Ico_add_blockLen hn₁ J ▸ ht
              have hyI : blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂) ∈
                  Ico (blockEndpoint n₁ J) (blockEndpoint n₁ J + blockLen hn₁ J) :=
                blockInterval_eq_Ico_add_blockLen hn₁ J ▸ hy_mem
              have hlen := blockLen_le_pow hn₁ hJ
              rw [abs_le]
              constructor <;> linarith [hyI.1, hyI.2, hsubI.1, hsubI.2]
          _ = volume.real (blockInterval n₁ J) *
                (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) := by
              rw [setIntegral_const, smul_eq_mul]
      calc (volume.real (blockInterval n₁ J))⁻¹ *
            |∫ t in blockInterval n₁ J,
              (g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) - g t)|
          ≤ (volume.real (blockInterval n₁ J))⁻¹ *
              (volume.real (blockInterval n₁ J) * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁)) :=
            mul_le_mul_of_nonneg_left h_int_bound (inv_nonneg.mpr hv_pos.le)
        _ = derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ :=
            inv_mul_cancel_left₀ hv_pos.ne' _
    have h_step : ∑ J ∈ omegaFinset n₁,
          |∑ J' ∈ omegaExtZero n₁ n₂ J,
            (Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
                g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) -
              Real.goldenRatio⁻¹ ^ (n₁ + n₂) * avg J)| ≤
        ∑ J ∈ omegaFinset n₁, ∑ _J' ∈ omegaExtZero n₁ n₂ J,
          Real.goldenRatio⁻¹ ^ (n₁ + n₂) * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) :=
      Finset.sum_le_sum fun J hJ ↦ h_inner J hJ
    calc ∑ J ∈ omegaFinset n₁,
          |∑ J' ∈ omegaExtZero n₁ n₂ J,
              Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
                g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂)) -
            ∑ _J' ∈ omegaExtZero n₁ n₂ J, Real.goldenRatio⁻¹ ^ (n₁ + n₂) * avg J|
        ≤ ∑ J ∈ omegaFinset n₁, ∑ _J' ∈ omegaExtZero n₁ n₂ J,
            Real.goldenRatio⁻¹ ^ (n₁ + n₂) * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) := by
          simpa only [← Finset.sum_sub_distrib] using h_step
      _ = (Real.goldenRatio⁻¹ ^ (n₁ + n₂) * (omegaSubCount (n₁ + n₂) 0 : ℝ)) *
            (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) := by
          rw [sum_omegaExtZero, Finset.sum_const, omegaSubCount_def, nsmul_eq_mul]
          ring
      _ ≤ Real.goldenRatio * (derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁) :=
          mul_le_mul_of_nonneg_right (inv_pow_mul_omegaSubCount_zero_le (by omega))
            (mul_nonneg (derivSupNormUnit_nonneg g) (pow_nonneg goldenRatio_inv_pos.le n₁))
      _ = Real.goldenRatio * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ := by ring
  have h_diff2 : |S₁ - Real.goldenRatio / √5| ≤ Real.goldenRatio⁻¹ ^ (2 * n₂ - 1) := by
    have hS1_eq : S₁ = ∑ J ∈ omegaFinset n₁,
        (Real.goldenRatio⁻¹ ^ (n₁ + n₂) * ((omegaExtZero n₁ n₂ J).card : ℝ) *
          (volume.real (blockInterval n₁ J))⁻¹) *
        (volume.real (blockInterval n₁ J) * avg J) := by
      dsimp only [S₁]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul,
        show ((omegaExtZero n₁ n₂ J).card : ℝ) * (Real.goldenRatio⁻¹ ^ (n₁ + n₂) * avg J) =
          Real.goldenRatio⁻¹ ^ (n₁ + n₂) * ((omegaExtZero n₁ n₂ J).card : ℝ) *
            ((volume.real (blockInterval n₁ J))⁻¹ *
              (volume.real (blockInterval n₁ J) * avg J)) by
          rw [inv_mul_cancel_left₀ (volume_real_blockInterval_pos hn₁ hJ).ne']; ring]
      ring
    have h_target : Real.goldenRatio / √5 =
        ∑ J ∈ omegaFinset n₁,
          (Real.goldenRatio / √5) * (volume.real (blockInterval n₁ J) * avg J) := by
      rw [← Finset.mul_sum, h_sum_avg, mul_one]
    rw [hS1_eq, h_target, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_term : ∀ J ∈ omegaFinset n₁,
        |(Real.goldenRatio⁻¹ ^ (n₁ + n₂) * ((omegaExtZero n₁ n₂ J).card : ℝ) *
            (volume.real (blockInterval n₁ J))⁻¹) *
          (volume.real (blockInterval n₁ J) * avg J) -
          (Real.goldenRatio / √5) * (volume.real (blockInterval n₁ J) * avg J)| ≤
        Real.goldenRatio⁻¹ ^ (2 * n₂ - 1) * (volume.real (blockInterval n₁ J) * avg J) := by
      intro J hJ
      have hwt : 0 ≤ volume.real (blockInterval n₁ J) * avg J :=
        mul_nonneg ENNReal.toReal_nonneg (h_avg_nonneg J hJ)
      rw [← sub_mul, abs_mul, abs_of_nonneg hwt]
      refine mul_le_mul_of_nonneg_right ?_ hwt
      have hsq5_ge1 : (1 : ℝ) ≤ √5 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      rcases (mem_omegaFinset_iff.mp hJ).1 ⟨n₁ - 1, Nat.sub_lt hn₁ zero_lt_one⟩ with h0 | h1
      · have hJ0 : J ∈ omegaSubFinset n₁ 0 := (mem_omegaSubFinset_iff hn₁).mpr ⟨hJ, h0⟩
        rw [card_omegaExtZero_of_last_zero hn₁ hn₂ hJ0, volume_real_blockInterval_last_zero hn₁ h0,
          pow_add, mul_assoc (Real.goldenRatio⁻¹ ^ n₁), mul_comm (Real.goldenRatio⁻¹ ^ n₁),
          mul_assoc, mul_inv_cancel₀ (pow_ne_zero n₁ goldenRatio_inv_pos.ne'), mul_one]
        refine (abs_inv_pow_mul_omegaSubCount_zero_sub hn₂).trans ?_
        calc Real.goldenRatio⁻¹ ^ (2 * n₂ + 1) / √5
            ≤ Real.goldenRatio⁻¹ ^ (2 * n₂ + 1) / 1 :=
              div_le_div_of_nonneg_left (pow_nonneg goldenRatio_inv_pos.le _) zero_lt_one hsq5_ge1
          _ = Real.goldenRatio⁻¹ ^ (2 * n₂ + 1) := div_one _
          _ ≤ Real.goldenRatio⁻¹ ^ (2 * n₂ - 1) :=
              pow_le_pow_of_le_one goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le (by omega)
      · have hJ1 : J ∈ omegaSubFinset n₁ 1 := (mem_omegaSubFinset_iff hn₁).mpr ⟨hJ, h1⟩
        rcases eq_or_lt_of_le hn₂ with rfl | hn₂_ge2
        · rw [card_omegaExtZero_of_last_one_eq_one hn₁ hJ1,
            volume_real_blockInterval_last_one hn₁ h1, Nat.cast_one, mul_one,
            mul_inv_cancel₀ (pow_ne_zero (n₁ + 1) goldenRatio_inv_pos.ne')]
          simpa using abs_one_sub_goldenRatio_div_sqrt5
        · rw [card_omegaExtZero_of_last_one_ge_two hn₁ hn₂_ge2 hJ1,
            volume_real_blockInterval_last_one hn₁ h1]
          have hcoeff : Real.goldenRatio⁻¹ ^ (n₁ + n₂) * (omegaSubCount (n₂ - 1) 0 : ℝ) *
              (Real.goldenRatio⁻¹ ^ (n₁ + 1))⁻¹ =
              Real.goldenRatio⁻¹ ^ (n₂ - 1) * (omegaSubCount (n₂ - 1) 0 : ℝ) := by
            have hexp : n₁ + n₂ = (n₁ + 1) + (n₂ - 1) := by omega
            rw [hexp, pow_add, mul_assoc (Real.goldenRatio⁻¹ ^ (n₁ + 1)),
              mul_comm (Real.goldenRatio⁻¹ ^ (n₁ + 1)), mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero (n₁ + 1) goldenRatio_inv_pos.ne'), mul_one]
          rw [hcoeff]
          refine (abs_inv_pow_mul_omegaSubCount_zero_sub (by omega)).trans ?_
          have hexp2 : 2 * (n₂ - 1) + 1 = 2 * n₂ - 1 := by omega
          rw [hexp2]
          exact div_le_self (pow_nonneg goldenRatio_inv_pos.le _) hsq5_ge1
    calc ∑ J ∈ omegaFinset n₁,
          |(Real.goldenRatio⁻¹ ^ (n₁ + n₂) * ((omegaExtZero n₁ n₂ J).card : ℝ) *
              (volume.real (blockInterval n₁ J))⁻¹) *
            (volume.real (blockInterval n₁ J) * avg J) -
            (Real.goldenRatio / √5) * (volume.real (blockInterval n₁ J) * avg J)|
        ≤ ∑ J ∈ omegaFinset n₁,
            Real.goldenRatio⁻¹ ^ (2 * n₂ - 1) * (volume.real (blockInterval n₁ J) * avg J) :=
          Finset.sum_le_sum h_term
      _ = Real.goldenRatio⁻¹ ^ (2 * n₂ - 1) := by rw [← Finset.mul_sum, h_sum_avg, mul_one]
  calc |(∑ J ∈ omegaFinset n₁, ∑ J' ∈ omegaExtZero n₁ n₂ J,
          Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
            g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂))) -
        Real.goldenRatio / √5|
      ≤ |((∑ J ∈ omegaFinset n₁, ∑ J' ∈ omegaExtZero n₁ n₂ J,
          Real.goldenRatio⁻¹ ^ (n₁ + n₂) *
            g (blockEndpoint (n₁ + n₂) J' + x * Real.goldenRatio⁻¹ ^ (n₁ + n₂))) - S₁)| +
        |S₁ - Real.goldenRatio / √5| := abs_sub_le _ _ _
    _ ≤ Real.goldenRatio * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ +
          Real.goldenRatio⁻¹ ^ (2 * n₂ - 1) := add_le_add h_diff1 h_diff2

/-- Equation `\eqref{gn-fT}` (`main.tex:333-335`): uniform bound on $[0, 1)$ combining
`\eqref{gn1}` and `\eqref{gn2}` for $g \in CD([0, 1])$ and $n = n_1 + n_2$ ($n_1, n_2 \ge 1$). -/
theorem remainderPdf_sub_goldenDensity_le {g : ℝ → ℝ} (hg : IsSmoothUnitPdf g)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    |remainderPdf g (n₁ + n₂) x - goldenDensity x| ≤
      Real.goldenRatio ^ 2 * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ +
        Real.goldenRatio⁻¹ ^ (2 * n₂ - 1) := by
  rcases lt_or_ge x Real.goldenRatio⁻¹ with hlt | hge
  · refine (remainderPdf_sub_goldenDensity_le_of_lt_inv hg hn₁ hn₂ hx.1 hlt).trans ?_
    exact add_le_add_right
      (pow_le_pow_of_le_one goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le (by omega)) _
  · refine (remainderPdf_sub_goldenDensity_le_of_inv_le hg hn₁ hn₂ hge hx.2).trans ?_
    have hphi : Real.goldenRatio ≤ Real.goldenRatio ^ 2 := by
      nlinarith [Real.one_lt_goldenRatio]
    have hmul : Real.goldenRatio * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ ≤
        Real.goldenRatio ^ 2 * derivSupNormUnit g * Real.goldenRatio⁻¹ ^ n₁ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hphi (derivSupNormUnit_nonneg g))
        (pow_nonneg goldenRatio_inv_pos.le n₁)
    exact add_le_add_left hmul _

end PointwiseBounds

end Papers.arxiv_2312_09652
