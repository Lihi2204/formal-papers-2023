module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.Defs
public import Papers.arxiv_2304_14748.TractabilityDefs
public import Papers.arxiv_2304_14748.PeriodicApprox
public import Papers.arxiv_2304_14748.TractabilityEquiv
public import Papers.arxiv_2304_14748.MainBoundsCore

import PaperLib.Analysis.Approximation.L2SamplingWidth.WeightedLeastSquares
import PaperLib.Analysis.Matrix.SpectralPartition.Subsampling

/-!
# Main Sampling-Number and Information-Complexity Upper Bounds

Formalizes Subsection 2.4 and Section 3 (Theorems 2.1, 2.2, 2.3, 2.4) of Geng and Wang
(`arXiv:2304.14748`), bounding worst-case $L_\infty$-sampling numbers $g_n$ in reproducing kernel
Hilbert spaces and periodic smoothness spaces $H^\omega(\mathbb{T}^d)$ via weighted least squares
and the subsampling/dyadic tail bounds in `MainBoundsCore`, and deducing the
information-complexity comparison
$n^\star(\varepsilon, d; \Lambda^{\mathrm{std}}) \le 2 c_1 n^\star(\varepsilon / c_2, d;
\Lambda^{\mathrm{all}})$ and all twelve tractability equivalences for $\mathrm{APP}_{\infty, d}$.

## Main declarations

* `Papers.arxiv_2304_14748.thm2_1_samplingNumber_rkhs_le`: Theorem 2.1 upper bound on
  $g_{c_1 m}(I_{\infty, d})^2$.
* `Papers.arxiv_2304_14748.thm2_2_samplingNumber_periodic_le`,
  `thm2_2_minWorstCaseErr_periodic_le`: Theorem 2.2 sharp periodic sampling bound
  $g_{c_1 m}(\mathrm{APP}_{\infty, d}) \le c_2 a_{m+1}(\mathrm{APP}_{\infty, d})$.
* `Papers.arxiv_2304_14748.thm2_3_infoComplexity_std_le`, `thm2_4_periodic_tractability`:
  Theorem 2.3 information-complexity comparison and Theorem 2.4 instantiation for
  $\mathrm{APP} = \{\mathrm{APP}_{\infty, d}\}_{d \ge 1}$.

## Source correspondence

From `main.tex` (`arXiv:2304.14748`, Subsection 2.4 and Section 3):
* Subsection 2.4 (`\label{thm2.1}`–`\label{2.19}`, Theorems 2.1–2.4):
  `thm2_1_samplingNumber_rkhs_le`, `thm2_2_samplingNumber_periodic_le`,
  `thm2_2_minWorstCaseErr_periodic_le`, `thm2_3_infoComplexity_std_le`,
  `thm2_4_periodic_tractability`.
* Section 3 (proofs of Theorems 2.1–2.3, building on Lemmas 3.1–3.3 in `MainBoundsCore`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2304_14748

/-! ### 1. Theorem 2.1: Upper Bound on $g_{c_1 m}(I_{\infty, d})^2$ -/

section Theorem21

private lemma rkhs_nonempty_domain {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) : Nonempty D := by
  refine isEmpty_or_nonempty D |>.resolve_left fun hempty ↦ ?_
  have hsub : Subsingleton H :=
    (RKHS.coeCLM_injective (𝕜 := 𝕜) (H := H) (X := D) (V := 𝕜)).subsingleton
  have he0 : sys.e 0 = 0 := Subsingleton.elim _ _
  have hnorm1 : ‖sys.e 0‖ = 1 := sys.e.orthonormal.1 0
  rw [he0, norm_zero] at hnorm1
  exact zero_ne_one hnorm1

private lemma christoffelSup_nonneg {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) (m : ℕ)
    (hbdd : BddAbove (Set.range fun x : D ↦ christoffelAt sys m x)) :
    0 ≤ christoffelSup sys m := by
  obtain ⟨x₀⟩ := rkhs_nonempty_domain sys
  rw [christoffelSup_def]
  exact (christoffelAt_nonneg sys m x₀).trans (le_csSup hbdd ⟨x₀, rfl⟩)

private lemma tsum_ite_le_eq_tsum_add {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (m : ℕ) (g : ℕ → α) :
    (∑' k : ℕ, if m ≤ k then g k else 0) = ∑' k : ℕ, g (k + m) := by
  have hinj : ∑' k : ℕ, (if m ≤ k + m then g (k + m) else 0) =
      ∑' k : ℕ, if m ≤ k then g k else 0 :=
    (add_left_injective m).tsum_eq (f := fun k ↦ if m ≤ k then g k else 0) fun k hk ↦ by
      rw [Function.mem_support] at hk
      have hmk : m ≤ k := by
        by_contra h
        exact hk (ite_eq_right h)
      exact ⟨k - m, Nat.sub_add_cancel hmk⟩
  rw [← hinj]
  exact tsum_congr fun k ↦ ite_eq_left (Nat.le_add_left m k)

private lemma gamma_m_sq_le_half_tail {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [MeasurableSpace D]
    {ϱ : Measure D} (sys : SingularSystem 𝕜 H D ϱ) {m : ℕ} (hm : 1 ≤ m) :
    max (sys.σ m ^ 2) ((m : ℝ)⁻¹ * ∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0) ≤
      (2 / (m : ℝ)) * ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsum_half : Summable fun k : ℕ ↦ if m / 2 ≤ k then sys.σ k ^ 2 else 0 :=
    sys.summable_σ_sq.of_nonneg_of_le
      (fun k ↦ by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl)
      (fun k ↦ by
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _)
  have hterm1 : sys.σ m ^ 2 ≤ (2 / (m : ℝ)) * ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0 := by
    let I : Finset ℕ := Finset.Icc (m / 2) m
    have hcard : m ≤ 2 * I.card := by
      have hcard_eq : I.card = m + 1 - m / 2 := Nat.card_Icc (m / 2) m
      omega
    have hsum_I : ((I.card : ℕ) : ℝ) * sys.σ m ^ 2 ≤
        ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0 := by
      have h1 : ((I.card : ℕ) : ℝ) * sys.σ m ^ 2 ≤ ∑ k ∈ I, sys.σ k ^ 2 := by
        calc ((I.card : ℕ) : ℝ) * sys.σ m ^ 2
            = ∑ _k ∈ I, sys.σ m ^ 2 := by simp
          _ ≤ ∑ k ∈ I, sys.σ k ^ 2 := Finset.sum_le_sum fun k hk ↦
              pow_le_pow_left₀ (sys.σ_pos m).le
                (sys.σ_antitone (Finset.mem_Icc.mp hk).2) 2
      have h2 : (∑ k ∈ I, sys.σ k ^ 2) = ∑ k ∈ I, if m / 2 ≤ k then sys.σ k ^ 2 else 0 :=
        Finset.sum_congr rfl fun k hk ↦
          (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hk).1 h).symm
      rw [h2] at h1
      exact h1.trans (hsum_half.sum_le_tsum I fun k _ ↦ by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl)
    have hcard_cast : (m : ℝ) ≤ 2 * ((I.card : ℕ) : ℝ) := by exact_mod_cast hcard
    calc sys.σ m ^ 2
        = ((m : ℝ) * sys.σ m ^ 2) / (m : ℝ) := (mul_div_cancel_left₀ _ hm_pos.ne').symm
      _ ≤ ((2 * ((I.card : ℕ) : ℝ)) * sys.σ m ^ 2) / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_cast (sq_nonneg _)) hm_pos.le
      _ = (2 / (m : ℝ)) * (((I.card : ℕ) : ℝ) * sys.σ m ^ 2) := by ring
      _ ≤ (2 / (m : ℝ)) * ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0 :=
          mul_le_mul_of_nonneg_left hsum_I (by positivity)
  have hterm2 : ((m : ℝ)⁻¹ * ∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0) ≤
      (2 / (m : ℝ)) * ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0 := by
    have hsum_m : Summable fun k : ℕ ↦ if m ≤ k then sys.σ k ^ 2 else 0 :=
      sys.summable_σ_sq.of_nonneg_of_le
        (fun k ↦ by
          split_ifs
          · exact sq_nonneg _
          · exact le_rfl)
        (fun k ↦ by
          split_ifs
          · exact le_rfl
          · exact sq_nonneg _)
    have hle_tsum : (∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0) ≤
        ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0 :=
      hsum_m.tsum_le_tsum (fun k ↦ by
        split_ifs <;> first | exact le_rfl | exact sq_nonneg _ | omega) hsum_half
    have hnn : 0 ≤ ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0 :=
      tsum_nonneg fun k ↦ by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    calc (m : ℝ)⁻¹ * (∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0)
        ≤ (m : ℝ)⁻¹ * (∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left hle_tsum (inv_nonneg.mpr hm_pos.le)
      _ ≤ (2 / (m : ℝ)) * (∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0) := by
          have h1 : (m : ℝ)⁻¹ ≤ 2 / (m : ℝ) := by
            rw [← one_div]
            exact div_le_div_of_nonneg_right (by norm_num) hm_pos.le
          exact mul_le_mul_of_nonneg_right h1 hnn
  exact max_le hterm1 hterm2

/-- **Theorem 2.1**: there exist absolute constants `c₁, c₂ : ℕ` (`1 ≤ c₁`,
`1 ≤ c₂`) such that for every RKHS with continuous kernel on a compact probability space `(D, ϱ)`
and every `1 ≤ m`,
$$g_{c_1 m}(I_{\infty, d})^2 \le c_2 \max \left\{\frac{N_{\varrho_d}(m)}{m}
  \sum_{k \ge \lfloor m/2 \rfloor} \sigma_{k,d}^2,
  \sum_{k \ge \max(1, \lfloor m/4 \rfloor)} \frac{N_{\varrho_d}(4k)}{k} \sigma_{k,d}^2\right\}$$
(the `max 1` avoids the 0-indexed `k = 0` term when `m < 4`). -/
theorem thm2_1_samplingNumber_rkhs_le :
    ∃ c₁ c₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        [CompleteSpace H] [RKHS 𝕜 H D 𝕜] [TopologicalSpace D] [CompactSpace D]
        [MeasurableSpace D] {ϱ : Measure D} [IsProbabilityMeasure ϱ]
        (hK_cont : Continuous fun p : D × D ↦ RKHS.kernel H p.1 p.2)
        (sys : SingularSystem 𝕜 H D ϱ) {m : ℕ}, 1 ≤ m →
        (∀ k, BddAbove (Set.range fun x : D ↦ christoffelAt sys k x)) →
        (Summable fun k : ℕ ↦
          if max 1 (m / 4) ≤ k then christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 else 0) →
        samplingNumber 𝕜 H D (rkhsEmbeddingCont 𝕜 H D hK_cont) (c₁ * m) ^ 2 ≤
          (c₂ : ℝ) * max
            ((christoffelSup sys m / (m : ℝ)) * ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0)
            (∑' k : ℕ,
              if max 1 (m / 4) ≤ k then
                christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2
              else 0) := by
  refine ⟨3 * Matrix.twoBlockSubsamplingConst, 640, ?_, by norm_num, ?_⟩
  · have := Matrix.twoBlockSubsamplingConst_pos; omega
  intro 𝕜 H D _ _ _ _ _ _ _ _ ϱ _ hK_cont sys m hm hbdd hsum
  obtain ⟨n, x, lam, hn_le, hlam_pos, hframe, htail⟩ :=
    lemma3_1_and_3_2_tail_sampling_bound sys hm
  let φ : Fin m → Lp 𝕜 2 ϱ := fun a ↦ (sys.memLp_η a.1).toLp (sys.η a.1)
  have hφ_orth : Orthonormal 𝕜 φ := by
    rw [orthonormal_iff_ite]
    intro a b
    dsimp only [φ]
    exact (orthonormal_iff_ite.mp sys.orthonormal_η a.1 b.1).trans (by simp [Fin.ext_iff])
  obtain ⟨ψ_rec, hψ_rec⟩ := exists_weightedLeastSquares_lp_recovery hφ_orth
    (fun a ↦ sys.η a.1) x (fun s ↦ (hlam_pos s).le) (by norm_num : (0 : ℝ) < 1 / 2) hframe
  let recH : (Fin n → 𝕜) → H := fun y ↦
    ∑ a : Fin m, (⟪φ a, ∑ s : Fin n, y s • ψ_rec s⟫_𝕜 * (sys.σ a.1 : 𝕜)⁻¹) • sys.e a.1
  let Φ : (Fin n → 𝕜) → C(D, 𝕜) := fun y ↦ rkhsEmbeddingCont 𝕜 H D hK_cont (recH y)
  have hΦ_sub : ∀ (y₁ y₂ : Fin n → 𝕜), Φ y₁ - Φ y₂ = Φ (y₁ - y₂) := by
    intro y₁ y₂
    have hrec_sub : recH y₁ - recH y₂ = recH (y₁ - y₂) := by
      dsimp only [recH]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsum_sub : (∑ s : Fin n, y₁ s • ψ_rec s) - (∑ s : Fin n, y₂ s • ψ_rec s) =
          ∑ s : Fin n, (y₁ - y₂) s • ψ_rec s := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Pi.sub_apply, sub_smul]
      rw [← sub_smul, ← sub_mul, ← inner_sub_right, hsum_sub]
    dsimp only [Φ]
    rw [← map_sub, hrec_sub]
  have hΦ_proj : ∀ f : H, Φ (fun s ↦ rkhsProj sys m f (x s)) =
      rkhsEmbeddingCont 𝕜 H D hK_cont (rkhsProj sys m f) := by
    intro f
    dsimp only [Φ]
    congr 1
    let u : Fin m → 𝕜 := fun a ↦ ⟪sys.e a.1, f⟫_𝕜 * (sys.σ a.1 : 𝕜)
    let g₀ : Lp 𝕜 2 ϱ := ∑ a : Fin m, u a • φ a
    have hg₀_inner : ∀ b : Fin m, ⟪φ b, g₀⟫_𝕜 = u b := fun b ↦ by
      dsimp only [g₀]
      rw [inner_sum, Finset.sum_eq_single b]
      · rw [inner_smul_right, orthonormal_iff_ite.mp hφ_orth b b,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      · intro a _ hab
        rw [inner_smul_right, orthonormal_iff_ite.mp hφ_orth b a,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hab, mul_zero]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hy₀_eq : ∀ s : Fin n,
        rkhsProj sys m f (x s) = ∑ a : Fin m, ⟪φ a, g₀⟫_𝕜 * sys.η a.1 (x s) := by
      intro s
      rw [rkhsProj_apply]
      have hrange : (∑ k ∈ Finset.range m, ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k (x s))) =
          ∑ a : Fin m, ⟪sys.e a.1, f⟫_𝕜 * ((sys.σ a.1 : 𝕜) * sys.η a.1 (x s)) :=
        (Fin.sum_univ_eq_sum_range
          (fun k ↦ ⟪sys.e k, f⟫_𝕜 * ((sys.σ k : 𝕜) * sys.η k (x s))) m).symm
      rw [hrange]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hg₀_inner a]
      dsimp only [u]
      ring
    have hzero_err := hψ_rec g₀ (fun s ↦ rkhsProj sys m f (x s))
    have hrhs0 : ‖g₀ - ∑ a : Fin m, ⟪φ a, g₀⟫_𝕜 • φ a‖ ^ 2 +
        (1 / 2 : ℝ)⁻¹ * ∑ s : Fin n, lam s *
          ‖rkhsProj sys m f (x s) - ∑ a : Fin m, ⟪φ a, g₀⟫_𝕜 * sys.η a.1 (x s)‖ ^ 2 = 0 := by
      have hg₀_eq : (∑ a : Fin m, ⟪φ a, g₀⟫_𝕜 • φ a) = g₀ :=
        Finset.sum_congr rfl fun a _ ↦ by rw [hg₀_inner a]
      rw [hg₀_eq, sub_self]
      simp_rw [hy₀_eq, sub_self]
      simp
    have hnorm0 : g₀ - ∑ s : Fin n, (rkhsProj sys m f (x s)) • ψ_rec s = 0 := by
      rw [← norm_eq_zero]
      nlinarith [hzero_err.trans_eq hrhs0,
        norm_nonneg (g₀ - ∑ s : Fin n, (rkhsProj sys m f (x s)) • ψ_rec s)]
    have hsum_rec : (∑ s : Fin n, (rkhsProj sys m f (x s)) • ψ_rec s) = g₀ :=
      (sub_eq_zero.mp hnorm0).symm
    dsimp only [recH]
    rw [hsum_rec, rkhsProj_def]
    have hrange : (∑ k ∈ Finset.range m, ⟪sys.e k, f⟫_𝕜 • sys.e k) =
        ∑ a : Fin m, ⟪sys.e a.1, f⟫_𝕜 • sys.e a.1 :=
      (Fin.sum_univ_eq_sum_range (fun k ↦ ⟪sys.e k, f⟫_𝕜 • sys.e k) m).symm
    rw [hrange]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hg₀_inner a]
    dsimp only [u]
    have hsig_ne : (sys.σ a.1 : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (sys.σ_pos a.1).ne'
    rw [mul_assoc, mul_inv_cancel₀ hsig_ne, mul_one]
  let T₁ : ℝ := (christoffelSup sys m / (m : ℝ)) *
    ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0
  let T₂ : ℝ := ∑' k : ℕ,
    if max 1 (m / 4) ≤ k then christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2 else 0
  have hT₁_nn : 0 ≤ T₁ := by
    refine mul_nonneg (div_nonneg (christoffelSup_nonneg sys m (hbdd m)) (Nat.cast_nonneg m)) ?_
    exact tsum_nonneg fun k ↦ by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have hT₂_nn : 0 ≤ T₂ := tsum_nonneg fun k ↦ by
    split_ifs
    · exact mul_nonneg (div_nonneg (christoffelSup_nonneg sys (4 * k) (hbdd (4 * k)))
        (Nat.cast_nonneg k)) (sq_nonneg _)
    · exact le_rfl
  let B_const : ℝ := Real.sqrt (640 * max T₁ T₂)
  have hB_nn : 0 ≤ B_const := Real.sqrt_nonneg _
  have herr_bound : ∀ f : H, ‖f‖ ≤ 1 →
      ‖rkhsEmbeddingCont 𝕜 H D hK_cont f - Φ (fun s ↦ f (x s))‖ ≤ B_const := by
    intro f hf
    refine (ContinuousMap.norm_le _ hB_nn).mpr fun z ↦ ?_
    have hsplit : rkhsEmbeddingCont 𝕜 H D hK_cont f - Φ (fun s ↦ f (x s)) =
        rkhsEmbeddingCont 𝕜 H D hK_cont (f - rkhsProj sys m f) -
          Φ (fun s ↦ (f - rkhsProj sys m f) (x s)) := by
      have hy_sub : (fun s ↦ f (x s)) - (fun s ↦ rkhsProj sys m f (x s)) =
          fun s ↦ (f - rkhsProj sys m f) (x s) := funext fun s ↦ by
        rw [Pi.sub_apply, RKHS.coe_sub, Pi.sub_apply]
      rw [map_sub, ← hΦ_proj f, ← hy_sub, ← hΦ_sub]
      abel
    rw [hsplit, ContinuousMap.sub_apply, rkhsEmbeddingCont_apply]
    let y_err : Fin n → 𝕜 := fun s ↦ (f - rkhsProj sys m f) (x s)
    let w_lp : Lp 𝕜 2 ϱ := ∑ s : Fin n, y_err s • ψ_rec s
    have hw_norm_sq : ‖w_lp‖ ^ 2 ≤ 2 * ∑ s : Fin n, lam s * ‖y_err s‖ ^ 2 := by
      have h0 := hψ_rec 0 y_err
      simpa only [zero_sub, norm_neg, inner_zero_right, zero_smul, Finset.sum_const_zero,
        zero_mul, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, one_div, inv_inv] using h0
    have hq_bessel : ∑ a : Fin m, ‖⟪φ a, w_lp⟫_𝕜‖ ^ 2 ≤ ‖w_lp‖ ^ 2 :=
      hφ_orth.sum_inner_products_le w_lp
    have hΦ_eval : Φ y_err z = ∑ a : Fin m, ⟪φ a, w_lp⟫_𝕜 * sys.η a.1 z := by
      rw [rkhsEmbeddingCont_apply]
      have heval : (recH y_err) z = RKHS.eval H z (recH y_err) :=
        (RKHS.eval_apply z (recH y_err)).symm
      rw [heval, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, RKHS.eval_apply, smul_eq_mul, sys.e_apply]
      have hsig_ne : (sys.σ a.1 : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (sys.σ_pos a.1).ne'
      rw [← mul_assoc (⟪φ a, ∑ s, y_err s • ψ_rec s⟫_𝕜 * (sys.σ a.1 : 𝕜)⁻¹),
        mul_assoc (⟪φ a, ∑ s, y_err s • ψ_rec s⟫_𝕜), inv_mul_cancel₀ hsig_ne, mul_one]
    have hcs_z : ‖Φ y_err z‖ ^ 2 ≤ ‖w_lp‖ ^ 2 * christoffelSup sys m := by
      rw [hΦ_eval]
      have htri : ‖∑ a : Fin m, ⟪φ a, w_lp⟫_𝕜 * sys.η a.1 z‖ ≤
          ∑ a : Fin m, ‖⟪φ a, w_lp⟫_𝕜‖ * ‖sys.η a.1 z‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun a : Fin m ↦ ‖⟪φ a, w_lp⟫_𝕜‖) (fun a : Fin m ↦ ‖sys.η a.1 z‖)
      have hchr_eq : (∑ a : Fin m, ‖sys.η a.1 z‖ ^ 2) = christoffelAt sys m z := by
        rw [christoffelAt_def]
        exact Fin.sum_univ_eq_sum_range (fun k ↦ ‖sys.η k z‖ ^ 2) m
      have hle_sup : christoffelAt sys m z ≤ christoffelSup sys m := by
        rw [christoffelSup_def]
        exact le_csSup (hbdd m) ⟨z, rfl⟩
      calc ‖∑ a : Fin m, ⟪φ a, w_lp⟫_𝕜 * sys.η a.1 z‖ ^ 2
          ≤ (∑ a : Fin m, ‖⟪φ a, w_lp⟫_𝕜‖ * ‖sys.η a.1 z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ a : Fin m, ‖⟪φ a, w_lp⟫_𝕜‖ ^ 2) * (∑ a : Fin m, ‖sys.η a.1 z‖ ^ 2) := hcs
        _ ≤ ‖w_lp‖ ^ 2 * (∑ a : Fin m, ‖sys.η a.1 z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hq_bessel (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ‖w_lp‖ ^ 2 * christoffelAt sys m z := by rw [hchr_eq]
        _ ≤ ‖w_lp‖ ^ 2 * christoffelSup sys m :=
            mul_le_mul_of_nonneg_left hle_sup (sq_nonneg _)
    have hΦ_sq : ‖Φ y_err z‖ ^ 2 ≤ 160 * T₁ := by
      have hgam := gamma_m_sq_le_half_tail sys hm
      have htail_f := htail f hf
      have hchr_nn := christoffelSup_nonneg sys m (hbdd m)
      have h1 : ‖Φ y_err z‖ ^ 2 ≤
          (2 * (40 * ((2 / (m : ℝ)) * ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0))) *
            christoffelSup sys m := by
        calc ‖Φ y_err z‖ ^ 2
            ≤ ‖w_lp‖ ^ 2 * christoffelSup sys m := hcs_z
          _ ≤ (2 * ∑ s : Fin n, lam s * ‖y_err s‖ ^ 2) * christoffelSup sys m :=
              mul_le_mul_of_nonneg_right hw_norm_sq hchr_nn
          _ ≤ (2 * (40 * max (sys.σ m ^ 2)
                ((m : ℝ)⁻¹ * ∑' k : ℕ, if m ≤ k then sys.σ k ^ 2 else 0))) *
                christoffelSup sys m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail_f (by norm_num)) hchr_nn
          _ ≤ (2 * (40 * ((2 / (m : ℝ)) * ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0))) *
                christoffelSup sys m :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgam (by norm_num))
                  (by norm_num))
                hchr_nn
      calc ‖Φ y_err z‖ ^ 2
          ≤ (2 * (40 * ((2 / (m : ℝ)) * ∑' k : ℕ, if m / 2 ≤ k then sys.σ k ^ 2 else 0))) *
              christoffelSup sys m := h1
        _ = 160 * T₁ := by dsimp only [T₁]; ring
    have hpu_sq : ‖(f - rkhsProj sys m f) z‖ ^ 2 ≤ 2 * T₂ :=
      lemma3_3_dyadic_tail_bound sys hm hbdd hsum f hf z
    have hsq_all : ‖(f - rkhsProj sys m f) z - Φ y_err z‖ ^ 2 ≤ B_const ^ 2 := by
      have htri := norm_sub_le ((f - rkhsProj sys m f) z) (Φ y_err z)
      have h1 : ‖(f - rkhsProj sys m f) z - Φ y_err z‖ ^ 2 ≤
          2 * ‖(f - rkhsProj sys m f) z‖ ^ 2 + 2 * ‖Φ y_err z‖ ^ 2 := by
        nlinarith [norm_nonneg ((f - rkhsProj sys m f) z), norm_nonneg (Φ y_err z),
          norm_nonneg ((f - rkhsProj sys m f) z - Φ y_err z),
          sq_nonneg (‖(f - rkhsProj sys m f) z‖ - ‖Φ y_err z‖)]
      have hmax1 : T₁ ≤ max T₁ T₂ := le_max_left T₁ T₂
      have hmax2 : T₂ ≤ max T₁ T₂ := le_max_right T₁ T₂
      rw [Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [norm_nonneg ((f - rkhsProj sys m f) z - Φ y_err z)]
  let _ : Nonempty D := rkhs_nonempty_domain sys
  have hsamp_n : samplingNumber 𝕜 H D (rkhsEmbeddingCont 𝕜 H D hK_cont) n ≤ B_const :=
    samplingNumber_le_of_nodes (rkhsEmbeddingCont 𝕜 H D hK_cont) n x Φ hB_nn herr_bound
  have hsamp_c1m : samplingNumber 𝕜 H D (rkhsEmbeddingCont 𝕜 H D hK_cont)
      ((3 * Matrix.twoBlockSubsamplingConst) * m) ≤ B_const :=
    (antitone_samplingNumber 𝕜 H D (rkhsEmbeddingCont 𝕜 H D hK_cont) hn_le).trans hsamp_n
  calc samplingNumber 𝕜 H D (rkhsEmbeddingCont 𝕜 H D hK_cont)
          ((3 * Matrix.twoBlockSubsamplingConst) * m) ^ 2
      ≤ B_const ^ 2 :=
        pow_le_pow_left₀ (samplingNumber_nonneg 𝕜 H D _ _) hsamp_c1m 2
    _ = (640 : ℝ) * max T₁ T₂ := Real.sq_sqrt (by positivity)

end Theorem21

/-! ### 4. Theorems 2.2, 2.3, and 2.4 for Periodic Approximation $\mathrm{APP}_{\infty, d}$ -/

section Theorem22And23And24

private lemma isProbabilityMeasure_volume_unitAddTorus (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
  refine ⟨?_⟩
  have hfin : (volume (Set.univ : Set (UnitAddTorus (Fin d)))) ≠ ⊤ :=
    (measure_lt_top (volume : Measure (UnitAddTorus (Fin d))) Set.univ).ne
  let f0 : PeriodicSobolevSpace d ω := UnitAddTorus.WeightedFourierSpace.fourierMode 0
  have hae := UnitAddTorus.WeightedFourierSpace.toL2_eq_ae_evalFun f0
  have h_inner_eq :
      ⟪UnitAddTorus.WeightedFourierSpace.toL2 f0,
        UnitAddTorus.WeightedFourierSpace.toL2 f0⟫_ℂ = 1 := by
    rw [UnitAddTorus.WeightedFourierSpace.inner_toL2_eq_tsum, tsum_eq_single (0 : Fin d → ℤ)]
    · simp [f0, UnitAddTorus.WeightedFourierSpace.coeff_fourierMode]
    · intro h hh
      simp [f0, UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, hh]
  have h_int_eq :
      ⟪UnitAddTorus.WeightedFourierSpace.toL2 f0,
        UnitAddTorus.WeightedFourierSpace.toL2 f0⟫_ℂ =
        ((volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal : ℂ) := by
    rw [L2.inner_def]
    have hcongr : ∫ x : UnitAddTorus (Fin d),
        inner ℂ ((UnitAddTorus.WeightedFourierSpace.toL2 f0 : UnitAddTorus (Fin d) → ℂ) x)
          ((UnitAddTorus.WeightedFourierSpace.toL2 f0 : UnitAddTorus (Fin d) → ℂ) x) ∂volume =
        ∫ _ : UnitAddTorus (Fin d), (1 : ℂ) ∂volume := by
      refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx]
      dsimp only [f0]
      rw [UnitAddTorus.WeightedFourierSpace.evalFun_apply, tsum_eq_single (0 : Fin d → ℤ)]
      · simp only [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, ↓reduceIte, one_mul,
          RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mFourier_apply]
        norm_num
      · intro h hh
        simp [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, hh]
    rw [hcongr, integral_const, Measure.real, Complex.real_smul, mul_one]
  have hvol : (volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal = 1 := by
    have h1 : ((volume (Set.univ : Set (UnitAddTorus (Fin d)))).toReal : ℂ) = (1 : ℂ) :=
      h_int_eq.symm.trans h_inner_eq
    exact_mod_cast h1
  exact (ENNReal.toReal_eq_one_iff _).mp hvol

private lemma continuous_kernel_periodicSobolevSpace (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [hω_pos : Fact (∀ h, 0 < ω h ^ 2)] [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Continuous fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 := by
  let scale : ℂ → (ℂ →L[ℂ] ℂ) := fun w ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w
  have hscale_cont : Continuous scale := by
    refine Metric.continuous_iff.mpr fun w ε hε ↦ ⟨ε, hε, fun w' hww' ↦ ?_⟩
    rw [dist_eq_norm] at hww' ⊢
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (w' - w)) fun z ↦ ?_).trans_lt ?_
    · simp only [scale, sub_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, smul_eq_mul]
      rw [← mul_sub, norm_mul, mul_comm]
    · exact hww'
  have hker1_cont : Continuous fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1 := by
    have heq : (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
        RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1) =
        fun p ↦ ∑' h : Fin d → ℤ, (((ω h ^ 2 : ℝ) : ℂ))⁻¹ * UnitAddTorus.mFourier h (p.1 - p.2) :=
      funext fun p ↦ UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum (r := fun h ↦ ω h ^ 2) p.1 p.2
    rw [heq]
    refine continuous_tsum
      (fun h ↦ continuous_const.mul
        ((UnitAddTorus.mFourier h).continuous.comp (continuous_fst.sub continuous_snd)))
      hω_sum.out fun h p ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hω_pos.out h).le, norm_mFourier_apply, mul_one]
  have hker_eq : (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2) =
      fun p ↦ scale (RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1) := by
    ext p : 1
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [scale, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    have h1 : RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 z =
        z * RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1 := by
      calc RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 z
          = RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 (z • (1 : ℂ)) := by
              rw [smul_eq_mul, mul_one]
        _ = z • RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1 :=
              map_smul _ z (1 : ℂ)
        _ = z * RKHS.kernel (PeriodicSobolevSpace d ω) p.1 p.2 1 := smul_eq_mul _ _
    rw [h1]
  rw [hker_eq]
  exact hscale_cont.comp hker1_cont

private noncomputable def periodicSys (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    SingularSystem ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d)) volume where
  σ := fun k ↦ Real.sqrt (periodicEigenvalue d hd ω k)
  σ_pos := fun k ↦ Real.sqrt_pos.mpr (periodicEigenvalue_pos d hd ω k)
  σ_antitone := fun _ _ hmn ↦ Real.sqrt_le_sqrt (periodicEigenvalue_antitone d hd ω hmn)
  summable_σ_sq := (summable_periodicEigenvalue d hd ω).congr fun k ↦
    (Real.sq_sqrt (periodicEigenvalue_pos d hd ω k).le).symm
  e := periodicBasis d hd ω
  η := fun k x ↦ UnitAddTorus.mFourier (periodicModeEquiv d hd ω k) x
  measurable_η := fun k ↦ (UnitAddTorus.mFourier (periodicModeEquiv d hd ω k)).continuous.measurable
  memLp_η := fun k ↦ MemLp.of_bound
    (UnitAddTorus.mFourier (periodicModeEquiv d hd ω k)).continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by rw [norm_mFourier_apply])
  orthonormal_η := by
    have hmem : ∀ k : ℕ, MemLp (fun x ↦ UnitAddTorus.mFourier (periodicModeEquiv d hd ω k) x)
        2 (volume : Measure (UnitAddTorus (Fin d))) := fun k ↦ MemLp.of_bound
      (UnitAddTorus.mFourier (periodicModeEquiv d hd ω k)).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rw [norm_mFourier_apply])
    have htoLp : ∀ k : ℕ,
        (hmem k).toLp (fun x ↦ UnitAddTorus.mFourier (periodicModeEquiv d hd ω k) x) =
        UnitAddTorus.WeightedFourierSpace.toL2 (d := d) (r := fun h ↦ ω h ^ 2)
          (UnitAddTorus.WeightedFourierSpace.fourierMode (periodicModeEquiv d hd ω k)) := by
      intro k
      rw [Lp.ext_iff]
      have hae1 := (hmem k).coeFn_toLp
      have hae2 := UnitAddTorus.WeightedFourierSpace.toL2_eq_ae_evalFun
        (d := d) (r := fun h ↦ ω h ^ 2)
        (UnitAddTorus.WeightedFourierSpace.fourierMode (periodicModeEquiv d hd ω k))
      filter_upwards [hae1, hae2] with x hx1 hx2
      rw [hx1, hx2, ← UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun,
        UnitAddTorus.WeightedFourierSpace.fourierMode_apply]
    rw [orthonormal_iff_ite]
    intro j k
    rw [htoLp j, htoLp k, UnitAddTorus.WeightedFourierSpace.inner_toL2_eq_tsum]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      rw [tsum_eq_single (periodicModeEquiv d hd ω j)]
      · simp [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode]
      · intro h hh
        simp [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode, hh]
    · simp only [hjk, ↓reduceIte]
      have hzero : ∀ h : Fin d → ℤ,
          star ((UnitAddTorus.WeightedFourierSpace.fourierMode
              (d := d) (r := fun m ↦ ω m ^ 2) (periodicModeEquiv d hd ω j)).coeff h) *
            (UnitAddTorus.WeightedFourierSpace.fourierMode
              (d := d) (r := fun m ↦ ω m ^ 2) (periodicModeEquiv d hd ω k)).coeff h = 0 := by
        intro h
        have hne : periodicModeEquiv d hd ω j ≠ periodicModeEquiv d hd ω k :=
          (periodicModeEquiv d hd ω).injective.ne hjk
        simp only [UnitAddTorus.WeightedFourierSpace.coeff_fourierMode]
        by_cases h1 : h = periodicModeEquiv d hd ω j
        · subst h1; simp [hne]
        · simp [h1]
      exact (tsum_congr hzero).trans tsum_zero
  e_apply := fun k x ↦ by
    rw [periodicBasis_apply, UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun,
      UnitAddTorus.WeightedFourierSpace.evalFun_apply,
      tsum_eq_single (periodicModeEquiv d hd ω k)]
    · rw [UnitAddTorus.WeightedFourierSpace.coeff_smul,
        UnitAddTorus.WeightedFourierSpace.coeff_fourierMode]
      simp
    · intro h hh
      rw [UnitAddTorus.WeightedFourierSpace.coeff_smul,
        UnitAddTorus.WeightedFourierSpace.coeff_fourierMode]
      simp [hh]

private lemma christoffelAt_periodicSys (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (m : ℕ) (x : UnitAddTorus (Fin d)) :
    christoffelAt (periodicSys d hd ω) m x = (m : ℝ) := by
  rw [christoffelAt_def]
  simp [periodicSys, norm_mFourier_apply]

private lemma christoffelSup_periodicSys (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (m : ℕ) :
    christoffelSup (periodicSys d hd ω) m = (m : ℝ) := by
  rw [christoffelSup_def]
  simp [christoffelAt_periodicSys]

/-- **Theorem 2.2 (`\label{2.19-0}`, sampling-number form)**: there exist absolute constants
`c₁, c₂ : ℕ` (`1 ≤ c₁`, `1 ≤ c₂`) such that for every `1 ≤ d`, every weight `ω`, and all `m : ℕ`
(including `m = 0` and `1 ≤ m`),
$$g_{c_1 m}(\mathrm{APP}_{\infty, d}) \le c_2 \, a_{m+1}(\mathrm{APP}_{\infty, d}).$$ -/
theorem thm2_2_samplingNumber_periodic_le :
    ∃ c₁ c₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (ω : (Fin d → ℤ) → ℝ)
        [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (m : ℕ),
        samplingNumber ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
            (periodicEmbeddingInfty d ω) (c₁ * m) ≤
          (c₂ : ℝ) * approxNumber ℂ (periodicEmbeddingInfty d ω) m := by
  obtain ⟨c₁₀, c₂₀, hc₁₀, hc₂₀, hthm21⟩ := thm2_1_samplingNumber_rkhs_le
  let c₁ : ℕ := 8 * c₁₀
  let c₂ : ℕ := Nat.sqrt (4 * c₂₀) + 1
  refine ⟨c₁, c₂, by omega, by omega, fun d hd ω _ _ m ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [mul_zero, samplingNumber_def, minWorstCaseErr_zero_eq_initialErr,
      ← minWorstCaseErr_all_eq_approxNumber ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
        (periodicEmbeddingInfty d ω) 0]
    have hc₂_ge : (1 : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ c₂)
    exact le_mul_of_one_le_left (initialErr_periodicEmbeddingInfty_pos d hd ω).le hc₂_ge
  · let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
      isProbabilityMeasure_volume_unitAddTorus d ω
    have hK_cont := continuous_kernel_periodicSobolevSpace d ω
    let sys := periodicSys d hd ω
    have hbdd : ∀ k : ℕ,
        BddAbove (Set.range fun x : UnitAddTorus (Fin d) ↦ christoffelAt sys k x) :=
      fun k ↦ ⟨(k : ℝ), by rintro _ ⟨x, rfl⟩; simp [sys, christoffelAt_periodicSys]⟩
    have hsum : Summable fun k : ℕ ↦
        if max 1 ((8 * m) / 4) ≤ k then
          christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2
        else 0 := by
      refine (sys.summable_σ_sq.mul_left 4).of_nonneg_of_le
        (fun k ↦ by
          split_ifs
          · exact mul_nonneg (div_nonneg (christoffelSup_nonneg sys (4 * k) (hbdd (4 * k)))
              (Nat.cast_nonneg k)) (sq_nonneg _)
          · exact le_rfl)
        (fun k ↦ by
          split_ifs with hk
          · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hchr : christoffelSup sys (4 * k) = ((4 * k : ℕ) : ℝ) :=
              christoffelSup_periodicSys d hd ω (4 * k)
            rw [hchr, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hk_pos.ne']
          · exact mul_nonneg (by norm_num) (sq_nonneg _))
    have hemb_eq : rkhsEmbeddingCont ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d)) hK_cont =
        periodicEmbeddingInfty d ω := by
      ext f x
      rw [rkhsEmbeddingCont_apply, periodicEmbeddingInfty_apply,
        UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun]
    have h21 := hthm21 hK_cont sys (m := 8 * m) (by omega) hbdd hsum
    rw [hemb_eq] at h21
    have hT1_eq : (christoffelSup sys (8 * m) / ((8 * m : ℕ) : ℝ)) *
        (∑' k : ℕ, if (8 * m) / 2 ≤ k then sys.σ k ^ 2 else 0) =
        ∑' k : ℕ, if 4 * m ≤ k then periodicEigenvalue d hd ω k else 0 := by
      have hm8_pos : (0 : ℝ) < ((8 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 8 * m)
      rw [christoffelSup_periodicSys d hd ω (8 * m), div_self hm8_pos.ne', one_mul]
      have hdiv : (8 * m) / 2 = 4 * m := by omega
      rw [hdiv]
      refine tsum_congr fun k ↦ ?_
      split_ifs
      · dsimp only [sys, periodicSys]
        exact Real.sq_sqrt (periodicEigenvalue_pos d hd ω k).le
      · rfl
    have hT2_eq : (∑' k : ℕ,
        if max 1 ((8 * m) / 4) ≤ k then
          christoffelSup sys (4 * k) / (k : ℝ) * sys.σ k ^ 2
        else 0) =
        4 * ∑' k : ℕ, if 2 * m ≤ k then periodicEigenvalue d hd ω k else 0 := by
      have hdiv : max 1 ((8 * m) / 4) = 2 * m := by omega
      rw [hdiv, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      split_ifs with hk
      · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        rw [christoffelSup_periodicSys d hd ω (4 * k), Nat.cast_mul, Nat.cast_ofNat,
          mul_div_cancel_right₀ _ hk_pos.ne']
        dsimp only [sys, periodicSys]
        rw [Real.sq_sqrt (periodicEigenvalue_pos d hd ω k).le]
      · simp
    have htail_le : (∑' k : ℕ, if 2 * m ≤ k then periodicEigenvalue d hd ω k else 0) ≤
        ∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd ω k else 0 := by
      have hs1 : Summable fun k : ℕ ↦ if 2 * m ≤ k then periodicEigenvalue d hd ω k else 0 :=
        (summable_periodicEigenvalue d hd ω).of_nonneg_of_le
          (fun k ↦ by
            split_ifs
            · exact (periodicEigenvalue_pos d hd ω k).le
            · exact le_rfl)
          (fun k ↦ by
            split_ifs
            · exact le_rfl
            · exact (periodicEigenvalue_pos d hd ω k).le)
      have hs2 : Summable fun k : ℕ ↦ if m ≤ k then periodicEigenvalue d hd ω k else 0 :=
        (summable_periodicEigenvalue d hd ω).of_nonneg_of_le
          (fun k ↦ by
            split_ifs
            · exact (periodicEigenvalue_pos d hd ω k).le
            · exact le_rfl)
          (fun k ↦ by
            split_ifs
            · exact le_rfl
            · exact (periodicEigenvalue_pos d hd ω k).le)
      exact hs1.tsum_le_tsum (fun k ↦ by
        split_ifs <;> first | exact le_rfl | exact (periodicEigenvalue_pos d hd ω k).le | omega) hs2
    have hT1_le_T2 : (∑' k : ℕ, if 4 * m ≤ k then periodicEigenvalue d hd ω k else 0) ≤
        4 * ∑' k : ℕ, if 2 * m ≤ k then periodicEigenvalue d hd ω k else 0 := by
      have hs4 : Summable fun k : ℕ ↦ if 4 * m ≤ k then periodicEigenvalue d hd ω k else 0 :=
        (summable_periodicEigenvalue d hd ω).of_nonneg_of_le
          (fun k ↦ by
            split_ifs
            · exact (periodicEigenvalue_pos d hd ω k).le
            · exact le_rfl)
          (fun k ↦ by
            split_ifs
            · exact le_rfl
            · exact (periodicEigenvalue_pos d hd ω k).le)
      have hs2 : Summable fun k : ℕ ↦ if 2 * m ≤ k then periodicEigenvalue d hd ω k else 0 :=
        (summable_periodicEigenvalue d hd ω).of_nonneg_of_le
          (fun k ↦ by
            split_ifs
            · exact (periodicEigenvalue_pos d hd ω k).le
            · exact le_rfl)
          (fun k ↦ by
            split_ifs
            · exact le_rfl
            · exact (periodicEigenvalue_pos d hd ω k).le)
      have h1 := hs4.tsum_le_tsum (fun k ↦ by
        split_ifs <;> first | exact le_rfl | exact (periodicEigenvalue_pos d hd ω k).le | omega) hs2
      have h2 : 0 ≤ ∑' k : ℕ, if 2 * m ≤ k then periodicEigenvalue d hd ω k else 0 :=
        tsum_nonneg fun k ↦ by
          split_ifs
          · exact (periodicEigenvalue_pos d hd ω k).le
          · exact le_rfl
      linarith
    rw [hT1_eq, hT2_eq, max_eq_right hT1_le_T2] at h21
    have hc₁_mul : c₁₀ * (8 * m) = c₁ * m := by dsimp only [c₁]; ring
    rw [hc₁_mul] at h21
    have hc₂_sq_ge : (4 * c₂₀ : ℝ) ≤ (c₂ : ℝ) ^ 2 := by
      have hnat : 4 * c₂₀ ≤ c₂ ^ 2 := by
        dsimp only [c₂]
        have hlt := Nat.lt_succ_sqrt (4 * c₂₀)
        nlinarith
      exact_mod_cast hnat
    have htail_nn : 0 ≤ ∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd ω k else 0 :=
      tsum_nonneg fun k ↦ by
        split_ifs
        · exact (periodicEigenvalue_pos d hd ω k).le
        · exact le_rfl
    have hsq_bound : samplingNumber ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
        (periodicEmbeddingInfty d ω) (c₁ * m) ^ 2 ≤
        ((c₂ : ℝ) * approxNumber ℂ (periodicEmbeddingInfty d ω) m) ^ 2 := by
      rw [approxNumber_periodicEmbeddingInfty d hd ω m, mul_pow, Real.sq_sqrt htail_nn]
      calc samplingNumber ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
              (periodicEmbeddingInfty d ω) (c₁ * m) ^ 2
          ≤ (c₂₀ : ℝ) * (4 * ∑' k : ℕ, if 2 * m ≤ k then periodicEigenvalue d hd ω k else 0) := h21
        _ = (4 * c₂₀ : ℝ) *
              ∑' k : ℕ, if 2 * m ≤ k then periodicEigenvalue d hd ω k else 0 := by ring
        _ ≤ (c₂ : ℝ) ^ 2 * ∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd ω k else 0 :=
            mul_le_mul hc₂_sq_ge htail_le (tsum_nonneg fun k ↦ by
              split_ifs
              · exact (periodicEigenvalue_pos d hd ω k).le
              · exact le_rfl) (by positivity)
    have h1 := samplingNumber_nonneg ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d ω) (c₁ * m)
    have h2 : 0 ≤ (c₂ : ℝ) * approxNumber ℂ (periodicEmbeddingInfty d ω) m :=
      mul_nonneg (Nat.cast_nonneg c₂) (approxNumber_nonneg ℂ (periodicEmbeddingInfty d ω) m)
    calc samplingNumber ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
            (periodicEmbeddingInfty d ω) (c₁ * m)
        = Real.sqrt (samplingNumber ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
            (periodicEmbeddingInfty d ω) (c₁ * m) ^ 2) := (Real.sqrt_sq h1).symm
      _ ≤ Real.sqrt (((c₂ : ℝ) * approxNumber ℂ (periodicEmbeddingInfty d ω) m) ^ 2) :=
          Real.sqrt_le_sqrt hsq_bound
      _ = (c₂ : ℝ) * approxNumber ℂ (periodicEmbeddingInfty d ω) m := Real.sqrt_sq h2

/-- **Theorem 2.2 (`\label{2.19-0}`, minimal worst-case error form)**:
$$e(c_1 m, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{std}})
  \le c_2 e(m, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{all}}).$$ -/
theorem thm2_2_minWorstCaseErr_periodic_le :
    ∃ c₁ c₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (ω : (Fin d → ℤ) → ℝ)
        [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (m : ℕ),
        minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
            (periodicEmbeddingInfty d ω) (c₁ * m) InfoClass.std ≤
          (c₂ : ℝ) * minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
            (periodicEmbeddingInfty d ω) m InfoClass.all := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h22⟩ := thm2_2_samplingNumber_periodic_le
  refine ⟨c₁, c₂, hc₁, hc₂, fun d hd ω _ _ m ↦ ?_⟩
  rw [← samplingNumber_def, minWorstCaseErr_all_eq_approxNumber]
  exact h22 d hd ω m

/-- **Theorem 2.3**: for $\star \in \{\mathrm{ABS}, \mathrm{NOR}\}$, $d \ge 1$,
and $\varepsilon > 0$,
$$n^\star(\varepsilon, d; \Lambda^{\mathrm{std}})
  \le 2 c_1 \, n^\star(\varepsilon / c_2, d; \Lambda^{\mathrm{all}}).$$ -/
theorem thm2_3_infoComplexity_std_le :
    ∃ c₁ c₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      ∀ (star : ErrorCriterion) (d : ℕ), 1 ≤ d → ∀ (ω : (Fin d → ℤ) → ℝ)
        [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
        {ε : ℝ}, 0 < ε →
        infoComplexity
            (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
              (periodicEmbeddingInfty d ω) n InfoClass.std)
            star (initialErr ℂ (periodicEmbeddingInfty d ω)) ε ≤
          2 * c₁ * infoComplexity
            (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
              (periodicEmbeddingInfty d ω) n InfoClass.all)
            star (initialErr ℂ (periodicEmbeddingInfty d ω)) (ε / (c₂ : ℝ)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h22⟩ := thm2_2_minWorstCaseErr_periodic_le
  refine ⟨c₁, c₂, hc₁, hc₂, fun star d hd ω _ _ {ε} hε ↦ ?_⟩
  let eStd : ℕ → ℝ := fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
    (periodicEmbeddingInfty d ω) n InfoClass.std
  let eAll : ℕ → ℝ := fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
    (periodicEmbeddingInfty d ω) n InfoClass.all
  let e₀ : ℝ := initialErr ℂ (periodicEmbeddingInfty d ω)
  have hc₂_pos : (0 : ℝ) < (c₂ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hc₂)
  have hcri_pos : 0 < criVal star e₀ := by
    cases star with
    | abs => rw [criVal_abs]; exact zero_lt_one
    | nor => rw [criVal_nor]; exact initialErr_periodicEmbeddingInfty_pos d hd ω
  let δ : ℝ := (ε / (c₂ : ℝ)) * criVal star e₀
  have hδ_pos : 0 < δ := mul_pos (div_pos hε hc₂_pos) hcri_pos
  have hatt : ∃ m : ℕ, eAll m ≤ δ := by
    have hlim : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd ω k else 0)
        atTop (𝓝 0) := by
      have hsplit : ∀ m : ℕ,
          (∑ k ∈ Finset.range m, periodicEigenvalue d hd ω k) +
            (∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd ω k else 0) =
            ∑' k : ℕ, periodicEigenvalue d hd ω k := by
        intro m
        rw [tsum_ite_le_eq_tsum_add]
        exact (summable_periodicEigenvalue d hd ω).sum_add_tsum_nat_add m
      have hconv := (summable_periodicEigenvalue d hd ω).hasSum.tendsto_sum_nat
      have hsub : Tendsto (fun m : ℕ ↦
          (∑' k : ℕ, periodicEigenvalue d hd ω k) -
            ∑ k ∈ Finset.range m, periodicEigenvalue d hd ω k)
          atTop (𝓝 ((∑' k : ℕ, periodicEigenvalue d hd ω k) -
            ∑' k : ℕ, periodicEigenvalue d hd ω k)) :=
        tendsto_const_nhds.sub hconv
      rw [sub_self] at hsub
      refine hsub.congr fun m ↦ ?_
      linarith [hsplit m]
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hlim (Iio_mem_nhds (sq_pos_of_pos hδ_pos)))
    refine ⟨m₀, ?_⟩
    dsimp only [eAll]
    rw [minWorstCaseErr_all_periodicEmbeddingInfty d hd ω m₀]
    rw [Real.sqrt_le_iff]
    exact ⟨hδ_pos.le, (hm₀ m₀ le_rfl).le⟩
  let nAll : ℕ := infoComplexity eAll star e₀ (ε / (c₂ : ℝ))
  have hnAll_err : eAll nAll ≤ (ε / (c₂ : ℝ)) * criVal star e₀ :=
    err_infoComplexity_le hatt
  have hnStd_err : eStd (c₁ * nAll) ≤ ε * criVal star e₀ := by
    calc eStd (c₁ * nAll)
        ≤ (c₂ : ℝ) * eAll nAll := h22 d hd ω nAll
      _ ≤ (c₂ : ℝ) * ((ε / (c₂ : ℝ)) * criVal star e₀) :=
          mul_le_mul_of_nonneg_left hnAll_err hc₂_pos.le
      _ = ε * criVal star e₀ := by field_simp [hc₂_pos.ne']
  exact (infoComplexity_le_of_err_le hnStd_err).trans
    (Nat.mul_le_mul_right nAll (by omega : c₁ ≤ 2 * c₁))

/-- **Theorem 2.4**: for the periodic approximation problem
$\mathrm{APP} = \{\mathrm{APP}_{\infty, d}\}_{d \ge 1}$ in the worst case setting for the
absolute or normalized error criterion (`star : ErrorCriterion`), all twelve algebraic and
exponential tractability notions (`SPT`, `PT`, `QPT`, `WT`, `(s,t)-WT`, `UWT`) are equivalent
between $\Lambda^{\mathrm{all}}$ and $\Lambda^{\mathrm{std}}$, and both `SPT` exponents coincide. -/
theorem thm2_4_periodic_tractability (star : ErrorCriterion)
    (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)] :
    let nAll : ℕ → ℝ → ℕ := fun d ε ↦
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (ω d)) n InfoClass.all)
        star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε
    let nStd : ℕ → ℝ → ℕ := fun d ε ↦
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (ω d)) n InfoClass.std)
        star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε
    (IsAlgSPT nAll ↔ IsAlgSPT nStd) ∧
    (IsAlgPT nAll ↔ IsAlgPT nStd) ∧
    (IsAlgQPT nAll ↔ IsAlgQPT nStd) ∧
    (IsAlgWT nAll ↔ IsAlgWT nStd) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsAlgSTWT nAll s t ↔ IsAlgSTWT nStd s t)) ∧
    (IsAlgUWT nAll ↔ IsAlgUWT nStd) ∧
    (IsExpSPT nAll ↔ IsExpSPT nStd) ∧
    (IsExpPT nAll ↔ IsExpPT nStd) ∧
    (IsExpQPT nAll ↔ IsExpQPT nStd) ∧
    (IsExpWT nAll ↔ IsExpWT nStd) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsExpSTWT nAll s t ↔ IsExpSTWT nStd s t)) ∧
    (IsExpUWT nAll ↔ IsExpUWT nStd) ∧
    algSPTExponent nAll = algSPTExponent nStd ∧
    expSPTExponent nAll = expSPTExponent nStd := by
  intro nAll nStd
  obtain ⟨c₁, c₂, hc₁, hc₂, h23⟩ := thm2_3_infoComplexity_std_le
  have h_le : ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAll d ε ≤ nStd d ε := by
    intro d ε hd hε _
    have hcri_pos : 0 < criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) := by
      cases star with
      | abs => rw [criVal_abs]; exact zero_lt_one
      | nor => rw [criVal_nor]; exact initialErr_periodicEmbeddingInfty_pos d hd (ω d)
    have hδ_pos : 0 < ε * criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) :=
      mul_pos hε hcri_pos
    have hatt : ∃ n : ℕ,
        minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (ω d)) n InfoClass.std ≤
        ε * criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) := by
      obtain ⟨c₁', c₂', hc₁', hc₂', h22⟩ := thm2_2_minWorstCaseErr_periodic_le
      have hc₂'_pos : (0 : ℝ) < (c₂' : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hc₂')
      have hδ'_pos : 0 < (ε / (c₂' : ℝ)) *
          criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) :=
        mul_pos (div_pos hε hc₂'_pos) hcri_pos
      have hlim : Tendsto
          (fun m : ℕ ↦ ∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd (ω d) k else 0)
          atTop (𝓝 0) := by
        have hsplit : ∀ m : ℕ,
            (∑ k ∈ Finset.range m, periodicEigenvalue d hd (ω d) k) +
              (∑' k : ℕ, if m ≤ k then periodicEigenvalue d hd (ω d) k else 0) =
              ∑' k : ℕ, periodicEigenvalue d hd (ω d) k := by
          intro m
          rw [tsum_ite_le_eq_tsum_add]
          exact (summable_periodicEigenvalue d hd (ω d)).sum_add_tsum_nat_add m
        have hconv := (summable_periodicEigenvalue d hd (ω d)).hasSum.tendsto_sum_nat
        have hsub : Tendsto (fun m : ℕ ↦
            (∑' k : ℕ, periodicEigenvalue d hd (ω d) k) -
              ∑ k ∈ Finset.range m, periodicEigenvalue d hd (ω d) k)
            atTop (𝓝 ((∑' k : ℕ, periodicEigenvalue d hd (ω d) k) -
              ∑' k : ℕ, periodicEigenvalue d hd (ω d) k)) :=
          tendsto_const_nhds.sub hconv
        rw [sub_self] at hsub
        refine hsub.congr fun m ↦ ?_
        linarith [hsplit m]
      obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hlim (Iio_mem_nhds (sq_pos_of_pos hδ'_pos)))
      refine ⟨c₁' * m₀, ?_⟩
      have hall_le : minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (ω d)) m₀ InfoClass.all ≤
          (ε / (c₂' : ℝ)) * criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) := by
        rw [minWorstCaseErr_all_periodicEmbeddingInfty d hd (ω d) m₀, Real.sqrt_le_iff]
        exact ⟨hδ'_pos.le, (hm₀ m₀ le_rfl).le⟩
      calc minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
              (periodicEmbeddingInfty d (ω d)) (c₁' * m₀) InfoClass.std
          ≤ (c₂' : ℝ) * minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
              (periodicEmbeddingInfty d (ω d)) m₀ InfoClass.all := h22 d hd (ω d) m₀
        _ ≤ (c₂' : ℝ) * ((ε / (c₂' : ℝ)) *
              criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d)))) :=
            mul_le_mul_of_nonneg_left hall_le hc₂'_pos.le
        _ = ε * criVal star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) := by
            field_simp [hc₂'_pos.ne']
    exact infoComplexity_mono
      (fun n ↦ minWorstCaseErr_all_le_std ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
        (periodicEmbeddingInfty d (ω d)) n)
      star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε hatt
  have h_bound : ∃ (c₁' : ℕ) (c₂' : ℝ), 1 ≤ c₁' ∧ 1 ≤ c₂' ∧
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nStd d ε ≤ 2 * c₁' * nAll d (ε / c₂') :=
    ⟨c₁, (c₂ : ℝ), hc₁, Nat.one_le_cast.mpr hc₂, fun d ε hd hε _ ↦ h23 star d hd (ω d) hε⟩
  exact thm2_4_tractability_equivalences h_le h_bound

end Theorem22And23And24

end Papers.arxiv_2304_14748
