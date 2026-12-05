module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jingyang Li,
   Guojian Yin, "Restoration Guarantee of Image Inpainting via Low Rank Patch Matrix
   Completion", arXiv:2309.01328 (v1), https://arxiv.org/abs/2309.01328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01328.DeterministicRecovery

/-!
# Deterministic Noisy Recovery Stability Bound

Formalization of the deterministic noisy recovery stability estimate from Section 3.2 of
`arXiv:2309.01328v1`, showing that whenever the distinct-sample tangent-space restricted isometry
and dual-certificate conditions hold alongside `m ≤ 2 * m'`, any solution `z` to (2.9) satisfies
`‖z - z_star‖_2 ≤ 26 √(M K N^2 max(n^2, N_p)) δ`.

## Main declarations

- `noisy_recovery_deterministic`: deterministic $\ell_2$ reconstruction error bound under
  bounded observation noise (Section 3.2, repaired via `distinctSampleOpB` and the sharp
  pixel-occurrence balance `c_max / c_min ≤ M`).

## Source correspondence

Corresponds to `template.tex`:
- Section 3.2 (`template.tex:864-945`): deterministic stability analysis for `\label{prob:noise}`.

## Formalization notes

- At `template.tex:885`, the maximum pixel occurrence $\max_{\omega} c_{\omega}$ is bounded by
  $K N_p n^2 / N^2$, omitting the balance factor $M$ from Assumption 2.1(c); keeping $c_{\max}$
  explicitly and applying $c_{\max} / c_{\min} \le M$ preserves the sharp $M^{1/2}$ factor in
  `noisy_recovery_deterministic` and Theorem 2.2(2).
- At `template.tex:926`, the proof bounds $\|\sqrt{N^2 / m}\,\bmB_{\La} + \bmB^{\perp}\| \le
  2\sqrt{N^2 / m}$, which fails when a pixel is sampled $\ge 3$ times with replacement. Using
  the distinct-support projector $\bmB_{\La}'$ (with $m' = |\mathrm{range}(\La)|$ and
  $m \le 2m'$) gives the sharp bound $\|\sqrt{N^2 / m'}\,\bmB_{\La}' + \bmB^{\perp}\| \le
  \sqrt{N^2 / m'}$ via orthogonality and avoids any $\log N$ loss.
-/

namespace Papers.arxiv_2309_01328

open Finset Matrix
open scoped BigOperators

public section

noncomputable section

private lemma frobNorm_liftBlockDiag_sq {N K n N_p : ℕ}
    (φ : PatchMap N K n N_p) (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω) (w : Image N) :
    frobNorm (liftBlockDiag φ w) ^ 2 = ∑ ω : Pixel N, (pixelOccurrence φ ω : ℝ) * w ω ^ 2 := by
  rw [frobNorm_sq_eq_projB_add_projBCompl φ, projBCompl_liftBlockDiag hpos,
    show frobNorm (0 : LiftedMatrix K n N_p) = 0 by simp [frobNorm_def, frobInner_zero_left],
    zero_pow two_ne_zero, add_zero, frobNorm_projB_sq_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [frobInner_liftBlockDiag_samplingBasis hpos, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]

private lemma frobNorm_distinctSampleOpB_liftBlockDiag_sq {N K n N_p m : ℕ}
    (φ : PatchMap N K n N_p) (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω)
    (Λ : Fin m → Pixel N) (w : Image N) :
    frobNorm (distinctSampleOpB φ Λ (liftBlockDiag φ w)) ^ 2 =
      ∑ ω ∈ Finset.univ.image Λ, (pixelOccurrence φ ω : ℝ) * w ω ^ 2 := by
  classical
  have hnorm_sum : ∀ s : Finset (Pixel N),
      frobNorm (∑ ω ∈ s, (w ω * Real.sqrt (pixelOccurrence φ ω : ℝ)) •
        samplingBasis φ ω) ^ 2 = ∑ ω ∈ s, (pixelOccurrence φ ω : ℝ) * w ω ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [frobNorm_def, frobInner_zero_left]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have horth : frobInner
          ((w a * Real.sqrt (pixelOccurrence φ a : ℝ)) • samplingBasis φ a)
          (∑ ω ∈ t, (w ω * Real.sqrt (pixelOccurrence φ ω : ℝ)) • samplingBasis φ ω) = 0 := by
        rw [frobInner_sum_right]
        refine Finset.sum_eq_zero fun ω hω ↦ ?_
        rw [frobInner_smul_left, frobInner_smul_right,
          frobInner_samplingBasis_eq_zero φ (fun heq ↦ by subst heq; exact ha hω),
          mul_zero, mul_zero]
      rw [frobNorm_sq_add_of_frobInner_eq_zero horth, ih, frobNorm_smul,
        frobNorm_samplingBasis (hpos a), mul_one]
      simp only [mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
  have heq : distinctSampleOpB φ Λ (liftBlockDiag φ w) =
      ∑ ω ∈ Finset.univ.image Λ,
        (w ω * Real.sqrt (pixelOccurrence φ ω : ℝ)) • samplingBasis φ ω := by
    rw [distinctSampleOpB_def]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [singleSampleOpB_def, frobInner_liftBlockDiag_samplingBasis hpos]
  rw [heq]
  exact hnorm_sum _

private lemma frobNorm_distinctSampleOpB_le {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω) (Λ : Fin m → Pixel N)
    (M : LiftedMatrix K n N_p) :
    frobNorm (distinctSampleOpB φ Λ M) ^ 2 ≤ frobNorm (projB φ M) ^ 2 := by
  classical
  have hnorm_sum : ∀ s : Finset (Pixel N),
      frobNorm (∑ ω ∈ s, singleSampleOpB φ ω M) ^ 2 =
        ∑ ω ∈ s, frobInner M (samplingBasis φ ω) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [frobNorm_def, frobInner_zero_left]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have horth : frobInner (singleSampleOpB φ a M)
          (∑ ω ∈ t, singleSampleOpB φ ω M) = 0 := by
        rw [frobInner_sum_right]
        refine Finset.sum_eq_zero fun ω hω ↦ ?_
        rw [singleSampleOpB_def, singleSampleOpB_def, frobInner_smul_left, frobInner_smul_right,
          frobInner_samplingBasis_eq_zero φ (fun heq ↦ by subst heq; exact ha hω),
          mul_zero, mul_zero]
      rw [frobNorm_sq_add_of_frobInner_eq_zero horth, ih, singleSampleOpB_def, frobNorm_smul,
        frobNorm_samplingBasis (hpos a), mul_one, sq_abs]
  rw [distinctSampleOpB_def, hnorm_sum, frobNorm_projB_sq_eq_sum]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

private lemma frobNorm_liftBlockDiag_sq_eq_sum_blocks {N K n N_p : ℕ}
    (φ : PatchMap N K n N_p) (w : Image N) :
    frobNorm (liftBlockDiag φ w) ^ 2 = ∑ k : Fin K, frobNorm (patchGroupMatrix φ w k) ^ 2 := by
  rw [frobNorm_sq_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [frobNorm_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k₁]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [liftBlockDiag_apply, patchGroupMatrix_apply]
  · intro k₂ _ hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [liftBlockDiag_apply, Ne.symm hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma nuclearNorm_distinctSampleOpB_liftBlockDiag_le {N K n N_p m : ℕ}
    (φ : PatchMap N K n N_p) (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω)
    (Λ : Fin m → Pixel N) (w : Image N) :
    Matrix.nuclearNorm (distinctSampleOpB φ Λ (liftBlockDiag φ w)) ≤
      Real.sqrt (K * max (n ^ 2) N_p : ℝ) *
        frobNorm (distinctSampleOpB φ Λ (liftBlockDiag φ w)) := by
  classical
  let w_samp : Image N := fun ω ↦ if ω ∈ Finset.univ.image Λ then w ω else 0
  have heq : distinctSampleOpB φ Λ (liftBlockDiag φ w) = liftBlockDiag φ w_samp := by
    rw [distinctSampleOpB_def, liftBlockDiag_eq_sum_samplingBasis hpos w_samp]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image Λ))]
    · refine Finset.sum_congr rfl fun ω hω ↦ ?_
      rw [singleSampleOpB_def, frobInner_liftBlockDiag_samplingBasis hpos]
      simp only [w_samp, ite_eq_left_iff.mpr fun h ↦ False.elim (h hω)]
    · intro ω _ hω
      simp only [w_samp, ite_eq_right_iff.mpr fun h ↦ False.elim (hω h), zero_mul, zero_smul]
  rw [heq, nuclearNorm_liftBlockDiag_eq_patchNuclearNormSum, patchNuclearNormSum_def]
  have hblock : ∀ k : Fin K,
      Matrix.nuclearNorm (patchGroupMatrix φ w_samp k) ≤
        Real.sqrt (max (n ^ 2) N_p : ℝ) * frobNorm (patchGroupMatrix φ w_samp k) := by
    intro k
    have h1 := Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius (patchGroupMatrix φ w_samp k)
    have hrank : ((patchGroupMatrix φ w_samp k).rank : ℝ) ≤ (max (n ^ 2) N_p : ℝ) := by
      have hr1 : (patchGroupMatrix φ w_samp k).rank ≤ Fintype.card (PatchCoord n) :=
        Matrix.rank_le_card_height _
      simp only [Fintype.card_prod, Fintype.card_fin, ← sq] at hr1
      exact_mod_cast hr1.trans (le_max_left _ _)
    rw [← frobNorm_eq_frobenius_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrank) (frobNorm_nonneg _))
  have hsum_sq :
      (∑ k : Fin K, frobNorm (patchGroupMatrix φ w_samp k)) ^ 2 ≤
        (K : ℝ) * ∑ k : Fin K, frobNorm (patchGroupMatrix φ w_samp k) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
      (fun _ ↦ (1 : ℝ)) (fun k ↦ frobNorm (patchGroupMatrix φ w_samp k))
    simpa [Finset.card_univ, Fintype.card_fin] using hcs
  have hsum_le : ∑ k : Fin K, frobNorm (patchGroupMatrix φ w_samp k) ≤
      Real.sqrt K * frobNorm (liftBlockDiag φ w_samp) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), frobNorm_liftBlockDiag_sq_eq_sum_blocks]
    exact hsum_sq
  calc ∑ k : Fin K, Matrix.nuclearNorm (patchGroupMatrix φ w_samp k)
      ≤ ∑ k : Fin K, Real.sqrt (max (n ^ 2) N_p : ℝ) *
          frobNorm (patchGroupMatrix φ w_samp k) :=
          Finset.sum_le_sum fun k _ ↦ hblock k
    _ = Real.sqrt (max (n ^ 2) N_p : ℝ) * ∑ k : Fin K, frobNorm (patchGroupMatrix φ w_samp k) := by
          rw [← Finset.mul_sum]
    _ ≤ Real.sqrt (max (n ^ 2) N_p : ℝ) * (Real.sqrt K * frobNorm (liftBlockDiag φ w_samp)) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
    _ = Real.sqrt (K * max (n ^ 2) N_p : ℝ) * frobNorm (liftBlockDiag φ w_samp) := by
          rw [← mul_assoc, ← Real.sqrt_mul (le_max_of_le_left (sq_nonneg _))]
          congr 2; push_cast; ring

private lemma eq_zero_of_distinct_tangentProjCompl_le {N K n N_p m : ℕ}
    {φ : PatchMap N K n N_p} {Λ : Fin m → Pixel N}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k}
    (hpos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω)
    (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    (hCond1 : ∀ H : LiftedMatrix K n N_p,
      |frobInner H (tangentProj S (((N : ℝ) ^ 2 / ((Finset.univ.image Λ).card : ℝ)) •
        distinctSampleOpB φ Λ (tangentProj S H) - projB φ (tangentProj S H)))| ≤
        (1 / 2) * frobNorm H ^ 2)
    {Z : LiftedMatrix K n N_p}
    (hBperpZ : projBCompl φ Z = 0) (hSampZ : distinctSampleOpB φ Λ Z = 0)
    (hRatio : frobNorm (tangentProjCompl S Z) ≤ (2 / (N : ℝ) ^ 4) * frobNorm (tangentProj S Z)) :
    Z = 0 := by
  classical
  set m' : ℕ := (Finset.univ.image Λ).card
  have hm'_pos_nat : 0 < m' :=
    Finset.card_pos.mpr ⟨Λ ⟨0, hm1⟩, Finset.mem_image_of_mem Λ (Finset.mem_univ _)⟩
  have hm'_le_m : m' ≤ m := (Finset.card_image_le).trans (by simp)
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos_nat
  have hm'_le_N2 : (m' : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hm'_le_m.trans hm2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set α : ℝ := (N : ℝ) ^ 2 / (m' : ℝ)
  have hα_nonneg : 0 ≤ α := div_nonneg (sq_nonneg _) hm'_pos.le
  have hα_ge_one : 1 ≤ α := (one_le_div hm'_pos).mpr hm'_le_N2
  let T : LiftedMatrix K n N_p → LiftedMatrix K n N_p :=
    fun A ↦ α • distinctSampleOpB φ Λ A + projBCompl φ A
  have hTZ : T Z = 0 := by simp [T, hSampZ, hBperpZ]
  set ZT := tangentProj S Z
  set ZTp := tangentProjCompl S Z
  have hZ_split : Z = ZT + ZTp := by
    change Z = tangentProj S Z + tangentProjCompl S Z
    rw [tangentProjCompl_def, add_sub_cancel]
  have hT_norm_eq : frobNorm (T ZT) = frobNorm (T ZTp) := by
    have hT_add : T ZT + T ZTp = 0 := by
      have hlin : T (ZT + ZTp) = T ZT + T ZTp := by
        simp only [T, distinctSampleOpB_def, projBCompl_def, projB_def, singleSampleOpB_def,
          frobInner_add_left, add_smul, Finset.sum_add_distrib, smul_add]
        abel
      rw [← hlin, ← hZ_split, hTZ]
    rw [eq_neg_of_add_eq_zero_left hT_add, frobNorm_neg]
  have hLow : (1 / 2) * frobNorm ZT ^ 2 ≤ frobNorm (T ZT) ^ 2 := by
    have horth : frobInner (α • distinctSampleOpB φ Λ ZT) (projBCompl φ ZT) = 0 := by
      rw [frobInner_smul_left, frobInner_distinctSampleOpB_projBCompl, mul_zero]
    have hsq : frobNorm (T ZT) ^ 2 =
        α ^ 2 * frobInner (distinctSampleOpB φ Λ ZT) (distinctSampleOpB φ Λ ZT) +
          frobInner (projBCompl φ ZT) (projBCompl φ ZT) := by
      rw [frobNorm_sq_add_of_frobInner_eq_zero horth, frobNorm_sq, frobNorm_sq,
        frobInner_smul_left, frobInner_smul_right]; ring
    have hself : frobInner (distinctSampleOpB φ Λ ZT) (distinctSampleOpB φ Λ ZT) =
        frobInner ZT (distinctSampleOpB φ Λ ZT) := by
      rw [frobInner_distinctSampleOpB_symm, distinctSampleOpB_distinctSampleOpB]
    have hnonneg : 0 ≤ frobInner ZT (distinctSampleOpB φ Λ ZT) := by
      rw [← hself, ← frobNorm_sq]; exact sq_nonneg _
    have h1 : α * frobInner ZT (distinctSampleOpB φ Λ ZT) ≤
        α ^ 2 * frobInner (distinctSampleOpB φ Λ ZT) (distinctSampleOpB φ Λ ZT) := by
      rw [hself]
      have hα_sq : α ≤ α ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hα_sq hnonneg
    have h2' : frobNorm ZT ^ 2 - frobInner ZT (projB φ ZT) =
        frobInner (projBCompl φ ZT) (projBCompl φ ZT) := by
      have h2 : frobInner ZT (projBCompl φ ZT) =
          frobInner (projBCompl φ ZT) (projBCompl φ ZT) := by
        calc frobInner ZT (projBCompl φ ZT)
            = frobInner (projB φ ZT + projBCompl φ ZT) (projBCompl φ ZT) := by
              rw [projBCompl_def, add_sub_cancel]
          _ = frobInner (projB φ ZT) (projBCompl φ ZT) +
                frobInner (projBCompl φ ZT) (projBCompl φ ZT) := frobInner_add_left _ _ _
          _ = frobInner (projBCompl φ ZT) (projBCompl φ ZT) := by
              rw [frobInner_projB_projBCompl, zero_add]
      rw [← h2, projBCompl_def, frobInner_sub_right, frobNorm_sq]
    have hc1 := hCond1 ZT
    have hUU : tangentProj S ZT = ZT := tangentProj_tangentProj S Z
    change |frobInner ZT (tangentProj S (α • distinctSampleOpB φ Λ (tangentProj S ZT) -
        projB φ (tangentProj S ZT)))| ≤ (1 / 2) * frobNorm ZT ^ 2 at hc1
    rw [hUU, ← frobInner_tangentProj_symm, hUU] at hc1
    have h4 : -((1 / 2) * frobNorm ZT ^ 2) ≤
        α * frobInner ZT (distinctSampleOpB φ Λ ZT) - frobInner ZT (projB φ ZT) := by
      have := (abs_le.mp hc1).1
      rwa [frobInner_sub_right, frobInner_smul_right] at this
    linarith only [hsq, h1, h2', h4]
  have hHigh : frobNorm (T ZTp) ≤ (N : ℝ) ^ 2 * frobNorm ZTp := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (frobNorm_nonneg ZTp))
    have horth : frobInner (α • distinctSampleOpB φ Λ ZTp) (projBCompl φ ZTp) = 0 := by
      rw [frobInner_smul_left, frobInner_distinctSampleOpB_projBCompl, mul_zero]
    have hsq : frobNorm (T ZTp) ^ 2 =
        α ^ 2 * frobNorm (distinctSampleOpB φ Λ ZTp) ^ 2 + frobNorm (projBCompl φ ZTp) ^ 2 := by
      rw [frobNorm_sq_add_of_frobInner_eq_zero horth, frobNorm_smul,
        abs_of_nonneg hα_nonneg]
      ring
    have hdist_le := frobNorm_distinctSampleOpB_le φ hpos Λ ZTp
    have hα_le : α ≤ (N : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (m' : ℝ) := Nat.one_le_cast.mpr hm'_pos_nat
      exact div_le_self (sq_nonneg _) h1
    have hα_sq_le : α ^ 2 ≤ (N : ℝ) ^ 4 := by
      calc α ^ 2 ≤ ((N : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hα_nonneg hα_le 2
        _ = (N : ℝ) ^ 4 := by ring
    have hN4_ge : (1 : ℝ) ≤ (N : ℝ) ^ 4 :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
    have hpyth := frobNorm_sq_eq_projB_add_projBCompl φ ZTp
    calc frobNorm (T ZTp) ^ 2
        ≤ (N : ℝ) ^ 4 * frobNorm (projB φ ZTp) ^ 2 +
            (N : ℝ) ^ 4 * frobNorm (projBCompl φ ZTp) ^ 2 := by
          nlinarith [sq_nonneg (frobNorm (distinctSampleOpB φ Λ ZTp)),
            sq_nonneg (frobNorm (projBCompl φ ZTp))]
      _ = ((N : ℝ) ^ 2 * frobNorm ZTp) ^ 2 := by rw [← mul_add, ← hpyth]; ring
  have hN2_ge_four : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hTV_chain : frobNorm (T ZT) ≤ (2 / (N : ℝ) ^ 2) * frobNorm ZT := by
    rw [hT_norm_eq]
    calc frobNorm (T ZTp) ≤ (N : ℝ) ^ 2 * frobNorm ZTp := hHigh
      _ ≤ (N : ℝ) ^ 2 * ((2 / (N : ℝ) ^ 4) * frobNorm ZT) :=
            mul_le_mul_of_nonneg_left hRatio (sq_nonneg _)
      _ = (2 / (N : ℝ) ^ 2) * frobNorm ZT := by field_simp [hN_pos.ne']
  have hTU_sq : frobNorm (T ZT) ^ 2 ≤ ((2 / (N : ℝ) ^ 2) * frobNorm ZT) ^ 2 :=
    pow_le_pow_left₀ (frobNorm_nonneg _) hTV_chain 2
  have hU_zero : frobNorm ZT = 0 := by
    have hcoeff : (2 / (N : ℝ) ^ 2) ^ 2 ≤ 1 / 4 := by
      have hle : 2 / (N : ℝ) ^ 2 ≤ 1 / 2 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hN2_ge_four])
      have h0 : 0 ≤ 2 / (N : ℝ) ^ 2 := by positivity
      nlinarith
    have hnonneg := frobNorm_nonneg ZT
    nlinarith
  have hV_zero : frobNorm ZTp = 0 := by
    have hle : frobNorm ZTp ≤ 0 := by
      calc frobNorm ZTp ≤ (2 / (N : ℝ) ^ 4) * frobNorm ZT := hRatio
        _ = 0 := by rw [hU_zero, mul_zero]
    linarith only [hle, frobNorm_nonneg ZTp]
  have hZ_zero : frobNorm Z = 0 := by
    have hpyth := frobNorm_sq_eq_tangentProj_add_tangentProjCompl S Z
    change frobNorm Z ^ 2 = frobNorm ZT ^ 2 + frobNorm ZTp ^ 2 at hpyth
    rw [hU_zero, hV_zero] at hpyth
    exact sq_eq_zero_iff.mp (by linarith only [hpyth])
  exact (frobNorm_eq_zero_iff Z).mp hZ_zero

/-- Deterministic noisy recovery stability guarantee (Section 3.2, `template.tex:864-945`),
repaired via `distinctSampleOpB` and the sharp pixel occurrence ratio `c_max / c_min ≤ M`:
if `m ≤ 2 * m'`, `‖(N^2 / m') P_T B'_Λ P_T - P_T B P_T‖ ≤ 1 / 2`, and a dual certificate `Y`
exists, then any solution `z` to (2.9) satisfies
`‖z - z_star‖_2 ≤ 26 √(M K N^2 max(n^2, N_p)) δ`. -/
theorem noisy_recovery_deterministic
    {N K n N_p m : ℕ} {φ : PatchMap N K n N_p} {Λ : Fin m → Pixel N}
    {z_star : Image N} {r_k : Fin K → ℕ} {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    {y : Fin m → ℝ} {δ : ℝ}
    (hobs_star : vecL2Norm (fun i ↦ obsVec Λ z_star i - y i) ≤ Real.sqrt (m : ℝ) * δ)
    {z : Image N} (hz : IsNoisySolution φ Λ y δ z)
    (hm_half : m ≤ 2 * (Finset.univ.image Λ).card)
    (hCond1 : ∀ H : LiftedMatrix K n N_p,
      |frobInner H (tangentProj S (((N : ℝ) ^ 2 / ((Finset.univ.image Λ).card : ℝ)) •
        distinctSampleOpB φ Λ (tangentProj S H) - projB φ (tangentProj S H)))| ≤
        (1 / 2) * frobNorm H ^ 2)
    (hCond2 : ∃ Y : LiftedMatrix K n N_p,
      projB φ Y - distinctSampleOpB φ Λ Y = 0 ∧
      specNorm (tangentProjCompl S Y) ≤ 1 / 2 ∧
      frobNorm (S.U * S.Vᵀ - tangentProj S Y) < 1 / (2 * (N : ℝ) ^ 4)) :
    vecL2Norm (fun ω ↦ z ω - z_star ω) ≤
      26 * Real.sqrt (M * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hK_pos : 1 ≤ K := by
    have hsum := sum_pixelOccurrence_eq φ
    have h0 := hA.occurrence_pos (0, 0)
    have hle : pixelOccurrence φ (0, 0) ≤ K * n ^ 2 * N_p := by
      rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hprod : 0 < K * n ^ 2 * N_p := h0.trans_le hle
    exact Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod
  have hmax_ge_one : (1 : ℝ) ≤ (max (n ^ 2) N_p : ℝ) := by
    have hsum := sum_pixelOccurrence_eq φ
    have h0 := hA.occurrence_pos (0, 0)
    have hle : pixelOccurrence φ (0, 0) ≤ K * n ^ 2 * N_p := by
      rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hprod : 0 < K * n ^ 2 * N_p := h0.trans_le hle
    have hNp : 1 ≤ N_p := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod
    exact_mod_cast hNp.trans (le_max_right _ _)
  have hδ_nonneg : 0 ≤ δ := by
    have h1 := vecL2Norm_nonneg (fun i ↦ obsVec Λ z_star i - y i)
    have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
    exact nonneg_of_mul_nonneg_right (h1.trans hobs_star) hm_pos
  set m' : ℕ := (Finset.univ.image Λ).card
  have hm'_pos_nat : 0 < m' :=
    Finset.card_pos.mpr ⟨Λ ⟨0, hm1⟩, Finset.mem_image_of_mem Λ (Finset.mem_univ _)⟩
  have hm'_le_m : m' ≤ m := (Finset.card_image_le).trans (by simp)
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos_nat
  have hm'_le_N2 : (m' : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hm'_le_m.trans hm2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set c_max : ℕ := Finset.univ.sup' Finset.univ_nonempty (fun ω : Pixel N ↦ pixelOccurrence φ ω)
  set c_min : ℕ := Finset.univ.inf' Finset.univ_nonempty (fun ω : Pixel N ↦ pixelOccurrence φ ω)
  have hc_le_max : ∀ ω : Pixel N, pixelOccurrence φ ω ≤ c_max :=
    fun ω ↦ Finset.le_sup' (f := fun α ↦ pixelOccurrence φ α) (Finset.mem_univ ω)
  have hc_min_le : ∀ ω : Pixel N, c_min ≤ pixelOccurrence φ ω :=
    fun ω ↦ Finset.inf'_le (f := fun α ↦ pixelOccurrence φ α) (Finset.mem_univ ω)
  have hc_min_pos : 0 < c_min := by
    obtain ⟨ω₀, _, hω₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun ω : Pixel N ↦ pixelOccurrence φ ω)
    dsimp only [c_min]; rw [hω₀]; exact hA.occurrence_pos ω₀
  have hc_ratio_M : (c_max : ℝ) ≤ M * (c_min : ℝ) := by
    obtain ⟨ω₁, _, hω₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun ω : Pixel N ↦ pixelOccurrence φ ω)
    obtain ⟨ω₂, _, hω₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun ω : Pixel N ↦ pixelOccurrence φ ω)
    dsimp only [c_max, c_min]; rw [hω₁, hω₂]; exact hA.occurrence_ratio ω₁ ω₂
  let y_bar : Image N := fun ω ↦
    let S_ω := Finset.univ.filter fun i : Fin m ↦ Λ i = ω
    if S_ω.card = 0 then 0 else (∑ i ∈ S_ω, y i) / (S_ω.card : ℝ)
  have hfib_bound : ∀ w : Image N,
      frobNorm (distinctSampleOpB φ Λ (liftBlockDiag φ (fun ω ↦ w ω - y_bar ω))) ≤
        Real.sqrt (c_max : ℝ) * vecL2Norm (fun i ↦ obsVec Λ w i - y i) := by
    intro w
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _))
    rw [frobNorm_distinctSampleOpB_liftBlockDiag_sq φ hA.occurrence_pos, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), vecL2Norm_sq]
    have hpt : ∀ ω ∈ Finset.univ.image Λ,
        (pixelOccurrence φ ω : ℝ) * (w ω - y_bar ω) ^ 2 ≤
          (c_max : ℝ) * ∑ i ∈ Finset.univ with Λ i = ω, (w (Λ i) - y i) ^ 2 := by
      intro ω hω
      let S_ω := Finset.univ.filter fun i : Fin m ↦ Λ i = ω
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hω
      have hcard_pos : 0 < S_ω.card :=
        Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hcard_ge1 : (1 : ℝ) ≤ (S_ω.card : ℝ) := Nat.one_le_cast.mpr hcard_pos
      have hy_def : y_bar (Λ i₀) = (∑ i ∈ S_ω, y i) / (S_ω.card : ℝ) := by
        simp [y_bar, S_ω]
      have hsum_diff : (S_ω.card : ℝ) * (w (Λ i₀) - y_bar (Λ i₀)) =
          ∑ i ∈ S_ω, (w (Λ i) - y i) := by
        rw [hy_def, mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hcard_pos.ne'),
          Finset.sum_sub_distrib]
        congr 1
        rw [← nsmul_eq_mul, ← Finset.sum_const (s := S_ω) (b := w (Λ i₀))]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      have hcs : ((S_ω.card : ℝ) * (w (Λ i₀) - y_bar (Λ i₀))) ^ 2 ≤
          (S_ω.card : ℝ) * ∑ i ∈ S_ω, (w (Λ i) - y i) ^ 2 := by
        rw [hsum_diff]
        have h := Finset.sum_mul_sq_le_sq_mul_sq S_ω (fun _ ↦ (1 : ℝ)) (fun i ↦ w (Λ i) - y i)
        simpa [Finset.sum_const, nsmul_eq_mul] using h
      have h1 : (w (Λ i₀) - y_bar (Λ i₀)) ^ 2 ≤
          (S_ω.card : ℝ) * (w (Λ i₀) - y_bar (Λ i₀)) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hcard_ge1
      have h2 : (S_ω.card : ℝ) * (w (Λ i₀) - y_bar (Λ i₀)) ^ 2 ≤
          ∑ i ∈ S_ω, (w (Λ i) - y i) ^ 2 := by
        have hcard_pos_r : (0 : ℝ) < (S_ω.card : ℝ) := Nat.cast_pos.mpr hcard_pos
        nlinarith [sq_nonneg (w (Λ i₀) - y_bar (Λ i₀))]
      calc (pixelOccurrence φ (Λ i₀) : ℝ) * (w (Λ i₀) - y_bar (Λ i₀)) ^ 2
          ≤ (c_max : ℝ) * (w (Λ i₀) - y_bar (Λ i₀)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hc_le_max (Λ i₀)) (sq_nonneg _)
        _ ≤ (c_max : ℝ) * ∑ i ∈ S_ω, (w (Λ i) - y i) ^ 2 :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
    calc ∑ ω ∈ Finset.univ.image Λ, (pixelOccurrence φ ω : ℝ) * (w ω - y_bar ω) ^ 2
        ≤ ∑ ω ∈ Finset.univ.image Λ,
            (c_max : ℝ) * ∑ i ∈ Finset.univ with Λ i = ω, (w (Λ i) - y i) ^ 2 :=
          Finset.sum_le_sum fun ω hω ↦ hpt ω hω
      _ = (c_max : ℝ) * ∑ ω ∈ Finset.univ.image Λ,
            ∑ i ∈ Finset.univ with Λ i = ω, (w (Λ i) - y i) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (c_max : ℝ) * ∑ i : Fin m, (obsVec Λ w i - y i) ^ 2 := by
          congr 1
          simp_rw [obsVec_apply]
          exact Finset.sum_fiberwise_of_maps_to (g := Λ) (t := Finset.univ.image Λ)
            (fun i _ ↦ Finset.mem_image_of_mem Λ (Finset.mem_univ i))
            (fun i ↦ (w (Λ i) - y i) ^ 2)
  set H_star := liftBlockDiag φ z_star
  set H := liftBlockDiag φ z
  set X := H - H_star
  set Z := X - distinctSampleOpB φ Λ X
  have hX_split : X = distinctSampleOpB φ Λ X + Z := by simp [Z]
  have hBX_eq : distinctSampleOpB φ Λ X =
      distinctSampleOpB φ Λ (liftBlockDiag φ (fun ω ↦ z ω - y_bar ω)) -
        distinctSampleOpB φ Λ (liftBlockDiag φ (fun ω ↦ z_star ω - y_bar ω)) := by
    have hlin : ∀ w₁ w₂ : Image N,
        liftBlockDiag φ (fun ω ↦ w₁ ω - w₂ ω) = liftBlockDiag φ w₁ - liftBlockDiag φ w₂ := by
      intro w₁ w₂; ext ⟨k₁, i⟩ ⟨k₂, j⟩
      simp only [liftBlockDiag_apply, Matrix.sub_apply]
      split_ifs <;> ring
    have hdist_sub : ∀ A B : LiftedMatrix K n N_p,
        distinctSampleOpB φ Λ (A - B) = distinctSampleOpB φ Λ A - distinctSampleOpB φ Λ B := by
      intro A B; simp only [distinctSampleOpB_def, singleSampleOpB_def, frobInner_sub_left,
        sub_smul, Finset.sum_sub_distrib]
    have hx_eq : liftBlockDiag φ z - liftBlockDiag φ z_star =
        liftBlockDiag φ (fun ω ↦ z ω - y_bar ω) -
          liftBlockDiag φ (fun ω ↦ z_star ω - y_bar ω) := by
      rw [← hlin, ← hlin]
      congr 1; ext ω; ring
    change distinctSampleOpB φ Λ (H - H_star) = _
    dsimp only [H, H_star]
    rw [hx_eq, hdist_sub]
  have hBX_frob : frobNorm (distinctSampleOpB φ Λ X) ≤
      2 * Real.sqrt ((c_max : ℝ) * (m : ℝ)) * δ := by
    have hz_feas : vecL2Norm (fun i ↦ obsVec Λ z i - y i) ≤ Real.sqrt (m : ℝ) * δ :=
      ((isNoisySolution_iff φ Λ y δ z).mp hz).1
    have htri : frobNorm (distinctSampleOpB φ Λ X) ≤
        frobNorm (distinctSampleOpB φ Λ (liftBlockDiag φ (fun ω ↦ z ω - y_bar ω))) +
          frobNorm (distinctSampleOpB φ Λ (liftBlockDiag φ (fun ω ↦ z_star ω - y_bar ω))) := by
      rw [hBX_eq, sub_eq_add_neg]
      exact (frobNorm_add_le _ _).trans_eq (by rw [frobNorm_neg])
    have h1 := (hfib_bound z).trans (mul_le_mul_of_nonneg_left hz_feas (Real.sqrt_nonneg _))
    have h2 := (hfib_bound z_star).trans
      (mul_le_mul_of_nonneg_left hobs_star (Real.sqrt_nonneg _))
    calc frobNorm (distinctSampleOpB φ Λ X)
        ≤ Real.sqrt (c_max : ℝ) * (Real.sqrt (m : ℝ) * δ) +
            Real.sqrt (c_max : ℝ) * (Real.sqrt (m : ℝ) * δ) := by linarith only [htri, h1, h2]
      _ = 2 * Real.sqrt ((c_max : ℝ) * (m : ℝ)) * δ := by
          rw [← mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  have hX_img : X = liftBlockDiag φ (fun ω ↦ z ω - z_star ω) := by
    ext ⟨k₁, i⟩ ⟨k₂, j⟩
    simp only [X, H, H_star, Matrix.sub_apply, liftBlockDiag_apply]
    split_ifs <;> ring
  have hBX_nuc : Matrix.nuclearNorm (distinctSampleOpB φ Λ X) ≤
      Real.sqrt ((K : ℝ) * (max (n ^ 2) N_p : ℝ)) * frobNorm (distinctSampleOpB φ Λ X) := by
    rw [hX_img]
    exact (nuclearNorm_distinctSampleOpB_liftBlockDiag_le φ hA.occurrence_pos Λ _).trans_eq
      (by congr 3; push_cast; rfl)
  have hBperpZ : projBCompl φ Z = 0 := by
    have hBX : projBCompl φ X = 0 := by
      rw [hX_img]; exact projBCompl_liftBlockDiag hA.occurrence_pos _
    exact projBCompl_sub_eq_zero φ hBX (by
      rw [projBCompl_def, projB_distinctSampleOpB, sub_self])
  have hDistZ : distinctSampleOpB φ Λ Z = 0 := by
    have hdist_sub : ∀ A B : LiftedMatrix K n N_p,
        distinctSampleOpB φ Λ (A - B) = distinctSampleOpB φ Λ A - distinctSampleOpB φ Λ B := by
      intro A B; simp only [distinctSampleOpB_def, singleSampleOpB_def, frobInner_sub_left,
        sub_smul, Finset.sum_sub_distrib]
    change distinctSampleOpB φ Λ (X - distinctSampleOpB φ Λ X) = 0
    rw [hdist_sub, distinctSampleOpB_distinctSampleOpB, sub_self]
  obtain ⟨Y, hY1, hY2, hY3⟩ := hCond2
  have hX_frob : frobNorm X ≤
      26 * Real.sqrt ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ := by
    have hK_real : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK_pos
    have hm_le_N2 : (m : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hm2
    have hBX_norm_big : frobNorm (distinctSampleOpB φ Λ X) ≤
        2 * Real.sqrt ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ := by
      have hsq : (c_max : ℝ) * (m : ℝ) ≤
          (c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ) := by
        have h1 : (m : ℝ) ≤ (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ) := by
          calc (m : ℝ) ≤ (N : ℝ) ^ 2 := hm_le_N2
            _ = 1 * (N : ℝ) ^ 2 * 1 := by ring
            _ ≤ (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ) := by gcongr
        calc (c_max : ℝ) * (m : ℝ) ≤
              (c_max : ℝ) * ((K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ) := by ring
      exact hBX_frob.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (by norm_num)) hδ_nonneg)
    by_cases hCase : frobNorm (tangentProj S Z) ≤
        ((N : ℝ) ^ 4 / 2) * frobNorm (tangentProjCompl S Z)
    · have hbound := nuclearNorm_add_ge_of_dual_certificate hBperpZ hDistZ hY1 hY2 hY3
      have hfn_le := frobNorm_le_nuclearNorm (tangentProjCompl S Z)
      have hlow_Z : (1 / 4) * frobNorm (tangentProjCompl S Z) ≤
          Matrix.nuclearNorm (H_star + Z) - Matrix.nuclearNorm H_star := by
        have hdiv : (1 / (2 * (N : ℝ) ^ 4)) * frobNorm (tangentProj S Z) ≤
            (1 / 4) * frobNorm (tangentProjCompl S Z) := by
          have h1 := mul_le_mul_of_nonneg_left hCase
            (by positivity : 0 ≤ 1 / (2 * (N : ℝ) ^ 4))
          have h2 : 1 / (2 * (N : ℝ) ^ 4) * ((N : ℝ) ^ 4 / 2 *
              frobNorm (tangentProjCompl S Z)) = (1 / 4) * frobNorm (tangentProjCompl S Z) := by
            field_simp [hN_pos.ne']; ring
          linarith only [h1, h2]
        linarith only [hbound, hfn_le, hdiv]
      have hopt : Matrix.nuclearNorm H ≤ Matrix.nuclearNorm H_star := by
        rw [nuclearNorm_liftBlockDiag_eq_patchNuclearNormSum,
          nuclearNorm_liftBlockDiag_eq_patchNuclearNormSum]
        exact ((isNoisySolution_iff φ Λ y δ z).mp hz).2 z_star hobs_star
      have htri_nuc : Matrix.nuclearNorm (H_star + Z) ≤
          Matrix.nuclearNorm H + Matrix.nuclearNorm (distinctSampleOpB φ Λ X) := by
        have hdecomp : H_star + Z = H + (-distinctSampleOpB φ Λ X) := by
          simp only [Z, X]; abel
        rw [hdecomp]
        exact (Matrix.nuclearNorm_add_le _ _).trans_eq (by rw [Matrix.nuclearNorm_neg])
      have hZperp_le : frobNorm (tangentProjCompl S Z) ≤
          8 * Real.sqrt ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ := by
        have h1 : (1 / 4) * frobNorm (tangentProjCompl S Z) ≤
            Real.sqrt ((K : ℝ) * (max (n ^ 2) N_p : ℝ)) *
              (2 * Real.sqrt ((c_max : ℝ) * (m : ℝ)) * δ) := by
          have hmul := mul_le_mul_of_nonneg_left hBX_frob
            (Real.sqrt_nonneg ((K : ℝ) * (max (n ^ 2) N_p : ℝ)))
          linarith only [hlow_Z, hopt, htri_nuc, hBX_nuc, hmul]
        have h2 : Real.sqrt ((K : ℝ) * (max (n ^ 2) N_p : ℝ)) *
              Real.sqrt ((c_max : ℝ) * (m : ℝ)) ≤
            Real.sqrt ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) := by
          rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left (sq_nonneg _)))]
          refine Real.sqrt_le_sqrt ?_
          calc (K : ℝ) * (max (n ^ 2) N_p : ℝ) * ((c_max : ℝ) * (m : ℝ))
              ≤ (K : ℝ) * (max (n ^ 2) N_p : ℝ) * ((c_max : ℝ) * (N : ℝ) ^ 2) := by gcongr
            _ = (c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ) := by ring
        calc frobNorm (tangentProjCompl S Z)
            ≤ 8 * (Real.sqrt ((K : ℝ) * (max (n ^ 2) N_p : ℝ)) *
                Real.sqrt ((c_max : ℝ) * (m : ℝ))) * δ := by linarith only [h1]
          _ ≤ 8 * Real.sqrt ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 *
                (max (n ^ 2) N_p : ℝ)) * δ := by gcongr
      have hZT_le : frobNorm (tangentProj S Z) ≤
          Real.sqrt (2 * ((N : ℝ) ^ 2 / (m' : ℝ))) * frobNorm (tangentProjCompl S Z) := by
        refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _))
        set α : ℝ := (N : ℝ) ^ 2 / (m' : ℝ)
        have hα_nonneg : 0 ≤ α := div_nonneg (sq_nonneg _) hm'_pos.le
        let T' : LiftedMatrix K n N_p → LiftedMatrix K n N_p :=
          fun A ↦ Real.sqrt α • distinctSampleOpB φ Λ A + projBCompl φ A
        have hTZ' : T' Z = 0 := by simp [T', hDistZ, hBperpZ]
        have hT'_eq : frobNorm (T' (tangentProj S Z)) = frobNorm (T' (tangentProjCompl S Z)) := by
          have hadd : T' (tangentProj S Z) + T' (tangentProjCompl S Z) = 0 := by
            have hlin : T' (tangentProj S Z + tangentProjCompl S Z) =
                T' (tangentProj S Z) + T' (tangentProjCompl S Z) := by
              simp only [T', distinctSampleOpB_def, projBCompl_def, projB_def, singleSampleOpB_def,
                frobInner_add_left, add_smul, Finset.sum_add_distrib, smul_add]
              abel
            rw [← hlin, show tangentProj S Z + tangentProjCompl S Z = Z by
              rw [tangentProjCompl_def, add_sub_cancel], hTZ']
          rw [eq_neg_of_add_eq_zero_left hadd, frobNorm_neg]
        have hlow' : (1 / 2) * frobNorm (tangentProj S Z) ^ 2 ≤
            frobNorm (T' (tangentProj S Z)) ^ 2 := by
          have horth : frobInner (Real.sqrt α • distinctSampleOpB φ Λ (tangentProj S Z))
              (projBCompl φ (tangentProj S Z)) = 0 := by
            rw [frobInner_smul_left, frobInner_distinctSampleOpB_projBCompl, mul_zero]
          have hsq : frobNorm (T' (tangentProj S Z)) ^ 2 =
              α * frobInner (distinctSampleOpB φ Λ (tangentProj S Z))
                (distinctSampleOpB φ Λ (tangentProj S Z)) +
                frobInner (projBCompl φ (tangentProj S Z)) (projBCompl φ (tangentProj S Z)) := by
            rw [frobNorm_sq_add_of_frobInner_eq_zero horth, frobNorm_sq, frobNorm_sq,
              frobInner_smul_left, frobInner_smul_right, ← mul_assoc,
              Real.mul_self_sqrt hα_nonneg]
          have hself : frobInner (distinctSampleOpB φ Λ (tangentProj S Z))
                (distinctSampleOpB φ Λ (tangentProj S Z)) =
              frobInner (tangentProj S Z) (distinctSampleOpB φ Λ (tangentProj S Z)) := by
            rw [frobInner_distinctSampleOpB_symm, distinctSampleOpB_distinctSampleOpB]
          rw [hself] at hsq
          have h2 : frobNorm (tangentProj S Z) ^ 2 -
              frobInner (tangentProj S Z) (projB φ (tangentProj S Z)) =
              frobInner (projBCompl φ (tangentProj S Z)) (projBCompl φ (tangentProj S Z)) := by
            have h' : frobInner (tangentProj S Z) (projBCompl φ (tangentProj S Z)) =
                frobInner (projBCompl φ (tangentProj S Z)) (projBCompl φ (tangentProj S Z)) := by
              calc frobInner (tangentProj S Z) (projBCompl φ (tangentProj S Z))
                  = frobInner (projB φ (tangentProj S Z) + projBCompl φ (tangentProj S Z))
                      (projBCompl φ (tangentProj S Z)) := by rw [projBCompl_def, add_sub_cancel]
                _ = frobInner (projB φ (tangentProj S Z)) (projBCompl φ (tangentProj S Z)) +
                      frobInner (projBCompl φ (tangentProj S Z))
                        (projBCompl φ (tangentProj S Z)) := frobInner_add_left _ _ _
                _ = frobInner (projBCompl φ (tangentProj S Z))
                      (projBCompl φ (tangentProj S Z)) := by
                    rw [frobInner_projB_projBCompl, zero_add]
            rw [← h', projBCompl_def, frobInner_sub_right, frobNorm_sq]
          have hc1 := hCond1 (tangentProj S Z)
          change |frobInner (tangentProj S Z) (tangentProj S
              (α • distinctSampleOpB φ Λ (tangentProj S (tangentProj S Z)) -
                projB φ (tangentProj S (tangentProj S Z))))| ≤
              (1 / 2) * frobNorm (tangentProj S Z) ^ 2 at hc1
          rw [tangentProj_tangentProj, ← frobInner_tangentProj_symm,
            tangentProj_tangentProj] at hc1
          have h4 : -((1 / 2) * frobNorm (tangentProj S Z) ^ 2) ≤
              α * frobInner (tangentProj S Z) (distinctSampleOpB φ Λ (tangentProj S Z)) -
                frobInner (tangentProj S Z) (projB φ (tangentProj S Z)) := by
            have := (abs_le.mp hc1).1
            rwa [frobInner_sub_right, frobInner_smul_right] at this
          linarith only [hsq, h2, h4]
        have hhigh' : frobNorm (T' (tangentProjCompl S Z)) ^ 2 ≤
            α * frobNorm (tangentProjCompl S Z) ^ 2 := by
          have horth : frobInner (Real.sqrt α • distinctSampleOpB φ Λ (tangentProjCompl S Z))
              (projBCompl φ (tangentProjCompl S Z)) = 0 := by
            rw [frobInner_smul_left, frobInner_distinctSampleOpB_projBCompl, mul_zero]
          have hsq : frobNorm (T' (tangentProjCompl S Z)) ^ 2 =
              α * frobNorm (distinctSampleOpB φ Λ (tangentProjCompl S Z)) ^ 2 +
                frobNorm (projBCompl φ (tangentProjCompl S Z)) ^ 2 := by
            simp only [T', frobNorm_sq_add_of_frobInner_eq_zero horth, frobNorm_smul, mul_pow,
              sq_abs, Real.sq_sqrt hα_nonneg]
          have hdist := frobNorm_distinctSampleOpB_le φ hA.occurrence_pos Λ (tangentProjCompl S Z)
          have hα1 : 1 ≤ α := (one_le_div hm'_pos).mpr hm'_le_N2
          have hpyth := frobNorm_sq_eq_projB_add_projBCompl φ (tangentProjCompl S Z)
          calc frobNorm (T' (tangentProjCompl S Z)) ^ 2
              ≤ α * frobNorm (projB φ (tangentProjCompl S Z)) ^ 2 +
                  α * frobNorm (projBCompl φ (tangentProjCompl S Z)) ^ 2 := by
                nlinarith [sq_nonneg (frobNorm (distinctSampleOpB φ Λ (tangentProjCompl S Z))),
                  sq_nonneg (frobNorm (projBCompl φ (tangentProjCompl S Z)))]
            _ = α * frobNorm (tangentProjCompl S Z) ^ 2 := by rw [← mul_add, ← hpyth]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hα_nonneg)]
        rw [hT'_eq] at hlow'
        linarith only [hlow', hhigh']
      have hZT_final : frobNorm (tangentProj S Z) ≤
          16 * Real.sqrt ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ := by
        have h1 : (1 / 4) * frobNorm (tangentProjCompl S Z) ≤
            2 * Real.sqrt ((K : ℝ) * (max (n ^ 2) N_p : ℝ)) *
              Real.sqrt ((c_max : ℝ) * (m : ℝ)) * δ := by
          have hmul := mul_le_mul_of_nonneg_left hBX_frob
            (Real.sqrt_nonneg ((K : ℝ) * (max (n ^ 2) N_p : ℝ)))
          have hlow_Z' : (1 / 4) * frobNorm (tangentProjCompl S Z) ≤
              Real.sqrt ((K : ℝ) * (max (n ^ 2) N_p : ℝ)) *
                frobNorm (distinctSampleOpB φ Λ X) := by
            have hdiv : (1 / (2 * (N : ℝ) ^ 4)) * frobNorm (tangentProj S Z) ≤
                (1 / 4) * frobNorm (tangentProjCompl S Z) := by
              have ha := mul_le_mul_of_nonneg_left hCase
                (by positivity : 0 ≤ 1 / (2 * (N : ℝ) ^ 4))
              have hb : 1 / (2 * (N : ℝ) ^ 4) * ((N : ℝ) ^ 4 / 2 *
                  frobNorm (tangentProjCompl S Z)) =
                  (1 / 4) * frobNorm (tangentProjCompl S Z) := by
                field_simp [hN_pos.ne']; ring
              linarith only [ha, hb]
            have hopt : Matrix.nuclearNorm H ≤ Matrix.nuclearNorm H_star := by
              rw [nuclearNorm_liftBlockDiag_eq_patchNuclearNormSum,
                nuclearNorm_liftBlockDiag_eq_patchNuclearNormSum]
              exact ((isNoisySolution_iff φ Λ y δ z).mp hz).2 z_star hobs_star
            have htri_nuc : Matrix.nuclearNorm (H_star + Z) ≤
                Matrix.nuclearNorm H + Matrix.nuclearNorm (distinctSampleOpB φ Λ X) := by
              have hdecomp : H_star + Z = H + (-distinctSampleOpB φ Λ X) := by
                simp only [Z, X]; abel
              rw [hdecomp]
              exact (Matrix.nuclearNorm_add_le _ _).trans_eq (by rw [Matrix.nuclearNorm_neg])
            linarith only [hbound, hfn_le, hdiv, hopt, htri_nuc, hBX_nuc]
          linarith only [hlow_Z', hmul]
        have hcomb : Real.sqrt (2 * ((N : ℝ) ^ 2 / (m' : ℝ))) *
              Real.sqrt ((c_max : ℝ) * (m : ℝ)) ≤
            2 * Real.sqrt ((c_max : ℝ) * (N : ℝ) ^ 2) := by
          have h2sq : (2 : ℝ) * Real.sqrt ((c_max : ℝ) * (N : ℝ) ^ 2) =
              Real.sqrt (2 ^ 2 * ((c_max : ℝ) * (N : ℝ) ^ 2)) := by
            conv_rhs => rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
          rw [← Real.sqrt_mul
            (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hm'_pos.le)), h2sq]
          refine Real.sqrt_le_sqrt ?_
          have hm_half' : (m : ℝ) ≤ 2 * (m' : ℝ) := by exact_mod_cast hm_half
          calc 2 * ((N : ℝ) ^ 2 / (m' : ℝ)) * ((c_max : ℝ) * (m : ℝ))
              = 2 * ((N : ℝ) ^ 2 * (c_max : ℝ)) * ((m : ℝ) / (m' : ℝ)) := by ring
            _ ≤ 2 * ((N : ℝ) ^ 2 * (c_max : ℝ)) * 2 := by
                gcongr
                exact (div_le_iff₀ hm'_pos).mpr hm_half'
            _ = 2 ^ 2 * ((c_max : ℝ) * (N : ℝ) ^ 2) := by ring
        have hsq_comb : Real.sqrt ((c_max : ℝ) * (N : ℝ) ^ 2) *
              Real.sqrt ((K : ℝ) * (max (n ^ 2) N_p : ℝ)) =
            Real.sqrt ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) := by
          rw [← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
          congr 1; ring
        calc frobNorm (tangentProj S Z)
            ≤ Real.sqrt (2 * ((N : ℝ) ^ 2 / (m' : ℝ))) *
                (8 * Real.sqrt ((K : ℝ) * (max (n ^ 2) N_p : ℝ)) *
                  Real.sqrt ((c_max : ℝ) * (m : ℝ)) * δ) := by
                refine hZT_le.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
                linarith only [h1]
          _ = 8 * (Real.sqrt (2 * ((N : ℝ) ^ 2 / (m' : ℝ))) *
                Real.sqrt ((c_max : ℝ) * (m : ℝ))) *
                Real.sqrt ((K : ℝ) * (max (n ^ 2) N_p : ℝ)) * δ := by ring
          _ ≤ 8 * (2 * Real.sqrt ((c_max : ℝ) * (N : ℝ) ^ 2)) *
                Real.sqrt ((K : ℝ) * (max (n ^ 2) N_p : ℝ)) * δ := by gcongr
          _ = 16 * (Real.sqrt ((c_max : ℝ) * (N : ℝ) ^ 2) *
                Real.sqrt ((K : ℝ) * (max (n ^ 2) N_p : ℝ))) * δ := by ring
          _ = 16 * Real.sqrt ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 *
                (max (n ^ 2) N_p : ℝ)) * δ := by rw [hsq_comb]
      have hX_tri : frobNorm X ≤ frobNorm (distinctSampleOpB φ Λ X) +
          frobNorm (tangentProj S Z) + frobNorm (tangentProjCompl S Z) := by
        have hZ_split : Z = tangentProj S Z + tangentProjCompl S Z := by
          rw [tangentProjCompl_def, add_sub_cancel]
        have h1 : frobNorm X ≤ frobNorm (distinctSampleOpB φ Λ X) + frobNorm Z := by
          conv_lhs => rw [hX_split]
          exact frobNorm_add_le _ _
        have h2 : frobNorm Z ≤ frobNorm (tangentProj S Z) + frobNorm (tangentProjCompl S Z) := by
          conv_lhs => rw [hZ_split]
          exact frobNorm_add_le _ _
        linarith only [h1, h2]
      linarith only [hX_tri, hBX_norm_big, hZT_final, hZperp_le]
    · push Not at hCase
      have hRatio : frobNorm (tangentProjCompl S Z) ≤
          (2 / (N : ℝ) ^ 4) * frobNorm (tangentProj S Z) := by
        have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hN4_pos]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)] at hCase
        linarith only [hCase]
      have hZ0 : Z = 0 := eq_zero_of_distinct_tangentProjCompl_le hA.occurrence_pos hN hm1 hm2
        hCond1 hBperpZ hDistZ hRatio
      rw [hX_split, hZ0, add_zero]
      linarith only [hBX_norm_big, mul_nonneg (Real.sqrt_nonneg ((c_max : ℝ) * (K : ℝ) *
        (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ))) hδ_nonneg]
  have hz_sq_le : (c_min : ℝ) * vecL2Norm (fun ω ↦ z ω - z_star ω) ^ 2 ≤ frobNorm X ^ 2 := by
    rw [vecL2Norm_sq, Finset.mul_sum, hX_img, frobNorm_liftBlockDiag_sq φ hA.occurrence_pos]
    exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast hc_min_le ω) (sq_nonneg _)
  have hc_min_pos_r : (0 : ℝ) < (c_min : ℝ) := Nat.cast_pos.mpr hc_min_pos
  have hz_le_div : vecL2Norm (fun ω ↦ z ω - z_star ω) ≤
      (Real.sqrt (c_min : ℝ))⁻¹ * frobNorm X := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (frobNorm_nonneg _))
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_mul_eq_div,
      le_div_iff₀ hc_min_pos_r, mul_comm]
    exact hz_sq_le
  have hsqrt_ratio : (Real.sqrt (c_min : ℝ))⁻¹ *
      Real.sqrt ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) ≤
      Real.sqrt (M * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    have hdiv : (c_min : ℝ)⁻¹ * (c_max : ℝ) ≤ M := by
      rw [inv_mul_eq_div, div_le_iff₀ hc_min_pos_r]
      exact hc_ratio_M
    calc (c_min : ℝ)⁻¹ * ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ))
        = ((c_min : ℝ)⁻¹ * (c_max : ℝ)) * ((K : ℝ) * (N : ℝ) ^ 2 *
            (max (n ^ 2) N_p : ℝ)) := by ring
      _ ≤ M * ((K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = M * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ) := by ring
  calc vecL2Norm (fun ω ↦ z ω - z_star ω)
      ≤ (Real.sqrt (c_min : ℝ))⁻¹ * frobNorm X := hz_le_div
    _ ≤ (Real.sqrt (c_min : ℝ))⁻¹ *
          (26 * Real.sqrt ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 *
            (max (n ^ 2) N_p : ℝ)) * δ) :=
        mul_le_mul_of_nonneg_left hX_frob (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = 26 * ((Real.sqrt (c_min : ℝ))⁻¹ *
          Real.sqrt ((c_max : ℝ) * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ))) * δ := by
        ring
    _ ≤ 26 * Real.sqrt (M * (K : ℝ) * (N : ℝ) ^ 2 * (max (n ^ 2) N_p : ℝ)) * δ := by
        gcongr

end

end

end Papers.arxiv_2309_01328
