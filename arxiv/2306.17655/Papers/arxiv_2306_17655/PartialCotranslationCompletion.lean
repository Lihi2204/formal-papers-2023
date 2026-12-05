module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, "Groupoid morphisms as an
   algebraic structure for nonautonomous dynamics", arXiv:2306.17655,
   https://arxiv.org/abs/2306.17655. Original paper copyright (c) 2023 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2306_17655.OrthogonalFrameNormalForm

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Orthogonal Completion and Factorization of Partial Cotranslations

Continuous and bounded orthogonal conjugation, orthogonal completion of partial cotranslations to
full invertible cotranslations, and factorization of every partial cotranslation as a
cotranslation multiplied by an invariant projector, formalizing Section 5.21–5.24
(`lines 1134–1199`) of Néstor Jara, *Groupoid morphisms as an algebraic structure for
nonautonomous dynamics* (`arXiv:2306.17655`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_17655`:
* **Continuous and bounded conjugation (Cor. 5.21 & Rem. 5.22)**:
  `exists_continuous_conj_stdBlockProj_of_frame`,
  `exists_continuous_and_bounded_conj_stdBlockProj_of_frame`,
  `exists_continuous_conj_stdBlockProj_of_discrete`,
  `exists_continuous_and_bounded_conj_stdBlockProj_of_discrete`.
* **Orthogonal completion to a full cotranslation (Thm. 5.23)**:
  `exists_orthogonal_completion_partialCotranslation`,
  `exists_continuous_orthogonal_completion_of_frame`,
  `exists_continuous_orthogonal_completion_of_discrete`.
* **Factorization into cotranslation and invariant projector (Cor. 5.24)**:
  `exists_cotranslation_mul_invariantProjector`,
  `exists_continuous_cotranslation_mul_invariantProjector_of_frame`,
  `exists_continuous_cotranslation_mul_invariantProjector_of_discrete`.
* **Non-vacuity witnesses**: `shearPartialCotranslation_completion_witness`,
  `discretePartialCotranslation_continuous_conj_witness`.

## Source correspondence

Corresponds to `main.tex` (Section 5.21–5.24, `lines 1134–1199`):
* Cor. 5.21 (, `1136–1141`) & Rem. 5.22 (`1143–1151`):
  `exists_continuous_conj_stdBlockProj_of_frame`,
  `exists_continuous_and_bounded_conj_stdBlockProj_of_frame`,
  `exists_continuous_conj_stdBlockProj_of_discrete`,
  `exists_continuous_and_bounded_conj_stdBlockProj_of_discrete`.
* Thm. 5.23 (, `1155–1191`):
  `exists_orthogonal_completion_partialCotranslation`,
  `exists_continuous_orthogonal_completion_of_frame`,
  `exists_continuous_orthogonal_completion_of_discrete`.
* Cor. 5.24 (`1193–1198`): `exists_cotranslation_mul_invariantProjector`,
  `exists_continuous_cotranslation_mul_invariantProjector_of_frame`,
  `exists_continuous_cotranslation_mul_invariantProjector_of_discrete`.
-/

@[expose] public section

namespace Papers.arxiv_2306_17655

open Function Set Topology
open scoped InnerProductSpace Real

/-! ### 1. Continuous Conjugation, Orthogonal Completion, and Factorization -/

section CompletionAndFactorization

variable {G 𝕜 : Type*} [Group G] [RCLike 𝕜]

private lemma norm_frame_le_of_orthonormal_cols {d n : ℕ} (hn : n ≤ d)
    {P : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (T : (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ)
    (hconj : ((T⁻¹ : (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) * P *
      (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) = stdBlockProj d n)
    (horth₁ : Orthonormal 𝕜 (fun k : Fin n ↦
      (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
        (EuclideanSpace.single ⟨k.val, lt_of_lt_of_le k.isLt hn⟩ (1 : 𝕜))))
    (horth₂ : Orthonormal 𝕜 (fun k : Fin (d - n) ↦
      (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
        (EuclideanSpace.single ⟨n + k.val, by omega⟩ (1 : 𝕜))))
    {M : ℝ} (hM : 0 ≤ M) (hPM : ‖P‖ ≤ M) (hQM : ‖1 - P‖ ≤ M) :
    ‖(T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) ∧
      ‖((T⁻¹ : (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) * M := by
  let η : Fin d → EuclideanSpace 𝕜 (Fin d) := fun i ↦
    (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))
      (EuclideanSpace.single i (1 : 𝕜))
  have hη_norm : ∀ i : Fin d, ‖η i‖ = 1 := fun i ↦ by
    by_cases hi : i.val < n
    · exact horth₁.1 ⟨i.val, hi⟩
    · have heq : (⟨n + (i.val - n), by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
      simpa [η, heq] using horth₂.1 ⟨i.val - n, by omega⟩
  have hPT : P * (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) =
      (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) * stdBlockProj d n := by
    have hmul := congrArg
      (fun L : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) ↦
        (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) * L) hconj
    simpa [mul_assoc, Units.val_inv] using hmul
  have hPη : ∀ i : Fin d, P (η i) = if i.val < n then η i else 0 := fun i ↦ by
    have h := congrArg
      (fun L : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) ↦
        L (EuclideanSpace.single i (1 : 𝕜))) hPT
    simp only [mul_apply_eq_comp, stdBlockProj_single] at h
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceIte] at h ⊢; exact h
    · simp only [hi, ↓reduceIte, map_zero] at h ⊢; exact h
  have hsingle1 : ∀ i : Fin d,
      ‖(EuclideanSpace.single i (1 : 𝕜) : EuclideanSpace 𝕜 (Fin d))‖ = 1 := fun i ↦ by simp
  have hT_le : ‖(T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d) fun ζ ↦ ?_
    have hexp : ζ = ∑ i : Fin d, ζ i • EuclideanSpace.single i (1 : 𝕜) := by
      ext j; simp [Pi.single_apply]
    calc ‖(T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) ζ‖
        = ‖∑ i : Fin d, ζ i • η i‖ := by
          conv_lhs => rw [hexp]
          simp [map_sum, map_smul, η]
      _ ≤ ∑ i : Fin d, ‖ζ i • η i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖ζ i‖ := Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, hη_norm i, mul_one]
      _ ≤ ∑ _ : Fin d, ‖ζ‖ := Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le ζ i
      _ = (d : ℝ) * ‖ζ‖ := by simp
  have hTinv_le : ‖((T⁻¹ : (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
      EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))‖ ≤ (d : ℝ) * M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg d) hM) fun ζ ↦ ?_
    let w : EuclideanSpace 𝕜 (Fin d) :=
      ((T⁻¹ : (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ) :
        EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) ζ
    have hζ : ζ = ∑ i : Fin d, w i • η i := by
      have hw : (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) w = ζ := by
        have h := congrArg
          (fun L : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) ↦ L ζ) T.val_inv
        simp only [mul_apply_eq_comp, one_apply_eq_self] at h
        exact h
      have hexp : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : 𝕜) := by
        ext j; simp [Pi.single_apply]
      calc ζ = (T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) w := hw.symm
        _ = ∑ i : Fin d, w i • η i := by
          conv_lhs => rw [hexp]
          simp [map_sum, map_smul, η]
    have hPζ : P ζ = ∑ i : Fin d with i.val < n, w i • η i := by
      conv_lhs => rw [hζ]
      rw [map_sum,
        ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin d ↦ i.val < n)]
      have h1 : (∑ i : Fin d with i.val < n, P (w i • η i)) =
          ∑ i : Fin d with i.val < n, w i • η i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi' : i.val < n := (Finset.mem_filter.mp hi).2
          rw [map_smul, hPη i]; simp only [hi', ↓reduceIte]
      have h2 : (∑ i : Fin d with ¬ i.val < n, P (w i • η i)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi' : ¬ i.val < n := (Finset.mem_filter.mp hi).2
          rw [map_smul, hPη i]; simp only [hi', ↓reduceIte, smul_zero]
      rw [h1, h2, add_zero]
    have hQζ : (1 - P) ζ = ∑ i : Fin d with ¬ i.val < n, w i • η i := by
      rw [sub_apply, one_apply_eq_self, hPζ]
      conv_lhs => rw [hζ]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i : Fin d ↦ i.val < n)]
      abel
    have hw_le : ∀ i : Fin d, ‖w i‖ ≤ M * ‖ζ‖ := fun i ↦ by
      by_cases hi : i.val < n
      · have hinner : inner 𝕜 (η i) (P ζ) = w i := by
          rw [hPζ, inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_right]
            have horth : inner 𝕜 (η i) (η i) = (1 : 𝕜) := by
              rw [inner_self_eq_norm_sq_to_K, hη_norm i]; norm_num
            rw [horth, mul_one]
          · intro j hj hne
            have hj' : j.val < n := (Finset.mem_filter.mp hj).2
            have hne' : (⟨i.val, hi⟩ : Fin n) ≠ ⟨j.val, hj'⟩ := fun h ↦
              hne (Fin.ext (congrArg Fin.val h).symm)
            rw [inner_smul_right, horth₁.2 hne', mul_zero]
          · intro hmem; exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
        calc ‖w i‖ = ‖inner 𝕜 (η i) (P ζ)‖ := by rw [hinner]
          _ ≤ ‖η i‖ * ‖P ζ‖ := norm_inner_le_norm _ _
          _ = ‖P ζ‖ := by rw [hη_norm i, one_mul]
          _ ≤ ‖P‖ * ‖ζ‖ := P.le_opNorm ζ
          _ ≤ M * ‖ζ‖ := mul_le_mul_of_nonneg_right hPM (norm_nonneg ζ)
      · have hinner : inner 𝕜 (η i) ((1 - P) ζ) = w i := by
          rw [hQζ, inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_right]
            have horth : inner 𝕜 (η i) (η i) = (1 : 𝕜) := by
              rw [inner_self_eq_norm_sq_to_K, hη_norm i]; norm_num
            rw [horth, mul_one]
          · intro j hj hne
            have hj' : ¬ j.val < n := (Finset.mem_filter.mp hj).2
            have hne' : (⟨i.val - n, by omega⟩ : Fin (d - n)) ≠ ⟨j.val - n, by omega⟩ := fun h ↦
              hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
            have hi_eq : (⟨n + (i.val - n), by omega⟩ : Fin d) = i :=
              Fin.ext (by dsimp only; omega)
            have hj_eq : (⟨n + (j.val - n), by omega⟩ : Fin d) = j :=
              Fin.ext (by dsimp only; omega)
            have horth : inner 𝕜 (η i) (η j) = 0 := by
              have h2 := horth₂.2 hne'
              simpa [η, hi_eq, hj_eq] using h2
            rw [inner_smul_right, horth, mul_zero]
          · intro hmem; exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
        calc ‖w i‖ = ‖inner 𝕜 (η i) ((1 - P) ζ)‖ := by rw [hinner]
          _ ≤ ‖η i‖ * ‖(1 - P) ζ‖ := norm_inner_le_norm _ _
          _ = ‖(1 - P) ζ‖ := by rw [hη_norm i, one_mul]
          _ ≤ ‖1 - P‖ * ‖ζ‖ := (1 - P).le_opNorm ζ
          _ ≤ M * ‖ζ‖ := mul_le_mul_of_nonneg_right hQM (norm_nonneg ζ)
    have hwnorm : ‖w‖ ≤ (d : ℝ) * M * ‖ζ‖ := by
      have hexp : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : 𝕜) := by
        ext j; simp [Pi.single_apply]
      calc ‖w‖ = ‖∑ i : Fin d, w i • EuclideanSpace.single i (1 : 𝕜)‖ := by
              conv_lhs => rw [hexp]
        _ ≤ ∑ i : Fin d, ‖w i • EuclideanSpace.single i (1 : 𝕜)‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, ‖w i‖ := Finset.sum_congr rfl fun i _ ↦ by
              rw [norm_smul, hsingle1 i, mul_one]
        _ ≤ ∑ _ : Fin d, M * ‖ζ‖ := Finset.sum_le_sum fun i _ ↦ hw_le i
        _ = (d : ℝ) * M * ‖ζ‖ := by simp [mul_assoc]
    exact hwnorm
  exact ⟨hT_le, hTinv_le⟩

/-- Corollary 5.21 (, part 1): if `W` is a jointly continuous partial cotranslation
whose unit-space projector admits a continuous orthogonal frame, then `W` is continuously
conjugated to a partial cotranslation `W_hat` with `unitProjector W_hat = stdBlockProj d r`. -/
theorem exists_continuous_conj_stdBlockProj_of_frame [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) (hWcont : Continuous (Function.uncurry W))
    (hframe : HasContinuousOrthogonalFrame (unitProjector W) (partialCotranslationRank W)) :
    ∃ W_hat : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      AreContinuouslyConjugated W W_hat ∧
        IsPartialCotranslation W_hat ∧
        unitProjector W_hat = fun _ ↦ stdBlockProj d (partialCotranslationRank W) := by
  obtain ⟨_, T, hTcont, hTconj, _, _⟩ := hframe
  refine ⟨conjPartialCotranslation W T,
    areContinuouslyConjugated_conjPartialCotranslation hWcont hTcont,
    hW.conjPartialCotranslation T, funext fun g ↦ ?_⟩
  rw [unitProjector_conjPartialCotranslation]; exact hTconj g

/-- Corollary 5.21 (, part 2, ): if in addition `unitProjector W` and
`1 - unitProjector W` are uniformly bounded, then `W` is simultaneously continuously and
boundedly conjugated (via the same frame `T`) to `W_hat`. -/
theorem exists_continuous_and_bounded_conj_stdBlockProj_of_frame [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) (hWcont : Continuous (Function.uncurry W))
    (hframe : HasContinuousOrthogonalFrame (unitProjector W) (partialCotranslationRank W))
    (hbdd : ∃ M : ℝ, 1 ≤ M ∧ ∀ g : G, ‖unitProjector W g‖ ≤ M ∧ ‖1 - unitProjector W g‖ ≤ M) :
    ∃ W_hat : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      AreContinuouslyConjugated W W_hat ∧
        AreBoundedlyConjugated W W_hat ∧
        IsPartialCotranslation W_hat ∧
        unitProjector W_hat = fun _ ↦ stdBlockProj d (partialCotranslationRank W) := by
  obtain ⟨M, hM, hMbdd⟩ := hbdd
  obtain ⟨hn, T, hTcont, hTconj, horth₁, horth₂⟩ := hframe
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hTbdd : IsBoundedConjugation T := by
    refine ⟨max (d : ℝ) ((d : ℝ) * M), fun g ↦ ?_⟩
    have hnb := norm_frame_le_of_orthonormal_cols hn (T g) (hTconj g)
      (horth₁ g) (horth₂ g) hM0 (hMbdd g).1 (hMbdd g).2
    exact ⟨hnb.1.trans (le_max_left _ _), hnb.2.trans (le_max_right _ _)⟩
  refine ⟨conjPartialCotranslation W T,
    areContinuouslyConjugated_conjPartialCotranslation hWcont hTcont,
    ⟨T, hTbdd, isConjugatedPartialCotranslation_conjPartialCotranslation W T⟩,
    hW.conjPartialCotranslation T, funext fun g ↦ ?_⟩
  rw [unitProjector_conjPartialCotranslation]; exact hTconj g

/-- Remark 5.22 (`line 1149`): for any discrete group `G`, every partial cotranslation `W` is
unconditionally continuously conjugated (and boundedly conjugated whenever  holds) to
a partial cotranslation whose unit-space projector is `stdBlockProj d r`. -/
theorem exists_continuous_conj_stdBlockProj_of_discrete [TopologicalSpace G] [DiscreteTopology G]
    {d : ℕ} {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) :
    ∃ W_hat : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      AreContinuouslyConjugated W W_hat ∧
        IsPartialCotranslation W_hat ∧
        unitProjector W_hat = fun _ ↦ stdBlockProj d (partialCotranslationRank W) :=
  exists_continuous_conj_stdBlockProj_of_frame hW continuous_of_discreteTopology
    (hasContinuousOrthogonalFrame_of_discreteTopology hW.isInvariantProjector_unitProjector.1
      hW.finrank_range_unitProjector_eq)

/-- Unconditional discrete-group version of Corollary 5.21 (, Remark `1149`) with
uniform norm bounds. -/
theorem exists_continuous_and_bounded_conj_stdBlockProj_of_discrete [TopologicalSpace G]
    [DiscreteTopology G] {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W)
    (hbdd : ∃ M : ℝ, 1 ≤ M ∧ ∀ g : G, ‖unitProjector W g‖ ≤ M ∧ ‖1 - unitProjector W g‖ ≤ M) :
    ∃ W_hat : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      AreContinuouslyConjugated W W_hat ∧
        AreBoundedlyConjugated W W_hat ∧
        IsPartialCotranslation W_hat ∧
        unitProjector W_hat = fun _ ↦ stdBlockProj d (partialCotranslationRank W) :=
  exists_continuous_and_bounded_conj_stdBlockProj_of_frame hW continuous_of_discreteTopology
    (hasContinuousOrthogonalFrame_of_discreteTopology hW.isInvariantProjector_unitProjector.1
      hW.finrank_range_unitProjector_eq) hbdd

private lemma isUnit_of_finrank_range_eq_dim {d : ℕ}
    {A : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    (hrk : Module.finrank 𝕜 (LinearMap.range A.toLinearMap) = d) : IsUnit A := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
  rw [hrk, finrank_euclideanSpace_fin] at hrn
  have hker0 : LinearMap.ker A.toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hinj : Function.Injective A.toLinearMap := LinearMap.ker_eq_bot.mp hker0
  let e : EuclideanSpace 𝕜 (Fin d) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
    LinearEquiv.ofInjectiveEndo A.toLinearMap hinj
  have heq : e.toContinuousLinearEquiv.toUnit.val = A := by ext x; rfl
  rw [← heq]; exact e.toContinuousLinearEquiv.toUnit.isUnit

/-- Theorem 5.23 (, unconditional part): every partial cotranslation
`W : G → G → End(𝕜^d)` can be completed to a full cotranslation `W + V` of rank `d` via a
mutually orthogonal partial cotranslation `V`. -/
theorem exists_orthogonal_completion_partialCotranslation {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) :
    ∃ V : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      IsPartialCotranslation V ∧
        IsOrthogonalPartialCotranslations W V ∧
        IsPartialCotranslation (W + V) ∧
        partialCotranslationRank (W + V) = d ∧
        ∀ g h : G, IsUnit (W g h + V g h) := by
  let r := partialCotranslationRank W
  obtain ⟨T, hT⟩ := exists_conj_stdBlockProj_of_const_rank
    hW.isInvariantProjector_unitProjector.1 hW.finrank_range_unitProjector_eq
  let W_hat := conjPartialCotranslation W T
  have hW_hat : IsPartialCotranslation W_hat := hW.conjPartialCotranslation T
  have hunit_hat : unitProjector W_hat = fun _ ↦ stdBlockProj d r := funext fun g ↦ by
    rw [unitProjector_conjPartialCotranslation]; exact hT g
  let V_hat := constBlockComplPartialCotranslation (𝕜 := 𝕜) G d r
  have hV_hat : IsPartialCotranslation V_hat :=
    isPartialCotranslation_constBlockComplPartialCotranslation d r
  have horth_hat : IsOrthogonalPartialCotranslations W_hat V_hat :=
    isOrthogonalPartialCotranslations_of_unitProjector_stdBlockProj hW_hat hunit_hat
  let Tinv : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ := fun g ↦ (T g)⁻¹
  let V := conjPartialCotranslation V_hat Tinv
  have hW_rec : conjPartialCotranslation W_hat Tinv = W := conjPartialCotranslation_inv_cancel W T
  have hV : IsPartialCotranslation V := hV_hat.conjPartialCotranslation Tinv
  have horth : IsOrthogonalPartialCotranslations W V := by
    rw [← hW_rec]; exact horth_hat.conjPartialCotranslation Tinv
  have hsum : IsPartialCotranslation (W + V) := hW.add hV horth
  have hsum_11 : (W_hat + V_hat) 1 1 = 1 := by
    change unitProjector W_hat 1 + stdBlockComplProj d r = 1
    rw [hunit_hat]; exact stdBlockProj_add_compl d r
  have hrk_hat : partialCotranslationRank (W_hat + V_hat) = d := by
    rw [partialCotranslationRank_def, hsum_11]
    have htop : LinearMap.range
        ((1 : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))).toLinearMap = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hrk : partialCotranslationRank (W + V) = d := by
    rw [← hW_rec, ← conjPartialCotranslation_add, partialCotranslationRank_conjPartialCotranslation,
      hrk_hat]
  refine ⟨V, hV, horth, hsum, hrk, fun g h ↦ ?_⟩
  exact isUnit_of_finrank_range_eq_dim
    ((hsum.finrank_range_eq_partialCotranslationRank g h).trans hrk)

/-- Theorem 5.23 (, continuous part): if `W` is jointly continuous and its
unit-space projector admits a continuous orthogonal frame (in particular under Conjecture 5.20
), the orthogonal completion `V` and the completed cotranslation `W + V` are also
jointly continuous. -/
theorem exists_continuous_orthogonal_completion_of_frame [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) (hWcont : Continuous (Function.uncurry W))
    (hframe : HasContinuousOrthogonalFrame (unitProjector W) (partialCotranslationRank W)) :
    ∃ V : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      IsPartialCotranslation V ∧
        Continuous (Function.uncurry V) ∧
        IsOrthogonalPartialCotranslations W V ∧
        IsPartialCotranslation (W + V) ∧
        Continuous (Function.uncurry (W + V)) ∧
        partialCotranslationRank (W + V) = d ∧
        ∀ g h : G, IsUnit (W g h + V g h) := by
  let r := partialCotranslationRank W
  obtain ⟨_, T, hTcont, hTconj, _, _⟩ := hframe
  let W_hat := conjPartialCotranslation W T
  have hW_hat : IsPartialCotranslation W_hat := hW.conjPartialCotranslation T
  have hunit_hat : unitProjector W_hat = fun _ ↦ stdBlockProj d r := funext fun g ↦ by
    rw [unitProjector_conjPartialCotranslation]; exact hTconj g
  let V_hat := constBlockComplPartialCotranslation (𝕜 := 𝕜) G d r
  have hV_hat : IsPartialCotranslation V_hat :=
    isPartialCotranslation_constBlockComplPartialCotranslation d r
  have horth_hat : IsOrthogonalPartialCotranslations W_hat V_hat :=
    isOrthogonalPartialCotranslations_of_unitProjector_stdBlockProj hW_hat hunit_hat
  let Tinv : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ := fun g ↦ (T g)⁻¹
  let V := conjPartialCotranslation V_hat Tinv
  have hW_rec : conjPartialCotranslation W_hat Tinv = W := conjPartialCotranslation_inv_cancel W T
  have hV : IsPartialCotranslation V := hV_hat.conjPartialCotranslation Tinv
  have hVcont : Continuous (Function.uncurry V) :=
    continuous_conjPartialCotranslation (continuous_constBlockComplPartialCotranslation d r)
      (continuous_inv_val_of_continuous_val hTcont)
  have horth : IsOrthogonalPartialCotranslations W V := by
    rw [← hW_rec]; exact horth_hat.conjPartialCotranslation Tinv
  have hsum : IsPartialCotranslation (W + V) := hW.add hV horth
  have hsum_11 : (W_hat + V_hat) 1 1 = 1 := by
    change unitProjector W_hat 1 + stdBlockComplProj d r = 1
    rw [hunit_hat]; exact stdBlockProj_add_compl d r
  have hrk_hat : partialCotranslationRank (W_hat + V_hat) = d := by
    rw [partialCotranslationRank_def, hsum_11]
    have htop : LinearMap.range
        ((1 : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))).toLinearMap = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ ⟨x, rfl⟩
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hrk : partialCotranslationRank (W + V) = d := by
    rw [← hW_rec, ← conjPartialCotranslation_add, partialCotranslationRank_conjPartialCotranslation,
      hrk_hat]
  refine ⟨V, hV, hVcont, horth, hsum, continuous_add_partialCotranslation hWcont hVcont, hrk,
    fun g h ↦ ?_⟩
  exact isUnit_of_finrank_range_eq_dim
    ((hsum.finrank_range_eq_partialCotranslationRank g h).trans hrk)

/-- Unconditional discrete-group version of continuous orthogonal completion (Theorem 5.23
 and Remark `1149`). -/
theorem exists_continuous_orthogonal_completion_of_discrete [TopologicalSpace G]
    [DiscreteTopology G] {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) :
    ∃ V : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      IsPartialCotranslation V ∧
        Continuous (Function.uncurry V) ∧
        IsOrthogonalPartialCotranslations W V ∧
        IsPartialCotranslation (W + V) ∧
        Continuous (Function.uncurry (W + V)) ∧
        partialCotranslationRank (W + V) = d ∧
        ∀ g h : G, IsUnit (W g h + V g h) :=
  exists_continuous_orthogonal_completion_of_frame hW continuous_of_discreteTopology
    (hasContinuousOrthogonalFrame_of_discreteTopology hW.isInvariantProjector_unitProjector.1
      hW.finrank_range_unitProjector_eq)

/-- Corollary 5.24 (`lines 1193–1198`): every partial cotranslation `W : G → G → End(𝕜^d)` is a
cotranslation `Z` right-multiplied by an invariant projector `P` associated to `Z`. -/
theorem exists_cotranslation_mul_invariantProjector {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) :
    ∃ (Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ)
      (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))),
      IsCotranslation Z ∧
        IsInvariantProjector (fun g h ↦ (Z g h : _)) P ∧
        W = projPartialCotranslation (fun g h ↦ (Z g h : _)) P := by
  obtain ⟨V, _, horth, hsum, _, hunit⟩ := exists_orthogonal_completion_partialCotranslation hW
  let Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ := fun g h ↦
    (hunit g h).unit
  have hZval : (fun g h ↦ (Z g h : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) =
      W + V := by funext g h; exact (hunit g h).unit_spec
  have hZ : IsCotranslation Z := fun g h k ↦ by
    apply Units.ext
    simpa [Z, IsUnit.unit_spec] using hsum g h k
  refine ⟨Z, unitProjector W, hZ, ?_, ?_⟩
  · rw [hZval]; exact isInvariantProjector_add_unitProjector hW horth
  · rw [hZval]; exact (projPartialCotranslation_add_unitProjector hW horth).symm

/-- Continuous version of Corollary 5.24 (`lines 1193–1198`): if `W` is jointly continuous and
`unitProjector W` admits a continuous orthogonal frame, then `Z` and `P` are continuous. -/
theorem exists_continuous_cotranslation_mul_invariantProjector_of_frame [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) (hWcont : Continuous (Function.uncurry W))
    (hframe : HasContinuousOrthogonalFrame (unitProjector W) (partialCotranslationRank W)) :
    ∃ (Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ)
      (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))),
      IsCotranslation Z ∧
        Continuous (Function.uncurry
          (fun g h ↦ (Z g h : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)))) ∧
        IsInvariantProjector (fun g h ↦ (Z g h : _)) P ∧
        Continuous P ∧
        W = projPartialCotranslation (fun g h ↦ (Z g h : _)) P := by
  obtain ⟨V, _, hVcont, horth, hsum, _, _, hunit⟩ :=
    exists_continuous_orthogonal_completion_of_frame hW hWcont hframe
  let Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ := fun g h ↦
    (hunit g h).unit
  have hZval : (fun g h ↦ (Z g h : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) =
      W + V := by funext g h; exact (hunit g h).unit_spec
  have hZuncurry : Function.uncurry
      (fun g h ↦ (Z g h : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))) =
      Function.uncurry (W + V) := by rw [hZval]
  have hZ : IsCotranslation Z := fun g h k ↦ by
    apply Units.ext
    simpa [Z, IsUnit.unit_spec] using hsum g h k
  refine ⟨Z, unitProjector W, hZ, ?_, ?_, continuous_unitProjector hWcont, ?_⟩
  · rw [hZuncurry]; exact continuous_add_partialCotranslation hWcont hVcont
  · rw [hZval]; exact isInvariantProjector_add_unitProjector hW horth
  · rw [hZval]; exact (projPartialCotranslation_add_unitProjector hW horth).symm

/-- Unconditional discrete-group version of continuous factorization (Corollary 5.24). -/
theorem exists_continuous_cotranslation_mul_invariantProjector_of_discrete [TopologicalSpace G]
    [DiscreteTopology G] {d : ℕ}
    {W : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))}
    (hW : IsPartialCotranslation W) :
    ∃ (Z : G → G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))ˣ)
      (P : G → (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d))),
      IsCotranslation Z ∧
        Continuous (Function.uncurry
          (fun g h ↦ (Z g h : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)))) ∧
        IsInvariantProjector (fun g h ↦ (Z g h : _)) P ∧
        Continuous P ∧
        W = projPartialCotranslation (fun g h ↦ (Z g h : _)) P :=
  exists_continuous_cotranslation_mul_invariantProjector_of_frame hW continuous_of_discreteTopology
    (hasContinuousOrthogonalFrame_of_discreteTopology hW.isInvariantProjector_unitProjector.1
      hW.finrank_range_unitProjector_eq)

end CompletionAndFactorization

/-! ### 2. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness instantiating Proposition 5.17, Theorem 5.23, and Corollary 5.24 on the
nonautonomous planar shear partial cotranslation
`shearPartialCotranslation` over `Multiplicative ℝ`. -/
theorem shearPartialCotranslation_completion_witness :
    (∃ W_hat, AreConjugatedPartialCotranslations shearPartialCotranslation W_hat ∧
      IsPartialCotranslation W_hat ∧
      unitProjector W_hat = fun _ ↦ stdBlockProj 2 1) ∧
    (∃ V, IsPartialCotranslation V ∧
      IsOrthogonalPartialCotranslations shearPartialCotranslation V ∧
      IsPartialCotranslation (shearPartialCotranslation + V) ∧
      partialCotranslationRank (shearPartialCotranslation + V) = 2) ∧
    (∃ (Z : Multiplicative ℝ → Multiplicative ℝ →
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ),
      ∃ P, IsCotranslation Z ∧
        IsInvariantProjector (fun g h ↦ (Z g h : _)) P ∧
        shearPartialCotranslation = projPartialCotranslation (fun g h ↦ (Z g h : _)) P) := by
  have hW : IsPartialCotranslation shearPartialCotranslation :=
    shearPartialCotranslation_props.2.2.1
  have hrk : partialCotranslationRank shearPartialCotranslation = 1 :=
    shearPartialCotranslation_props.2.2.2.2.1
  obtain ⟨W_hat, hconj, hWhat, hunit⟩ := exists_conj_stdBlockProj_unitProjector hW
  rw [hrk] at hunit
  obtain ⟨V, hV, horth, hsum, hsumrk, _⟩ := exists_orthogonal_completion_partialCotranslation hW
  obtain ⟨Z, P, hZ, hP, hfac⟩ := exists_cotranslation_mul_invariantProjector hW
  exact ⟨⟨W_hat, hconj, hWhat, hunit⟩, ⟨V, hV, horth, hsum, hsumrk⟩, ⟨Z, P, hZ, hP, hfac⟩⟩

/-- Non-vacuity witness instantiating Corollary 5.21 and Remark 5.22
(`line 1149`) on the discrete non-constant-rank partial cotranslation `rankJumpPartialCotranslation`
over `Multiplicative ℤ` (whose unit-space projector is constant `coord1Proj` of rank `1`). -/
theorem discretePartialCotranslation_continuous_conj_witness :
    ∃ W_hat, AreContinuouslyConjugated rankJumpPartialCotranslation W_hat ∧
      AreBoundedlyConjugated rankJumpPartialCotranslation W_hat ∧
      IsPartialCotranslation W_hat ∧
      unitProjector W_hat = fun _ ↦ stdBlockProj 2 1 := by
  have hW : IsPartialCotranslation rankJumpPartialCotranslation :=
    isPartialCotranslation_rankJumpPartialCotranslation
  have hrk : partialCotranslationRank rankJumpPartialCotranslation = 1 :=
    partialCotranslationRank_rankJumpPartialCotranslation
  have hbdd : ∃ M : ℝ, 1 ≤ M ∧ ∀ g : Multiplicative ℤ,
      ‖unitProjector rankJumpPartialCotranslation g‖ ≤ M ∧
        ‖1 - unitProjector rankJumpPartialCotranslation g‖ ≤ M := by
    have huniv : ∀ g : Multiplicative ℤ,
        unitProjector rankJumpPartialCotranslation g = coord1Proj :=
      fun g ↦ by
        simp [unitProjector_apply, rankJumpPartialCotranslation_def]
    refine ⟨max 1 (max ‖coord1Proj‖ ‖1 - coord1Proj‖), le_max_left _ _, fun g ↦ ?_⟩
    rw [huniv g]
    exact ⟨(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨W_hat, hcont, hbddc, hWhat, hunit⟩ :=
    exists_continuous_and_bounded_conj_stdBlockProj_of_discrete hW hbdd
  rw [hrk] at hunit
  exact ⟨W_hat, hcont, hbddc, hWhat, hunit⟩

end NonVacuityWitnesses

end Papers.arxiv_2306_17655
