module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.GroupLassoDuality

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Group-Lasso Nullspace Condition Openness and Low-Noise Sparsistency

Openness of the refined nullspace condition `(N)`, injectivity of the linearized KKT operator and
column-direction operator `U_η`, noiseless minimum-`ℓ_{1,2}`-norm uniqueness, and low-noise
uniqueness, support recovery, and convergence `z_{λ,w} → z^*` for the general group-Lasso problem
over an arbitrary real Hilbert space `H`.

## Main declarations

- `columnDirOp`, `columnDirOp_injective_of_satisfiesNullspaceCondition`: column-direction operator
  `U_η` and its injectivity under `(N)`.
- `linearizedGroupOp`, `linearizedGroupOp_injective`,
  `exists_pos_of_satisfiesNullspaceCondition`: linearized KKT operator, its injectivity under
  `(N)`, and openness of `(N)` around `restrictToSupport I z^*`.
- `eq_of_groupOp_eq_of_groupNorm12_le`: noiseless uniqueness of `z^*` under `(N)` and `(IC)`.
- `forall_minimizer_close_of_satisfiesIC`, `tendsto_minimizer_of_satisfiesIC`,
  `prop_group_spp_stab1`, `exists_pos_unique_minimizer_of_satisfiesIC`: low-noise uniqueness,
  exact support recovery, persistence of `(N)`, and convergence `z_{λ,w} → z^*`.

## Source correspondence

- `arXiv:2311.09928`, Section 3 (`sections/sparsitency-group-lasso.tex`): Proposition 1
  (`prop:group_spp_stab1`, `eq:abs_val_glasso`).
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

public section

variable {ι : Type*} {n : ι → ℕ}

/-! ### Group-Subspace Projection and Sign Stability Helpers -/

section GroupSubspaceHelpers

private lemma inner_self_groupOrthProjPerp {I : Finset ι} (z v : GroupSubspace n I) (i : I) :
    ⟪v i, groupOrthProjPerp z v i⟫ = ‖groupOrthProjPerp z v i‖ ^ 2 := by
  have horth : ⟪z i, groupOrthProjPerp z v i⟫ = 0 := by
    by_cases hzi : z i = 0
    · simp [hzi]
    · rw [groupOrthProjPerp_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hne : ‖z i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hzi)
      field_simp [hne]
      ring
  have hdecomp : v i = groupOrthProjPerp z v i + ((‖z i‖ ^ 2)⁻¹ * ⟪z i, v i⟫) • z i := by
    rw [groupOrthProjPerp_apply]
    abel
  conv_lhs => rw [hdecomp]
  rw [inner_add_left, inner_smul_left, conj_trivial, horth, mul_zero, add_zero,
    real_inner_self_eq_norm_sq]

private lemma norm_groupSignOn_sub_le {I : Finset ι} {z z₀ : GroupSubspace n I} {i : I}
    (hz : z i ≠ 0) (hz₀ : z₀ i ≠ 0) :
    ‖groupSignOn z i - groupSignOn z₀ i‖ ≤ 2 * (‖z i‖)⁻¹ * ‖z i - z₀ i‖ := by
  have hz_pos : 0 < ‖z i‖ := norm_pos_iff.mpr hz
  have hz₀_pos : 0 < ‖z₀ i‖ := norm_pos_iff.mpr hz₀
  have hdecomp : groupSignOn z i - groupSignOn z₀ i =
      (‖z i‖)⁻¹ • (z i - z₀ i) + ((‖z i‖)⁻¹ - (‖z₀ i‖)⁻¹) • z₀ i := by
    simp only [groupSignOn_apply, smul_sub, sub_smul]
    abel
  rw [hdecomp]
  calc
    ‖(‖z i‖)⁻¹ • (z i - z₀ i) + ((‖z i‖)⁻¹ - (‖z₀ i‖)⁻¹) • z₀ i‖
        ≤ ‖(‖z i‖)⁻¹ • (z i - z₀ i)‖ + ‖((‖z i‖)⁻¹ - (‖z₀ i‖)⁻¹) • z₀ i‖ := norm_add_le _ _
    _ = (‖z i‖)⁻¹ * ‖z i - z₀ i‖ + |(‖z i‖)⁻¹ - (‖z₀ i‖)⁻¹| * ‖z₀ i‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        Real.norm_eq_abs]
    _ ≤ (‖z i‖)⁻¹ * ‖z i - z₀ i‖ + (‖z i‖)⁻¹ * ‖z i - z₀ i‖ := by
      have habs : |(‖z i‖)⁻¹ - (‖z₀ i‖)⁻¹| * ‖z₀ i‖ = |‖z₀ i‖ - ‖z i‖| * (‖z i‖)⁻¹ := by
        have hfrac : (‖z i‖)⁻¹ - (‖z₀ i‖)⁻¹ = (‖z₀ i‖ - ‖z i‖) / (‖z i‖ * ‖z₀ i‖) := by
          field_simp [ne_of_gt hz_pos, ne_of_gt hz₀_pos]
        rw [hfrac, abs_div, abs_of_pos (mul_pos hz_pos hz₀_pos)]
        field_simp [ne_of_gt hz_pos, ne_of_gt hz₀_pos]
      rw [habs]
      have hrev : |‖z₀ i‖ - ‖z i‖| ≤ ‖z i - z₀ i‖ := by
        rw [norm_sub_rev]
        exact abs_norm_sub_norm_le (z₀ i) (z i)
      nlinarith [inv_pos.mpr hz_pos]
    _ = 2 * (‖z i‖)⁻¹ * ‖z i - z₀ i‖ := by ring

private lemma norm_groupOrthProjPerp_sub_le {I : Finset ι} {z z₀ : GroupSubspace n I}
    (hz : ∀ i : I, z i ≠ 0) (hz₀ : ∀ i : I, z₀ i ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i : I, ‖groupSignOn z i - groupSignOn z₀ i‖ ≤ M) (v : GroupSubspace n I) :
    ‖groupOrthProjPerp z v - groupOrthProjPerp z₀ v‖ ≤ 2 * M * ‖v‖ := by
  have hsq : ‖groupOrthProjPerp z v - groupOrthProjPerp z₀ v‖ ^ 2 ≤ (2 * M * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    have hblock : ∀ i : I,
        ‖groupOrthProjPerp z v i - groupOrthProjPerp z₀ v i‖ ≤ 2 * M * ‖v i‖ := by
      intro i
      have hproj_eq : ∀ {w : GroupSubspace n I}, w i ≠ 0 →
          groupOrthProj w v i = ⟪groupSignOn w i, v i⟫ • groupSignOn w i := by
        intro w hw
        rw [groupOrthProj_apply, groupSignOn_apply, inner_smul_left, conj_trivial, smul_smul]
        congr 1
        field_simp [norm_ne_zero_iff.mpr hw]
      have hdiff : groupOrthProjPerp z v i - groupOrthProjPerp z₀ v i =
          -(⟪groupSignOn z i - groupSignOn z₀ i, v i⟫ • groupSignOn z i +
            ⟪groupSignOn z₀ i, v i⟫ • (groupSignOn z i - groupSignOn z₀ i)) := by
        have h1 : groupOrthProjPerp z v i - groupOrthProjPerp z₀ v i =
            -(groupOrthProj z v i - groupOrthProj z₀ v i) := by
          simp only [groupOrthProjPerp_apply, groupOrthProj_apply]
          abel
        rw [h1, hproj_eq (hz i), hproj_eq (hz₀ i), inner_sub_left, sub_smul, smul_sub]
        abel
      rw [hdiff, norm_neg]
      calc
        ‖⟪groupSignOn z i - groupSignOn z₀ i, v i⟫ • groupSignOn z i +
            ⟪groupSignOn z₀ i, v i⟫ • (groupSignOn z i - groupSignOn z₀ i)‖
            ≤ ‖⟪groupSignOn z i - groupSignOn z₀ i, v i⟫ • groupSignOn z i‖ +
              ‖⟪groupSignOn z₀ i, v i⟫ • (groupSignOn z i - groupSignOn z₀ i)‖ :=
          norm_add_le _ _
        _ = |⟪groupSignOn z i - groupSignOn z₀ i, v i⟫| * ‖groupSignOn z i‖ +
              |⟪groupSignOn z₀ i, v i⟫| * ‖groupSignOn z i - groupSignOn z₀ i‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (‖groupSignOn z i - groupSignOn z₀ i‖ * ‖v i‖) * 1 +
              (1 * ‖v i‖) * ‖groupSignOn z i - groupSignOn z₀ i‖ := by
          rw [norm_groupSignOn_apply (hz i)]
          have hcs1 := abs_real_inner_le_norm (groupSignOn z i - groupSignOn z₀ i) (v i)
          have hcs2 := abs_real_inner_le_norm (groupSignOn z₀ i) (v i)
          rw [norm_groupSignOn_apply (hz₀ i)] at hcs2
          gcongr
        _ = 2 * ‖groupSignOn z i - groupSignOn z₀ i‖ * ‖v i‖ := by ring
        _ ≤ 2 * M * ‖v i‖ := by gcongr; exact hbound i
    calc
      ∑ i : I, ⟪(groupOrthProjPerp z v - groupOrthProjPerp z₀ v) i,
          (groupOrthProjPerp z v - groupOrthProjPerp z₀ v) i⟫
          = ∑ i : I, ‖groupOrthProjPerp z v i - groupOrthProjPerp z₀ v i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.sub_apply, real_inner_self_eq_norm_sq]
      _ ≤ ∑ i : I, (2 * M * ‖v i‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (hblock i) 2
      _ = (2 * M) ^ 2 * ∑ i : I, ‖v i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (2 * M * ‖v‖) ^ 2 := by
        have hv : ∑ i : I, ‖v i‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
          exact Finset.sum_congr rfl fun i _ ↦ (real_inner_self_eq_norm_sq (v i)).symm
        rw [hv]
        ring
  exact le_of_sq_le_sq hsq (by positivity)

end GroupSubspaceHelpers

/-! ### Column-Direction Operator `U_η` -/

section ColumnDirOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Column-direction operator `U_η : ℝ^{|I|} →L[ℝ] H` sending `t ↦ ∑_{i ∈ I} t_i Γ_i η_i`. -/
noncomputable def columnDirOp (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (η : GroupSubspace n I) : EuclideanSpace ℝ I →L[ℝ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ ∑ i : I, t i • Γ i.1 (η i)
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

@[simp]
lemma columnDirOp_apply (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (η : GroupSubspace n I) (t : EuclideanSpace ℝ I) :
    columnDirOp Γ I η t = ∑ i : I, t i • Γ i.1 (η i) := by
  rfl

private lemma norm_columnDirOp_sub_le (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (η η₀ : GroupSubspace n I) (t : EuclideanSpace ℝ I) :
    ‖columnDirOp Γ I η t - columnDirOp Γ I η₀ t‖ ≤
      (∑ i : I, ‖Γ i.1‖) * ‖η - η₀‖ * ‖t‖ := by
  have hsub : columnDirOp Γ I η t - columnDirOp Γ I η₀ t =
      ∑ i : I, t i • Γ i.1 (η i - η₀ i) := by
    rw [columnDirOp_apply, columnDirOp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sub, smul_sub]
  rw [hsub]
  calc
    ‖∑ i : I, t i • Γ i.1 (η i - η₀ i)‖ ≤ ∑ i : I, ‖t i • Γ i.1 (η i - η₀ i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : I, ‖Γ i.1‖ * ‖η - η₀‖ * ‖t‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : ‖Γ i.1 (η i - η₀ i)‖ ≤ ‖Γ i.1‖ * ‖η i - η₀ i‖ := (Γ i.1).le_opNorm _
      have h2 : ‖η i - η₀ i‖ ≤ ‖η - η₀‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (η - η₀) i
      have h3 : |t i| ≤ ‖t‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t i
      have h4 : ‖Γ i.1 (η i - η₀ i)‖ ≤ ‖Γ i.1‖ * ‖η - η₀‖ :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      calc
        |t i| * ‖Γ i.1 (η i - η₀ i)‖ ≤ ‖t‖ * (‖Γ i.1‖ * ‖η - η₀‖) :=
          mul_le_mul h3 h4 (norm_nonneg _) (norm_nonneg _)
        _ = ‖Γ i.1‖ * ‖η - η₀‖ * ‖t‖ := by ring
    _ = (∑ i : I, ‖Γ i.1‖) * ‖η - η₀‖ * ‖t‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]

variable [Fintype ι]

private lemma columnDirOp_norm_eq_groupOp
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι)
    (η : GroupSubspace n I) {z : GroupSpace n}
    (hout : ∀ i ∉ I, z i = 0) (hin : ∀ i : I, z i.1 = ‖z i.1‖ • η i) :
    columnDirOp Γ I η (WithLp.toLp 2 (fun i : I ↦ ‖z i.1‖)) = groupOp Γ z := by
  classical
  rw [columnDirOp_apply, groupOp_apply]
  symm
  trans ∑ i ∈ I, Γ i (z i)
  · symm
    refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hout i hi]
  · rw [← Finset.sum_attach I]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [← map_smul, ← hin i]

/-- Under `(N)`, the column-direction operator `U_{sign(z^*_I)}` is injective. -/
theorem columnDirOp_injective_of_satisfiesNullspaceCondition
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hN : SatisfiesNullspaceCondition Γ I zStar) :
    Function.Injective (columnDirOp Γ I (groupSignOn (restrictToSupport I zStar))) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  set z₀ : GroupSubspace n I := restrictToSupport I zStar
  have hz₀_ne : ∀ i : I, z₀ i ≠ 0 := fun i ↦ by
    rw [restrictToSupport_apply]
    exact mem_groupSupport.mp (hSupp.symm ▸ i.2)
  set v : GroupSubspace n I := WithLp.toLp 2 (fun i : I ↦ t i • groupSignOn z₀ i)
  have hGv : groupOpRestrict Γ I v = 0 := by
    rw [groupOpRestrict_apply]
    have hsum : ∑ i : I, Γ i.1 (v i) = columnDirOp Γ I (groupSignOn z₀) t := by
      rw [columnDirOp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v, map_smul]
    rw [hsum, ht]
  have hQv : groupOrthProjPerp z₀ v = 0 := by
    ext i k
    have hnorm_ne : ‖z₀ i‖ ≠ 0 := norm_ne_zero_iff.mpr (hz₀_ne i)
    simp only [groupOrthProjPerp_apply, v, groupSignOn_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    field_simp [hnorm_ne]
    ring
  have hv0 : v = 0 := (satisfiesNullspaceCondition_iff Γ I zStar).mp hN v hGv hQv
  ext i
  have hvi : t i • groupSignOn z₀ i = 0 := by
    simpa [v] using congr_fun (congr_arg WithLp.ofLp hv0) i
  have hnorm : |t i| * ‖groupSignOn z₀ i‖ = 0 := by
    rw [← Real.norm_eq_abs, ← norm_smul, hvi, norm_zero]
  rw [norm_groupSignOn_apply (hz₀_ne i), mul_one, abs_eq_zero] at hnorm
  exact hnorm

private lemma exists_pos_lower_bound_of_injective
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hN : SatisfiesNullspaceCondition Γ I zStar) :
    ∃ m > 0, ∀ t : EuclideanSpace ℝ I,
      m * ‖t‖ ≤ ‖columnDirOp Γ I (groupSignOn (restrictToSupport I zStar)) t‖ := by
  set U₀ := columnDirOp Γ I (groupSignOn (restrictToSupport I zStar))
  have hinj : Function.Injective U₀ :=
    columnDirOp_injective_of_satisfiesNullspaceCondition Γ hSupp hN
  set S : Set (EuclideanSpace ℝ I) := Metric.sphere 0 1
  by_cases hS : S.Nonempty
  · obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ I) 1).exists_isMinOn hS
        U₀.continuous.norm.continuousOn
    have hm_pos : 0 < ‖U₀ t₀‖ := by
      have ht₀_ne : t₀ ≠ 0 := by
        intro h0
        have h1 : ‖t₀‖ = 1 := by
          simpa only [S, Metric.mem_sphere, dist_zero_right] using ht₀_mem
        rw [h0, norm_zero] at h1
        norm_num at h1
      exact norm_pos_iff.mpr fun hU ↦ ht₀_ne (hinj (by rw [hU, map_zero]))
    refine ⟨‖U₀ t₀‖, hm_pos, fun t ↦ ?_⟩
    by_cases ht : t = 0
    · simp [ht]
    · have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
      set u : EuclideanSpace ℝ I := (‖t‖)⁻¹ • t
      have hu_mem : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)),
          inv_mul_cancel₀ (ne_of_gt ht_pos)]
      have hle : ‖U₀ t₀‖ ≤ ‖U₀ u‖ := ht₀_min hu_mem
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)),
        inv_mul_eq_div, le_div_iff₀ ht_pos] at hle
      exact hle
  · refine ⟨1, zero_lt_one, fun t ↦ ?_⟩
    by_cases ht : t = 0
    · simp [ht]
    · exfalso
      have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
      refine hS ⟨(‖t‖)⁻¹ • t, ?_⟩
      simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)),
        inv_mul_cancel₀ (ne_of_gt ht_pos)]

end ColumnDirOp

/-! ### Linearized KKT Operator, Openness of `(N)`, and Noiseless Uniqueness -/

section NullspaceAndColumnOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Linearized KKT operator `v ↦ Γ_I^* Γ_I v + λ (‖z_i‖⁻¹ Q_{z_i}^⊥ v_i)_{i ∈ I}` on
`GroupSubspace n I`. -/
noncomputable def linearizedGroupOp (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (z : GroupSubspace n I) (lam : ℝ) :
    GroupSubspace n I →L[ℝ] GroupSubspace n I :=
  gramRestrict Γ I +
    lam • LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (fun i : I ↦ (‖z i‖)⁻¹ • groupOrthProjPerp z v i)
        map_add' := fun u v ↦ by
          ext i k
          simp [map_add, smul_add]
        map_smul' := fun c u ↦ by
          ext i k
          simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }

@[simp]
lemma linearizedGroupOp_apply (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    (I : Finset ι) (z : GroupSubspace n I) (lam : ℝ) (v : GroupSubspace n I) (i : I) :
    linearizedGroupOp Γ I z lam v i =
      gramRestrict Γ I v i + lam • ((‖z i‖)⁻¹ • groupOrthProjPerp z v i) := by
  rfl

variable [Fintype ι]

/-- Under `(N)` and nonvanishing blocks on `I`, `linearizedGroupOp Γ I z lam` is injective for
every `lam > 0`. -/
theorem linearizedGroupOp_injective (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {z : GroupSubspace n I} (hz_ne : ∀ i : I, z i ≠ 0)
    (hN : SatisfiesNullspaceCondition Γ I (extendByZero I z)) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (linearizedGroupOp Γ I z lam) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hinner : ⟪v, linearizedGroupOp Γ I z lam v⟫ = 0 := by rw [hv, inner_zero_right]
  have hexpand : ⟪v, linearizedGroupOp Γ I z lam v⟫ =
      ‖groupOpRestrict Γ I v‖ ^ 2 +
        lam * ∑ i : I, (‖z i‖)⁻¹ * ‖groupOrthProjPerp z v i‖ ^ 2 := by
    have h1 : ⟪v, gramRestrict Γ I v⟫ = ‖groupOpRestrict Γ I v‖ ^ 2 := by
      rw [gramRestrict_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have h2 : ⟪v, linearizedGroupOp Γ I z lam v⟫ =
        ⟪v, gramRestrict Γ I v⟫ +
          lam * ∑ i : I, (‖z i‖)⁻¹ * ‖groupOrthProjPerp z v i‖ ^ 2 := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [linearizedGroupOp_apply, inner_add_right, inner_smul_right, inner_smul_right,
        inner_self_groupOrthProjPerp]
    linarith
  rw [hexpand] at hinner
  have hsum_nonneg : 0 ≤ ∑ i : I, (‖z i‖)⁻¹ * ‖groupOrthProjPerp z v i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hGzero : groupOpRestrict Γ I v = 0 := by
    have hsq : ‖groupOpRestrict Γ I v‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖groupOpRestrict Γ I v‖]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (groupOpRestrict Γ I v)])
  have hsum_zero : ∑ i : I, (‖z i‖)⁻¹ * ‖groupOrthProjPerp z v i‖ ^ 2 = 0 := by
    have : lam * ∑ i : I, (‖z i‖)⁻¹ * ‖groupOrthProjPerp z v i‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖groupOpRestrict Γ I v‖]
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hlam)
  have hQzero : groupOrthProjPerp z v = 0 := by
    ext i k
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by positivity)).mp hsum_zero i
      (Finset.mem_univ i)
    have hinv_pos : 0 < (‖z i‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hz_ne i))
    have hsq : ‖groupOrthProjPerp z v i‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hinv_pos)
    have hblock : groupOrthProjPerp z v i = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg (groupOrthProjPerp z v i)])
    simp [hblock]
  have hN' := (satisfiesNullspaceCondition_iff Γ I (extendByZero I z)).mp hN
  rw [restrictToSupport_extendByZero] at hN'
  exact hN' v hGzero hQzero

/-- Openness of `(N)`: if `zStar` satisfies `(N)` on its support `I`, then there is a neighborhood
of `restrictToSupport I zStar` on which all blocks remain nonzero, `(N)` continues to hold, and
`linearizedGroupOp Γ I z lam` is injective for every `lam > 0`. -/
theorem exists_pos_of_satisfiesNullspaceCondition
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hN : SatisfiesNullspaceCondition Γ I zStar) :
    ∃ δ > 0, ∀ z : GroupSubspace n I, ‖z - restrictToSupport I zStar‖ < δ →
      (∀ i : I, z i ≠ 0) ∧
        SatisfiesNullspaceCondition Γ I (extendByZero I z) ∧
        ∀ lam > 0, Function.Injective (linearizedGroupOp Γ I z lam) := by
  set z₀ : GroupSubspace n I := restrictToSupport I zStar
  have hz₀_ne : ∀ i : I, z₀ i ≠ 0 := fun i ↦ by
    rw [restrictToSupport_apply]
    exact mem_groupSupport.mp (hSupp.symm ▸ i.2)
  have hmin_block : ∃ r > 0, ∀ i : I, r ≤ ‖z₀ i‖ := by
    by_cases hI : Nonempty I
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : I ↦ ‖z₀ i‖)
        Finset.univ_nonempty
      exact ⟨‖z₀ i₀‖, norm_pos_iff.mpr (hz₀_ne i₀), fun i ↦ hi₀ i (Finset.mem_univ i)⟩
    · exact ⟨1, zero_lt_one, fun i ↦ (hI ⟨i⟩).elim⟩
  obtain ⟨r, hr_pos, hr_le⟩ := hmin_block
  have hz_half_of : ∀ {z : GroupSubspace n I}, ‖z - z₀‖ < r / 2 → ∀ i : I, r / 2 < ‖z i‖ := by
    intro z hz i
    have h1 : ‖z i - z₀ i‖ ≤ ‖z - z₀‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z - z₀) i
    have h2 : ‖z₀ i‖ - ‖z i‖ ≤ ‖z i - z₀ i‖ := by
      rw [norm_sub_rev]
      exact le_trans (le_abs_self _) (abs_norm_sub_norm_le (z₀ i) (z i))
    linarith [hr_le i]
  set S : Set (GroupSubspace n I) := Metric.sphere 0 1
  by_cases hS : S.Nonempty
  · have hcomp : IsCompact S := isCompact_sphere 0 1
    set g : GroupSubspace n I → ℝ := fun v ↦
      ‖groupOpRestrict Γ I v‖ + ‖groupOrthProjPerp z₀ v‖
    have hg_cont : Continuous g :=
      (groupOpRestrict Γ I).continuous.norm.add (groupOrthProjPerp z₀).continuous.norm
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hcomp.exists_isMinOn hS hg_cont.continuousOn
    have hm_pos : 0 < g v₀ := by
      have hge : 0 ≤ g v₀ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      rcases eq_or_lt_of_le hge with hzero | hpos
      · exfalso
        have hnn1 : 0 ≤ ‖groupOpRestrict Γ I v₀‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖groupOrthProjPerp z₀ v₀‖ := norm_nonneg _
        have hG0 : groupOpRestrict Γ I v₀ = 0 := norm_eq_zero.mp (by linarith)
        have hQ0 : groupOrthProjPerp z₀ v₀ = 0 := norm_eq_zero.mp (by linarith)
        have hv0 : v₀ = 0 := (satisfiesNullspaceCondition_iff Γ I zStar).mp hN v₀ hG0 hQ0
        have hv1 : ‖v₀‖ = 1 := by
          simpa only [S, Metric.mem_sphere, dist_zero_right] using hv₀_mem
        rw [hv0, norm_zero] at hv1
        norm_num at hv1
      · exact hpos
    set m : ℝ := g v₀
    set δ : ℝ := min (r / 2) (m * r / 16)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
    have hz_half : ∀ i : I, r / 2 < ‖z i‖ := hz_half_of (lt_of_lt_of_le hz (min_le_left _ _))
    have hz_ne : ∀ i : I, z i ≠ 0 := fun i ↦
      norm_pos_iff.mp (lt_trans (by positivity) (hz_half i))
    have hsign_bound : ∀ i : I, ‖groupSignOn z i - groupSignOn z₀ i‖ ≤ m / 4 := by
      intro i
      have h1 := norm_groupSignOn_sub_le (hz_ne i) (hz₀_ne i)
      have h2 : (‖z i‖)⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) (le_of_lt (hz_half i))
      have h3 : ‖z i - z₀ i‖ ≤ ‖z - z₀‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z - z₀) i
      have h4 : ‖z - z₀‖ < m * r / 16 := lt_of_lt_of_le hz (min_le_right _ _)
      have h5 : 2 * (‖z i‖)⁻¹ * ‖z i - z₀ i‖ ≤ 2 * (r / 2)⁻¹ * (m * r / 16) := by
        calc
          2 * (‖z i‖)⁻¹ * ‖z i - z₀ i‖ ≤ 2 * (r / 2)⁻¹ * ‖z i - z₀ i‖ := by gcongr
          _ ≤ 2 * (r / 2)⁻¹ * (m * r / 16) := by
            gcongr; exact le_of_lt (lt_of_le_of_lt h3 h4)
      have h6 : 2 * (r / 2)⁻¹ * (m * r / 16) = m / 4 := by
        field_simp [ne_of_gt hr_pos]
        ring
      linarith
    have hNz : SatisfiesNullspaceCondition Γ I (extendByZero I z) := by
      rw [satisfiesNullspaceCondition_iff]
      intro v hGv hQv
      rw [restrictToSupport_extendByZero] at hQv
      by_contra hv_ne
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      set u : GroupSubspace n I := (‖v‖)⁻¹ • v
      have hu_mem : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
          inv_mul_cancel₀ (ne_of_gt hv_pos)]
      have hGu : groupOpRestrict Γ I u = 0 := by simp [u, map_smul, hGv]
      have hQu : groupOrthProjPerp z u = 0 := by simp [u, map_smul, hQv]
      have hm_le : m ≤ g u := hv₀_min hu_mem
      have hdiff := norm_groupOrthProjPerp_sub_le hz_ne hz₀_ne (by positivity : 0 ≤ m / 4)
        hsign_bound u
      have hu_norm : ‖u‖ = 1 := by
        simpa only [S, Metric.mem_sphere, dist_zero_right] using hu_mem
      rw [hQu, zero_sub, norm_neg, hu_norm] at hdiff
      simp only [g, hGu, norm_zero, zero_add] at hm_le
      linarith
    exact ⟨hz_ne, hNz, fun lam hlam ↦ linearizedGroupOp_injective Γ hz_ne hNz hlam⟩
  · refine ⟨r / 2, by positivity, fun z hz ↦ ?_⟩
    have hz_ne : ∀ i : I, z i ≠ 0 := fun i ↦
      norm_pos_iff.mp (lt_trans (by positivity) (hz_half_of hz i))
    have hNz : SatisfiesNullspaceCondition Γ I (extendByZero I z) := by
      rw [satisfiesNullspaceCondition_iff]
      intro v _ _
      by_contra hv_ne
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      refine hS ⟨(‖v‖)⁻¹ • v, ?_⟩
      simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
        inv_mul_cancel₀ (ne_of_gt hv_pos)]
    exact ⟨hz_ne, hNz, fun lam hlam ↦ linearizedGroupOp_injective Γ hz_ne hNz hlam⟩

/-- Under `(IC)` and `(N)`, `zStar` is the unique minimum-`ℓ_{1,2}`-norm solution of
`groupOp Γ z = groupOp Γ zStar`. -/
theorem eq_of_groupOp_eq_of_groupNorm12_le
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hN : SatisfiesNullspaceCondition Γ I zStar)
    (hIC : SatisfiesIC Γ I zStar) {z : GroupSpace n} (hGz : groupOp Γ z = groupOp Γ zStar)
    (hnorm : groupNorm12 z ≤ groupNorm12 zStar) : z = zStar := by
  obtain ⟨hIC1, hIC2⟩ := (satisfiesIC_iff Γ I zStar).mp hIC
  set p₀ : H := preCertificate Γ I zStar
  have hp₀ : ∀ i : ι, ‖(Γ i).adjoint p₀‖ ≤ 1 :=
    (mem_dualFeasibleSet Γ p₀).mp (preCertificate_mem_dualFeasibleSet Γ hIC)
  have hnorm_eq : groupNorm12 z = groupNorm12 zStar :=
    le_antisymm hnorm (isGroupLassoMinimizer_zero_of_satisfiesIC Γ hSupp hIC hGz)
  have hinner : ⟪groupOp Γ z, p₀⟫ = groupNorm12 z := by
    rw [hGz, hnorm_eq]
    exact inner_groupOp_preCertificate Γ hSupp hIC
  have hsum_eq : ∑ i : ι, ⟪z i, (Γ i).adjoint p₀⟫ = ∑ i : ι, ‖z i‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, groupNorm12_def] at hinner
    simpa [groupOp_adjoint_apply] using hinner
  have hterm_le : ∀ i ∈ (Finset.univ : Finset ι), ⟪z i, (Γ i).adjoint p₀⟫ ≤ ‖z i‖ := by
    intro i _
    calc
      ⟪z i, (Γ i).adjoint p₀⟫ ≤ ‖z i‖ * ‖(Γ i).adjoint p₀‖ := real_inner_le_norm _ _
      _ ≤ ‖z i‖ * 1 := by gcongr; exact hp₀ i
      _ = ‖z i‖ := mul_one _
  have hterm_eq : ∀ i : ι, ⟪z i, (Γ i).adjoint p₀⟫ = ‖z i‖ := fun i ↦
    (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq i (Finset.mem_univ i)
  have hzero_out : ∀ i ∉ I, z i = 0 := by
    intro i hi
    by_contra hzi
    have hpos : 0 < ‖z i‖ := norm_pos_iff.mpr hzi
    have hlt : ‖z i‖ * ‖(Γ i).adjoint p₀‖ < ‖z i‖ := by
      have := hIC2 i hi
      nlinarith
    have hcs := real_inner_le_norm (z i) ((Γ i).adjoint p₀)
    linarith [hterm_eq i]
  have hdir_in : ∀ i ∈ I, z i = ‖z i‖ • groupSign zStar i := by
    intro i hi
    by_cases hzi : z i = 0
    · simp [hzi]
    · have hsign : (Γ i).adjoint p₀ = groupSign zStar i := hIC1 i hi
      have hinner_i : ⟪z i, groupSign zStar i⟫ = ‖z i‖ := by
        rw [← hsign]
        exact hterm_eq i
      have hunit : groupSign zStar i = (‖z i‖)⁻¹ • z i :=
        eq_groupSign_of_inner_eq_norm hzi (norm_groupSign_apply_le zStar i) hinner_i
      rw [hunit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hzi), one_smul]
  have hdir_star : ∀ i ∈ I, zStar i = ‖zStar i‖ • groupSign zStar i := by
    intro i hi
    have hzi : zStar i ≠ 0 := mem_groupSupport.mp (hSupp.symm ▸ hi)
    rw [groupSign_apply, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hzi), one_smul]
  set t : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i : I ↦ ‖z i.1‖)
  set tStar : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i : I ↦ ‖zStar i.1‖)
  have hzero_star : ∀ i ∉ I, zStar i = 0 := fun i hi ↦ by
    by_contra hne; exact hi (hSupp ▸ mem_groupSupport.mpr hne)
  have hUt : columnDirOp Γ I (groupSignOn (restrictToSupport I zStar)) t = groupOp Γ z :=
    columnDirOp_norm_eq_groupOp Γ I _ hzero_out fun i ↦ by
      simp only [groupSignOn_restrictToSupport, restrictToSupport_apply]
      exact hdir_in i.1 i.2
  have hUtStar :
      columnDirOp Γ I (groupSignOn (restrictToSupport I zStar)) tStar = groupOp Γ zStar :=
    columnDirOp_norm_eq_groupOp Γ I _ hzero_star fun i ↦ by
      simp only [groupSignOn_restrictToSupport, restrictToSupport_apply]
      exact hdir_star i.1 i.2
  have ht_eq : t = tStar :=
    columnDirOp_injective_of_satisfiesNullspaceCondition Γ hSupp hN (by rw [hUt, hUtStar, hGz])
  ext i k
  by_cases hi : i ∈ I
  · have hnorm_i : ‖z i‖ = ‖zStar i‖ := by
      simpa [t, tStar] using congr_fun (congr_arg WithLp.ofLp ht_eq) ⟨i, hi⟩
    rw [hdir_in i hi, hdir_star i hi, hnorm_i]
  · rw [hzero_out i hi, hzero_star i hi]

end NullspaceAndColumnOp

/-! ### Low-Noise Sparsistency and Convergence -/

section Sparsistency

variable [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under `(IC)` and `(N)`, every group-Lasso minimizer converges to `zStar` as `λ → 0⁺` inside
any noise cone `‖w‖ / λ ≤ c`. -/
theorem forall_minimizer_close_of_satisfiesIC
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hN : SatisfiesNullspaceCondition Γ I zStar)
    (hIC : SatisfiesIC Γ I zStar) {c ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (lam : ℝ) (w : H) (z : GroupSpace n),
      0 < lam → lam < δ → ‖w‖ / lam ≤ c →
      IsGroupLassoMinimizer Γ (groupOp Γ zStar + w) lam z → ‖z - zStar‖ < ε := by
  set yStar : H := groupOp Γ zStar
  by_contra hnot
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ lam : ℝ, ∃ w : H, ∃ z : GroupSpace n,
      0 < lam ∧ lam < 1 / ((k : ℝ) + 1) ∧ ‖w‖ / lam ≤ c ∧
      IsGroupLassoMinimizer Γ (yStar + w) lam z ∧ ε ≤ ‖z - zStar‖ := by
    intro k
    obtain ⟨lam, w, z, h1, h2, h3, h4, h5⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨lam, w, z, h1, h2, h3, h4, h5⟩
  choose lam w z hlam_pos hlam_lt hw_cone hz_min hdist_ge using hex
  have hlam_le_one : ∀ k : ℕ, lam k ≤ 1 := by
    intro k
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact le_trans (le_of_lt (hlam_lt k)) (div_le_one_of_le₀ h1 (by positivity))
  have hw_le : ∀ k : ℕ, ‖w k‖ ≤ c * lam k := fun k ↦
    (div_le_iff₀ (hlam_pos k)).mp (hw_cone k)
  have hobj_le : ∀ k : ℕ,
      lam k * groupNorm12 (z k) + (1 / 2 : ℝ) * ‖groupOp Γ (z k) - (yStar + w k)‖ ^ 2 ≤
        lam k * groupNorm12 zStar + (1 / 2 : ℝ) * ‖w k‖ ^ 2 := by
    intro k
    have h := (isGroupLassoMinimizer_iff Γ (yStar + w k) (lam k) (z k)).mp (hz_min k) zStar
    rw [groupLassoObj_def, groupLassoObj_def, show yStar - (yStar + w k) = -w k by abel,
      norm_neg] at h
    exact h
  have hnorm12_le : ∀ k : ℕ, groupNorm12 (z k) ≤ groupNorm12 zStar + (c ^ 2 / 2) * lam k := by
    intro k
    have h1 : lam k * groupNorm12 (z k) ≤
        lam k * groupNorm12 zStar + (1 / 2 : ℝ) * ‖w k‖ ^ 2 := by
      linarith [hobj_le k, sq_nonneg ‖groupOp Γ (z k) - (yStar + w k)‖]
    have h2 : ‖w k‖ ^ 2 ≤ (c * lam k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hw_le k) 2
    have h3 : lam k * groupNorm12 (z k) ≤
        lam k * (groupNorm12 zStar + (c ^ 2 / 2) * lam k) := by
      nlinarith
    exact le_of_mul_le_mul_left h3 (hlam_pos k)
  set R : ℝ := groupNorm12 zStar + c ^ 2 / 2
  have hz_ball : ∀ k : ℕ, z k ∈ Metric.closedBall (0 : GroupSpace n) R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_le_groupNorm12 (z k)
    have h2 := hnorm12_le k
    have h3 : (c ^ 2 / 2) * lam k ≤ c ^ 2 / 2 := by
      nlinarith [hlam_le_one k, sq_nonneg c]
    dsimp only [R]
    linarith
  have hcomp : IsCompact (Metric.closedBall (0 : GroupSpace n) R) := isCompact_closedBall _ _
  obtain ⟨zBar, _, φ, hφ_mono, hz_tendsto⟩ := hcomp.tendsto_subseq hz_ball
  have hlam_tendsto : Filter.Tendsto (fun k ↦ lam (φ k)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ le_of_lt (hlam_pos (φ k))) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hle : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 :=
      add_le_add_left (Nat.cast_le.mpr (hφ_mono.id_le k)) 1
    exact le_trans (le_of_lt (hlam_lt (φ k))) (one_div_le_one_div_of_le (by positivity) hle)
  have hw_tendsto : Filter.Tendsto (fun k ↦ ‖w (φ k)‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ hw_le (φ k)) ?_
    simpa using hlam_tendsto.const_mul c
  have hfit_tendsto :
      Filter.Tendsto (fun k ↦ ‖groupOp Γ (z (φ k)) - (yStar + w (φ k))‖ ^ 2)
        Filter.atTop (nhds 0) := by
    refine squeeze_zero (g := fun k ↦ 2 * lam (φ k) * groupNorm12 zStar + ‖w (φ k)‖ ^ 2)
      (fun k ↦ sq_nonneg _) (fun k ↦ ?_) ?_
    · have h1 := hobj_le (φ k)
      have h2 : 0 ≤ lam (φ k) * groupNorm12 (z (φ k)) :=
        mul_nonneg (le_of_lt (hlam_pos (φ k))) (groupNorm12_nonneg _)
      linarith
    · simpa using
        ((hlam_tendsto.const_mul 2).mul_const (groupNorm12 zStar)).add (hw_tendsto.pow 2)
  have hGz_tendsto : Filter.Tendsto (fun k ↦ groupOp Γ (z (φ k))) Filter.atTop
      (nhds (groupOp Γ zBar)) :=
    ((groupOp Γ).continuous.tendsto zBar).comp hz_tendsto
  have hGz_eq : groupOp Γ zBar = yStar := by
    have hw_vec_tendsto : Filter.Tendsto (fun k ↦ w (φ k)) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hw_tendsto
    have hdiff_tendsto :
        Filter.Tendsto (fun k ↦ ‖groupOp Γ (z (φ k)) - (yStar + w (φ k))‖ ^ 2)
          Filter.atTop (nhds (‖groupOp Γ zBar - (yStar + 0)‖ ^ 2)) :=
      ((hGz_tendsto.sub (tendsto_const_nhds.add hw_vec_tendsto)).norm).pow 2
    have hzero : ‖groupOp Γ zBar - yStar‖ ^ 2 = 0 := by
      simpa using tendsto_nhds_unique hdiff_tendsto hfit_tendsto
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (groupOp Γ zBar - yStar)]))
  have hnorm12_bar : groupNorm12 zBar ≤ groupNorm12 zStar := by
    have hlim1 : Filter.Tendsto (fun k ↦ groupNorm12 (z (φ k))) Filter.atTop
        (nhds (groupNorm12 zBar)) :=
      (continuous_groupNorm12.tendsto zBar).comp hz_tendsto
    have hlim2 : Filter.Tendsto (fun k ↦ groupNorm12 zStar + (c ^ 2 / 2) * lam (φ k))
        Filter.atTop (nhds (groupNorm12 zStar)) := by
      simpa using tendsto_const_nhds.add (hlam_tendsto.const_mul (c ^ 2 / 2))
    exact le_of_tendsto_of_tendsto' hlim1 hlim2 (fun k ↦ hnorm12_le (φ k))
  have hzBar_eq : zBar = zStar :=
    eq_of_groupOp_eq_of_groupNorm12_le Γ hSupp hN hIC hGz_eq hnorm12_bar
  have hdist_tendsto : Filter.Tendsto (fun k ↦ ‖z (φ k) - zStar‖) Filter.atTop (nhds 0) := by
    simpa [hzBar_eq] using (hz_tendsto.sub (tendsto_const_nhds (x := zStar))).norm
  have hge_lim : ε ≤ 0 := ge_of_tendsto' hdist_tendsto (fun k ↦ hdist_ge (φ k))
  linarith

/-- Filter convergence of any selection of group-Lasso minimizers `z_{λ,w} → z^*` as
`(λ, w) → (0, 0)` within the cone `0 < λ`, `‖w‖ / λ ≤ c`. -/
theorem tendsto_minimizer_of_satisfiesIC
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hN : SatisfiesNullspaceCondition Γ I zStar)
    (hIC : SatisfiesIC Γ I zStar) {c : ℝ} {zSol : ℝ × H → GroupSpace n}
    (hzSol : ∀ p : ℝ × H, 0 < p.1 → ‖p.2‖ / p.1 ≤ c →
      IsGroupLassoMinimizer Γ (groupOp Γ zStar + p.2) p.1 (zSol p)) :
    Filter.Tendsto zSol
      (nhds (0, (0 : H)) ⊓ Filter.principal {p : ℝ × H | 0 < p.1 ∧ ‖p.2‖ / p.1 ≤ c})
      (nhds zStar) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := forall_minimizer_close_of_satisfiesIC Γ hSupp hN hIC (c := c) hε
  rw [Filter.eventually_inf_principal]
  have hball : Metric.ball ((0 : ℝ), (0 : H)) δ ∈ nhds ((0 : ℝ), (0 : H)) :=
    Metric.ball_mem_nhds _ hδ
  filter_upwards [hball] with p hp hcone
  have hp1 : p.1 < δ := by
    have hdist : dist p.1 0 < δ := lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hp)
    rw [Real.dist_eq, sub_zero, abs_of_pos hcone.1] at hdist
    exact hdist
  rw [dist_eq_norm]
  exact hclose p.1 p.2 (zSol p) hcone.1 hp1 hcone.2 (hzSol p hcone.1 hcone.2)

/-- Low-noise sparsistency for group-Lasso: under `(N)` and `(IC)`, for all sufficiently small
`λ > 0` and `‖w‖ / λ`, the group-Lasso problem with observation `Γ z^* + w` has a unique global
minimizer `z`, which satisfies `(N)` and has exact group support `groupSupport z = I`. -/
theorem prop_group_spp_stab1 (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H)
    {I : Finset ι} {zStar : GroupSpace n} (hSupp : groupSupport zStar = I)
    (hN : SatisfiesNullspaceCondition Γ I zStar) (hIC : SatisfiesIC Γ I zStar) :
    ∃ c > 0, ∀ (lam : ℝ) (w : H), 0 < lam → lam ≤ c → ‖w‖ / lam ≤ c →
      (∃! z : GroupSpace n, IsGroupLassoMinimizer Γ (groupOp Γ zStar + w) lam z) ∧
        ∀ z : GroupSpace n, IsGroupLassoMinimizer Γ (groupOp Γ zStar + w) lam z →
          SatisfiesNullspaceCondition Γ I z ∧ groupSupport z = I := by
  obtain ⟨hIC1, hIC2⟩ := (satisfiesIC_iff Γ I zStar).mp hIC
  set yStar : H := groupOp Γ zStar
  set p₀ : H := preCertificate Γ I zStar
  set η₀ : GroupSubspace n I := groupSignOn (restrictToSupport I zStar)
  obtain ⟨m, hm_pos, hm_lb⟩ := exists_pos_lower_bound_of_injective Γ hSupp hN
  obtain ⟨δN, hδN_pos, hN_open⟩ := exists_pos_of_satisfiesNullspaceCondition Γ hSupp hN
  have hmin_zStar : ∃ r > 0, ∀ i ∈ I, r ≤ ‖zStar i‖ := by
    by_cases hI : I.Nonempty
    · obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image I (fun i ↦ ‖zStar i‖) hI
      exact ⟨‖zStar i₀‖, norm_pos_iff.mpr (mem_groupSupport.mp (hSupp.symm ▸ hi₀_mem)), hi₀_min⟩
    · exact ⟨1, zero_lt_one, fun i hi ↦ (hI ⟨i, hi⟩).elim⟩
  obtain ⟨r, hr_pos, hr_le⟩ := hmin_zStar
  have hIC_gap : ∃ ρ > 0, ∀ i ∉ I, ‖(Γ i).adjoint p₀‖ + ρ < 1 := by
    classical
    set Ic : Finset ι := Finset.univ.filter (fun i ↦ i ∉ I)
    by_cases hIc : Ic.Nonempty
    · obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
        Finset.exists_max_image Ic (fun i ↦ ‖(Γ i).adjoint p₀‖) hIc
      have hi₀_not : i₀ ∉ I := (Finset.mem_filter.mp hi₀_mem).2
      refine ⟨(1 - ‖(Γ i₀).adjoint p₀‖) / 2, by linarith [hIC2 i₀ hi₀_not], fun i hi ↦ ?_⟩
      have hle : ‖(Γ i).adjoint p₀‖ ≤ ‖(Γ i₀).adjoint p₀‖ :=
        hi₀_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      linarith [hIC2 i₀ hi₀_not]
    · exact ⟨1, zero_lt_one, fun i hi ↦
        (hIc ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).elim⟩
  obtain ⟨ρ, hρ_pos, hρ_gap⟩ := hIC_gap
  set M_out : ℝ := (∑ i : ι, ‖(Γ i).adjoint‖) + 1
  have hM_out_pos : 0 < M_out :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) one_pos
  set M_in : ℝ := (∑ i : I, ‖Γ i.1‖) * ‖(groupOpRestrict Γ I).adjoint‖ + 1
  have hM_in_pos : 0 < M_in :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) (norm_nonneg _)) one_pos
  set εp : ℝ := min (ρ / M_out) (m / (2 * M_in))
  have hεp_pos : 0 < εp := lt_min (div_pos hρ_pos hM_out_pos) (div_pos hm_pos (by positivity))
  have htend :=
    Metric.tendsto_nhdsWithin_nhds.mp (tendsto_dualSolution_nhdsWithin_zero Γ hSupp hIC)
  obtain ⟨δp, hδp_pos, hδp_close⟩ := htend (εp / 2) (by positivity)
  set εz : ℝ := min δN r
  have hεz_pos : 0 < εz := lt_min hδN_pos hr_pos
  obtain ⟨δz, hδz_pos, hδz_close⟩ :=
    forall_minimizer_close_of_satisfiesIC Γ hSupp hN hIC (c := εp / 2) hεz_pos
  set c : ℝ := min (min (εp / 2) (δp / 2)) (δz / 2)
  have hc_pos : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨c, hc_pos, fun lam w hlam hlam_le hw_le ↦ ?_⟩
  have hc_le_eps : c ≤ εp / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hlam_lt_dp : lam < δp := by
    have : lam ≤ δp / 2 := le_trans hlam_le (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hlam_lt_dz : lam < δz := by
    have : lam ≤ δz / 2 := le_trans hlam_le (min_le_right _ _)
    linarith
  set p : H := dualSolution Γ (yStar + w) lam
  have hp_close : ‖p - p₀‖ < εp := by
    have h1 : ‖p - dualSolution Γ yStar lam‖ ≤ ‖w‖ / lam := by
      simpa [add_sub_cancel_left] using norm_dualSolution_sub_le Γ (yStar + w) yStar hlam
    have h2 : ‖dualSolution Γ yStar lam - p₀‖ < εp / 2 := by
      have hd : dist lam 0 < δp := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hlam]
        exact hlam_lt_dp
      simpa only [dist_eq_norm] using hδp_close hlam hd
    have h3 : ‖p - p₀‖ ≤ ‖p - dualSolution Γ yStar lam‖ + ‖dualSolution Γ yStar lam - p₀‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (p - dualSolution Γ yStar lam) (dualSolution Γ yStar lam - p₀)
    linarith
  have hstrict_out : ∀ i ∉ I, ‖(Γ i).adjoint p‖ < 1 := by
    intro i hi
    have hle_M : ‖(Γ i).adjoint‖ ≤ M_out := by
      have hsingle : ‖(Γ i).adjoint‖ ≤ ∑ j : ι, ‖(Γ j).adjoint‖ :=
        Finset.single_le_sum (f := fun j : ι ↦ ‖(Γ j).adjoint‖)
          (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
      linarith
    have hstep : ‖(Γ i).adjoint p - (Γ i).adjoint p₀‖ ≤ ρ := by
      rw [← map_sub]
      calc
        ‖(Γ i).adjoint (p - p₀)‖ ≤ ‖(Γ i).adjoint‖ * ‖p - p₀‖ := (Γ i).adjoint.le_opNorm _
        _ ≤ M_out * εp :=
          mul_le_mul hle_M (le_of_lt hp_close) (norm_nonneg _) (le_of_lt hM_out_pos)
        _ ≤ M_out * (ρ / M_out) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hM_out_pos)
        _ = ρ := mul_div_cancel₀ ρ (ne_of_gt hM_out_pos)
    have htri : ‖(Γ i).adjoint p‖ ≤
        ‖(Γ i).adjoint p₀‖ + ‖(Γ i).adjoint p - (Γ i).adjoint p₀‖ := by
      simpa [add_sub_cancel] using
        norm_add_le ((Γ i).adjoint p₀) ((Γ i).adjoint p - (Γ i).adjoint p₀)
    linarith [hρ_gap i hi]
  set η : GroupSubspace n I := (groupOpRestrict Γ I).adjoint p
  have hη₀_eq : η₀ = (groupOpRestrict Γ I).adjoint p₀ := by
    ext i k
    simp only [η₀, groupSignOn_restrictToSupport, restrictToSupport_apply,
      groupOpRestrict_adjoint_apply, hIC1 i.1 i.2]
  have hU_inj : Function.Injective (columnDirOp Γ I η) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have hη_close : ‖η - η₀‖ ≤ ‖(groupOpRestrict Γ I).adjoint‖ * ‖p - p₀‖ := by
      rw [hη₀_eq, ← map_sub]
      exact (groupOpRestrict Γ I).adjoint.le_opNorm (p - p₀)
    have hdiff_le : ‖columnDirOp Γ I η t - columnDirOp Γ I η₀ t‖ ≤ (m / 2) * ‖t‖ := by
      calc
        ‖columnDirOp Γ I η t - columnDirOp Γ I η₀ t‖
            ≤ (∑ i : I, ‖Γ i.1‖) * ‖η - η₀‖ * ‖t‖ := norm_columnDirOp_sub_le Γ I η η₀ t
        _ ≤ (∑ i : I, ‖Γ i.1‖) * (‖(groupOpRestrict Γ I).adjoint‖ * ‖p - p₀‖) * ‖t‖ := by
          gcongr
        _ = ((∑ i : I, ‖Γ i.1‖) * ‖(groupOpRestrict Γ I).adjoint‖) * ‖p - p₀‖ * ‖t‖ := by ring
        _ ≤ M_in * εp * ‖t‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by simp only [M_in]; linarith) (le_of_lt hp_close)
              (norm_nonneg _) (le_of_lt hM_in_pos))
            (norm_nonneg _)
        _ ≤ M_in * (m / (2 * M_in)) * ‖t‖ := by gcongr; exact min_le_right _ _
        _ = (m / 2) * ‖t‖ := by field_simp [ne_of_gt hM_in_pos]
    rw [ht, zero_sub, norm_neg] at hdiff_le
    have hlb := hm_lb t
    have htnorm : ‖t‖ = 0 := by nlinarith [norm_nonneg t]
    exact norm_eq_zero.mp htnorm
  have hrepr : ∀ z : GroupSpace n, IsGroupLassoMinimizer Γ (yStar + w) lam z →
      (∀ i ∉ I, z i = 0) ∧
        (∀ i : I, z i.1 = ‖z i.1‖ • η i) ∧
        columnDirOp Γ I η (WithLp.toLp 2 (fun i : I ↦ ‖z i.1‖)) = yStar + w - lam • p := by
    intro z hz
    have hp_eq : p = lam⁻¹ • (yStar + w - groupOp Γ z) :=
      dualSolution_eq_of_isGroupLassoMinimizer Γ (yStar + w) hlam hz
    have hkkt := (isGroupLassoMinimizer_iff_kkt Γ (yStar + w) hlam z).mp hz
    rw [← hp_eq] at hkkt
    obtain ⟨hkkt1, _⟩ := (isGroupLassoSubgrad_iff z ((groupOp Γ).adjoint p)).mp hkkt
    have hout : ∀ i ∉ I, z i = 0 := by
      intro i hi
      by_contra hzi
      have hsign : (Γ i).adjoint p = groupSign z i := by
        simpa only [groupOp_adjoint_apply] using hkkt1 i hzi
      have h1 : ‖(Γ i).adjoint p‖ = 1 := by rw [hsign, norm_groupSign_apply hzi]
      linarith [hstrict_out i hi]
    have hin : ∀ i : I, z i.1 = ‖z i.1‖ • η i := by
      intro i
      by_cases hzi : z i.1 = 0
      · simp [hzi]
      · have hsign : η i = groupSign z i.1 := by
          simp only [η, groupOpRestrict_adjoint_apply]
          simpa only [groupOp_adjoint_apply] using hkkt1 i.1 hzi
        rw [hsign, groupSign_apply, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hzi),
          one_smul]
    have hUt : columnDirOp Γ I η (WithLp.toLp 2 (fun i : I ↦ ‖z i.1‖)) =
        yStar + w - lam • p := by
      rw [columnDirOp_norm_eq_groupOp Γ I η hout hin]
      have h1 : lam • p = yStar + w - groupOp Γ z := by
        rw [hp_eq, smul_smul, mul_inv_cancel₀ (ne_of_gt hlam), one_smul]
      abel_nf at h1 ⊢
      rw [h1]
      abel
    exact ⟨hout, hin, hUt⟩
  have huniq : ∀ z₁ z₂ : GroupSpace n,
      IsGroupLassoMinimizer Γ (yStar + w) lam z₁ →
      IsGroupLassoMinimizer Γ (yStar + w) lam z₂ → z₁ = z₂ := by
    intro z₁ z₂ hz₁ hz₂
    obtain ⟨hout₁, hin₁, hUt₁⟩ := hrepr z₁ hz₁
    obtain ⟨hout₂, hin₂, hUt₂⟩ := hrepr z₂ hz₂
    have ht_eq :
        WithLp.toLp 2 (fun i : I ↦ ‖z₁ i.1‖) = WithLp.toLp 2 (fun i : I ↦ ‖z₂ i.1‖) :=
      hU_inj (by rw [hUt₁, hUt₂])
    ext i k
    by_cases hi : i ∈ I
    · have hnorm_eq : ‖z₁ i‖ = ‖z₂ i‖ := by
        simpa using congr_fun (congr_arg WithLp.ofLp ht_eq) ⟨i, hi⟩
      rw [hin₁ ⟨i, hi⟩, hin₂ ⟨i, hi⟩, hnorm_eq]
    · rw [hout₁ i hi, hout₂ i hi]
  have hprops : ∀ z : GroupSpace n, IsGroupLassoMinimizer Γ (yStar + w) lam z →
      SatisfiesNullspaceCondition Γ I z ∧ groupSupport z = I := by
    intro z hz
    obtain ⟨hout, _, _⟩ := hrepr z hz
    have hclose : ‖z - zStar‖ < εz :=
      hδz_close lam w z hlam hlam_lt_dz (le_trans hw_le hc_le_eps) hz
    have hsupp_eq : groupSupport z = I := by
      ext i
      rw [mem_groupSupport]
      constructor
      · intro hzi
        by_contra hi
        exact hzi (hout i hi)
      · intro hi hzi
        have h1 : ‖z i - zStar i‖ ≤ ‖z - zStar‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z - zStar) i
        rw [hzi, zero_sub, norm_neg] at h1
        have h2 : ‖z - zStar‖ < r := lt_of_lt_of_le hclose (min_le_right _ _)
        linarith [hr_le i hi]
    have hsub_close : ‖restrictToSupport I z - restrictToSupport I zStar‖ < δN := by
      have hle : ‖restrictToSupport I z - restrictToSupport I zStar‖ ≤ ‖z - zStar‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          PiLp.inner_apply, PiLp.inner_apply]
        have h1 : ∑ i : I, ⟪(restrictToSupport I z - restrictToSupport I zStar) i,
            (restrictToSupport I z - restrictToSupport I zStar) i⟫ =
            ∑ i ∈ I, ⟪(z - zStar) i, (z - zStar) i⟫ := by
          rw [← Finset.sum_attach I]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [PiLp.sub_apply, restrictToSupport_apply]
        rw [h1]
        exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ real_inner_self_nonneg
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hclose (min_le_left _ _))
    have hNz : SatisfiesNullspaceCondition Γ I z := by
      have h := (hN_open (restrictToSupport I z) hsub_close).2.1
      rwa [extendByZero_restrictToSupport_of_support_subset (hsupp_eq.subset)] at h
    exact ⟨hNz, hsupp_eq⟩
  obtain ⟨z, hz⟩ := exists_isGroupLassoMinimizer Γ (yStar + w) hlam
  exact ⟨⟨z, hz, fun z' hz' ↦ huniq z' z hz' hz⟩, hprops⟩

/-- Existence and uniqueness of a group-Lasso minimizer satisfying `(N)` with exact group support
`I` for all sufficiently small `λ > 0` and `‖w‖ / λ`. -/
theorem exists_pos_unique_minimizer_of_satisfiesIC
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) (hN : SatisfiesNullspaceCondition Γ I zStar)
    (hIC : SatisfiesIC Γ I zStar) :
    ∃ c > 0, ∀ (lam : ℝ) (w : H), 0 < lam → lam ≤ c → ‖w‖ / lam ≤ c →
      ∃ z : GroupSpace n,
        IsGroupLassoMinimizer Γ (groupOp Γ zStar + w) lam z ∧
          (∀ z' : GroupSpace n, IsGroupLassoMinimizer Γ (groupOp Γ zStar + w) lam z' → z' = z) ∧
          SatisfiesNullspaceCondition Γ I z ∧ groupSupport z = I := by
  obtain ⟨c, hc, hmain⟩ := prop_group_spp_stab1 Γ hSupp hN hIC
  refine ⟨c, hc, fun lam w hlam hlam_le hw_le ↦ ?_⟩
  obtain ⟨⟨z, hz, huniq⟩, hprops⟩ := hmain lam w hlam hlam_le hw_le
  exact ⟨z, hz, fun z' hz' ↦ huniq z' hz', (hprops z hz).1, (hprops z hz).2⟩

end Sparsistency

end

end Papers.arxiv_2311_09928
