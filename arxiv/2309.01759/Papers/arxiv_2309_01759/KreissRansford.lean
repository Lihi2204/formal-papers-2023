module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Rastogi, "Extremal Growth of Multiple
   Toeplitz Operators and Applications to Numerical Stability of Approximation Schemes",
   arXiv:2309.01759, https://arxiv.org/abs/2309.01759v3. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01759.CauchyResolvent

/-!
# Finite-Set Kreiss-Ritt Bound and Segment-Spectrum Resolvent Estimates

This module formalizes the El-Fallah–Ransford finite-set Kreiss-Ritt power bound cited in Section 1
and the segment-spectrum resolvent comparison from Section 5 (Theorem 3.2) of Yash Rastogi,
*Extremal Growth of Multiple Toeplitz Operators and Applications to Numerical Stability of
Approximation Schemes* (`arXiv:2309.01759v3`). All results are proved under standard Lean axioms.

## Main declarations

* `elFallahRansford_powerBound_le`, `elFallahRansford_powerBound_le_of_forall_notMem`:
  El-Fallah–Ransford finite-set Kreiss-Ritt bound `M(A) ≤ (e / 2) C^2 #E`.
* `unitIntervalComplex`, `twoPointCircleSet`, `infDist_unitIntervalComplex_of_one_le_abs_re`,
  `infDist_unitIntervalComplex_of_abs_re_lt_one`, `infDist_twoPointCircleSet`,
  `infDist_unitIntervalComplex_le_twoPointCircleSet`,
  `infDist_twoPointCircleSet_le_sqrt_two_mul`: explicit Euclidean distances to `[-1, 1]` and
  `{-1, 1}`.
* `kreissResolventBound_le_kreissResolventBoundOn_twoPointCircleSet`,
  `powerBound_le_exp_mul_kreissResolventBoundOn_twoPointCircleSet_sq`,
  `exp_mul_kreissResolventBoundOn_twoPointCircleSet_sq_le`,
  `powerBound_le_two_mul_exp_mul_kreissResolventBound_sq`,
  `sqrt_toReal_powerBound_div_le_toReal_kreissResolventBound`: Proposition 5.1 / Theorem 3.2
  inequalities `P_{σ(A)}(A) ≤ P_{\{-1,1\}}(A)` and `M(A) ≤ e P_{\{-1,1\}}(A)^2 ≤ 2e P_{σ(A)}(A)^2`
  when `σ(A) = [-1, 1]`.

## Source correspondence

* Section 1 (Corollary 1.3 of El-Fallah and Ransford): `elFallahRansford_powerBound_le`,
  `elFallahRansford_powerBound_le_of_forall_notMem`.
* Section 3 & Section 5: `unitIntervalComplex`, `twoPointCircleSet`,
  `kreissResolventBound_le_kreissResolventBoundOn_twoPointCircleSet`,
  `powerBound_le_exp_mul_kreissResolventBoundOn_twoPointCircleSet_sq`,
  `exp_mul_kreissResolventBoundOn_twoPointCircleSet_sq_le`,
  `powerBound_le_two_mul_exp_mul_kreissResolventBound_sq`,
  `sqrt_toReal_powerBound_div_le_toReal_kreissResolventBound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped ENNReal Real Interval

namespace Papers.arxiv_2309_01759

/-! ### El-Fallah–Ransford finite-set Kreiss-Ritt bound -/

section ElFallahRansford

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **El-Fallah–Ransford Finite-Set Kreiss-Ritt Bound** (Section 1): if `E ⊆ ∂𝔻` is finite,
`σ(A) ⊆ E`, and `‖(zI - A)⁻¹‖ ≤ C / dist(z, E)` for `|z| > 1`, then
`M(A) ≤ (e / 2) C^2 #E`. -/
theorem elFallahRansford_powerBound_le {A : X →L[ℂ] X}
    {E : Finset ℂ} (hE : (E : Set ℂ) ⊆ Metric.sphere (0 : ℂ) 1)
    {C : ℝ} (hC : 0 < C) (hspec : spectrum ℂ A ⊆ (E : Set ℂ))
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent A z‖ ≤ C / Metric.infDist z (E : Set ℂ)) :
    powerBound A ≤ ENNReal.ofReal ((Real.exp 1 / 2) * C ^ 2 * (E.card : ℝ)) := by
  have hconst_nn : 0 ≤ (Real.exp 1 / 2) * C ^ 2 * (E.card : ℝ) := by positivity
  rw [powerBound_le_ofReal_iff hconst_nn]
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · intro n
    have hzero : A ^ n = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact hconst_nn
  · obtain ⟨ζ, hζ_spec⟩ := spectrum.nonempty A
    have hζE : ζ ∈ E := hspec hζ_spec
    have hE_ne : E.Nonempty := ⟨ζ, hζE⟩
    have hζ_norm : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hE hζE
    have hspec_cb : spectrum ℂ A ⊆ Metric.closedBall 0 1 :=
      hspec.trans (hE.trans Metric.sphere_subset_closedBall)
    have hC_ge_one : 1 ≤ C := by
      let E' : Finset ℂ := E.erase ζ
      have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ∀ η ∈ E, η ≠ ζ → 2 * ε ≤ ‖ζ - η‖ := by
        rcases E'.eq_empty_or_nonempty with hE'_empty | hE'_ne
        · refine ⟨1, zero_lt_one, fun η hηE hη_ne ↦ ?_⟩
          have : η ∈ E' := Finset.mem_erase.mpr ⟨hη_ne, hηE⟩
          simp [hE'_empty] at this
        · obtain ⟨η₀, hη₀E', hη₀_min⟩ := Finset.exists_min_image E' (fun η ↦ ‖ζ - η‖) hE'_ne
          have hη₀_ne : η₀ ≠ ζ := (Finset.mem_erase.mp hη₀E').1
          have hd_pos : 0 < ‖ζ - η₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hη₀_ne.symm)
          refine ⟨‖ζ - η₀‖ / 2, half_pos hd_pos, fun η hηE hη_ne ↦ ?_⟩
          have hηE' : η ∈ E' := Finset.mem_erase.mpr ⟨hη_ne, hηE⟩
          linarith [hη₀_min η hηE']
      obtain ⟨ε, hε_pos, hε_sep⟩ := hε_exists
      let z : ℂ := ((1 + ε : ℝ) : ℂ) * ζ
      have hz_norm : ‖z‖ = 1 + ε := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
          hζ_norm, mul_one]
      have hz_gt : 1 < ‖z‖ := by linarith
      have hz_res : z ∈ resolventSet ℂ A :=
        mem_resolventSet_of_spectrum_subset_closedBall hspec_cb hz_gt
      have hdist_z_ζ : dist z ζ = ε := by
        have hsub : z - ζ = (ε : ℂ) * ζ := by dsimp [z]; push_cast; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε_pos, hζ_norm, mul_one]
      have hinf_eq : Metric.infDist z (E : Set ℂ) = ε := by
        refine le_antisymm ?_ ?_
        · exact hdist_z_ζ ▸ Metric.infDist_le_dist_of_mem hζE
        · refine (Metric.le_infDist hE_ne).2 fun η hηE ↦ ?_
          rcases eq_or_ne η ζ with rfl | hη_ne
          · exact hdist_z_ζ.ge
          · have hsep := hε_sep η hηE hη_ne
            have htri : ‖ζ - η‖ - ‖z - ζ‖ ≤ ‖z - η‖ := by
              have h1 : ‖ζ - η‖ - ‖ζ - z‖ ≤ ‖(ζ - η) - (ζ - z)‖ := norm_sub_norm_le (ζ - η) (ζ - z)
              have h2 : (ζ - η) - (ζ - z) = z - η := by abel
              rw [h2, norm_sub_rev ζ z] at h1
              exact h1
            rw [dist_eq_norm] at hdist_z_ζ ⊢
            linarith
      have hsub_mem : z - ζ ∈ spectrum ℂ (hz_res.unit : X →L[ℂ] X) := by
        rw [spectrum.mem_iff]
        have heq : algebraMap ℂ (X →L[ℂ] X) (z - ζ) - (hz_res.unit : X →L[ℂ] X) =
            -(algebraMap ℂ (X →L[ℂ] X) ζ - A) := by
          rw [map_sub, hz_res.unit_spec]
          abel
        rw [heq, IsUnit.neg_iff]
        exact spectrum.mem_iff.mp hζ_spec
      have hinv_mem : (z - ζ)⁻¹ ∈ spectrum ℂ (resolvent A z) := by
        rw [spectrum.resolvent_eq hz_res]
        exact spectrum.inv₀_mem_inv_iff.mpr hsub_mem
      have hnorm_le : ε⁻¹ ≤ ‖resolvent A z‖ := by
        have h1 : ‖(z - ζ)⁻¹‖ ≤ ‖resolvent A z‖ := spectrum.norm_le_norm_of_mem hinv_mem
        rwa [norm_inv, ← dist_eq_norm, hdist_z_ζ] at h1
      have hres_le := hres z hz_gt
      rw [hinf_eq] at hres_le
      have hmul := mul_le_mul_of_nonneg_left (hnorm_le.trans hres_le) hε_pos.le
      rwa [mul_inv_cancel₀ hε_pos.ne', mul_div_cancel₀ C hε_pos.ne'] at hmul
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id]
      have hexp2 : 1 ≤ Real.exp 1 / 2 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hcard1 : (1 : ℝ) ≤ (E.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hE_ne)
      have hCsq : 1 ≤ C ^ 2 := by nlinarith
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (Real.exp 1 / 2) * C ^ 2 * (E.card : ℝ) := by gcongr
    · exact norm_pow_le_elFallahRansford_of_one_le hspec_cb hE_ne hE hC hres hn

private lemma spectrum_subset_of_forall_notMem_resolvent_le {A : X →L[ℂ] X}
    {E : Finset ℂ}
    {C : ℝ}
    (hres : ∀ z ∉ (E : Set ℂ), ‖resolvent A z‖ ≤ C / Metric.infDist z (E : Set ℂ)) :
    spectrum ℂ A ⊆ (E : Set ℂ) := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · intro w hw
    have hunit : IsUnit (algebraMap ℂ (X →L[ℂ] X) w - A) := by
      have h1 : algebraMap ℂ (X →L[ℂ] X) w - A = 1 := Subsingleton.elim _ _
      rw [h1]
      exact isUnit_one
    exact False.elim (spectrum.notMem_iff.mpr hunit hw)
  · intro w₀ hw₀
    by_contra hw₀E
    have hE_closed : IsClosed (E : Set ℂ) := E.finite_toSet.isClosed
    have hE_ne : (E : Set ℂ).Nonempty := by
      by_contra hE_empty
      rw [Set.not_nonempty_iff_eq_empty] at hE_empty
      have hz_far : ((‖A‖ + 1 : ℝ) : ℂ) ∈ resolventSet ℂ A := by
        refine spectrum.mem_resolventSet_of_norm_lt_mul ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have h1_le : ‖(1 : X →L[ℂ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        nlinarith [norm_nonneg A]
      have hfar0 : resolvent A ((‖A‖ + 1 : ℝ) : ℂ) = 0 := by
        have hle := hres ((‖A‖ + 1 : ℝ) : ℂ) (by simp [hE_empty])
        rw [hE_empty, Metric.infDist_empty, div_zero] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      exact resolvent_ne_zero_of_mem_resolventSet hz_far hfar0
    have hC_pos : 0 < C := by
      obtain ⟨R₀, hR₀⟩ := E.finite_toSet.isBounded.subset_closedBall 0
      let r_big : ℝ := max (‖A‖ + 2) (R₀ + 1)
      have hr_big_pos : 0 < r_big := by
        have : 0 < ‖A‖ + 2 := by positivity
        exact this.trans_le (le_max_left _ _)
      have hbig_notE : (r_big : ℂ) ∉ (E : Set ℂ) := by
        intro hmem
        have h1 : ‖(r_big : ℂ)‖ ≤ R₀ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hmem
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_big_pos] at h1
        linarith [le_max_right (‖A‖ + 2) (R₀ + 1)]
      have hbig_res : (r_big : ℂ) ∈ resolventSet ℂ A := by
        refine spectrum.mem_resolventSet_of_norm_lt_mul ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_big_pos]
        have h1_le : ‖(1 : X →L[ℂ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        have hle1 : ‖A‖ + 2 ≤ r_big := le_max_left _ _
        nlinarith [norm_nonneg A]
      have hbig_pos : 0 < ‖resolvent A (r_big : ℂ)‖ :=
        norm_pos_iff.mpr (resolvent_ne_zero_of_mem_resolventSet hbig_res)
      have hd_pos : 0 < Metric.infDist (r_big : ℂ) (E : Set ℂ) :=
        (hE_closed.notMem_iff_infDist_pos hE_ne).mp hbig_notE
      have hle := hres (r_big : ℂ) hbig_notE
      by_contra hC_le
      push Not at hC_le
      have : C / Metric.infDist (r_big : ℂ) (E : Set ℂ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hC_le hd_pos.le
      linarith
    let badDirs : Finset ℂ := Finset.image (fun ζ ↦ (ζ - w₀) / (‖ζ - w₀‖ : ℂ)) E
    have hinf_sph : (Metric.sphere (0 : ℂ) 1).Infinite := by
      let f : ℕ → ℂ := fun m ↦
        (1 + ((m : ℂ) + 1) * Complex.I) / (1 - ((m : ℂ) + 1) * Complex.I)
      have hden_ne : ∀ m : ℕ, 1 - ((m : ℂ) + 1) * Complex.I ≠ 0 := by
        intro m hm
        have hre := congr_arg Complex.re hm
        simp at hre
      refine (Set.infinite_range_of_injective (f := f) fun m n hmn ↦ ?_).mono ?_
      · dsimp [f] at hmn
        rw [div_eq_div_iff (hden_ne m) (hden_ne n)] at hmn
        have hdiff : 2 * (((m : ℂ) - (n : ℂ)) * Complex.I) = 0 := by
          linear_combination hmn
        rcases mul_eq_zero.mp hdiff with h2 | hrest
        · norm_num at h2
        · rcases mul_eq_zero.mp hrest with hmn' | hI
          · exact Nat.cast_injective (sub_eq_zero.mp hmn')
          · exact False.elim (Complex.I_ne_zero hI)
      · rintro _ ⟨m, rfl⟩
        simp only [Metric.mem_sphere, dist_zero_right, f, norm_div]
        have hconj : starRingEnd ℂ (1 + ((m : ℂ) + 1) * Complex.I) =
            1 - ((m : ℂ) + 1) * Complex.I := by
          simp only [map_add, map_one, map_mul, map_natCast, Complex.conj_I]
          ring
        have hnorm_eq : ‖1 + ((m : ℂ) + 1) * Complex.I‖ = ‖1 - ((m : ℂ) + 1) * Complex.I‖ := by
          rw [← hconj, Complex.norm_conj]
        rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr (hden_ne m))]
    obtain ⟨u, hu_sph, hu_not_bad⟩ := (hinf_sph.sdiff badDirs.finite_toSet).nonempty
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    let L : ℝ := ‖w₀‖ + ‖A‖ + 2
    have hL_pos : 0 < L := by dsimp [L]; positivity
    let z₁ : ℂ := w₀ + (L : ℂ) * u
    have hz₁_res : z₁ ∈ resolventSet ℂ A := by
      refine spectrum.mem_resolventSet_of_norm_lt_mul ?_
      have h1 : ‖(L : ℂ) * u‖ - ‖w₀‖ ≤ ‖z₁‖ := by
        simpa [z₁, add_comm] using norm_sub_norm_le ((L : ℂ) * u) (-w₀)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos, hu_norm, mul_one] at h1
      have h1_le : ‖(1 : X →L[ℂ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      nlinarith [norm_nonneg A]
    let γ : ℝ → ℂ := fun t ↦ w₀ + ((t * L : ℝ) : ℂ) * u
    have hγ_cont : Continuous γ := by fun_prop
    have hγ_notMem_E : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ (E : Set ℂ) := by
      intro t ht hγE
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [γ, zero_mul, Complex.ofReal_zero, add_zero] at hγE
        exact hw₀E hγE
      · have hnorm_eq : ‖γ t - w₀‖ = t * L := by
          dsimp [γ]
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (mul_pos ht_pos hL_pos), hu_norm, mul_one]
        have hu_eq : (γ t - w₀) / (‖γ t - w₀‖ : ℂ) = u := by
          rw [hnorm_eq]
          simp only [γ, add_sub_cancel_left]
          have hne0 : ((t * L : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (mul_pos ht_pos hL_pos).ne'
          field_simp [hne0]
        apply hu_not_bad
        exact Finset.mem_image.mpr ⟨γ t, hγE, hu_eq⟩
    let K : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' spectrum ℂ A
    have hK_comp : IsCompact K := isCompact_Icc.inter_right ((spectrum.isClosed A).preimage hγ_cont)
    have hK_ne : K.Nonempty := ⟨0, ⟨left_mem_Icc.mpr zero_le_one, by simpa [γ] using hw₀⟩⟩
    let t₀ : ℝ := sSup K
    have ht₀_mem : t₀ ∈ K := hK_comp.sSup_mem hK_ne
    have ht₀_lt_one : t₀ < 1 := by
      refine lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ ?_
      have hz₁_spec : z₁ ∈ spectrum ℂ A := by
        have : γ 1 ∈ spectrum ℂ A := h1 ▸ ht₀_mem.2
        simpa [γ, z₁] using this
      exact spectrum.notMem_iff.mpr hz₁_res hz₁_spec
    have ht₀_notE : γ t₀ ∉ (E : Set ℂ) := hγ_notMem_E t₀ ht₀_mem.1
    have hd₀ : 0 < Metric.infDist (γ t₀) (E : Set ℂ) :=
      (hE_closed.notMem_iff_infDist_pos hE_ne).mp ht₀_notE
    have hinf_cont : Continuous fun t : ℝ ↦ Metric.infDist (γ t) (E : Set ℂ) :=
      (Metric.continuous_infDist_pt (E : Set ℂ)).comp hγ_cont
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hinf_cont.continuousAt (x := t₀))
      (Metric.infDist (γ t₀) (E : Set ℂ) / 2) (half_pos hd₀)
    let M : ℝ := 2 * C / Metric.infDist (γ t₀) (E : Set ℂ)
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (min δ₁ (1 - t₀)) ((2 * L * M)⁻¹)
    have hδ_pos : 0 < δ := by
      have : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt_one
      positivity
    let t₁ : ℝ := t₀ + δ / 2
    have ht₁_gt : t₀ < t₁ := by dsimp [t₁]; linarith
    have ht₁_lt_one : t₁ < 1 := by
      have : δ ≤ 1 - t₀ := (min_le_left _ _).trans (min_le_right _ _)
      dsimp [t₁]; linarith
    have ht₁_res : γ t₁ ∈ resolventSet ℂ A := by
      by_contra hmem
      have ht₁K : t₁ ∈ K := ⟨⟨ht₀_mem.1.1.trans ht₁_gt.le, ht₁_lt_one.le⟩, hmem⟩
      exact not_lt_of_ge (le_csSup hK_comp.bddAbove ht₁K) ht₁_gt
    have ht₁_notE : γ t₁ ∉ (E : Set ℂ) :=
      hγ_notMem_E t₁ ⟨ht₀_mem.1.1.trans ht₁_gt.le, ht₁_lt_one.le⟩
    have hd₁_ge : Metric.infDist (γ t₀) (E : Set ℂ) / 2 ≤ Metric.infDist (γ t₁) (E : Set ℂ) := by
      have hdist_t : dist t₁ t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
        have : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
        dsimp [t₁]; linarith
      have h1 := hδ₁ hdist_t
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hres_t₁ : ‖resolvent A (γ t₁)‖ ≤ M := by
      calc ‖resolvent A (γ t₁)‖ ≤ C / Metric.infDist (γ t₁) (E : Set ℂ) := hres (γ t₁) ht₁_notE
        _ ≤ C / (Metric.infDist (γ t₀) (E : Set ℂ) / 2) :=
          div_le_div_of_nonneg_left hC_pos.le (half_pos hd₀) hd₁_ge
        _ = M := by dsimp [M]; ring
    have hstep_lt : ‖γ t₀ - γ t₁‖ * ‖resolvent A (γ t₁)‖ < 1 := by
      have hγ_diff : ‖γ t₀ - γ t₁‖ = (δ / 2) * L := by
        have hsub : γ t₀ - γ t₁ = -(((δ / 2) * L : ℝ) : ℂ) * u := by
          dsimp [γ, t₁]
          push_cast
          ring
        rw [hsub, neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity), hu_norm, mul_one]
      have hδ_le : δ ≤ (2 * L * M)⁻¹ := min_le_right _ _
      calc ‖γ t₀ - γ t₁‖ * ‖resolvent A (γ t₁)‖
          ≤ ((δ / 2) * L) * M := by
            rw [hγ_diff]
            exact mul_le_mul_of_nonneg_left hres_t₁ (by positivity)
        _ = (δ * (2 * L * M)) / 4 := by ring
        _ ≤ (((2 * L * M)⁻¹) * (2 * L * M)) / 4 := by gcongr
        _ = 1 / 4 := by rw [inv_mul_cancel₀ (by positivity)]
        _ < 1 := by norm_num
    have hw₀_res : γ t₀ ∈ resolventSet ℂ A := by
      rw [resolventSet, Set.mem_ofPred_eq]
      let u₁ := ht₁_res.unit
      have hpert : ‖algebraMap ℂ (X →L[ℂ] X) (γ t₀ - γ t₁)‖ < ‖(↑u₁⁻¹ : X →L[ℂ] X)‖⁻¹ := by
        have hinv_eq : (↑u₁⁻¹ : X →L[ℂ] X) = resolvent A (γ t₁) := by
          rw [spectrum.resolvent_eq ht₁_res]
        rw [hinv_eq]
        have hres_pos : 0 < ‖resolvent A (γ t₁)‖ :=
          norm_pos_iff.mpr (resolvent_ne_zero_of_mem_resolventSet ht₁_res)
        have halg_norm : ‖algebraMap ℂ (X →L[ℂ] X) (γ t₀ - γ t₁)‖ ≤ ‖γ t₀ - γ t₁‖ := by
          rw [Algebra.algebraMap_eq_smul_one, norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
        refine halg_norm.trans_lt ?_
        rw [inv_eq_one_div, lt_div_iff₀ hres_pos]
        exact hstep_lt
      have hsum_eq : algebraMap ℂ (X →L[ℂ] X) (γ t₀) - A =
          (u₁ : X →L[ℂ] X) + algebraMap ℂ (X →L[ℂ] X) (γ t₀ - γ t₁) := by
        rw [map_sub, ht₁_res.unit_spec]
        abel
      rw [hsum_eq]
      exact (u₁.add (algebraMap ℂ (X →L[ℂ] X) (γ t₀ - γ t₁)) hpert).isUnit
    exact ht₀_mem.2 hw₀_res

/-- **El-Fallah–Ransford Finite-Set Kreiss-Ritt Bound** (full complement variant): if `E ⊆ ∂𝔻`
is finite and `‖(zI - A)⁻¹‖ ≤ C / dist(z, E)` for all `z ∉ E`, then `σ(A) ⊆ E` and
`M(A) ≤ (e / 2) C^2 #E`. -/
theorem elFallahRansford_powerBound_le_of_forall_notMem {A : X →L[ℂ] X}
    {E : Finset ℂ} (hE : (E : Set ℂ) ⊆ Metric.sphere (0 : ℂ) 1)
    {C : ℝ} (hC : 0 < C)
    (hres : ∀ z ∉ (E : Set ℂ), ‖resolvent A z‖ ≤ C / Metric.infDist z (E : Set ℂ)) :
    powerBound A ≤ ENNReal.ofReal ((Real.exp 1 / 2) * C ^ 2 * (E.card : ℝ)) := by
  have hspec : spectrum ℂ A ⊆ (E : Set ℂ) := spectrum_subset_of_forall_notMem_resolvent_le hres
  refine elFallahRansford_powerBound_le hE hC hspec fun z hz ↦ hres z fun hzE ↦ ?_
  have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hE hzE
  linarith

end ElFallahRansford

/-! ### Section 5 / Theorem 3.2: Segment-spectrum resolvent and power bounds -/

section SegmentSpectrumBounds

/-- The real interval `[-1, 1]` embedded in the complex plane. -/
def unitIntervalComplex : Set ℂ := Complex.ofReal '' Set.Icc (-1 : ℝ) 1

/-- The two-point boundary set `{-1, 1} ⊆ ∂𝔻`. -/
def twoPointCircleSet : Set ℂ := {-1, 1}

/-- Explicit formula for the Euclidean distance from `z : ℂ` to `{-1, 1}`. -/
theorem infDist_twoPointCircleSet (z : ℂ) :
    Metric.infDist z twoPointCircleSet = Real.sqrt ((1 - |z.re|) ^ 2 + z.im ^ 2) := by
  have hinf_min : Metric.infDist z twoPointCircleSet = min (dist z (-1)) (dist z 1) := by
    refine le_antisymm ?_ ?_
    · exact le_min (Metric.infDist_le_dist_of_mem (by simp [twoPointCircleSet]))
        (Metric.infDist_le_dist_of_mem (by simp [twoPointCircleSet]))
    · refine (Metric.le_infDist ⟨-1, by simp [twoPointCircleSet]⟩).2 ?_
      rintro w (rfl | rfl)
      · exact min_le_left _ _
      · exact min_le_right _ _
  rw [hinf_min, dist_eq_norm, dist_eq_norm, Complex.norm_def, Complex.norm_def,
    ← Monotone.map_min (fun _ _ h ↦ Real.sqrt_le_sqrt h),
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, sub_im, sub_neg_eq_add, add_re, add_im, one_re, one_im, sub_zero, add_zero]
  rw [min_add_add_right]
  congr 1
  rcases le_or_gt 0 z.re with hre | hre
  · rw [abs_of_nonneg hre, min_eq_right (by nlinarith)]
    ring
  · rw [abs_of_neg hre, min_eq_left (by nlinarith)]
    ring

/-- When `1 ≤ |Re z|`, the distance from `z` to `[-1, 1]` agrees with the distance to `{-1, 1}`. -/
theorem infDist_unitIntervalComplex_of_one_le_abs_re {z : ℂ} (hz : 1 ≤ |z.re|) :
    Metric.infDist z unitIntervalComplex = Metric.infDist z twoPointCircleSet := by
  have hsub : twoPointCircleSet ⊆ unitIntervalComplex := by
    rintro w (rfl | rfl)
    · exact ⟨-1, ⟨by norm_num, by norm_num⟩, by simp⟩
    · exact ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩
  have hne₂ : twoPointCircleSet.Nonempty := ⟨-1, by simp [twoPointCircleSet]⟩
  refine le_antisymm (Metric.infDist_le_infDist_of_subset hsub hne₂) ?_
  refine (Metric.le_infDist (hne₂.mono hsub)).2 ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases le_abs.mp hz with hpos | hneg
  · have hle : Metric.infDist z twoPointCircleSet ≤ dist z 1 :=
      Metric.infDist_le_dist_of_mem (by simp [twoPointCircleSet])
    refine hle.trans ?_
    rw [dist_eq_norm, dist_eq_norm, Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, ofReal_re, ofReal_im]
    nlinarith [ht.2]
  · have hle : Metric.infDist z twoPointCircleSet ≤ dist z (-1) :=
      Metric.infDist_le_dist_of_mem (by simp [twoPointCircleSet])
    refine hle.trans ?_
    rw [dist_eq_norm, dist_eq_norm, Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply, sub_re, sub_im, sub_neg_eq_add, add_re, add_im,
      one_re, one_im, ofReal_re, ofReal_im]
    nlinarith [ht.1]

/-- When `|Re z| < 1`, the distance from `z` to `[-1, 1]` equals `|Im z|`. -/
theorem infDist_unitIntervalComplex_of_abs_re_lt_one {z : ℂ} (hz : |z.re| < 1) :
    Metric.infDist z unitIntervalComplex = |z.im| := by
  have hne : unitIntervalComplex.Nonempty := ⟨1, ⟨1, by norm_num, by simp⟩⟩
  refine le_antisymm ?_ ?_
  · have hmem : (z.re : ℂ) ∈ unitIntervalComplex :=
      ⟨z.re, ⟨(abs_lt.mp hz).1.le, (abs_lt.mp hz).2.le⟩, rfl⟩
    calc Metric.infDist z unitIntervalComplex ≤ dist z (z.re : ℂ) :=
          Metric.infDist_le_dist_of_mem hmem
      _ = |z.im| := by
          rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
          simp only [sub_re, ofReal_re, sub_self, sub_im, ofReal_im, sub_zero, ← sq]
          rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  · refine (Metric.le_infDist hne).2 ?_
    rintro _ ⟨t, _, rfl⟩
    rw [dist_eq_norm]
    simpa using Complex.abs_im_le_norm (z - (t : ℂ))

/-- For all `z : ℂ`, `dist(z, [-1, 1]) ≤ dist(z, {-1, 1})`. -/
theorem infDist_unitIntervalComplex_le_twoPointCircleSet (z : ℂ) :
    Metric.infDist z unitIntervalComplex ≤ Metric.infDist z twoPointCircleSet := by
  have hsub : twoPointCircleSet ⊆ unitIntervalComplex := by
    rintro w (rfl | rfl)
    · exact ⟨-1, ⟨by norm_num, by norm_num⟩, by simp⟩
    · exact ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩
  exact Metric.infDist_le_infDist_of_subset hsub ⟨-1, by simp [twoPointCircleSet]⟩

/-- For `1 < ‖z‖`, `dist(z, {-1, 1}) ≤ √2 · dist(z, [-1, 1])`. -/
theorem infDist_twoPointCircleSet_le_sqrt_two_mul {z : ℂ} (hz : 1 < ‖z‖) :
    Metric.infDist z twoPointCircleSet ≤ Real.sqrt 2 * Metric.infDist z unitIntervalComplex := by
  rcases le_or_gt 1 |z.re| with hre | hre
  · rw [infDist_unitIntervalComplex_of_one_le_abs_re hre]
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith [Metric.infDist_nonneg (x := z) (s := twoPointCircleSet)]
  · rw [infDist_twoPointCircleSet, infDist_unitIntervalComplex_of_abs_re_lt_one hre]
    have hnorm_sq : 1 < z.re ^ 2 + z.im ^ 2 := by
      have h1 : (1 : ℝ) < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
      exact h1
    have hre_abs_sq : |z.re| ^ 2 = z.re ^ 2 := sq_abs z.re
    have hre_nonneg : 0 ≤ |z.re| := abs_nonneg z.re
    have hsum_le : (1 - |z.re|) ^ 2 + z.im ^ 2 ≤ 2 * z.im ^ 2 := by
      nlinarith
    calc Real.sqrt ((1 - |z.re|) ^ 2 + z.im ^ 2)
        ≤ Real.sqrt (2 * z.im ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt 2 * Real.sqrt (z.im ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * |z.im| := by rw [Real.sqrt_sq_eq_abs]

section NonCompleteOps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Proposition 5.1 / Theorem 3.2 (part 1)**: if `σ(A) = [-1, 1]`, then
`P_{σ(A)}(A) ≤ P_{\{-1, 1\}}(A)`. -/
theorem kreissResolventBound_le_kreissResolventBoundOn_twoPointCircleSet {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A = unitIntervalComplex) :
    kreissResolventBound A ≤ kreissResolventBoundOn twoPointCircleSet A := by
  rw [kreissResolventBound_def, hspec]
  refine kreissResolventBoundOn_le_iff.mpr fun z hz ↦ ?_
  calc ENNReal.ofReal (Metric.infDist z unitIntervalComplex) * ‖resolvent A z‖ₑ
      ≤ ENNReal.ofReal (Metric.infDist z twoPointCircleSet) * ‖resolvent A z‖ₑ := by
        gcongr
        exact infDist_unitIntervalComplex_le_twoPointCircleSet z
    _ ≤ kreissResolventBoundOn twoPointCircleSet A :=
        le_kreissResolventBoundOn_of_one_lt_norm hz

/-- **Proposition 5.1 / Theorem 3.2 (part 2b)**: if `σ(A) = [-1, 1]`, then
`e P_{\{-1, 1\}}(A)^2 ≤ 2e P_{σ(A)}(A)^2`. -/
theorem exp_mul_kreissResolventBoundOn_twoPointCircleSet_sq_le {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A = unitIntervalComplex) :
    ENNReal.ofReal (Real.exp 1) * kreissResolventBoundOn twoPointCircleSet A ^ 2 ≤
      ENNReal.ofReal (2 * Real.exp 1) * kreissResolventBound A ^ 2 := by
  have hP_le : kreissResolventBoundOn twoPointCircleSet A ≤
      ENNReal.ofReal (Real.sqrt 2) * kreissResolventBound A := by
    refine kreissResolventBoundOn_le_iff.mpr fun z hz ↦ ?_
    have hdist : Metric.infDist z twoPointCircleSet ≤
        Real.sqrt 2 * Metric.infDist z (spectrum ℂ A) := by
      rw [hspec]
      exact infDist_twoPointCircleSet_le_sqrt_two_mul hz
    calc ENNReal.ofReal (Metric.infDist z twoPointCircleSet) * ‖resolvent A z‖ₑ
        ≤ ENNReal.ofReal (Real.sqrt 2 * Metric.infDist z (spectrum ℂ A)) *
            ‖resolvent A z‖ₑ := by
          gcongr
      _ = ENNReal.ofReal (Real.sqrt 2) *
            (ENNReal.ofReal (Metric.infDist z (spectrum ℂ A)) * ‖resolvent A z‖ₑ) := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2), mul_assoc]
      _ ≤ ENNReal.ofReal (Real.sqrt 2) * kreissResolventBound A := by
          gcongr
          exact le_kreissResolventBound_of_one_lt_norm hz
  have hsq_le : kreissResolventBoundOn twoPointCircleSet A ^ 2 ≤
      ENNReal.ofReal 2 * kreissResolventBound A ^ 2 := by
    calc kreissResolventBoundOn twoPointCircleSet A ^ 2
        ≤ (ENNReal.ofReal (Real.sqrt 2) * kreissResolventBound A) ^ 2 := pow_left_mono 2 hP_le
      _ = (ENNReal.ofReal (Real.sqrt 2)) ^ 2 * kreissResolventBound A ^ 2 := mul_pow _ _ 2
      _ = ENNReal.ofReal 2 * kreissResolventBound A ^ 2 := by
          congr 1
          rw [sq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2), Real.mul_self_sqrt (by norm_num)]
  calc ENNReal.ofReal (Real.exp 1) * kreissResolventBoundOn twoPointCircleSet A ^ 2
      ≤ ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal 2 * kreissResolventBound A ^ 2) := by
        gcongr
    _ = (ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal 2) * kreissResolventBound A ^ 2 := by
        rw [mul_assoc]
    _ = ENNReal.ofReal (2 * Real.exp 1) * kreissResolventBound A ^ 2 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le, mul_comm (Real.exp 1) 2]

end NonCompleteOps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Proposition 5.1 / Theorem 3.2 (part 2a)**: if `σ(A) = [-1, 1]`, then
`M(A) ≤ e P_{\{-1, 1\}}(A)^2`. -/
theorem powerBound_le_exp_mul_kreissResolventBoundOn_twoPointCircleSet_sq {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A = unitIntervalComplex) :
    powerBound A ≤
      ENNReal.ofReal (Real.exp 1) * kreissResolventBoundOn twoPointCircleSet A ^ 2 := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · exfalso
    have hemp : spectrum ℂ A = ∅ := by
      ext z
      simp only [spectrum.mem_iff, mem_empty_iff_false, iff_false, not_not]
      have : algebraMap ℂ (X →L[ℂ] X) z - A = 1 := Subsingleton.elim _ _
      rw [this]
      exact isUnit_one
    have h1_mem : (1 : ℂ) ∈ unitIntervalComplex := ⟨1, ⟨by norm_num, by norm_num⟩, by simp⟩
    rw [← hspec, hemp] at h1_mem
    exact Set.notMem_empty 1 h1_mem
  · by_cases htop : kreissResolventBoundOn twoPointCircleSet A = ⊤
    · have hexp_ne : ENNReal.ofReal (Real.exp 1) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos 1)).ne'
      rw [htop, sq, ENNReal.top_mul_top, ENNReal.mul_top hexp_ne]
      exact le_top
    · have hfin : kreissResolventBoundOn twoPointCircleSet A < ⊤ := lt_top_iff_ne_top.mpr htop
      set C : ℝ := (kreissResolventBoundOn twoPointCircleSet A).toReal
      have hspec_cb : spectrum ℂ A ⊆ Metric.closedBall 0 1 := by
        rw [hspec]
        rintro _ ⟨t, ht, rfl⟩
        simp [Metric.mem_closedBall, dist_zero_right, abs_le.mpr ht]
      have hP_ge_one : (1 : ℝ≥0∞) ≤ kreissResolventBoundOn twoPointCircleSet A :=
        (one_le_kreissResolventBound A hspec_cb).trans
          (kreissResolventBound_le_kreissResolventBoundOn_twoPointCircleSet hspec)
      have hC_ge_one : 1 ≤ C := by
        simpa [C, ENNReal.toReal_one] using ENNReal.toReal_mono htop hP_ge_one
      have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge_one
      let E₂ : Finset ℂ := {-1, 1}
      have hE₂_coe : (E₂ : Set ℂ) = twoPointCircleSet := by
        ext z; simp [E₂, twoPointCircleSet]
      have hE₂_ne : E₂.Nonempty := ⟨1, by simp [E₂]⟩
      have hE₂_sph : (E₂ : Set ℂ) ⊆ Metric.sphere (0 : ℂ) 1 := by
        simp only [E₂, Finset.coe_insert, Finset.coe_singleton]
        rintro z (rfl | rfl) <;> simp
      have hE₂_card : E₂.card = 2 := by
        refine Finset.card_pair ?_
        norm_num
      have hres_bound : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent A z‖ ≤ C / Metric.infDist z (E₂ : Set ℂ) := by
        intro z hz
        rw [hE₂_coe]
        refine norm_resolvent_le_of_kreissResolventBoundOn_lt_top hfin hz ?_
        rw [infDist_twoPointCircleSet]
        refine Real.sqrt_pos.mpr ?_
        have hnorm_sq : 1 < z.re ^ 2 + z.im ^ 2 := by
          have h1 : (1 : ℝ) < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
          rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
          exact h1
        have hre_abs_sq : |z.re| ^ 2 = z.re ^ 2 := sq_abs z.re
        have hre_nonneg : 0 ≤ |z.re| := abs_nonneg z.re
        by_cases h1 : (1 - |z.re|) ^ 2 = 0
        · have habs1 : |z.re| = 1 := by nlinarith [sq_eq_zero_iff.mp h1]
          nlinarith
        · have hpos1 : 0 < (1 - |z.re|) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h1)
          nlinarith [sq_nonneg z.im]
      have hbound_real : 0 ≤ Real.exp 1 * C ^ 2 := by positivity
      have hpow_le : powerBound A ≤ ENNReal.ofReal (Real.exp 1 * C ^ 2) := by
        rw [powerBound_le_ofReal_iff hbound_real]
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id]
          have hexp1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hCsq : 1 ≤ C ^ 2 := by nlinarith
          nlinarith
        · calc ‖A ^ n‖ ≤ (Real.exp 1 / 2) * C ^ 2 * (E₂.card : ℝ) :=
                norm_pow_le_elFallahRansford_of_one_le hspec_cb hE₂_ne hE₂_sph hC_pos hres_bound hn
            _ = (Real.exp 1 / 2) * C ^ 2 * 2 := by rw [hE₂_card]; norm_num
            _ = Real.exp 1 * C ^ 2 := by ring
      calc powerBound A ≤ ENNReal.ofReal (Real.exp 1 * C ^ 2) := hpow_le
        _ = ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (C ^ 2) :=
            ENNReal.ofReal_mul (Real.exp_pos 1).le
        _ = ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal C) ^ 2 := by
            rw [sq, sq, ENNReal.ofReal_mul hC_pos.le]
        _ = ENNReal.ofReal (Real.exp 1) * kreissResolventBoundOn twoPointCircleSet A ^ 2 := by
            rw [ENNReal.ofReal_toReal htop]

/-- Combined power-bound estimate `M(A) ≤ 2e P(A)^2` when `σ(A) = [-1, 1]`. -/
theorem powerBound_le_two_mul_exp_mul_kreissResolventBound_sq {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A = unitIntervalComplex) :
    powerBound A ≤ ENNReal.ofReal (2 * Real.exp 1) * kreissResolventBound A ^ 2 :=
  (powerBound_le_exp_mul_kreissResolventBoundOn_twoPointCircleSet_sq hspec).trans
    (exp_mul_kreissResolventBoundOn_twoPointCircleSet_sq_le hspec)

/-- Real-valued lower bound `√(M(A) / (2e)) ≤ P(A)` when `σ(A) = [-1, 1]` and `P(A) < ∞`. -/
theorem sqrt_toReal_powerBound_div_le_toReal_kreissResolventBound {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A = unitIntervalComplex) (hP : kreissResolventBound A < ⊤) :
    Real.sqrt ((powerBound A).toReal / (2 * Real.exp 1)) ≤ (kreissResolventBound A).toReal := by
  have hrhs_ne : ENNReal.ofReal (2 * Real.exp 1) * kreissResolventBound A ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hP.ne)
  have hreal_le :
      (powerBound A).toReal ≤ (2 * Real.exp 1) * (kreissResolventBound A).toReal ^ 2 := by
    have h1 :=
      ENNReal.toReal_mono hrhs_ne (powerBound_le_two_mul_exp_mul_kreissResolventBound_sq hspec)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow] at h1
    exact h1
  have hdiv_le :
      (powerBound A).toReal / (2 * Real.exp 1) ≤ (kreissResolventBound A).toReal ^ 2 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact hreal_le
  calc Real.sqrt ((powerBound A).toReal / (2 * Real.exp 1))
      ≤ Real.sqrt ((kreissResolventBound A).toReal ^ 2) := Real.sqrt_le_sqrt hdiv_le
    _ = (kreissResolventBound A).toReal := Real.sqrt_sq ENNReal.toReal_nonneg

end SegmentSpectrumBounds

end Papers.arxiv_2309_01759
