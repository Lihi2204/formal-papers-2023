module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rylan C. Paye, Dmitriy Y. Anistratov, Jim
   E. Morel, James S. Warsa, "Reduced-Memory Methods for Linear Discontinuous Discretization of
   the Time-Dependent Boltzmann Transport Equation", arXiv:2305.08983 (arXiv:2305.08983v1),
   https://arxiv.org/abs/2305.08983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08983.BenchmarksAndDiffusion

/-!
# Asymptotic Thick-Diffusion Limit Non-Vacuity Witnesses

Unconditional non-vacuity witnesses on the 2-cell $S_2$ slab transport model for the Section 5.2
asymptotic thick-diffusion Fick's law limit (`tendsto_diffusive_ficks_law`,
`tendsto_diffusive_ficks_law_modal`) and the $\beta_{LR}$ thick-diffusion coincidence theorem
(`tendsto_diffusive_betaLR_sub_ref_zero`) in Paye, Anistratov, Morel, and Warsa
(`arXiv:2305.08983v1`).

## Main declarations

* `Papers.arxiv_2305_08983.exists_nonzero_ficks_law_diffusive_limit_witness`: 2-cell $S_2$
  joint-satisfiability witness for the thick-diffusion Fick's law asymptotic limit with strictly
  nonzero limiting scalar fluxes $\bar{\phi}^0 = 1/4$, slopes $\hat{\phi}_0^0 = 1/4$ and
  $\hat{\phi}_1^0 = -1/4$, and Fick's law currents $-1/6$ and $+1/6$.
* `Papers.arxiv_2305_08983.exists_nonzero_diffusive_betaLR_witness`: 2-cell $S_2$ steady-state
  witness satisfying all hypotheses of `tendsto_diffusive_betaLR_sub_ref_zero` with strictly
  positive corner fluxes and nonzero limiting `betaLRFSM` scalar moment $3/8$.

## Source correspondence

* Section 5.2, Test B and thick-diffusion limit (lines 596–635):
  `exists_nonzero_ficks_law_diffusive_limit_witness`,
  `exists_nonzero_diffusive_betaLR_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_08983

private theorem tendsto_of_abs_le_const_mul_eventually {f : ℝ → ℝ} (C : ℝ)
    (hf : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), |f ε| ≤ C * ε) :
    Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have ht2 : Filter.Tendsto (fun ε : ℝ ↦ C * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (Continuous.tendsto (by fun_prop : Continuous fun ε : ℝ ↦ C * ε) 0).mono_left
      nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht2.neg) ht2
    (hf.mono fun _ h ↦ (abs_le.mp h).1) (hf.mono fun _ h ↦ (abs_le.mp h).2)

private theorem tendsto_of_sq_le_const_mul_eventually {f : ℝ → ℝ} (C : ℝ)
    (hf : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ ε ∧ f ε ^ 2 ≤ C * ε) :
    Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have habs : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      -Real.sqrt (C * ε) ≤ f ε ∧ f ε ≤ Real.sqrt (C * ε) :=
    hf.mono fun _ ⟨_, hsq⟩ ↦ by rw [← abs_le, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hsqrt : Filter.Tendsto (fun ε : ℝ ↦ Real.sqrt (C * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [mul_zero, Real.sqrt_zero] using
      ((by fun_prop : Continuous fun ε : ℝ ↦ Real.sqrt (C * ε)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsqrt.neg) hsqrt
    (habs.mono fun _ h ↦ h.1) (habs.mono fun _ h ↦ h.2)

private theorem tendsto_weighted_sum_zero (w : Fin 4 → ℝ) {f : Fin 4 → ℝ → ℝ} {l : Filter ℝ}
    (hf : ∀ m, Filter.Tendsto (f m) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ m : Fin 4, w m * f m x) l (nhds 0) := by
  simp_rw [Fin.sum_univ_four]
  have hsum := ((((hf 0).const_mul (w 0)).add ((hf 1).const_mul (w 1))).add
    ((hf 2).const_mul (w 2))).add ((hf 3).const_mul (w 3))
  rwa [mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hsum

private noncomputable def twoCellMesh : SlabMesh 2 :=
  uniformSlabMesh 2 (by omega) 2 (by norm_num)

private theorem twoCellMesh_cellWidth (i : Fin 2) : twoCellMesh.cellWidth i = 1 := by
  rw [twoCellMesh, uniformSlabMesh_cellWidth]; norm_num

private noncomputable def doubleS2Quad : AngularQuadrature 4 := doubleGaussLegendre 1 (by omega)

private noncomputable def twoCellBase : DiffusiveBaseCoeff 2 where
  speed := 1; dt := 1; sigmaT _ := 1; sigmaA _ := 1; sourceBar _ := 1; sourceHat := 0
  speed_pos := zero_lt_one; dt_pos := zero_lt_one
  sigmaT_pos _ := zero_lt_one; sigmaA_nonneg _ := zero_le_one

private theorem doubleS2Quad_weight (m : Fin 4) : doubleS2Quad.weight m = 1 / 2 := by
  rw [doubleS2Quad, doubleGaussLegendre_weight]
  fin_cases m <;> dsimp only <;> split_ifs with h <;> first
    | exact Quadrature.gaussLegendreUnitRule_one_weights_zero
    | exact Quadrature.gaussLegendreUnitRule_one_weights_one
    | (exfalso; revert h; decide)

private theorem doubleS2Quad_ordinate_vals :
    doubleS2Quad.ordinate 0 = (Real.sqrt 3 - 1) / (2 * Real.sqrt 3) - 1 ∧
    doubleS2Quad.ordinate 1 = (Real.sqrt 3 + 1) / (2 * Real.sqrt 3) - 1 ∧
    doubleS2Quad.ordinate 2 = (Real.sqrt 3 - 1) / (2 * Real.sqrt 3) ∧
    doubleS2Quad.ordinate 3 = (Real.sqrt 3 + 1) / (2 * Real.sqrt 3) := by
  simp only [doubleS2Quad, doubleGaussLegendre_ordinate]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs with h <;> try (exfalso; revert h; decide)
  · rw [Quadrature.gaussLegendreUnitRule_nodes,
      show (⟨(0 : Fin 4).val, h⟩ : Fin 2) = 0 from rfl, Quadrature.gaussLegendreUnitNodes_one_zero]
  · rw [Quadrature.gaussLegendreUnitRule_nodes,
      show (⟨(1 : Fin 4).val, h⟩ : Fin 2) = 1 from rfl, Quadrature.gaussLegendreUnitNodes_one_one]
  · rw [Quadrature.gaussLegendreUnitRule_nodes]; exact Quadrature.gaussLegendreUnitNodes_one_zero
  · rw [Quadrature.gaussLegendreUnitRule_nodes]; exact Quadrature.gaussLegendreUnitNodes_one_one

private theorem doubleS2Quad_ordinate_rev (m : Fin 4) :
    doubleS2Quad.ordinate m.rev = -doubleS2Quad.ordinate m := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨o0, o1, o2, o3⟩ := doubleS2Quad_ordinate_vals
  fin_cases m <;> dsimp only
  · change doubleS2Quad.ordinate 3 = -doubleS2Quad.ordinate 0
    rw [o3, o0]; field_simp [hpos.ne']; ring
  · change doubleS2Quad.ordinate 2 = -doubleS2Quad.ordinate 1
    rw [o2, o1]; field_simp [hpos.ne']; ring
  · change doubleS2Quad.ordinate 1 = -doubleS2Quad.ordinate 2
    rw [o1, o2]; field_simp [hpos.ne']; ring
  · change doubleS2Quad.ordinate 0 = -doubleS2Quad.ordinate 3
    rw [o0, o3]; field_simp [hpos.ne']; ring

private theorem doubleS2Quad_ordinate_pos_iff (m : Fin 4) :
    0 < doubleS2Quad.ordinate m ↔ 2 ≤ m.val := by
  have hgt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 := by linarith
  have hlt : ∀ {a : ℝ}, a < 2 * Real.sqrt 3 → a / (2 * Real.sqrt 3) - 1 < 0 := fun h ↦
    sub_lt_zero.mpr ((div_lt_one (by positivity)).mpr h)
  obtain ⟨o0, o1, o2, o3⟩ := doubleS2Quad_ordinate_vals
  fin_cases m <;> dsimp only
  · change 0 < doubleS2Quad.ordinate 0 ↔ 2 ≤ 0; rw [o0]
    exact ⟨fun h ↦ absurd h (hlt (by linarith)).asymm, by omega⟩
  · change 0 < doubleS2Quad.ordinate 1 ↔ 2 ≤ 1; rw [o1]
    exact ⟨fun h ↦ absurd h (hlt (by linarith)).asymm, by omega⟩
  · change 0 < doubleS2Quad.ordinate 2 ↔ 2 ≤ 2; rw [o2]
    exact ⟨fun _ ↦ by omega, fun _ ↦ div_pos (by linarith) (by positivity)⟩
  · change 0 < doubleS2Quad.ordinate 3 ↔ 2 ≤ 3; rw [o3]
    exact ⟨fun _ ↦ by omega, fun _ ↦ div_pos (by linarith) (by positivity)⟩

private theorem doubleS2Quad_ordinate_neg_iff (m : Fin 4) :
    doubleS2Quad.ordinate m < 0 ↔ m.val < 2 := by
  have hpos := doubleS2Quad_ordinate_pos_iff m
  refine ⟨fun h ↦ by by_contra hge; linarith [hpos.mpr (by omega)], fun h ↦ ?_⟩
  rcases lt_trichotomy (doubleS2Quad.ordinate m) 0 with hlt | heq | hgt
  · exact hlt
  · exact absurd heq (doubleS2Quad.ordinate_ne_zero m)
  · have := hpos.mp hgt; omega

private theorem doubleS2Quad_half_first_moment :
    doubleS2Quad.weight 0 * (-doubleS2Quad.ordinate 0) +
      doubleS2Quad.weight 1 * (-doubleS2Quad.ordinate 1) = 1 / 2 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨o0, o1, _, _⟩ := doubleS2Quad_ordinate_vals
  rw [doubleS2Quad_weight, doubleS2Quad_weight, o0, o1]; field_simp [hpos.ne']; ring

private theorem doubleS2Quad_half_second_moment :
    doubleS2Quad.weight 0 * (doubleS2Quad.ordinate 0) ^ 2 +
      doubleS2Quad.weight 1 * (doubleS2Quad.ordinate 1) ^ 2 = 1 / 3 := by
  have htot := doubleS2Quad.sum_weight_mul_ordinate_sq; rw [Fin.sum_univ_four] at htot
  simp only [doubleS2Quad_weight] at htot ⊢
  rw [show doubleS2Quad.ordinate 2 = -doubleS2Quad.ordinate 1 from doubleS2Quad_ordinate_rev 1,
    show doubleS2Quad.ordinate 3 = -doubleS2Quad.ordinate 0 from doubleS2Quad_ordinate_rev 0]
    at htot
  linarith

private noncomputable def twoCellParamCoeff (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 2) {ε : ℝ}
    (hε : IsAdmissibleDiffusiveScale twoCellBase ε) : CellStepCoeff 2 4 where
  speed := 2 / (lam * ε); dt := 1
  sigmaT _ := 1 / ε - (1 - lam / 2) * ε; sigmaS _ := 1 / ε - ε
  sourceBar _ := ε; sourceHat := 0; inflowLeft := 0; inflowRight := 0
  speed_pos := div_pos zero_lt_two (mul_pos hlam.1 hε.1); dt_pos := zero_lt_one
  sigmaS_nonneg i := by
    have h2 := hε.2 i; dsimp only [twoCellBase] at h2; rw [sub_nonneg, le_div_iff₀ hε.1]; nlinarith
  sigmaS_le_sigmaT _ := by linarith [mul_nonneg hlam.1.le hε.1.le]

private theorem twoCellParamCoeff_two_eq {ε : ℝ}
    (hε : IsAdmissibleDiffusiveScale twoCellBase ε) :
    twoCellParamCoeff 2 ⟨by norm_num, le_rfl⟩ hε = diffusiveStepCoeff 4 twoCellBase hε := by
  rw [diffusiveStepCoeff_def]
  ext <;> simp only [twoCellParamCoeff, twoCellBase, Pi.zero_apply] <;> ring

private noncomputable def twoCellParamSol (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 2) (ε : ℝ) :
    (Fin 4 → Fin 2 → ℝ) × (Fin 4 → Fin 2 → ℝ) × (Fin 4 → Fin 3 → ℝ) := by
  classical
  exact if hε : IsAdmissibleDiffusiveScale twoCellBase ε then
    modifiedLDBESolve twoCellMesh doubleS2Quad (twoCellParamCoeff lam hlam hε) 0 0 else (0, 0, 0)

private theorem twoCellParamSol_spec (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 2) {ε : ℝ}
    (hε : IsAdmissibleDiffusiveScale twoCellBase ε) :
    IsModifiedLDBEStep twoCellMesh doubleS2Quad (twoCellParamCoeff lam hlam hε) 0 0
      (twoCellParamSol lam hlam ε).1 (twoCellParamSol lam hlam ε).2.1
      (twoCellParamSol lam hlam ε).2.2 := by
  classical
  have heq : twoCellParamSol lam hlam ε =
      modifiedLDBESolve twoCellMesh doubleS2Quad (twoCellParamCoeff lam hlam hε) 0 0 := by
    rw [twoCellParamSol]; split_ifs; rfl
  simpa only [heq] using
    modifiedLDBESolve_spec twoCellMesh doubleS2Quad (twoCellParamCoeff lam hlam hε) 0 0

private theorem twoCellParamSol_two_eq (ε : ℝ) :
    twoCellParamSol 2 ⟨by norm_num, le_rfl⟩ ε =
      diffusiveRefSol twoCellMesh doubleS2Quad twoCellBase 0 0 ε := by
  classical
  by_cases hε : IsAdmissibleDiffusiveScale twoCellBase ε
  · rw [diffusiveRefSol_eq_of_admissible twoCellMesh doubleS2Quad twoCellBase 0 0 hε,
      twoCellParamSol]; split_ifs; rw [twoCellParamCoeff_two_eq hε]
  · rw [diffusiveRefSol_eq_zero_of_not_admissible twoCellMesh doubleS2Quad twoCellBase 0 0 hε,
      twoCellParamSol]; split_ifs; rfl

private theorem twoCellParamSol_one_isLDBEStep {ε : ℝ}
    (hε : IsAdmissibleDiffusiveScale twoCellBase ε) :
    let sol := twoCellParamSol 1 ⟨zero_lt_one, by norm_num⟩ ε
    IsLDBEStep twoCellMesh doubleS2Quad (diffusiveStepCoeff 4 twoCellBase hε)
      sol.1 sol.2.1 sol.1 sol.2.1 sol.2.2 := by
  intro sol
  have hs := twoCellParamSol_spec 1 ⟨zero_lt_one, by norm_num⟩ hε
  have h1 : (1 : ℝ) / ((2 : ℝ) / ((1 : ℝ) * ε) * 1) = ε / 2 := by field_simp [hε.1.ne']
  have h2 : (1 : ℝ) / ((1 : ℝ) / ε * 1) = ε := by field_simp [hε.1.ne']
  refine ⟨fun m i ↦ ?_, fun m i ↦ ?_, fun m i ↦ hs.2.2.1 m i, fun m ↦ hs.2.2.2 m⟩
  · have h0 := hs.1 m i; rw [twoCellMesh_cellWidth i] at h0 ⊢
    rw [diffusiveStepCoeff_def]
    dsimp only [twoCellParamCoeff, twoCellBase, Pi.zero_apply] at h0 ⊢
    rw [h1] at h0; rw [h2]; linarith
  · have h1' := hs.2.1 m i; rw [twoCellMesh_cellWidth i] at h1' ⊢
    rw [diffusiveStepCoeff_def]
    dsimp only [twoCellParamCoeff, twoCellBase, Pi.zero_apply] at h1' ⊢
    rw [h1] at h1'; rw [h2]; linarith

private theorem twoCellParamSol_bar_ne_zero (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 2) {ε : ℝ}
    (hε : IsAdmissibleDiffusiveScale twoCellBase ε) :
    (twoCellParamSol lam hlam ε).1 ≠ 0 := by
  intro hzero
  have hs := twoCellParamSol_spec lam hlam hε
  have hrel : ∀ m : Fin 4, 0 < doubleS2Quad.ordinate m →
      doubleS2Quad.ordinate m * (twoCellParamSol lam hlam ε).2.1 m 0 = ε / 2 ∧
      (1 / ε + (lam - 1) * ε + 3 * doubleS2Quad.ordinate m) *
          (twoCellParamSol lam hlam ε).2.1 m 0 =
        (1 / 2) * ((1 / ε - ε) *
          discScalarMoment doubleS2Quad (fun m' ↦ (twoCellParamSol lam hlam ε).2.1 m' 0)) := by
    intro m hm
    have he0 : (twoCellParamSol lam hlam ε).2.2 m 0 = 0 := (hs.2.2.2 m).1 hm
    have he1 : (twoCellParamSol lam hlam ε).2.2 m 1 = (twoCellParamSol lam hlam ε).2.1 m 0 := by
      have hcr := (hs.2.2.1 m 0).2 hm
      rw [show (0 : Fin 2).succ = 1 from rfl, cornerRight_apply, hzero] at hcr; simpa using hcr
    have hc0 := hs.1 m 0; have hc1 := hs.2.1 m 0
    rw [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl,
      twoCellMesh_cellWidth, he0, he1, hzero] at hc0 hc1
    dsimp only [twoCellParamCoeff, Pi.zero_apply] at hc0 hc1
    simp only [discScalarMoment_apply, mul_zero, Finset.sum_const_zero] at hc0
    rw [show (1 : ℝ) / ((2 / (lam * ε)) * 1) = (lam / 2) * ε by
      field_simp [hε.1.ne', hlam.1.ne']] at hc0 hc1
    exact ⟨by linarith, by simp only [discScalarMoment_apply] at hc1 ⊢; linarith⟩
  have hm2 : 0 < doubleS2Quad.ordinate 2 := (doubleS2Quad_ordinate_pos_iff 2).mpr (by decide)
  have hm3 : 0 < doubleS2Quad.ordinate 3 := (doubleS2Quad_ordinate_pos_iff 3).mpr (by decide)
  have hlt23 : doubleS2Quad.ordinate 2 < doubleS2Quad.ordinate 3 := by
    have hm : StrictMono doubleS2Quad.ordinate := by
      rw [doubleS2Quad]; exact strictMono_ordinate_doubleGaussLegendre 1 (by omega)
    exact hm (by decide : (2 : Fin 4) < 3)
  obtain ⟨h2a, h2b⟩ := hrel 2 hm2; obtain ⟨h3a, h3b⟩ := hrel 3 hm3
  set u₂ := (twoCellParamSol lam hlam ε).2.1 2 0
  set u₃ := (twoCellParamSol lam hlam ε).2.1 3 0
  have hα_pos : 0 < 1 / ε + (lam - 1) * ε := by
    have h1e : 0 ≤ 1 / ε - ε := by
      have h2 := hε.2 0; dsimp only [twoCellBase] at h2
      rw [sub_nonneg, le_div_iff₀ hε.1]; nlinarith [hε.1]
    nlinarith [mul_pos hlam.1 hε.1]
  have hu_eq : u₂ = u₃ := mul_left_cancel₀ hα_pos.ne' (by linarith)
  have hu₃_ne : u₃ ≠ 0 := by intro hu0; rw [hu0, mul_zero] at h3a; linarith [hε.1]
  have hμ₂₃ : doubleS2Quad.ordinate 2 = doubleS2Quad.ordinate 3 :=
    mul_right_cancel₀ hu₃_ne (by rw [← hu_eq, h2a, ← h3a, hu_eq])
  linarith

private theorem discScalarMoment_rev (f : Fin 4 → ℝ) :
    discScalarMoment doubleS2Quad (fun m ↦ f m.rev) = discScalarMoment doubleS2Quad f := by
  simp only [discScalarMoment_apply, Fin.sum_univ_four, doubleS2Quad_weight]
  rw [show (0 : Fin 4).rev = 3 from rfl, show (1 : Fin 4).rev = 2 from rfl,
    show (2 : Fin 4).rev = 1 from rfl, show (3 : Fin 4).rev = 0 from rfl]; ring

private theorem twoCellParamSol_symm (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 2) {ε : ℝ}
    (hε : IsAdmissibleDiffusiveScale twoCellBase ε) :
    let sol := twoCellParamSol lam hlam ε
    (∀ m i, sol.1 m.rev i.rev = sol.1 m i) ∧
      (∀ m i, -sol.2.1 m.rev i.rev = sol.2.1 m i) ∧
      (∀ m k, sol.2.2 m.rev k.rev = sol.2.2 m k) := by
  intro sol
  have hs := twoCellParamSol_spec lam hlam hε
  let bar' : Fin 4 → Fin 2 → ℝ := fun m i ↦ sol.1 m.rev i.rev
  let hat' : Fin 4 → Fin 2 → ℝ := fun m i ↦ -sol.2.1 m.rev i.rev
  let edge' : Fin 4 → Fin 3 → ℝ := fun m k ↦ sol.2.2 m.rev k.rev
  have hcs : ∀ i : Fin 2, i.rev.castSucc = i.succ.rev := fun i ↦ by fin_cases i <;> rfl
  have hsc : ∀ i : Fin 2, i.rev.succ = i.castSucc.rev := fun i ↦ by fin_cases i <;> rfl
  have hs' : IsModifiedLDBEStep twoCellMesh doubleS2Quad (twoCellParamCoeff lam hlam hε)
      0 0 bar' hat' edge' := by
    refine ⟨fun m i ↦ ?_, fun m i ↦ ?_, fun m i ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩,
      fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩⟩
    · have h0 := hs.1 m.rev i.rev
      rw [twoCellMesh_cellWidth i.rev, hsc i, hcs i, doubleS2Quad_ordinate_rev m] at h0
      rw [twoCellMesh_cellWidth i]
      dsimp only [bar', edge', twoCellParamCoeff, Pi.zero_apply] at h0 ⊢
      rw [discScalarMoment_rev (fun m ↦ sol.1 m i.rev)]; linarith
    · have h1 := hs.2.1 m.rev i.rev
      rw [twoCellMesh_cellWidth i.rev, hsc i, hcs i, doubleS2Quad_ordinate_rev m] at h1
      rw [twoCellMesh_cellWidth i]
      dsimp only [bar', hat', edge', twoCellParamCoeff, Pi.zero_apply] at h1 ⊢
      have hmhat : discScalarMoment doubleS2Quad (fun m ↦ -sol.2.1 m.rev i.rev) =
          -discScalarMoment doubleS2Quad (fun m ↦ sol.2.1 m i.rev) := by
        simp only [discScalarMoment_apply, mul_neg, Finset.sum_neg_distrib]
        exact congrArg Neg.neg (discScalarMoment_rev (fun m ↦ sol.2.1 m i.rev))
      rw [hmhat]; linarith
    · have hcr := (hs.2.2.1 m.rev i.rev).2 (by rw [doubleS2Quad_ordinate_rev]; linarith)
      rw [hsc i] at hcr; dsimp only [edge', bar', hat']
      rw [hcr, cornerRight_apply, cornerLeft_apply]; ring
    · have hcl := (hs.2.2.1 m.rev i.rev).1 (by rw [doubleS2Quad_ordinate_rev]; linarith)
      rw [hcs i] at hcl; dsimp only [edge', bar', hat']
      rw [hcl, cornerLeft_apply, cornerRight_apply]; ring
    · change sol.2.2 m.rev (Fin.last 2) = 0
      simpa only [twoCellParamCoeff, Pi.zero_apply] using
        (hs.2.2.2 m.rev).2 (by rw [doubleS2Quad_ordinate_rev]; linarith)
    · change sol.2.2 m.rev 0 = 0
      simpa only [twoCellParamCoeff, Pi.zero_apply] using
        (hs.2.2.2 m.rev).1 (by rw [doubleS2Quad_ordinate_rev]; linarith)
  have heq := (modifiedLDBESolve_unique hs').trans (modifiedLDBESolve_unique hs).symm
  rcases Prod.mk.inj heq with ⟨hb, hrest⟩; rcases Prod.mk.inj hrest with ⟨hh, he⟩
  exact ⟨fun m i ↦ congr_fun (congr_fun hb m) i, fun m i ↦ congr_fun (congr_fun hh m) i,
    fun m k ↦ congr_fun (congr_fun he m) k⟩

private theorem twoCellParamSol_JEdge_mid_eq_zero (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 2) {ε : ℝ}
    (hε : IsAdmissibleDiffusiveScale twoCellBase ε) :
    discCurrentMoment doubleS2Quad (fun m ↦ (twoCellParamSol lam hlam ε).2.2 m 1) = 0 := by
  have he := (twoCellParamSol_symm lam hlam hε).2.2
  have h0 : (twoCellParamSol lam hlam ε).2.2 3 1 = (twoCellParamSol lam hlam ε).2.2 0 1 := by
    simpa only [show (0 : Fin 4).rev = 3 from rfl, show (1 : Fin 3).rev = 1 from rfl] using he 0 1
  have h1 : (twoCellParamSol lam hlam ε).2.2 2 1 = (twoCellParamSol lam hlam ε).2.2 1 1 := by
    simpa only [show (1 : Fin 4).rev = 2 from rfl, show (1 : Fin 3).rev = 1 from rfl] using he 1 1
  simp only [discCurrentMoment_apply, Fin.sum_univ_four, doubleS2Quad_weight]
  rw [h0, h1, show doubleS2Quad.ordinate 2 = -doubleS2Quad.ordinate 1 from
      doubleS2Quad_ordinate_rev 1,
    show doubleS2Quad.ordinate 3 = -doubleS2Quad.ordinate 0 from
      doubleS2Quad_ordinate_rev 0]; ring

private theorem twoCellParamSol_phiBar_one (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 2) {ε : ℝ}
    (hε : IsAdmissibleDiffusiveScale twoCellBase ε) :
    discScalarMoment doubleS2Quad (fun m ↦ (twoCellParamSol lam hlam ε).1 m 1) =
      discScalarMoment doubleS2Quad (fun m ↦ (twoCellParamSol lam hlam ε).1 m 0) := by
  have hb := (twoCellParamSol_symm lam hlam hε).1
  rw [show (fun m ↦ (twoCellParamSol lam hlam ε).1 m 1) =
      fun m ↦ (twoCellParamSol lam hlam ε).1 m.rev 0 from
    funext fun m ↦ by rw [← hb m 1, show (1 : Fin 2).rev = 0 from rfl]]
  exact discScalarMoment_rev (fun m ↦ (twoCellParamSol lam hlam ε).1 m 0)

private theorem twoCellParamSol_phiHat_one (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 2) {ε : ℝ}
    (hε : IsAdmissibleDiffusiveScale twoCellBase ε) :
    discScalarMoment doubleS2Quad (fun m ↦ (twoCellParamSol lam hlam ε).2.1 m 1) =
      -discScalarMoment doubleS2Quad (fun m ↦ (twoCellParamSol lam hlam ε).2.1 m 0) := by
  have hh := (twoCellParamSol_symm lam hlam hε).2.1
  rw [show (fun m ↦ (twoCellParamSol lam hlam ε).2.1 m 1) =
      fun m ↦ -(twoCellParamSol lam hlam ε).2.1 m.rev 0 from
    funext fun m ↦ by have hm := hh m 1; rw [show (1 : Fin 2).rev = 0 from rfl] at hm; linarith]
  simp only [discScalarMoment_apply, mul_neg, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (discScalarMoment_rev (fun m ↦ (twoCellParamSol lam hlam ε).2.1 m 0))

private theorem twoCellParamSol_energy_bounds {lam ε : ℝ} (hlam : 1 ≤ lam ∧ lam ≤ 2)
    (hε : IsAdmissibleDiffusiveScale twoCellBase ε) :
    let sol := twoCellParamSol lam ⟨by linarith, hlam.2⟩ ε
    let coeff := twoCellParamCoeff lam ⟨by linarith, hlam.2⟩ hε
    (∑ i : Fin 2, ∑ m : Fin 4,
      doubleS2Quad.weight m * ((sol.1 m i) ^ 2 + (1 / 3) * (sol.2.1 m i) ^ 2)) ≤ 1 / lam ^ 2 ∧
    (∑ i : Fin 2, coeff.sigmaS i * ∑ m : Fin 4, doubleS2Quad.weight m *
      ((sol.1 m i - (1 / 2) * discScalarMoment doubleS2Quad (fun m' ↦ sol.1 m' i)) ^ 2 +
        (1 / 3) * (sol.2.1 m i -
          (1 / 2) * discScalarMoment doubleS2Quad (fun m' ↦ sol.2.1 m' i)) ^ 2)) ≤
      ε / (2 * lam) ∧
    upwindStreamingEnergy doubleS2Quad sol.1 sol.2.1 ≤ ε / (2 * lam) := by
  intro sol coeff
  set E := ∑ i : Fin 2, ∑ m : Fin 4,
    doubleS2Quad.weight m * ((sol.1 m i) ^ 2 + (1 / 3) * (sol.2.1 m i) ^ 2)
  set S := ∑ i : Fin 2, coeff.sigmaS i * ∑ m : Fin 4, doubleS2Quad.weight m *
    ((sol.1 m i - (1 / 2) * discScalarMoment doubleS2Quad (fun m' ↦ sol.1 m' i)) ^ 2 +
      (1 / 3) * (sol.2.1 m i -
        (1 / 2) * discScalarMoment doubleS2Quad (fun m' ↦ sol.2.1 m' i)) ^ 2)
  have hlam0 : 0 < lam := by linarith
  have hs := twoCellParamSol_spec lam ⟨hlam0, hlam.2⟩ hε
  have hopBar : ∀ m i, ldStepOpBar twoCellMesh doubleS2Quad coeff (sol.1, sol.2.1) m i =
      (1 / 2) * ε := fun m i ↦ by
    have h0 := hs.1 m i; rw [hs.psiEdge_eq, twoCellMesh_cellWidth i] at h0
    rw [ldStepOpBar_apply, twoCellMesh_cellWidth i]
    dsimp only [coeff, twoCellParamCoeff, Pi.zero_apply] at h0 ⊢; linarith
  have hopHat : ∀ m i, ldStepOpHat twoCellMesh doubleS2Quad coeff (sol.1, sol.2.1) m i = 0 :=
    fun m i ↦ by
      have h1 := hs.2.1 m i; rw [hs.psiEdge_eq, twoCellMesh_cellWidth i] at h1
      rw [ldStepOpHat_apply, twoCellMesh_cellWidth i]
      dsimp only [coeff, twoCellParamCoeff, Pi.zero_apply] at h1 ⊢; linarith
  have hpair := sum_ldStepOp_pairing_eq twoCellMesh doubleS2Quad coeff sol.1 sol.2.1
  simp_rw [hopBar, hopHat, twoCellMesh_cellWidth, mul_one] at hpair
  have hmass_eq : (∑ i : Fin 2, (1 / (coeff.speed * coeff.dt) + coeff.sigmaA i) *
      ∑ m : Fin 4, doubleS2Quad.weight m * ((sol.1 m i) ^ 2 + (1 / 3) * (sol.2.1 m i) ^ 2)) =
      (lam * ε) * E := by
    have hcoef : ∀ i : Fin 2, 1 / (coeff.speed * coeff.dt) + coeff.sigmaA i = lam * ε := fun i ↦ by
      rw [CellStepCoeff.sigmaA_apply]; dsimp only [coeff, twoCellParamCoeff]
      field_simp [hε.1.ne', hlam0.ne']; ring
    simp_rw [hcoef, ← Finset.mul_sum]; dsimp only [E]
  rw [hmass_eq] at hpair
  have hyoung : (∑ i : Fin 2, ∑ m : Fin 4,
      doubleS2Quad.weight m * (sol.1 m i * ((1 / 2) * ε) + (1 / 3) * sol.2.1 m i * 0)) ≤
      (1 / 2) * (lam * ε) * E + ε / (2 * lam) := by
    have h1 : (1 / 2) * (lam * ε) * E = ∑ i : Fin 2, ∑ m : Fin 4, doubleS2Quad.weight m *
        ((1 / 2) * (lam * ε) * ((sol.1 m i) ^ 2 + (1 / 3) * (sol.2.1 m i) ^ 2)) := by
      dsimp only [E]; simp_rw [mul_left_comm (doubleS2Quad.weight _), ← Finset.mul_sum]
    have h2 : ε / (2 * lam) =
        ∑ _i : Fin 2, ∑ m : Fin 4, doubleS2Quad.weight m * (ε / (8 * lam)) := by
      simp_rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, doubleS2Quad.sum_weight]; field_simp [hlam0.ne']; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (doubleS2Quad.weight_pos m).le
    have hsq : 0 ≤ (ε / (2 * lam)) * (lam * sol.1 m i - 1 / 2) ^ 2 +
        (1 / 6) * (lam * ε) * (sol.2.1 m i) ^ 2 := by positivity [hε.1, hlam0]
    linarith [show (ε / (2 * lam)) * (lam * sol.1 m i - 1 / 2) ^ 2 +
        (1 / 6) * (lam * ε) * (sol.2.1 m i) ^ 2 =
      ((1 / 2) * (lam * ε) * ((sol.1 m i) ^ 2 + (1 / 3) * (sol.2.1 m i) ^ 2) + ε / (8 * lam)) -
        (sol.1 m i * ((1 / 2) * ε) + (1 / 3) * sol.2.1 m i * 0) by
      field_simp [hlam0.ne']; ring]
  have hineq : (1 / 2) * (lam * ε) * E + S + upwindStreamingEnergy doubleS2Quad sol.1 sol.2.1 ≤
      ε / (2 * lam) := by
    change _ = (lam * ε) * E + S + upwindStreamingEnergy doubleS2Quad sol.1 sol.2.1 at hpair
    linarith
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun m _ ↦
    mul_nonneg (doubleS2Quad.weight_pos m).le (by positivity)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ mul_nonneg (coeff.sigmaS_nonneg j)
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (doubleS2Quad.weight_pos m).le (by positivity))
  have hU_nn := upwindStreamingEnergy_nonneg doubleS2Quad sol.1 sol.2.1
  have hE_mul : (1 / 2) * (lam * ε) * E ≤ (1 / 2) * (lam * ε) * (1 / lam ^ 2) := by
    have : (1 / 2) * (lam * ε) * (1 / lam ^ 2) = ε / (2 * lam) := by field_simp [hlam0.ne']
    linarith
  refine ⟨le_of_mul_le_mul_left hE_mul (by positivity [hlam0, hε.1]), ?_, ?_⟩ <;>
    linarith [mul_nonneg (by positivity [hlam0, hε.1] : 0 ≤ (1 / 2) * (lam * ε)) hE_nn]

private theorem twoCellParamSol_abs_le {lam ε : ℝ} (hlam : 1 ≤ lam ∧ lam ≤ 2)
    (hε : IsAdmissibleDiffusiveScale twoCellBase ε) (m : Fin 4) (i : Fin 2) :
    |(twoCellParamSol lam ⟨by linarith, hlam.2⟩ ε).1 m i| ≤ 3 / lam ∧
      |(twoCellParamSol lam ⟨by linarith, hlam.2⟩ ε).2.1 m i| ≤ 3 / lam := by
  have hlam0 : 0 < lam := by linarith
  obtain ⟨hE_le, _, _⟩ := twoCellParamSol_energy_bounds hlam hε
  set sol := twoCellParamSol lam ⟨hlam0, hlam.2⟩ ε
  let f : Fin 4 → ℝ := fun m' ↦
    doubleS2Quad.weight m' * ((sol.1 m' i) ^ 2 + (1 / 3) * (sol.2.1 m' i) ^ 2)
  have hi_le : ∑ m', f m' ≤ 1 / lam ^ 2 := (Finset.single_le_sum (fun j _ ↦
    Finset.sum_nonneg fun m' _ ↦ mul_nonneg (doubleS2Quad.weight_pos m').le (by positivity))
    (Finset.mem_univ i)).trans hE_le
  have hterm : f m ≤ 1 / lam ^ 2 := (Finset.single_le_sum (f := f) (fun m' _ ↦
    mul_nonneg (doubleS2Quad.weight_pos m').le (by positivity)) (Finset.mem_univ m)).trans hi_le
  dsimp only [f] at hterm; rw [doubleS2Quad_weight] at hterm
  have h9 : (3 / lam) ^ 2 = 9 * (1 / lam ^ 2) := by ring
  have hinv_nn : 0 ≤ 1 / lam ^ 2 := by positivity
  refine ⟨abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (sol.2.1 m i)]) (by positivity)),
    abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (sol.1 m i)]) (by positivity))⟩

private theorem twoCellParamSol_anisotropy_tendsto {lam : ℝ} (hlam : 1 ≤ lam ∧ lam ≤ 2)
    (m : Fin 4) (i : Fin 2) :
    let sol := twoCellParamSol lam ⟨by linarith, hlam.2⟩
    Filter.Tendsto (fun ε ↦ (sol ε).1 m i -
        (1 / 2) * discScalarMoment doubleS2Quad (fun m' ↦ (sol ε).1 m' i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun ε ↦ (sol ε).2.1 m i -
        (1 / 2) * discScalarMoment doubleS2Quad (fun m' ↦ (sol ε).2.1 m' i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro sol
  have hlam0 : 0 < lam := by linarith
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |(sol ε).1 m i - (1 / 2) * discScalarMoment doubleS2Quad (fun m' ↦ (sol ε).1 m' i)| ≤
        (6 / lam) * ε ∧
      |(sol ε).2.1 m i - (1 / 2) * discScalarMoment doubleS2Quad (fun m' ↦ (sol ε).2.1 m' i)| ≤
        (6 / lam) * ε := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε_lt⟩
    have hadm : IsAdmissibleDiffusiveScale twoCellBase ε :=
      (isAdmissibleDiffusiveScale_iff _ _).mpr ⟨hε0, fun _ ↦ by dsimp only [twoCellBase]; nlinarith⟩
    obtain ⟨_, hS_le, _⟩ := twoCellParamSol_energy_bounds hlam hadm
    set coeff := twoCellParamCoeff lam ⟨hlam0, hlam.2⟩ hadm
    set d1 := (sol ε).1 m i - (1 / 2) * discScalarMoment doubleS2Quad (fun m' ↦ (sol ε).1 m' i)
    set d2 := (sol ε).2.1 m i - (1 / 2) * discScalarMoment doubleS2Quad (fun m' ↦ (sol ε).2.1 m' i)
    let g : Fin 2 → Fin 4 → ℝ := fun j m' ↦ doubleS2Quad.weight m' *
      (((sol ε).1 m' j - (1 / 2) * discScalarMoment doubleS2Quad (fun m'' ↦ (sol ε).1 m'' j)) ^ 2 +
        (1 / 3) * ((sol ε).2.1 m' j -
          (1 / 2) * discScalarMoment doubleS2Quad (fun m'' ↦ (sol ε).2.1 m'' j)) ^ 2)
    have hS_term : coeff.sigmaS i * g i m ≤ ε / (2 * lam) :=
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := g i) (fun m' _ ↦
          mul_nonneg (doubleS2Quad.weight_pos m').le (by positivity)) (Finset.mem_univ m))
        (coeff.sigmaS_nonneg i)).trans
        ((Finset.single_le_sum (f := fun j ↦ coeff.sigmaS j * ∑ m', g j m') (fun j _ ↦
          mul_nonneg (coeff.sigmaS_nonneg j) (Finset.sum_nonneg fun m' _ ↦
            mul_nonneg (doubleS2Quad.weight_pos m').le (by positivity)))
          (Finset.mem_univ i)).trans hS_le)
    dsimp only [g] at hS_term
    have hσ_lb : 1 / (2 * ε) ≤ coeff.sigmaS i := by
      change 1 / (2 * ε) ≤ 1 / ε - ε
      rw [le_sub_iff_add_le, ← sub_nonneg,
        show 1 / ε - (1 / (2 * ε) + ε) = (1 - 2 * ε ^ 2) / (2 * ε) by field_simp [hε0.ne']; ring]
      exact div_nonneg (by nlinarith) (by positivity)
    have hhalf := (mul_le_mul_of_nonneg_right hσ_lb
      (mul_nonneg (doubleS2Quad.weight_pos m).le (by positivity))).trans hS_term
    rw [doubleS2Quad_weight] at hhalf
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 4 * ε)
    rw [show (4 * ε) * (1 / (2 * ε) * (1 / 2 * (d1 ^ 2 + (1 / 3) * d2 ^ 2))) =
        d1 ^ 2 + (1 / 3) * d2 ^ 2 by field_simp [hε0.ne']; ring,
      show (4 * ε) * (ε / (2 * lam)) = 2 * (ε ^ 2 / lam) by field_simp [hlam0.ne']; ring] at hmul
    have h12 : 2 * (ε ^ 2 / lam) ≤ (1 / 3) * ((6 / lam) * ε) ^ 2 := by
      rw [show 2 * (ε ^ 2 / lam) = (2 * lam) * (ε ^ 2 / lam ^ 2) by field_simp [hlam0.ne'],
        show (1 / 3) * ((6 / lam) * ε) ^ 2 = 12 * (ε ^ 2 / lam ^ 2) by ring]
      nlinarith [hlam.2, show (0 : ℝ) ≤ ε ^ 2 / lam ^ 2 by positivity]
    refine ⟨abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg d2]) (by positivity)),
      abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg d1]) (by positivity))⟩
  exact ⟨tendsto_of_abs_le_const_mul_eventually (6 / lam) (hev.mono fun _ h ↦ h.1),
    tendsto_of_abs_le_const_mul_eventually (6 / lam) (hev.mono fun _ h ↦ h.2)⟩

private theorem twoCellParamSol_interior_jump_tendsto {lam : ℝ} (hlam : 1 ≤ lam ∧ lam ≤ 2)
    (m : Fin 4) :
    let sol := twoCellParamSol lam ⟨by linarith, hlam.2⟩
    Filter.Tendsto (fun ε ↦ cornerLeft ((sol ε).1 m 1) ((sol ε).2.1 m 1) -
        cornerRight ((sol ε).1 m 0) ((sol ε).2.1 m 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro sol
  have hc_pos : 0 < (1 / 2) * doubleS2Quad.weight m * |doubleS2Quad.ordinate m| :=
    mul_pos (mul_pos (by norm_num) (doubleS2Quad.weight_pos m))
      (abs_pos.mpr (doubleS2Quad.ordinate_ne_zero m))
  refine tendsto_of_sq_le_const_mul_eventually
    ((1 / (2 * lam)) / ((1 / 2) * doubleS2Quad.weight m * |doubleS2Quad.ordinate m|)) ?_
  filter_upwards [eventually_isAdmissibleDiffusiveScale twoCellBase] with ε hadm
  refine ⟨hadm.1.le, ?_⟩
  obtain ⟨_, _, hU_le⟩ := twoCellParamSol_energy_bounds hlam hadm
  have h1 := jump_sq_le_upwindStreamingEnergy doubleS2Quad (sol ε).1 (sol ε).2.1 m (j := 0)
    (by omega)
  change (1 / 2) * doubleS2Quad.weight m * |doubleS2Quad.ordinate m| *
      (cornerLeft ((sol ε).1 m 1) ((sol ε).2.1 m 1) -
        cornerRight ((sol ε).1 m 0) ((sol ε).2.1 m 0)) ^ 2 ≤ _ at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
  linarith [show ε / (2 * lam) = (1 / (2 * lam)) * ε by ring]

private theorem twoCellParamSol_boundary_corner_tendsto {lam : ℝ} (hlam : 1 ≤ lam ∧ lam ≤ 2)
    {m : Fin 4} (hm : 0 < doubleS2Quad.ordinate m) :
    let sol := twoCellParamSol lam ⟨by linarith, hlam.2⟩
    Filter.Tendsto (fun ε ↦ cornerLeft ((sol ε).1 m 0) ((sol ε).2.1 m 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro sol
  have hc_pos : 0 < (1 / 2) * doubleS2Quad.weight m * |doubleS2Quad.ordinate m| :=
    mul_pos (mul_pos (by norm_num) (doubleS2Quad.weight_pos m)) (abs_pos.mpr hm.ne')
  refine tendsto_of_sq_le_const_mul_eventually
    ((1 / (2 * lam)) / ((1 / 2) * doubleS2Quad.weight m * |doubleS2Quad.ordinate m|)) ?_
  filter_upwards [eventually_isAdmissibleDiffusiveScale twoCellBase] with ε hadm
  refine ⟨hadm.1.le, ?_⟩
  obtain ⟨_, _, hU_le⟩ := twoCellParamSol_energy_bounds hlam hadm
  set uEdge := upwindEdgeFlux doubleS2Quad 0 0 (sol ε).1 (sol ε).2.1
  have hm_le : doubleS2Quad.weight m * |doubleS2Quad.ordinate m| *
      ((1 / 2) * (uEdge m (Fin.last 2)) ^ 2 + (1 / 2) * ∑ i : Fin 2,
        (cornerLeft ((sol ε).1 m i) ((sol ε).2.1 m i) - uEdge m i.castSucc) ^ 2) ≤
      upwindStreamingEnergy doubleS2Quad (sol ε).1 (sol ε).2.1 := by
    rw [upwindStreamingEnergy_def]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun m' _ ↦
      mul_nonneg (mul_nonneg (doubleS2Quad.weight_pos m').le (abs_nonneg _))
        (by split_ifs <;> positivity)) (Finset.mem_univ m))
    simp only [hm, ↓reduceIte, uEdge]
  have hi_le : (cornerLeft ((sol ε).1 m 0) ((sol ε).2.1 m 0)) ^ 2 ≤
      ∑ i : Fin 2, (cornerLeft ((sol ε).1 m i) ((sol ε).2.1 m i) - uEdge m i.castSucc) ^ 2 := by
    have h0 : uEdge m (0 : Fin 2).castSucc = 0 := by
      rw [show (0 : Fin 2).castSucc = 0 by rfl]
      exact upwindEdgeFlux_zero_of_pos doubleS2Quad 0 0 (sol ε).1 (sol ε).2.1 hm
    refine le_trans (le_of_eq ?_)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2)))
    rw [h0, sub_zero]
  have hterm : (cornerLeft ((sol ε).1 m 0) ((sol ε).2.1 m 0)) ^ 2 *
      ((1 / 2) * doubleS2Quad.weight m * |doubleS2Quad.ordinate m|) ≤
      doubleS2Quad.weight m * |doubleS2Quad.ordinate m| * ((1 / 2) * (uEdge m (Fin.last 2)) ^ 2 +
        (1 / 2) * ∑ i : Fin 2,
          (cornerLeft ((sol ε).1 m i) ((sol ε).2.1 m i) - uEdge m i.castSucc) ^ 2) := by
    nlinarith [mul_nonneg (doubleS2Quad.weight_pos m).le (abs_nonneg (doubleS2Quad.ordinate m)),
      sq_nonneg (uEdge m (Fin.last 2))]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
  linarith [show ε / (2 * lam) = (1 / (2 * lam)) * ε by ring]

private theorem twoCellParamSol_phiDiff_tendsto {lam : ℝ} (hlam : 1 ≤ lam ∧ lam ≤ 2) :
    let sol := twoCellParamSol lam ⟨by linarith, hlam.2⟩
    Filter.Tendsto (fun ε ↦ discScalarMoment doubleS2Quad (fun m ↦ (sol ε).1 m 0) -
        discScalarMoment doubleS2Quad (fun m ↦ (sol ε).2.1 m 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro sol
  have hm2 : 0 < doubleS2Quad.ordinate 2 := (doubleS2Quad_ordinate_pos_iff 2).mpr (by decide)
  obtain ⟨han1, han2⟩ := twoCellParamSol_anisotropy_tendsto hlam 2 0
  have h2 := (((twoCellParamSol_boundary_corner_tendsto hlam hm2).sub han1).add han2).const_mul 2
  rw [show 2 * ((0 : ℝ) - 0 + 0) = 0 by norm_num] at h2
  exact h2.congr fun ε ↦ by dsimp only [sol]; rw [cornerLeft_apply]; ring

private theorem twoCellParamSol_edge_tendsto {lam : ℝ} (hlam : 1 ≤ lam ∧ lam ≤ 2) :
    let sol := twoCellParamSol lam ⟨by linarith, hlam.2⟩
    (∀ m : Fin 4, Filter.Tendsto (fun ε ↦ (sol ε).2.2 m 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ m : Fin 4, Filter.Tendsto (fun ε ↦ (sol ε).2.2 m 1 -
        (1 / 2) * (discScalarMoment doubleS2Quad (fun m' ↦ (sol ε).1 m' 0) +
          discScalarMoment doubleS2Quad (fun m' ↦ (sol ε).2.1 m' 0)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  intro sol
  have hlam0 : 0 < lam := by linarith
  have hev := eventually_isAdmissibleDiffusiveScale twoCellBase
  have hdiff := twoCellParamSol_phiDiff_tendsto hlam
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · rcases lt_trichotomy (doubleS2Quad.ordinate m) 0 with hm_neg | hm_zero | hm_pos
    · obtain ⟨han1, han2⟩ := twoCellParamSol_anisotropy_tendsto hlam m 0
      have hlim := (han1.sub han2).add (hdiff.const_mul (1 / 2))
      rw [show (0 : ℝ) - 0 + 1 / 2 * 0 = 0 by norm_num] at hlim
      refine hlim.congr' (hev.mono fun ε hε ↦ ?_)
      have heq : (sol ε).2.2 m 0 = cornerLeft ((sol ε).1 m 0) ((sol ε).2.1 m 0) :=
        ((twoCellParamSol_spec lam ⟨hlam0, hlam.2⟩ hε).2.2.1 m 0).1 hm_neg
      dsimp only [sol] at *; rw [heq, cornerLeft_apply]; ring
    · exact absurd hm_zero (doubleS2Quad.ordinate_ne_zero m)
    · exact tendsto_const_nhds.congr' (hev.mono fun ε hε ↦
        ((twoCellParamSol_spec lam ⟨hlam0, hlam.2⟩ hε).2.2.2 m).1 hm_pos |>.symm)
  · obtain ⟨han1, han2⟩ := twoCellParamSol_anisotropy_tendsto hlam m 0
    rcases lt_trichotomy (doubleS2Quad.ordinate m) 0 with hm_neg | hm_zero | hm_pos
    · have hlim := ((twoCellParamSol_interior_jump_tendsto hlam m).add han1).add han2
      rw [show (0 : ℝ) + 0 + 0 = 0 by norm_num] at hlim
      refine hlim.congr' (hev.mono fun ε hε ↦ ?_)
      have heq : (sol ε).2.2 m 1 = cornerLeft ((sol ε).1 m 1) ((sol ε).2.1 m 1) := by
        rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl]
        exact ((twoCellParamSol_spec lam ⟨hlam0, hlam.2⟩ hε).2.2.1 m 1).1 hm_neg
      dsimp only [sol] at *; rw [heq, cornerRight_apply]; ring
    · exact absurd hm_zero (doubleS2Quad.ordinate_ne_zero m)
    · have hlim := han1.add han2
      rw [show (0 : ℝ) + 0 = 0 by norm_num] at hlim
      refine hlim.congr' (hev.mono fun ε hε ↦ ?_)
      have heq : (sol ε).2.2 m 1 = cornerRight ((sol ε).1 m 0) ((sol ε).2.1 m 0) := by
        rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl]
        exact ((twoCellParamSol_spec lam ⟨hlam0, hlam.2⟩ hε).2.2.1 m 0).2 hm_pos
      dsimp only [sol] at *; rw [heq, cornerRight_apply]; ring

private theorem twoCellParamSol_tendsto {lam : ℝ} (hlam : 1 ≤ lam ∧ lam ≤ 2) :
    let sol := twoCellParamSol lam ⟨by linarith, hlam.2⟩
    let L := 3 / (4 * (lam + 1))
    Filter.Tendsto (fun ε ↦ discScalarMoment doubleS2Quad (fun m ↦ (sol ε).1 m 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) ∧
    Filter.Tendsto (fun ε ↦ discScalarMoment doubleS2Quad (fun m ↦ (sol ε).2.1 m 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) ∧
    Filter.Tendsto (fun ε ↦ discScalarMoment doubleS2Quad (fun m ↦ (sol ε).1 m 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) ∧
    Filter.Tendsto (fun ε ↦ discScalarMoment doubleS2Quad (fun m ↦ (sol ε).2.1 m 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-L)) := by
  intro sol L
  have hlam0 : 0 < lam := by linarith
  obtain ⟨he0, he1⟩ := twoCellParamSol_edge_tendsto hlam
  have hdiff := twoCellParamSol_phiDiff_tendsto hlam
  let phiB0 : ℝ → ℝ := fun ε ↦ discScalarMoment doubleS2Quad (fun m ↦ (sol ε).1 m 0)
  let phiH0 : ℝ → ℝ := fun ε ↦ discScalarMoment doubleS2Quad (fun m ↦ (sol ε).2.1 m 0)
  let phiE0 : ℝ → ℝ := fun ε ↦ discScalarMoment doubleS2Quad (fun m ↦ (sol ε).2.2 m 0)
  let phiE1 : ℝ → ℝ := fun ε ↦ discScalarMoment doubleS2Quad (fun m ↦ (sol ε).2.2 m 1)
  let FE0 : ℝ → ℝ := fun ε ↦ discSecondMomentFactor doubleS2Quad (fun m ↦ (sol ε).2.2 m 0)
  let FE1 : ℝ → ℝ := fun ε ↦ discSecondMomentFactor doubleS2Quad (fun m ↦ (sol ε).2.2 m 1)
  have hphiE0 : Filter.Tendsto phiE0 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [phiE0,
      discScalarMoment_apply] using tendsto_weighted_sum_zero doubleS2Quad.weight he0
  have hFE0 : Filter.Tendsto FE0 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [FE0, discSecondMomentFactor_apply] using tendsto_weighted_sum_zero
      (fun m ↦ doubleS2Quad.weight m * (1 / 3 - doubleS2Quad.ordinate m ^ 2)) he0
  have hphiE1 : Filter.Tendsto (fun ε ↦ phiE1 ε - (phiB0 ε + phiH0 ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine (tendsto_weighted_sum_zero doubleS2Quad.weight he1).congr fun ε ↦ ?_
    dsimp only [phiE1, phiB0, phiH0]
    simp only [discScalarMoment_apply, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, doubleS2Quad.sum_weight]; ring
  have hFE1 : Filter.Tendsto FE1 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hzero : (∑ m : Fin 4, (doubleS2Quad.weight m * (1 / 3) -
        doubleS2Quad.weight m * doubleS2Quad.ordinate m ^ 2)) = 0 := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [doubleS2Quad.sum_weight, doubleS2Quad.sum_weight_mul_ordinate_sq]; ring
    refine (tendsto_weighted_sum_zero
      (fun m ↦ doubleS2Quad.weight m * (1 / 3 - doubleS2Quad.ordinate m ^ 2)) he1).congr
      fun ε ↦ ?_
    dsimp only [FE1]; simp only [discSecondMomentFactor_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rw [hzero, zero_mul, sub_zero]
  have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hquad_err : Filter.Tendsto (fun ε ↦ (lam - 1) * ε ^ 2 * lam *
      (phiB0 ε + (1 / 3) * phiH0 ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_abs_le_const_mul_eventually (8 * lam) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    have hadm : IsAdmissibleDiffusiveScale twoCellBase ε :=
      (isAdmissibleDiffusiveScale_iff _ _).mpr ⟨hε0, fun _ ↦ by dsimp only [twoCellBase]; nlinarith⟩
    have h3 : 3 / lam ≤ 3 := div_le_self (by norm_num) hlam.1
    have b1 := fun m ↦ abs_le.mp ((twoCellParamSol_abs_le hlam hadm m 0).1.trans h3)
    have b2 := fun m ↦ abs_le.mp ((twoCellParamSol_abs_le hlam hadm m 0).2.trans h3)
    have hsum_le : |phiB0 ε + (1 / 3) * phiH0 ε| ≤ 8 := by
      simp only [phiB0, phiH0, discScalarMoment_apply, Fin.sum_univ_four, doubleS2Quad_weight]
      rw [abs_le]; constructor <;> linarith [b1 0, b1 1, b1 2, b1 3, b2 0, b2 1, b2 2, b2 3]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlam.1),
      abs_of_nonneg (sq_nonneg ε), abs_of_pos hlam0]
    have hlam1 : lam - 1 ≤ 1 := by linarith [hlam.2]
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    calc (lam - 1) * ε ^ 2 * lam * |phiB0 ε + (1 / 3) * phiH0 ε|
        ≤ 1 * ε * lam * 8 := by gcongr
      _ = 8 * lam * ε := by ring
  have heps_sq : Filter.Tendsto (fun ε : ℝ ↦ 1 + (lam - 1) * ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using tendsto_const_nhds.add ((hid.pow 2).const_mul (lam - 1))
  have hlosm_eq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ((4 / 3) * lam + 4 / 3) * phiB0 ε =
        1 + (lam - 1) * ε ^ 2 - (lam - 1) * ε ^ 2 * lam * (phiB0 ε + (1 / 3) * phiH0 ε) +
          ((1 / 3) * lam + 2 / 3) * (phiB0 ε - phiH0 ε) -
          (2 / 3) * (phiE1 ε - (phiB0 ε + phiH0 ε)) + (2 / 3) * phiE0 ε +
          2 * (FE1 ε - FE0 ε) := by
    filter_upwards [eventually_isAdmissibleDiffusiveScale twoCellBase] with ε hε
    have hlosm := isDiscreteLOSMStep_of_isLDBEStep
      ((isLDBEStep_iff _ _ _ _ _ _ _ _).mpr (twoCellParamSol_spec lam ⟨hlam0, hlam.2⟩ hε))
    have e1 := hlosm.1 0; have e2 := hlosm.2.1 0; have e3 := hlosm.2.2.1 0
    rw [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl,
      twoCellMesh_cellWidth 0] at e1 e2 e3
    rw [CellStepCoeff.sigmaA_apply] at e1 e2
    dsimp only [twoCellParamCoeff, Pi.zero_apply] at e1 e2 e3
    rw [twoCellParamSol_JEdge_mid_eq_zero lam ⟨hlam0, hlam.2⟩ hε,
      show discScalarMoment doubleS2Quad (fun _ : Fin 4 ↦ (0 : ℝ)) = 0 by simp] at e1 e2
    rw [show discCurrentMoment doubleS2Quad (fun _ : Fin 4 ↦ (0 : ℝ)) = 0 by simp] at e3
    rw [show (1 : ℝ) / ((2 / (lam * ε)) * 1) = (lam / 2) * ε by
      field_simp [hε.1.ne', hlam0.ne']] at e1 e2 e3
    set J0 := discCurrentMoment doubleS2Quad (fun m ↦ (sol ε).1 m 0)
    dsimp only [phiB0, phiH0, phiE0, phiE1, FE0, FE1] at *
    have hcomb12 : lam * ε * (3 * phiB0 ε + phiH0 ε) - 6 * J0 = 3 * ε := by
      dsimp only [phiB0, phiH0]; linarith
    have he3_mul : (1 + (lam - 1) * ε ^ 2) * J0 + (1 / 3) * ε * (phiE1 ε - phiE0 ε) =
        ε * (FE1 ε - FE0 ε) := by
      have hmul := congrArg (· * ε) e3
      have hcoef : (lam / 2 * ε * (J0 - 0) + 1 / 3 * (phiE1 ε - phiE0 ε) +
          (1 / ε - (1 - lam / 2) * ε) * 1 * J0) * ε =
          (1 + (lam - 1) * ε ^ 2) * J0 + (1 / 3) * ε * (phiE1 ε - phiE0 ε) := by
        field_simp [hε.1.ne']; ring
      dsimp only [phiE0, phiE1, FE0, FE1] at hcoef ⊢; linarith
    refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hε.1.ne') ?_
    linear_combination (1 + (lam - 1) * ε ^ 2) * hcomb12 + 6 * he3_mul
  have hmul_lim : Filter.Tendsto (fun ε ↦ ((4 / 3) * lam + 4 / 3) * phiB0 ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have ht := (((((heps_sq.sub hquad_err).add (hdiff.const_mul ((1 / 3) * lam + 2 / 3))).sub
      (hphiE1.const_mul (2 / 3))).add (hphiE0.const_mul (2 / 3))).add
      ((hFE1.sub hFE0).const_mul 2))
    rw [show (1 : ℝ) - 0 + (1 / 3 * lam + 2 / 3) * 0 - 2 / 3 * 0 + 2 / 3 * 0 + 2 * (0 - 0) = 1
      by ring] at ht
    exact ht.congr' (hlosm_eq.mono fun _ h ↦ h.symm)
  have hphiBar0 : Filter.Tendsto phiB0 (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    have hc_ne : (4 / 3) * lam + 4 / 3 ≠ 0 := by linarith
    have hdiv := hmul_lim.const_mul (1 / ((4 / 3) * lam + 4 / 3))
    rw [show (1 / ((4 / 3) * lam + 4 / 3)) * 1 = L by
      dsimp only [L]; field_simp [hc_ne, show lam + 1 ≠ 0 by linarith]] at hdiv
    exact hdiv.congr fun ε ↦ by field_simp [hc_ne]
  have hphiHat0 : Filter.Tendsto phiH0 (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    have hsub := hphiBar0.sub hdiff; rw [show L - 0 = L by ring] at hsub
    exact hsub.congr fun _ ↦ sub_sub_cancel _ _
  exact ⟨hphiBar0, hphiHat0,
    hphiBar0.congr' ((eventually_isAdmissibleDiffusiveScale twoCellBase).mono fun ε hε ↦
      (twoCellParamSol_phiBar_one lam ⟨hlam0, hlam.2⟩ hε).symm),
    hphiHat0.neg.congr' ((eventually_isAdmissibleDiffusiveScale twoCellBase).mono fun ε hε ↦
      (twoCellParamSol_phiHat_one lam ⟨hlam0, hlam.2⟩ hε).symm)⟩

private theorem ssSol_phiL_pos_eventually :
    let sol := twoCellParamSol 1 ⟨zero_lt_one, by norm_num⟩
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < discScalarMoment doubleS2Quad
        (fun m ↦ cornerLeft ((sol ε).1 m 0) ((sol ε).2.1 m 0)) := by
  intro sol
  have hlam : (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 := ⟨le_rfl, by norm_num⟩
  obtain ⟨hphiBar0, hphiHat0, _, _⟩ := twoCellParamSol_tendsto hlam
  rw [show (3 / (4 * ((1 : ℝ) + 1)) : ℝ) = 3 / 8 by norm_num] at hphiBar0 hphiHat0
  have hdiff := twoCellParamSol_phiDiff_tendsto hlam
  let phiB0 : ℝ → ℝ := fun ε ↦ discScalarMoment doubleS2Quad (fun m ↦ (sol ε).1 m 0)
  let phiH0 : ℝ → ℝ := fun ε ↦ discScalarMoment doubleS2Quad (fun m ↦ (sol ε).2.1 m 0)
  let phiL : ℝ → ℝ := fun ε ↦
    discScalarMoment doubleS2Quad (fun m ↦ cornerLeft ((sol ε).1 m 0) ((sol ε).2.1 m 0))
  have hphiL_eq : ∀ ε, phiL ε = phiB0 ε - phiH0 ε := fun ε ↦ by
    simp only [phiL, phiB0, phiH0, discScalarMoment_apply, cornerLeft_apply, mul_sub,
      Finset.sum_sub_distrib]
  have hphiL_tend : Filter.Tendsto phiL (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hdiff.congr fun ε ↦ (hphiL_eq ε).symm
  let st : Fin 4 → ℝ → ℝ := fun m ε ↦ -2 * cornerLeft ((sol ε).1 m 1) ((sol ε).2.1 m 1) -
    4 * cornerLeft ((sol ε).1 m 0) ((sol ε).2.1 m 0) + 6 * (sol ε).1 m 0
  have hstream_tend : ∀ m : Fin 4, Filter.Tendsto (st m)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 8)) := fun m ↦ by
    obtain ⟨han1, han2⟩ := twoCellParamSol_anisotropy_tendsto hlam m 0
    have hcR : Filter.Tendsto (fun ε ↦ cornerRight ((sol ε).1 m 0) ((sol ε).2.1 m 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 8)) := by
      have h := (han1.add han2).add ((hphiBar0.add hphiHat0).const_mul (1 / 2))
      rw [show (0 : ℝ) + 0 + (1 / 2) * (3 / 8 + 3 / 8) = 3 / 8 by norm_num] at h
      exact h.congr fun ε ↦ by rw [cornerRight_apply]; ring
    have hcL1 : Filter.Tendsto (fun ε ↦ cornerLeft ((sol ε).1 m 1) ((sol ε).2.1 m 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 8)) := by
      have h := (twoCellParamSol_interior_jump_tendsto hlam m).add hcR
      rw [show (0 : ℝ) + 3 / 8 = 3 / 8 by norm_num] at h
      exact h.congr fun _ ↦ sub_add_cancel _ _
    have hcL0 : Filter.Tendsto (fun ε ↦ cornerLeft ((sol ε).1 m 0) ((sol ε).2.1 m 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (han1.sub han2).add (hdiff.const_mul (1 / 2))
      rw [show (0 : ℝ) - 0 + 1 / 2 * 0 = 0 by norm_num] at h
      exact h.congr fun ε ↦ by rw [cornerLeft_apply]; ring
    have hbar0 : Filter.Tendsto (fun ε ↦ (sol ε).1 m 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 16)) := by
      have h := han1.add (hphiBar0.const_mul (1 / 2))
      rw [show (0 : ℝ) + (1 / 2) * (3 / 8) = 3 / 16 by norm_num] at h
      exact h.congr fun _ ↦ sub_add_cancel _ _
    have hcomb := ((hcL1.const_mul (-2)).sub (hcL0.const_mul 4)).add (hbar0.const_mul 6)
    rw [show -2 * (3 / 8 : ℝ) - 4 * 0 + 6 * (3 / 16) = 3 / 8 by norm_num] at hcomb; exact hcomb
  have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hrel_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 / 4) * (phiL ε / ε) = (1 - phiB0 ε) -
        ((doubleS2Quad.weight 0 * (doubleS2Quad.ordinate 0) ^ 2) * st 0 ε +
          (doubleS2Quad.weight 1 * (doubleS2Quad.ordinate 1) ^ 2) * st 1 ε +
          (1 / 4) * ε * (1 - phiL ε)) := by
    filter_upwards [eventually_isAdmissibleDiffusiveScale twoCellBase] with ε hε
    have hs := twoCellParamSol_spec 1 ⟨zero_lt_one, by norm_num⟩ hε
    have hl0 := (isDiscreteLOSMStep_of_isLDBEStep ((isLDBEStep_iff _ _ _ _ _ _ _ _).mpr hs)).1 0
    rw [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl,
      twoCellMesh_cellWidth 0, CellStepCoeff.sigmaA_apply] at hl0
    dsimp only [twoCellParamCoeff] at hl0
    rw [twoCellParamSol_JEdge_mid_eq_zero 1 ⟨zero_lt_one, by norm_num⟩ hε] at hl0
    have hspeed : (1 : ℝ) / ((2 / ((1 : ℝ) * ε)) * 1) = ε / 2 := by field_simp [hε.1.ne']
    rw [hspeed] at hl0
    have hJ0_eq : -discCurrentMoment doubleS2Quad (fun m ↦ (sol ε).2.2 m 0) =
        ε * (1 - phiB0 ε) := by
      simp only [phiB0, discScalarMoment_apply, discCurrentMoment_apply, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero] at hl0 ⊢; linarith
    have hm_rel : ∀ m : Fin 4, doubleS2Quad.ordinate m < 0 →
        cornerLeft ((sol ε).1 m 0) ((sol ε).2.1 m 0) - (1 / 2) * phiL ε =
          ε * (-doubleS2Quad.ordinate m * st m ε + (1 / 2) * ε * (1 - phiL ε)) := fun m hm ↦ by
      have he0 : (sol ε).2.2 m 0 = cornerLeft ((sol ε).1 m 0) ((sol ε).2.1 m 0) :=
        (hs.2.2.1 m 0).1 hm
      have he1 : (sol ε).2.2 m 1 = cornerLeft ((sol ε).1 m 1) ((sol ε).2.1 m 1) := by
        rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl]; exact (hs.2.2.1 m 1).1 hm
      have hc0 := hs.1 m 0; have hc1 := hs.2.1 m 0
      rw [show (0 : Fin 2).castSucc = 0 from rfl, show (0 : Fin 2).succ = 1 from rfl,
        twoCellMesh_cellWidth 0, he0, he1] at hc0 hc1
      dsimp only [twoCellParamCoeff, Pi.zero_apply] at hc0 hc1; rw [hspeed] at hc0 hc1
      set cL0 := cornerLeft ((sol ε).1 m 0) ((sol ε).2.1 m 0)
      set cL1 := cornerLeft ((sol ε).1 m 1) ((sol ε).2.1 m 1)
      have hc0' : (sol ε).1 m 0 + ε * doubleS2Quad.ordinate m * (cL1 - cL0) =
          (1 / 2) * phiB0 ε + (1 / 2) * ε ^ 2 * (1 - phiB0 ε) := by
        have h := congrArg (· * ε) hc0; dsimp only [phiB0, cL0, cL1] at h ⊢
        field_simp [hε.1.ne'] at h ⊢; linarith
      have hc1' : (sol ε).2.1 m 0 +
          3 * ε * doubleS2Quad.ordinate m * (cL1 + cL0 - 2 * (sol ε).1 m 0) =
          (1 / 2) * phiH0 ε - (1 / 2) * ε ^ 2 * phiH0 ε := by
        have h := congrArg (· * ε) hc1; dsimp only [phiH0, cL0, cL1] at h ⊢
        field_simp [hε.1.ne'] at h ⊢; linarith
      dsimp only [st, cL0, cL1] at hc0' hc1' ⊢
      simp only [cornerLeft_apply] at hc0' hc1' ⊢; rw [hphiL_eq]; linarith
    have hm0 : doubleS2Quad.ordinate 0 < 0 := (doubleS2Quad_ordinate_neg_iff 0).mpr (by decide)
    have hm1 : doubleS2Quad.ordinate 1 < 0 := (doubleS2Quad_ordinate_neg_iff 1).mpr (by decide)
    have hm2 : 0 < doubleS2Quad.ordinate 2 := (doubleS2Quad_ordinate_pos_iff 2).mpr (by decide)
    have hm3 : 0 < doubleS2Quad.ordinate 3 := (doubleS2Quad_ordinate_pos_iff 3).mpr (by decide)
    have hJ0_half : -discCurrentMoment doubleS2Quad (fun m ↦ (sol ε).2.2 m 0) =
        doubleS2Quad.weight 0 * (-doubleS2Quad.ordinate 0) *
          cornerLeft ((sol ε).1 0 0) ((sol ε).2.1 0 0) +
        doubleS2Quad.weight 1 * (-doubleS2Quad.ordinate 1) *
          cornerLeft ((sol ε).1 1 0) ((sol ε).2.1 1 0) := by
      rw [discCurrentMoment_apply, Fin.sum_univ_four,
        show (sol ε).2.2 0 0 = cornerLeft ((sol ε).1 0 0) ((sol ε).2.1 0 0) from
          (hs.2.2.1 0 0).1 hm0,
        show (sol ε).2.2 1 0 = cornerLeft ((sol ε).1 1 0) ((sol ε).2.1 1 0) from
          (hs.2.2.1 1 0).1 hm1,
        (hs.2.2.2 2).1 hm2, (hs.2.2.2 3).1 hm3]
      dsimp only [twoCellParamCoeff, Pi.zero_apply]; ring
    have hsum_rel : ε * ((1 / 4) * (phiL ε / ε)) = ε * ((1 - phiB0 ε) -
        ((doubleS2Quad.weight 0 * (doubleS2Quad.ordinate 0) ^ 2) * st 0 ε +
          (doubleS2Quad.weight 1 * (doubleS2Quad.ordinate 1) ^ 2) * st 1 ε +
          (1 / 4) * ε * (1 - phiL ε))) := by
      rw [show ε * ((1 / 4) * (phiL ε / ε)) = (1 / 4) * phiL ε by field_simp [hε.1.ne']]
      linear_combination (hJ0_eq - hJ0_half) -
        (doubleS2Quad.weight 0 * (-doubleS2Quad.ordinate 0)) * (hm_rel 0 hm0) -
        (doubleS2Quad.weight 1 * (-doubleS2Quad.ordinate 1)) * (hm_rel 1 hm1) -
        ((1 / 2) * phiL ε + (1 / 2) * ε ^ 2 * (1 - phiL ε)) * doubleS2Quad_half_first_moment
    exact mul_left_cancel₀ hε.1.ne' hsum_rel
  have hlim_quarter : Filter.Tendsto (fun ε ↦ (1 / 4) * (phiL ε / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
    have hc1 : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
      tendsto_const_nhds
    have ht := (hc1.sub hphiBar0).sub
      ((((hstream_tend 0).const_mul (doubleS2Quad.weight 0 * (doubleS2Quad.ordinate 0) ^ 2)).add
        ((hstream_tend 1).const_mul (doubleS2Quad.weight 1 * (doubleS2Quad.ordinate 1) ^ 2))).add
        ((hid.const_mul (1 / 4)).mul (hc1.sub hphiL_tend)))
    have hlim_val : (1 - (3 / 8 : ℝ)) -
        ((doubleS2Quad.weight 0 * (doubleS2Quad.ordinate 0) ^ 2) * (3 / 8) +
          (doubleS2Quad.weight 1 * (doubleS2Quad.ordinate 1) ^ 2) * (3 / 8) +
          1 / 4 * 0 * (1 - 0)) = 1 / 2 := by
      have h2 := doubleS2Quad_half_second_moment; linarith
    rw [hlim_val] at ht; exact ht.congr' (hrel_ev.mono fun _ h ↦ h.symm)
  have hpos_div : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < phiL ε / ε := by
    have h := hlim_quarter.const_mul 4
    rw [show (4 : ℝ) * (1 / 2) = 2 by norm_num] at h
    exact (h.congr fun _ ↦ by ring).eventually (isOpen_Ioi.mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hpos_div] with ε hε0 hdiv
  have hmul : 0 < (phiL ε / ε) * ε := mul_pos hdiv hε0
  rwa [div_mul_cancel₀ _ hε0.ne'] at hmul

/-- **Non-trivial 2-cell $S_2$ Fick's law diffusive asymptotic limit witness**: on the 2-cell
uniform slab of length $2$ with `doubleGaussLegendre 1` ($M = 4$) and source-driven base
parameters, `diffusiveRefSol` satisfies all hypotheses of `tendsto_diffusive_ficks_law`,
`tendsto_diffusive_ficks_law_modal`, `diffusive_modal_l2_bounded`,
`tendsto_diffusive_anisotropy_zero`, `tendsto_diffusive_interior_jump_zero`, and
`tendsto_diffusive_sub_ref_zero` with strictly nonzero limiting cell averages
$\bar{\phi}^0 = 1/4$, strictly nonzero limiting slopes $\hat{\phi}_0^0 = 1/4$ and
$\hat{\phi}_1^0 = -1/4$, and strictly nonzero limiting Fick's law currents $-1/6$ and $+1/6$. -/
theorem exists_nonzero_ficks_law_diffusive_limit_witness :
    let mesh := uniformSlabMesh 2 (by omega) 2 (by norm_num)
    let quad := doubleGaussLegendre 1 (by omega)
    let base : DiffusiveBaseCoeff 2 := {
      speed := 1, dt := 1, sigmaT := fun _ ↦ 1, sigmaA := fun _ ↦ 1
      sourceBar := fun _ ↦ 1, sourceHat := 0
      speed_pos := zero_lt_one, dt_pos := zero_lt_one
      sigmaT_pos := fun _ ↦ zero_lt_one, sigmaA_nonneg := fun _ ↦ zero_le_one }
    let sol := fun ε ↦ diffusiveRefSol mesh quad base 0 0 ε
    let psiBar := fun ε ↦ (sol ε).1
    let psiHat := fun ε ↦ (sol ε).2.1
    let psiEdge := fun ε ↦ (sol ε).2.2
    let psiHatStar : ℝ → Fin 4 → Fin 2 → ℝ := 0
    let phiBar0 : Fin 2 → ℝ := fun _ ↦ 1 / 4
    let phiHat0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 4 else -(1 / 4)
    (∀ ε, IsAdmissibleDiffusiveScale base ε → psiBar ε ≠ 0) ∧
      IsUniformlyBoundedFSM psiHatStar ∧
      (∀ ε (hε : IsAdmissibleDiffusiveScale base ε),
        IsModifiedLDBEStep mesh quad (diffusiveStepCoeff 4 base hε)
          0 (psiHatStar ε) (psiBar ε) (psiHat ε) (psiEdge ε)) ∧
      (∀ j : Fin 2, Filter.Tendsto (fun ε ↦ discScalarMoment quad (fun m ↦ psiBar ε m j))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (phiBar0 j))) ∧
      (∀ j : Fin 2, Filter.Tendsto (fun ε ↦ discScalarMoment quad (fun m ↦ psiHat ε m j))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (phiHat0 j))) ∧
      (∀ i : Fin 2, phiBar0 i ≠ 0 ∧ phiHat0 i ≠ 0 ∧
        -(1 / (3 * base.sigmaT i * mesh.cellWidth i)) *
          (cornerRight (phiBar0 i) (phiHat0 i) - cornerLeft (phiBar0 i) (phiHat0 i)) ≠ 0) := by
  intro mesh quad base sol psiBar psiHat psiEdge psiHatStar phiBar0 phiHat0
  have hquad_eq : quad = doubleS2Quad := rfl
  obtain ⟨hb0, hh0, hb1, hh1⟩ := twoCellParamSol_tendsto (lam := 2) ⟨by norm_num, le_rfl⟩
  rw [show (3 / (4 * ((2 : ℝ) + 1)) : ℝ) = 1 / 4 by norm_num] at hb0 hh0 hb1 hh1
  have hsol_eq : ∀ ε, sol ε = twoCellParamSol 2 ⟨by norm_num, le_rfl⟩ ε :=
    fun ε ↦ (twoCellParamSol_two_eq ε).symm
  refine ⟨fun ε hε ↦ ?_, isUniformlyBoundedFSM_zeroSlope, fun ε hε ↦ ?_, fun j ↦ ?_,
    fun j ↦ ?_, fun i ↦ ?_⟩
  · simpa only [psiBar, hsol_eq ε] using twoCellParamSol_bar_ne_zero 2 ⟨by norm_num, le_rfl⟩ hε
  · have hEq := diffusiveRefSol_eq_of_admissible mesh quad base 0 0 hε
    simpa only [psiBar, psiHat, psiEdge, sol, psiHatStar, Pi.zero_apply, hEq] using
      modifiedLDBESolve_spec mesh quad (diffusiveStepCoeff 4 base hε) 0 0
  · fin_cases j <;> simp only [psiBar, phiBar0, hquad_eq, hsol_eq] <;> first | exact hb0 | exact hb1
  · fin_cases j <;> simp only [psiHat, phiHat0, hquad_eq, hsol_eq] <;> first | exact hh0 | exact hh1
  · fin_cases i <;>
      · dsimp only [phiBar0, phiHat0, base]
        rw [show mesh.cellWidth _ = 1 from twoCellMesh_cellWidth _, cornerRight_apply,
          cornerLeft_apply]; norm_num

/-- **Non-trivial 2-cell $S_2$ steady-state $\beta_{LR}$ thick-diffusion witness**: on the 2-cell
uniform slab of length $2$ with `doubleGaussLegendre 1` ($M = 4$), the steady-state family
constructed via `twoCellParamSol 1` solves `IsLDBEStep` identically for `diffusiveStepCoeff 4`,
satisfies all eventual uniform boundedness, moment consistency, strict corner positivity, and
`IsModifiedLDBEStep` hypotheses of `tendsto_diffusive_betaLR_sub_ref_zero`, and has strictly
nonzero limiting `betaLRFSM` scalar moment $3/8 \ne 0$. -/
theorem exists_nonzero_diffusive_betaLR_witness :
    let mesh := uniformSlabMesh 2 (by omega) 2 (by norm_num)
    let quad := doubleGaussLegendre 1 (by omega)
    let base : DiffusiveBaseCoeff 2 := {
      speed := 1, dt := 1, sigmaT := fun _ ↦ 1, sigmaA := fun _ ↦ 1
      sourceBar := fun _ ↦ 1, sourceHat := 0
      speed_pos := zero_lt_one, dt_pos := zero_lt_one
      sigmaT_pos := fun _ ↦ zero_lt_one, sigmaA_nonneg := fun _ ↦ zero_le_one }
    ∃ (psiBarPrev psiHatPrev psiBar psiHat : ℝ → Fin 4 → Fin 2 → ℝ)
      (psiEdge : ℝ → Fin 4 → Fin 3 → ℝ)
      (phiBarPrev phiHatPrev phiLPrev phiRPrev phiLCurr phiRCurr : ℝ → Fin 2 → ℝ)
      (B H CPrev : ℝ),
      0 ≤ B ∧ 0 ≤ H ∧ 0 ≤ CPrev ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ m i, |psiHatPrev ε m i| ≤ CPrev) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
        phiHatPrev ε i = discScalarMoment quad (fun m ↦ psiHatPrev ε m i)) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
        phiLPrev ε i = cornerLeft (phiBarPrev ε i) (phiHatPrev ε i) ∧
        phiRPrev ε i = cornerRight (phiBarPrev ε i) (phiHatPrev ε i)) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
        discScalarMoment quad (fun m ↦ cornerLeft (psiBar ε m i) (psiHat ε m i)) =
          phiLCurr ε i ∧
        discScalarMoment quad (fun m ↦ cornerRight (psiBar ε m i) (psiHat ε m i)) =
          phiRCurr ε i) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, 0 < phiLCurr ε i ∧ 0 < phiRCurr ε i) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i,
        |betaLeftFactor (phiLPrev ε) (phiLCurr ε) i| ≤ B ∧
        |betaRightFactor (phiRPrev ε) (phiRCurr ε) i| ≤ B) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ m i,
        |psiBar ε m i| ≤ H ∧ |psiHat ε m i| ≤ H) ∧
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ (hε : IsAdmissibleDiffusiveScale base ε),
        IsModifiedLDBEStep mesh quad (diffusiveStepCoeff 4 base hε) (psiBarPrev ε)
          (betaLRFSM (phiLPrev ε) (phiLCurr ε) (phiRPrev ε) (phiRCurr ε) (psiBar ε) (psiHat ε))
          (psiBar ε) (psiHat ε) (psiEdge ε)) ∧
      Filter.Tendsto
        (fun ε ↦ discScalarMoment quad (fun m ↦
          betaLRFSM (phiLPrev ε) (phiLCurr ε) (phiRPrev ε) (phiRCurr ε)
            (psiBar ε) (psiHat ε) m 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 8)) ∧
      ((3 / 8 : ℝ) ≠ 0) := by
  intro mesh quad base
  have hquad_eq : quad = doubleS2Quad := rfl
  let ssSol := twoCellParamSol 1 ⟨zero_lt_one, by norm_num⟩
  let psiBar : ℝ → Fin 4 → Fin 2 → ℝ := fun ε ↦ (ssSol ε).1
  let psiHat : ℝ → Fin 4 → Fin 2 → ℝ := fun ε ↦ (ssSol ε).2.1
  let psiEdge : ℝ → Fin 4 → Fin 3 → ℝ := fun ε ↦ (ssSol ε).2.2
  let phiBar : ℝ → Fin 2 → ℝ := fun ε i ↦ discScalarMoment quad (fun m ↦ psiBar ε m i)
  let phiHat : ℝ → Fin 2 → ℝ := fun ε i ↦ discScalarMoment quad (fun m ↦ psiHat ε m i)
  let phiL : ℝ → Fin 2 → ℝ := fun ε i ↦ cornerLeft (phiBar ε i) (phiHat ε i)
  let phiR : ℝ → Fin 2 → ℝ := fun ε i ↦ cornerRight (phiBar ε i) (phiHat ε i)
  have hL_eq : ∀ ε i, discScalarMoment quad (fun m ↦ cornerLeft (psiBar ε m i) (psiHat ε m i)) =
      phiL ε i := fun ε i ↦ by
    simp only [phiL, phiBar, phiHat, discScalarMoment_apply, cornerLeft_apply, mul_sub,
      Finset.sum_sub_distrib]
  have hR_eq : ∀ ε i, discScalarMoment quad (fun m ↦ cornerRight (psiBar ε m i) (psiHat ε m i)) =
      phiR ε i := fun ε i ↦ by
    simp only [phiR, phiBar, phiHat, discScalarMoment_apply, cornerRight_apply, mul_add,
      Finset.sum_add_distrib]
  have hlam : (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 := ⟨le_rfl, by norm_num⟩
  obtain ⟨hphiBar0, hphiHat0, _, _⟩ := twoCellParamSol_tendsto hlam
  rw [show (3 / (4 * ((1 : ℝ) + 1)) : ℝ) = 3 / 8 by norm_num] at hphiBar0 hphiHat0
  have hphiR0_pos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < phiR ε 0 := by
    have hsum := hphiBar0.add hphiHat0
    rw [show (3 / 8 : ℝ) + 3 / 8 = 3 / 4 by norm_num] at hsum
    exact (by simpa only [phiR, phiBar, phiHat, cornerRight_apply, hquad_eq] using hsum :
      Filter.Tendsto (fun ε ↦ phiR ε 0) _ _).eventually (isOpen_Ioi.mem_nhds (by norm_num))
  have hphiL0_pos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < phiL ε 0 := by
    filter_upwards [ssSol_phiL_pos_eventually] with ε h; simpa only [hquad_eq, ← hL_eq] using h
  have hpos_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 2,
      0 < phiL ε i ∧ 0 < phiR ε i := by
    filter_upwards [eventually_isAdmissibleDiffusiveScale base, hphiL0_pos, hphiR0_pos] with
      ε hε hL0 hR0 i
    fin_cases i <;> dsimp only
    · exact ⟨hL0, hR0⟩
    · change 0 < phiL ε 1 ∧ 0 < phiR ε 1
      have hb1 := twoCellParamSol_phiBar_one 1 ⟨zero_lt_one, by norm_num⟩ hε
      have hh1 := twoCellParamSol_phiHat_one 1 ⟨zero_lt_one, by norm_num⟩ hε
      simp only [phiL, phiR, phiBar, phiHat, psiBar, psiHat, ssSol, cornerLeft_apply,
        cornerRight_apply, hquad_eq, hb1, hh1] at hL0 hR0 ⊢
      exact ⟨by linarith, by linarith⟩
  have hbdd_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ m i, |psiBar ε m i| ≤ 3 ∧ |psiHat ε m i| ≤ 3 := by
    filter_upwards [eventually_isAdmissibleDiffusiveScale base] with ε hε m i
    simpa only [show (3 : ℝ) / 1 = 3 by norm_num] using twoCellParamSol_abs_le hlam hε m i
  refine ⟨psiBar, psiHat, psiBar, psiHat, psiEdge, phiBar, phiHat, phiL, phiR, phiL, phiR,
    1, 3, 3, zero_le_one, by norm_num, by norm_num, hbdd_ev.mono fun _ h m i ↦ (h m i).2,
    Filter.Eventually.of_forall fun _ _ ↦ rfl, Filter.Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl⟩,
    Filter.Eventually.of_forall fun ε i ↦ ⟨hL_eq ε i, hR_eq ε i⟩, hpos_ev, ?_, hbdd_ev, ?_, ?_,
    by norm_num⟩
  · filter_upwards [hpos_ev] with ε hpos i
    rw [betaLeftFactor_apply, betaRightFactor_apply, div_self (hpos i).1.ne',
      div_self (hpos i).2.ne', abs_one]
    exact ⟨le_rfl, le_rfl⟩
  · filter_upwards [hpos_ev] with ε hpos hε
    have hbeta : betaLRFSM (phiL ε) (phiL ε) (phiR ε) (phiR ε) (psiBar ε) (psiHat ε) =
        psiHat ε := by
      ext m i
      exact betaLRFSM_steady (psiBar ε) (psiHat ε) m rfl (hpos i).1.ne' rfl (hpos i).2.ne'
    rw [hbeta]; exact twoCellParamSol_one_isLDBEStep hε
  · refine hphiHat0.congr' (hpos_ev.mono fun ε hpos ↦ ?_)
    have hbeta : ∀ m, betaLRFSM (phiL ε) (phiL ε) (phiR ε) (phiR ε) (psiBar ε) (psiHat ε) m 0 =
        psiHat ε m 0 := fun m ↦
      betaLRFSM_steady (psiBar ε) (psiHat ε) m rfl (hpos 0).1.ne' rfl (hpos 0).2.ne'
    simp only [hquad_eq, hbeta, psiHat, ssSol]

end Papers.arxiv_2305_08983
