module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Don-Roberts Emenonye, Harpreet S. Dhillon,
   R. Michael Buehrer, "On the Limits of Single Anchor Localization: Near-Field vs Far-Field",
   arXiv:2307.00078 (v1), https://arxiv.org/abs/2307.00078. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00078.NearFieldCrossWitness

/-!
# Near-Field Same-Agent and Remaining $\mathbf{F} = \mathbf{I}_3$ Identifiability Witnesses

Formalizes the concrete separated-centroid, non-coplanar 3D near-field witnesses without
beamforming ($\mathbf{F} = \mathbf{I}_3, T = 1$) for Case I ($[\mathbf{p}_U, \mathbf{\Phi}_U]$),
3D $\mathbf{\Phi}_U$, Case III ($[\mathbf{p}_B, \mathbf{\Phi}_U]$), and Case IV
($[\mathbf{p}_B, \mathbf{\Phi}_B]$), together with the dual-role $T = 6$ time-division precoding
witness for Case IV (`arXiv:2307.00078v1`, Section II-B Cases I, III & IV and Section IV Table 1)
under unknown complex path gain $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$:

- **Primal $\mathbf{F} = \mathbf{I}_3$ ($T = 1$, no beamforming)**:
  `nearField_joint_destPos_destOrientation_efim_posDef_witness` (Case I),
  `nearField_destOrientation_efim_posDef_witness` (3D $\mathbf{\Phi}_U$),
  `nearField_joint_sourcePos_destOrientation_efim_posDef_witness` (Case III), and
  `nearField_joint_sourcePos_sourceOrientation_efim_posDef_witness` (Case IV).
- **Dual-role time-division (`nfDualF`, $T = 6$)**:
  `nearField_joint_sourcePos_sourceOrientation_dual_witness` (Case IV).

## Main declarations

- `Papers.arxiv_2307_00078.nearField_joint_destPos_destOrientation_efim_posDef_witness`:
  Case I joint 6D estimability ($\mathrm{rank} = 6$) without beamforming
  ($\mathbf{F} = \mathbf{I}_3$).
- `Papers.arxiv_2307_00078.nearField_destOrientation_efim_posDef_witness`:
  3D destination-orientation estimability ($\mathrm{rank} = 3$) without beamforming
  ($\mathbf{F} = \mathbf{I}_3$).
- `Papers.arxiv_2307_00078.nearField_joint_sourcePos_destOrientation_efim_posDef_witness`:
  Case III joint 6D estimability ($\mathrm{rank} = 6$) without beamforming
  ($\mathbf{F} = \mathbf{I}_3$).
- `Papers.arxiv_2307_00078.nearField_joint_sourcePos_sourceOrientation_efim_posDef_witness`:
  Case IV joint 6D estimability ($\mathrm{rank} = 6$) without beamforming
  ($\mathbf{F} = \mathbf{I}_3$).
- `Papers.arxiv_2307_00078.nearField_joint_sourcePos_sourceOrientation_dual_witness`:
  Case IV joint 6D estimability ($\mathrm{rank} = 6$) under dual $T = 6$ time-division signaling
  `nfDualF`.

## Source correspondence

- `main.tex` Section II-B (`lines 519–524`, Cases I, III, IV and
  Scenarios ii–iii) and Section IV (`Table 1`, `lines 675–698`, and `line 699`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00078

open Complex Real Matrix

private abbrev nfSelfDμPU : Fin 3 → Fin 1 → Fin 6 → ℂ :=
  nearFieldDerivDestPos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
    nfWitnessF nfWitnessX

private abbrev nfSelfDμΦU : Fin 3 → Fin 1 → Fin 6 → ℂ :=
  nearFieldDerivDestEuler (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
    nfWitnessF nfWitnessX

private lemma nfWitness_self8x8_posDef :
    (gaussianFIM 2 (Sum.elim (Sum.elim nfSelfDμPU nfSelfDμΦU) nfWitnessBeta)).PosDef := by
  set dμpU := nfSelfDμPU
  set dμΦU := nfSelfDμΦU
  set dμAll : (Fin 3 ⊕ Fin 3) ⊕ Fin 2 → Fin 1 → Fin 6 → ℂ :=
    Sum.elim (Sum.elim dμpU dμΦU) nfWitnessBeta
  have hc := nfWitness_global_coords
  have hd := nfWitness_dists
  have hcol := nfWitness_dest_orient_cols
  obtain ⟨hexp8, hexp6, hexp5, hexp4, hexp3, hexp_2pi⟩ := nfWitness_exp_helpers
  refine gaussianFIM_posDef_of_inj (by norm_num) dμAll fun z hz ↦ ?_
  have hu0 := hz 0 0
  have hu1 := hz 0 1
  have hu2 := hz 0 2
  have hu3 := hz 0 3
  have hu4 := hz 0 4
  have hu5 := hz 0 5
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, dμAll,
    Sum.elim_inl, Sum.elim_inr, nfWitnessBeta_apply, ↓reduceIte, one_ne_zero]
    at hu0 hu1 hu2 hu3 hu4 hu5
  set e2 : ℂ := Complex.exp (((-2 * Real.pi * Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
  set e3 : ℂ := Complex.exp (((-3 * Real.pi * Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)
  set e5 : ℂ := Complex.exp (((-Real.pi * Real.sqrt 41 / 2 : ℝ) : ℂ) * Complex.I)
  have harg2 : Complex.exp (-(Complex.I * (2 * Real.pi * Real.sqrt 2))) = e2 := by
    dsimp only [e2]; congr 1; push_cast; ring
  have harg3 : Complex.exp (-(Complex.I * (2 * Real.pi * (3 * Real.sqrt 2 / 4)))) = e3 := by
    dsimp only [e3]; congr 1; push_cast; ring
  have harg5 : Complex.exp (-(Complex.I * (2 * Real.pi * (Real.sqrt 41 / 4)))) = e5 := by
    dsimp only [e5]; congr 1; push_cast; ring
  have hval0 :
      dμpU 0 0 0 = 0 ∧
      dμpU 1 0 0 = ((Real.pi / 5 : ℝ) : ℂ) ∧
      dμpU 2 0 0 = -((2 * Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((Real.pi / 2 : ℝ) : ℂ) ∧
      dμΦU 0 0 0 = 0 ∧
      dμΦU 1 0 0 = 0 ∧
      dμΦU 2 0 0 = -((6 * Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) ∧
      nearFieldDerivBetaRe 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
        nfWitnessF nfWitnessX 0 0 = 1 ∧
      nearFieldDerivBetaIm 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
        nfWitnessF nfWitnessX 0 0 = Complex.I := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.1]
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.1, hexp5, hexp3]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.1, hexp5, hexp_2pi]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.1, hd.1]
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.1]
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.1, hd.1, hexp5, hexp_2pi]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hd.1, hexp5, hexp3, hexp_2pi]
    · simp only [nearFieldDerivBetaIm_apply]
      simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hd.1, hexp5, hexp3, hexp_2pi]
  have hval1 :
      dμpU 0 0 1 = 0 ∧
      dμpU 1 0 1 = ((3 * Real.pi / 10 : ℝ) : ℂ) ∧
      dμpU 2 0 1 = ((2 * Real.pi / 5 : ℝ) : ℂ) + Complex.I * (Real.pi : ℂ) ∧
      dμΦU 0 0 1 = 0 ∧
      dμΦU 1 0 1 = 0 ∧
      dμΦU 2 0 1 = ((12 * Real.pi / 5 : ℝ) : ℂ) ∧
      nearFieldDerivBetaRe 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
        nfWitnessF nfWitnessX 0 1 = 2 - Complex.I ∧
      nearFieldDerivBetaIm 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
        nfWitnessF nfWitnessX 0 1 = 1 + 2 * Complex.I := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.2.1]
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.2.1, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.2.1, hexp5, hexp8, hexp_2pi]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.1]
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.1, hd.2.1]
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.1, hd.2.1, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hd.2.1, hexp5, hexp8, hexp_2pi]
      ring
    · simp only [nearFieldDerivBetaIm_apply]
      simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hd.2.1, hexp5, hexp8, hexp_2pi]
      ring_nf; rw [Complex.I_sq]; ring
  have hval4 :
      dμpU 0 0 4 = 0 ∧
      dμpU 1 0 4 = -((Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((Real.pi / 2 : ℝ) : ℂ) ∧
      dμpU 2 0 4 = ((2 * Real.pi / 5 : ℝ) : ℂ) ∧
      dμΦU 0 0 4 = 0 ∧
      dμΦU 1 0 4 = 0 ∧
      dμΦU 2 0 4 = -((2 * Real.pi : ℝ) : ℂ) - Complex.I * ((2 * Real.pi : ℝ) : ℂ) ∧
      nearFieldDerivBetaRe 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
        nfWitnessF nfWitnessX 0 4 = -1 ∧
      nearFieldDerivBetaIm 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
        nfWitnessF nfWitnessX 0 4 = -Complex.I := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.2.2.2.2.1]
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.2.2.2.2.1, hexp3, hexp6, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.2.2.2.2.1, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.2.2.2.1, hd.2.2.2.2.1]
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.2.2.2.1, hd.2.2.2.2.1]
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.2.2.2.1, hd.2.2.2.2.1,
        hexp3, hexp6, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hd.2.2.2.2.1, hexp3, hexp6, hexp5]
    · simp only [nearFieldDerivBetaIm_apply]
      simp [nearFieldDerivBetaRe_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hd.2.2.2.2.1, hexp3, hexp6, hexp5]
  rw [hval0.1, hval0.2.1, hval0.2.2.1, hval0.2.2.2.1, hval0.2.2.2.2.1, hval0.2.2.2.2.2.1,
    hval0.2.2.2.2.2.2.1, hval0.2.2.2.2.2.2.2] at hu0
  rw [hval1.1, hval1.2.1, hval1.2.2.1, hval1.2.2.2.1, hval1.2.2.2.2.1, hval1.2.2.2.2.2.1,
    hval1.2.2.2.2.2.2.1, hval1.2.2.2.2.2.2.2] at hu1
  rw [hval4.1, hval4.2.1, hval4.2.2.1, hval4.2.2.2.1, hval4.2.2.2.2.1, hval4.2.2.2.2.2.1,
    hval4.2.2.2.2.2.2.1, hval4.2.2.2.2.2.2.2] at hu4
  have hu0_re := congrArg Complex.re hu0
  have hu0_im := congrArg Complex.im hu0
  have hu1_re := congrArg Complex.re hu1
  have hu1_im := congrArg Complex.im hu1
  have hu4_re := congrArg Complex.re hu4
  have hu4_im := congrArg Complex.im hu4
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.one_re, zero_mul,
    mul_zero, add_zero, zero_add, sub_zero, neg_zero, mul_one] at hu0_re hu1_re hu4_re
  simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.I_re, Complex.zero_im, zero_mul,
    mul_zero, add_zero, zero_add, neg_zero, mul_one] at hu0_im hu1_im hu4_im
  norm_num at hu0_re hu0_im hu1_re hu1_im hu4_re hu4_im
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hz_Φ2 : z (Sum.inl (Sum.inr 2)) = 0 := by
    have h1 : Real.pi * z (Sum.inl (Sum.inr 2)) = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left hpi.ne'
  rw [hz_Φ2] at hu0_re hu0_im hu1_re hu4_re hu4_im
  simp only [zero_mul, neg_zero, add_zero] at hu0_re hu0_im hu1_re hu4_re hu4_im
  have h_p12_sum : Real.pi * (z (Sum.inl (Sum.inl 1)) + z (Sum.inl (Sum.inl 2))) = 0 := by
    linarith
  have h_p12_lin : Real.pi * (z (Sum.inl (Sum.inl 1)) - 17 * z (Sum.inl (Sum.inl 2))) = 0 := by
    linarith
  have hp12_a : z (Sum.inl (Sum.inl 1)) + z (Sum.inl (Sum.inl 2)) = 0 :=
    (mul_eq_zero.mp h_p12_sum).resolve_left hpi.ne'
  have hp12_b : z (Sum.inl (Sum.inl 1)) - 17 * z (Sum.inl (Sum.inl 2)) = 0 :=
    (mul_eq_zero.mp h_p12_lin).resolve_left hpi.ne'
  have hz_p2 : z (Sum.inl (Sum.inl 2)) = 0 := by linarith
  have hz_p1 : z (Sum.inl (Sum.inl 1)) = 0 := by linarith
  have hz_r : z (Sum.inr 0) = 0 := by linarith
  have hz_i : z (Sum.inr 1) = 0 := by linarith
  rw [hz_p1, hz_p2, hz_Φ2, hz_r, hz_i] at hu2 hu3 hu5
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hu2 hu3 hu5
  have he2_ns : Complex.normSq e2 = 1 := by
    dsimp only [e2]
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have he3_ns : Complex.normSq e3 = 1 := by
    dsimp only [e3]
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have he5_ns : Complex.normSq e5 = 1 := by
    dsimp only [e5]
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt41 : Real.sqrt 41 * Real.sqrt 41 = 41 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs41_ne : Real.sqrt 41 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2C : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2_ne
  have hs41C : (Real.sqrt 41 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs41_ne
  have hval2 :
      dμpU 0 0 2 =
        -((2 * Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((Real.pi / 2 : ℝ) : ℂ) -
          Complex.I * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) * e2 ∧
      dμΦU 0 0 2 = ((6 * Real.pi / 5 : ℝ) : ℂ) ∧
      dμΦU 1 0 2 = ((8 * Real.pi / 5 : ℝ) : ℂ) + Complex.I * ((2 * Real.pi : ℝ) : ℂ) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.2.2.1, hexp5, harg2, hexp_2pi]
      field_simp [hs2C]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.2.1, hd.2.2.1, hexp5]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.2.1, hd.2.2.1, hexp5,
        hexp_2pi]
      ring_nf; rw [Complex.I_sq]; ring
  have hval3 :
      dμpU 0 0 3 =
        ((Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) * e3 ∧
      dμΦU 0 0 3 = Complex.I * ((3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) * e3 ∧
      dμΦU 1 0 3 = -((2 * Real.pi : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi / Real.sqrt 2 : ℝ) : ℂ) * e3 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.2.2.2.1, hexp3, hexp5, harg3]
      field_simp [hs2C]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.2.2.1, hd.2.2.2.1,
        harg3]
      field_simp [hs2C]
      ring
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.2.2.1, hd.2.2.2.1,
        hexp3, hexp5, harg3]
      field_simp [hs2C]
      ring_nf; rw [Complex.I_sq]; ring
  have hval5 :
      dμpU 0 0 5 =
        -((2 * Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((Real.pi / 2 : ℝ) : ℂ) -
          Complex.I * ((2 * Real.pi / Real.sqrt 41 : ℝ) : ℂ) * e5 ∧
      dμΦU 0 0 5 = Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) ∧
      dμΦU 1 0 5 = ((8 * Real.pi / 5 : ℝ) : ℂ) + Complex.I * ((2 * Real.pi : ℝ) : ℂ) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [dμpU, nfSelfDμPU, nearFieldDerivDestPos_apply, nearFieldDelay_def, Fin.sum_univ_three,
        nfWitnessF_apply, nfWitnessX_apply, hc, hd.2.2.2.2.2, hexp5, harg5, hexp_2pi]
      field_simp [hs41C]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.2.2.2.2, hd.2.2.2.2.2,
        hexp_2pi]
      ring
    · simp [dμΦU, nfSelfDμΦU, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
        Fin.sum_univ_three, nfWitnessF_apply, nfWitnessX_apply, hc, hcol.2.2.2.2.2, hd.2.2.2.2.2,
        hexp5, hexp_2pi]
      ring_nf; rw [Complex.I_sq]; ring
  rw [hval2.1, hval2.2.1, hval2.2.2] at hu2
  rw [hval3.1, hval3.2.1, hval3.2.2] at hu3
  rw [hval5.1, hval5.2.1, hval5.2.2] at hu5
  set xp0 : ℝ := z (Sum.inl (Sum.inl 0))
  set xΦ0 : ℝ := z (Sum.inl (Sum.inr 0))
  set xΦ1 : ℝ := z (Sum.inl (Sum.inr 1))
  set S : ℝ := -xp0 + 3 * xΦ0 + 4 * xΦ1
  have hns2 : Complex.normSq
      (Complex.I * e2 * (((xp0 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ))) =
      Complex.normSq
        ((((2 * S) * Real.pi / 5 : ℝ) : ℂ) +
          Complex.I * (((-xp0 + 4 * xΦ1) * Real.pi / 2 : ℝ) : ℂ)) := by
    congr 1
    dsimp only [S]
    push_cast at *
    linear_combination -hu2
  have hns3 : Complex.normSq
      (Complex.I * e3 * (((S * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ))) =
      Complex.normSq ((((xp0 - 10 * xΦ1) * Real.pi / 5 : ℝ) : ℂ)) := by
    rw [← Complex.normSq_neg ((((xp0 - 10 * xΦ1) * Real.pi / 5 : ℝ) : ℂ))]
    congr 1
    have hcoeff : ((3 * Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) =
        3 * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) := by push_cast; ring
    have hcoeff2 : ((2 * Real.pi / Real.sqrt 2 : ℝ) : ℂ) =
        4 * ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hcoeff, hcoeff2] at hu3
    dsimp only [S]
    push_cast at *
    linear_combination hu3
  have hns5 : Complex.normSq
      (Complex.I * e5 * (((2 * xp0 * Real.pi / Real.sqrt 41 : ℝ) : ℂ))) =
      Complex.normSq
        ((((-2 * xp0 + 8 * xΦ1) * Real.pi / 5 : ℝ) : ℂ) +
          Complex.I * ((S * Real.pi / 2 : ℝ) : ℂ)) := by
    congr 1
    dsimp only [S]
    push_cast at *
    linear_combination -hu5
  have hre_im_ns : ∀ a b : ℝ, Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) = a ^ 2 + b ^ 2 := by
    intro a b
    simp [Complex.normSq_apply, sq]
  simp only [Complex.normSq_mul, Complex.normSq_I, he2_ns, he3_ns, he5_ns, one_mul,
    Complex.normSq_ofReal, hre_im_ns] at hns2 hns3 hns5
  have hsqrt8 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by linear_combination 4 * hsqrt2
  have hpi_sq : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos hpi
  have hA : Real.pi ^ 2 * ((1 / 8 : ℝ) * xp0 ^ 2 -
      ((4 / 25 : ℝ) * S ^ 2 + (1 / 4 : ℝ) * (-xp0 + 4 * xΦ1) ^ 2)) = 0 := by
    have h1 : ((xp0 * Real.pi / (2 * Real.sqrt 2)) * (xp0 * Real.pi / (2 * Real.sqrt 2))) =
        Real.pi ^ 2 * ((1 / 8 : ℝ) * xp0 ^ 2) := by
      calc
        ((xp0 * Real.pi / (2 * Real.sqrt 2)) * (xp0 * Real.pi / (2 * Real.sqrt 2)))
            = Real.pi ^ 2 * xp0 ^ 2 / ((2 * Real.sqrt 2) * (2 * Real.sqrt 2)) := by ring
        _ = Real.pi ^ 2 * ((1 / 8 : ℝ) * xp0 ^ 2) := by rw [hsqrt8]; ring
    linear_combination hns2 - h1
  have hB : Real.pi ^ 2 * ((1 / 8 : ℝ) * S ^ 2 - (1 / 25 : ℝ) * (xp0 - 10 * xΦ1) ^ 2) = 0 := by
    have h1 : ((S * Real.pi / (2 * Real.sqrt 2)) * (S * Real.pi / (2 * Real.sqrt 2))) =
        Real.pi ^ 2 * ((1 / 8 : ℝ) * S ^ 2) := by
      calc
        ((S * Real.pi / (2 * Real.sqrt 2)) * (S * Real.pi / (2 * Real.sqrt 2)))
            = Real.pi ^ 2 * S ^ 2 / ((2 * Real.sqrt 2) * (2 * Real.sqrt 2)) := by ring
        _ = Real.pi ^ 2 * ((1 / 8 : ℝ) * S ^ 2) := by rw [hsqrt8]; ring
    linear_combination hns3 - h1
  have hD : Real.pi ^ 2 * ((4 / 41 : ℝ) * xp0 ^ 2 -
      ((1 / 25 : ℝ) * (-2 * xp0 + 8 * xΦ1) ^ 2 + (1 / 4 : ℝ) * S ^ 2)) = 0 := by
    have h1 : ((2 * xp0 * Real.pi / Real.sqrt 41) * (2 * xp0 * Real.pi / Real.sqrt 41)) =
        Real.pi ^ 2 * ((4 / 41 : ℝ) * xp0 ^ 2) := by
      calc
        ((2 * xp0 * Real.pi / Real.sqrt 41) * (2 * xp0 * Real.pi / Real.sqrt 41))
            = 4 * Real.pi ^ 2 * xp0 ^ 2 / (Real.sqrt 41 * Real.sqrt 41) := by ring
        _ = Real.pi ^ 2 * ((4 / 41 : ℝ) * xp0 ^ 2) := by rw [hsqrt41]; ring
    linear_combination hns5 - h1
  have hA' : 32 * S ^ 2 + 50 * (-xp0 + 4 * xΦ1) ^ 2 - 25 * xp0 ^ 2 = 0 := by
    have h := (mul_eq_zero.mp hA).resolve_left hpi_sq.ne'
    linear_combination -200 * h
  have hB' : 25 * S ^ 2 - 8 * (xp0 - 10 * xΦ1) ^ 2 = 0 := by
    have h := (mul_eq_zero.mp hB).resolve_left hpi_sq.ne'
    linear_combination 200 * h
  have hD' : 164 * (-2 * xp0 + 8 * xΦ1) ^ 2 + 1025 * S ^ 2 - 400 * xp0 ^ 2 = 0 := by
    have h := (mul_eq_zero.mp hD).resolve_left hpi_sq.ne'
    linear_combination -4100 * h
  have hQ1 : 45600 * xΦ1 ^ 2 - 15120 * (xΦ1 * xp0) + 881 * xp0 ^ 2 = 0 := by
    linear_combination 25 * hA' - 32 * hB'
  have hQ2 : 5412 * xΦ1 ^ 2 - 1476 * (xΦ1 * xp0) + 73 * xp0 ^ 2 = 0 := by
    linear_combination -(1 / 8 : ℝ) * (41 * hB' - hD')
  have hno_sq : xp0 * (403440 * xΦ1 - 39977 * xp0) = 0 := by
    linear_combination -(1 / 3 : ℝ) * (451 * hQ1 - 3800 * hQ2)
  have hno_cross : 403440 * xΦ1 ^ 2 - 5461 * xp0 ^ 2 = 0 := by
    linear_combination -(41 * hQ1 - 420 * hQ2)
  have hxp0 : xp0 = 0 := by
    by_contra hne0
    have hxlin : 403440 * xΦ1 = 39977 * xp0 := by
      have h1 := (mul_eq_zero.mp hno_sq).resolve_left hne0
      linarith
    have hcontra : (39977 ^ 2 - 5461 * 403440 : ℝ) * xp0 ^ 2 = 0 := by
      linear_combination (403440 : ℝ) * hno_cross -
        (403440 * xΦ1 + 39977 * xp0) * hxlin
    have hnum : (39977 ^ 2 - 5461 * 403440 : ℝ) ≠ 0 := by norm_num
    exact hne0 (sq_eq_zero_iff.mp ((mul_eq_zero.mp hcontra).resolve_left hnum))
  have hxΦ1 : xΦ1 = 0 := by
    have h1 : xΦ1 ^ 2 = 0 := by
      linear_combination (1 / 403440 : ℝ) * hno_cross + (5461 / 403440 : ℝ) * (xp0 * hxp0)
    exact sq_eq_zero_iff.mp h1
  have hS0 : S = 0 := by
    have h1 : S ^ 2 = 0 := by
      rw [hxp0, hxΦ1] at hB'
      linarith
    exact sq_eq_zero_iff.mp h1
  have hxΦ0 : xΦ0 = 0 := by
    dsimp only [S] at hS0
    linarith
  ext ((i | j) | b)
  · fin_cases i <;> simp [hxp0, hz_p1, hz_p2, xp0]
  · fin_cases j <;> simp [hxΦ0, hxΦ1, hz_Φ2, xΦ0, xΦ1]
  · fin_cases b <;> simp [hz_r, hz_i]

/-- **Near-Field Joint Case I ($[\mathbf{p}_U, \mathbf{\Phi}_U]$) 6D Identifiability Without
Beamforming (`main.tex` Section II-B, Table 1, line 699)**:
With separated centroids $\mathbf{p}_B = \mathbf{0}$, $\mathbf{p}_U = [0, 0, 4]^T$
($0 < d_{BU} < d_{\mathrm{f}}$) and identity beamforming $\mathbf{F} = \mathbf{I}_3$, the joint
$6 \times 6$ EFIM $\mathbf{J}_{[\mathbf{p}_U, \mathbf{\Phi}_U]}^{\mathrm{e}}$ (with unknown
complex path gain $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive definite
(`isEstimable`) and has full rank $6$. -/
theorem nearField_joint_destPos_destOrientation_efim_posDef_witness :
    let dμpU := nearFieldDerivDestPos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let dμΦU := nearFieldDerivDestEuler (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let J := gaussianFIM 2 (Sum.elim (Sum.elim dμpU dμΦU) nfWitnessBeta)
    isEstimable (efim J) ∧ (efim J).rank = 6 :=
  isEstimable_efim_of_posDef _ nfWitness_self8x8_posDef

/-- **Near-Field 3D Destination Orientation Identifiability Without Beamforming
(`main.tex` Table 1 & line 699)**:
With separated centroids $\mathbf{p}_B = \mathbf{0}$, $\mathbf{p}_U = [0, 0, 4]^T$
($0 < d_{BU} < d_{\mathrm{f}}$) and identity beamforming $\mathbf{F} = \mathbf{I}_3$, the
$3 \times 3$ destination-orientation EFIM $\mathbf{J}_{\mathbf{\Phi}_U}^{\mathrm{e}}$ (with
unknown complex path gain $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive
definite (`isEstimable`) and has full rank $3$. -/
theorem nearField_destOrientation_efim_posDef_witness :
    let dμΦU := nearFieldDerivDestEuler (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let J := gaussianFIM 2 (Sum.elim dμΦU nfWitnessBeta)
    isEstimable (efim J) ∧ (efim J).rank = 3 := by
  let f : Fin 3 ⊕ Fin 2 → (Fin 3 ⊕ Fin 3) ⊕ Fin 2 := fun
    | Sum.inl j => Sum.inl (Sum.inr j)
    | Sum.inr b => Sum.inr b
  have hf : Function.Injective f := by
    rintro (j₁ | b₁) (j₂ | b₂) hxy <;> simp_all [f]
  have hsub := isEstimable_submatrix_efim_of_posDef nfWitness_self8x8_posDef f hf
  have hJ : gaussianFIM 2 (Sum.elim nfSelfDμΦU nfWitnessBeta) =
      (gaussianFIM 2 (Sum.elim (Sum.elim nfSelfDμPU nfSelfDμΦU) nfWitnessBeta)).submatrix f f := by
    ext (j₁ | b₁) (j₂ | b₂) <;> simp [f, Matrix.submatrix_apply, gaussianFIM_apply]
  change isEstimable (efim (gaussianFIM 2 (Sum.elim nfSelfDμΦU nfWitnessBeta))) ∧ _
  rw [hJ]
  exact hsub

private abbrev nfSelfDμPB : Fin 3 → Fin 1 → Fin 6 → ℂ :=
  nearFieldDerivSourcePos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0 nfWitnessSU
    nfWitnessF nfWitnessX

/-- **Near-Field Joint Case III ($[\mathbf{p}_B, \mathbf{\Phi}_U]$) 6D Identifiability Without
Beamforming (`main.tex` Section II-B, Table 1, line 699)**:
With separated centroids $\mathbf{p}_B = \mathbf{0}$, $\mathbf{p}_U = [0, 0, 4]^T$
($0 < d_{BU} < d_{\mathrm{f}}$) and identity beamforming $\mathbf{F} = \mathbf{I}_3$, the joint
$6 \times 6$ EFIM $\mathbf{J}_{[\mathbf{p}_B, \mathbf{\Phi}_U]}^{\mathrm{e}}$ (with unknown
complex path gain $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive definite
(`isEstimable`) and has full rank $6$. -/
theorem nearField_joint_sourcePos_destOrientation_efim_posDef_witness :
    let dμpB := nearFieldDerivSourcePos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let dμΦU := nearFieldDerivDestEuler (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let J := gaussianFIM 2 (Sum.elim (Sum.elim dμpB dμΦU) nfWitnessBeta)
    isEstimable (efim J) ∧ (efim J).rank = 6 := by
  refine isEstimable_efim_of_posDef _
    (nearField_gaussianFIM_posDef_neg_left nfSelfDμPU nfSelfDμPB nfSelfDμΦU nfWitnessBeta
      (fun k t u ↦ ?_) nfWitness_self8x8_posDef)
  simp only [nfSelfDμPB, nfSelfDμPU, nearFieldDerivSourcePos_apply, nearFieldDerivDestPos_apply,
    neg_div, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- **Near-Field Joint Case IV ($[\mathbf{p}_B, \mathbf{\Phi}_B]$) 6D Identifiability Without
Beamforming (`main.tex` Section II-B, Table 1, line 699)**:
With separated centroids $\mathbf{p}_B = \mathbf{0}$, $\mathbf{p}_U = [0, 0, 4]^T$
($0 < d_{BU} < d_{\mathrm{f}}$) and identity beamforming $\mathbf{F} = \mathbf{I}_3$, the joint
$6 \times 6$ EFIM $\mathbf{J}_{[\mathbf{p}_B, \mathbf{\Phi}_B]}^{\mathrm{e}}$ (with unknown
complex path gain $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive definite
(`isEstimable`) and has full rank $6$. -/
theorem nearField_joint_sourcePos_sourceOrientation_efim_posDef_witness :
    let dμpB := nearFieldDerivSourcePos (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let dμΦB := nearFieldDerivSourceEuler (1 : ℂ) 1 4 nfWitnessPB 0 nfWitnessSB nfWitnessPU 0
      nfWitnessSU nfWitnessF nfWitnessX
    let J := gaussianFIM 2 (Sum.elim (Sum.elim dμpB dμΦB) nfWitnessBeta)
    isEstimable (efim J) ∧ (efim J).rank = 6 :=
  isEstimable_efim_of_posDef _ nfWitness_cross_sourcePos8x8_posDef

private abbrev nfSelfDualDμPB : Fin 3 → Fin 6 → Fin 3 → ℂ :=
  nearFieldDerivSourcePos (1 : ℂ) 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB
    nfDualF nfDualX

private abbrev nfDualDμΦB : Fin 3 → Fin 6 → Fin 3 → ℂ :=
  nearFieldDerivSourceEuler (1 : ℂ) 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0 nfWitnessSB
    nfDualF nfDualX

private lemma nfDual_self8x8_posDef :
    (gaussianFIM 2 (Sum.elim (Sum.elim nfSelfDualDμPB nfDualDμΦB) nfDualBeta)).PosDef := by
  refine nfDual_gaussianFIM_posDef_of_primal_sum
    (Sum.elim (Sum.elim nfSelfDμPU nfSelfDμΦU) nfWitnessBeta)
    (Sum.elim (Sum.elim nfSelfDualDμPB nfDualDμΦB) nfDualBeta)
    nfWitness_self8x8_posDef fun idx u ↦ ?_
  rcases idx with (k | k) | c
  · simp only [nfSelfDμPU, nfSelfDualDμPB, Sum.elim_inl, nearFieldDerivSourcePos_apply,
      nearFieldDerivDestPos_apply, nearFieldDelay_def, nfWitness_fx_one, nfDual_fdx_eq, mul_one,
      mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      nfDual_dist_symm, Pi.sub_apply, neg_sub]
    rw [← Finset.mul_sum]
  · simp only [nfSelfDμΦU, nfDualDμΦB, Sum.elim_inl, Sum.elim_inr,
      nearFieldDerivSourceEuler_apply, nearFieldDerivDestEuler_apply, nearFieldDelay_def,
      nfWitness_fx_one, nfDual_fdx_eq, mul_one, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nfDual_dist_symm]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← neg_dotProduct, neg_sub]
  · simpa only [Sum.elim_inr] using nfDual_beta_sum_eq c u

/-- **Near-Field Dual-Role Case IV ($[\mathbf{p}_B, \mathbf{\Phi}_B]$) 6D Identifiability With
Time-Division Precoding (`main.tex` Section II-B Scenario iii & Table 1)**:
Under the swapped dual-role configuration with time-division signaling `nfDualF` ($T = 6$),
the joint $6 \times 6$ EFIM $\mathbf{J}_{[\mathbf{p}_B, \mathbf{\Phi}_B]}^{\mathrm{e}}$ (with
unknown complex gain $[\beta_{\mathrm{R}}, \beta_{\mathrm{I}}]^T$) is strictly positive definite
(`isEstimable`) and has full rank $6$. -/
theorem nearField_joint_sourcePos_sourceOrientation_dual_witness :
    let dμpB := nearFieldDerivSourcePos (1 : ℂ) 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0
      nfWitnessSB nfDualF nfDualX
    let dμΦB := nearFieldDerivSourceEuler (1 : ℂ) 1 4 nfWitnessPU 0 nfWitnessSU nfWitnessPB 0
      nfWitnessSB nfDualF nfDualX
    let J := gaussianFIM 2 (Sum.elim (Sum.elim dμpB dμΦB) nfDualBeta)
    isEstimable (efim J) ∧ (efim J).rank = 6 :=
  isEstimable_efim_of_posDef _ nfDual_self8x8_posDef

end Papers.arxiv_2307_00078
