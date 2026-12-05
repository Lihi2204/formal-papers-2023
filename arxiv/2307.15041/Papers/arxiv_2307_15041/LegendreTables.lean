module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander K. Hartmann, Alexandre
   Krajenbrink, Pierre Le Doussal, "Probing the large deviations for the Beta random walk in
   random medium", arXiv:2307.15041 (v1), https://arxiv.org/abs/2307.15041. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15041.LegendreBranches

/-!
# Tables III–V Legendre Inversion Bijections and Parametric Formulas

This module extends `Papers.«arxiv-2307.15041».LegendreBranches` with the exact branch-derivative
identities (`psiBranch*Deriv_eq_add_deriv*`) and the complete piecewise bijections and parametric
rate-function evaluations of Tables III–V (`\label{tab:app-case2}`, `\label{tab:app-case3}`,
`\label{app-tab-branches-large-xi}`) in Appendix A.2 of `arXiv:2307.15041v1` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2307.15041».psiBranch1Deriv_eq_add_deriv_of_le_xi1`,
  `Papers.«arxiv-2307.15041».psiBranch1Deriv_eq_add_deriv_of_gt_xi1`,
  `Papers.«arxiv-2307.15041».psiBranch2Deriv_eq_add_deriv`,
  `Papers.«arxiv-2307.15041».psiBranch3Deriv_eq_add_deriv`: open-interior decompositions
  `B_ℓ'(ξ, z) = Ψ_ξ^0'(z) + Δ_ℓ'(z) (- Δ₁'(z))`.
* `Papers.«arxiv-2307.15041».table3_subcritical_branches`: Table III (`0 < ξ ≤ ξ₁`).
* `Papers.«arxiv-2307.15041».table4_intermediate_branches`: Table IV (`ξ₁ < ξ ≤ ξ₂`).
* `Papers.«arxiv-2307.15041».table5_supercritical_branches`: Table V (`ξ₂ < ξ`).

## Source correspondence

* Appendix A.2, L1255–1337 (Tables III–V, `\label{tab:app-case2}`, `\label{tab:app-case3}`,
  `\label{app-tab-branches-large-xi}`).
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Open-Interior Branch-Derivative Formulae -/

/-- For `0 < ξ ≤ ξ₁` and `z < z_c(ξ)`, `B₁'(ξ, z) = Ψ_ξ^0'(z) + Δ₁'(z)`. -/
theorem psiBranch1Deriv_eq_add_deriv_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < zCrit ξ) :
    psiBranch1Deriv ξ z = deriv (psiMainBranch ξ) z + deriv (deltaBranch1 ξ) z := by
  have hdiff : HasDerivAt (deltaBranch1 ξ) (psiBranch1Deriv ξ z - deriv (psiMainBranch ξ) z) z := by
    have hm := hasDerivAt_psiMainBranch_of_pos hξ0 z
    refine ((hasDerivAt_psiBranch1_of_le_xi1 hξ0 hξ1 z).sub
      (hm.congr_deriv hm.deriv.symm)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz] with y hy
    simp [psiBranch1_of_le_zCrit hξ0 (mem_Iio.mp hy).le]
  rw [hdiff.deriv]; ring

/-- For `ξ > ξ₁` and `z_{c1}(ξ) < z < z_c(ξ)`, `B₁'(ξ, z) = Ψ_ξ^0'(z) + Δ₁'(z)`. -/
theorem psiBranch1Deriv_eq_add_deriv_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit ξ) :
    psiBranch1Deriv ξ z = deriv (psiMainBranch ξ) z + deriv (deltaBranch1 ξ) z := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  rw [psiBranch1Deriv_of_le_zCrit hξ0 hz2.le,
    (hasDerivAt_deltaBranch1_of_gt_xi1 hξ hz1 (hz2.trans (zCrit_neg hξ0))).deriv]

/-- For `ξ > ξ₁` and `z ∈ (z_{c1}(ξ), z_{c2}(ξ))`, `B₂'(ξ, z)` equals `Ψ_ξ^0'(z) + Δ₂'(z)` when
`z ≤ z_c(ξ)` and `Ψ_ξ^0'(z) + Δ₂'(z) - Δ₁'(z)` when `z ≥ z_c(ξ)`. -/
theorem psiBranch2Deriv_eq_add_deriv {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    psiBranch2Deriv ξ z = deriv (psiMainBranch ξ) z + deriv (deltaBranch2 ξ) z -
      if zCrit ξ ≤ z then deriv (deltaBranch1 ξ) z else 0 := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  rw [psiBranch2Deriv_apply, (hasDerivAt_deltaBranch2_of_gt_xi1 hξ hz1 hz2).deriv]
  split_ifs with hzc
  · rcases eq_or_lt_of_le hzc with rfl | hlt
    · simp [branchRoot1_zCrit hξ0, deltaRootDeriv_zero,
        (hasDerivAt_deltaBranch1_zCrit hξ0).deriv]
    · rw [(hasDerivAt_deltaBranch1_of_gt_xi1 hξ ((zCrit1_lt_zCrit hξ).trans hlt)
        (hz2.trans (zCrit2_neg hξ))).deriv]
  · rfl

/-- For `ξ > ξ₁` and `z < z_{c2}(ξ)`, `B₃'(ξ, z)` equals `Ψ_ξ^0'(z) + Δ₃'(z)` when `z ≤ z_c(ξ)`
and `Ψ_ξ^0'(z) + Δ₃'(z) - Δ₁'(z)` when `z ≥ z_c(ξ)`. -/
theorem psiBranch3Deriv_eq_add_deriv {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z < zCrit2 ξ) :
    psiBranch3Deriv ξ z = deriv (psiMainBranch ξ) z + deriv (deltaBranch3 ξ) z -
      if zCrit ξ ≤ z then deriv (deltaBranch1 ξ) z else 0 := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  rw [psiBranch3Deriv_apply, (hasDerivAt_deltaBranch3_of_gt_xi1 hξ hz).deriv]
  split_ifs with hzc
  · rcases eq_or_lt_of_le hzc with rfl | hlt
    · simp [branchRoot1_zCrit hξ0, deltaRootDeriv_zero,
        (hasDerivAt_deltaBranch1_zCrit hξ0).deriv]
    · rw [(hasDerivAt_deltaBranch1_of_gt_xi1 hξ ((zCrit1_lt_zCrit hξ).trans hlt)
        (hz.trans (zCrit2_neg hξ))).deriv]
  · rfl

/-! ### 2. Tables III–V Piecewise Bijections and Parametric Evaluations -/

/-- Subcritical (`0 < ξ ≤ ξ₁`) two-regime piecewise bijection and parametric evaluation of
`Φ_ξ(H)` for all `H < 0`:
1. `H ≤ H_c(ξ)`: unique `z ≥ z_c(ξ)` with `H = log Ψ_ξ^0'(z)` and `Φ_ξ(H) = Ψ_ξ^0(z) - z Ψ_ξ^0'(z)`;
2. `H_c(ξ) < H < 0`: unique `z < z_c(ξ)` with `H = log (Ψ_ξ^0'(z) + Δ₁'(z))` and
   `Φ_ξ(H) = Ψ_ξ^0(z) + Δ₁(z) - z (Ψ_ξ^0'(z) + Δ₁'(z))`. -/
theorem table3_subcritical_branches {ξ H : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) (hH : H < 0) :
    (H ≤ critH ξ → ∃! z ∈ Ici (zCrit ξ),
      H = Real.log (deriv (psiMainBranch ξ) z) ∧
        phiCont ξ H = psiMainBranch ξ z - z * deriv (psiMainBranch ξ) z) ∧
    (critH ξ < H → ∃! z ∈ Iio (zCrit ξ),
      H = Real.log (deriv (psiMainBranch ξ) z + deriv (deltaBranch1 ξ) z) ∧
        phiCont ξ H = psiMainBranch ξ z + deltaBranch1 ξ z -
          z * (deriv (psiMainBranch ξ) z + deriv (deltaBranch1 ξ) z)) := by
  have hZ : Real.exp H ∈ Ioo 0 1 := ⟨Real.exp_pos H, Real.exp_lt_one_iff.mpr hH⟩
  have hanti := strictAnti_psiBranch1Deriv_of_le_xi1 hξ0 hξ1
  obtain ⟨z, hz, huniq⟩ := existsUnique_psiBranch1Deriv_of_le_xi1 hξ0 hξ1 hZ
  have hzc_val : psiBranch1Deriv ξ (zCrit ξ) = critZ ξ := (critZ_def ξ).symm
  constructor
  · intro hle
    rw [critH_def] at hle
    have hZ_le : Real.exp H ≤ critZ ξ := by
      rw [← Real.exp_log (critZ_mem_Ioo hξ0).1]; exact Real.exp_le_exp.mpr hle
    have hz_ge : zCrit ξ ≤ z := by
      by_contra hlt; push Not at hlt
      linarith [hanti hlt, hz, hzc_val]
    refine ⟨z, ⟨hz_ge, ?_, ?_⟩, fun y ⟨hy_ge, hyH, _⟩ ↦ huniq y ?_⟩
    · rw [← psiBranch1Deriv_of_ge_zCrit hξ0 hz_ge, hz, Real.log_exp]
    · rw [phiCont_def, ← hz, phiHatCont_psiBranch1_of_le_xi1 hξ0 hξ1 z,
        psiBranch1_of_ge_zCrit hξ0 hz_ge, psiBranch1Deriv_of_ge_zCrit hξ0 hz_ge]
    · dsimp only
      rw [psiBranch1Deriv_of_ge_zCrit hξ0 hy_ge,
        ← Real.exp_log (deriv_psiMainBranch_pos_of_ge_zCrit hξ0 hy_ge), ← hyH]
  · intro hgt
    rw [critH_def] at hgt
    have hZ_gt : critZ ξ < Real.exp H := by
      rw [← Real.exp_log (critZ_mem_Ioo hξ0).1]; exact Real.exp_lt_exp.mpr hgt
    have hz_lt : z < zCrit ξ := by
      by_contra hge; push Not at hge
      linarith [hanti.antitone hge, hz, hzc_val]
    have hdp : ∀ y ∈ Iio (zCrit ξ),
        deriv (psiMainBranch ξ) y + deriv (deltaBranch1 ξ) y = psiBranch1Deriv ξ y :=
      fun y hy ↦ (psiBranch1Deriv_eq_add_deriv_of_le_xi1 hξ0 hξ1 hy).symm
    refine ⟨z, ⟨hz_lt, ?_, ?_⟩, fun y ⟨hy_lt, hyH, _⟩ ↦ huniq y ?_⟩
    · rw [hdp z hz_lt, hz, Real.log_exp]
    · rw [phiCont_def, ← hz, phiHatCont_psiBranch1_of_le_xi1 hξ0 hξ1 z,
        psiBranch1_of_le_zCrit hξ0 hz_lt.le, hdp z hz_lt]
    · dsimp only
      have hpos : 0 < deriv (psiMainBranch ξ) y + deriv (deltaBranch1 ξ) y := by
        rw [hdp y hy_lt]; exact psiBranch1Deriv_pos_of_le_xi1 hξ0 hξ1 y
      rw [← hdp y hy_lt, ← Real.exp_log hpos, ← hyH]

/-- Intermediate (`ξ₁ < ξ ≤ ξ₂`) four-regime piecewise bijection and parametric evaluation of
`Φ_ξ(H)` for all `H < 0`, matching `B₁`, `B₁`, `B₂`, `B₃` across `(-∞, H_c]`, `(H_c, H_{c1}]`,
`(H_{c1}, H_{c2}]`, and `(H_{c2}, 0)`. -/
theorem table4_intermediate_branches {ξ H : ℝ} (hξ : xi1 < ξ) (hξ2 : ξ ≤ xi2) (hH : H < 0) :
    (H ≤ critH ξ → ∃! z ∈ Ici (zCrit ξ),
      H = Real.log (deriv (psiMainBranch ξ) z) ∧
        phiCont ξ H = psiMainBranch ξ z - z * deriv (psiMainBranch ξ) z) ∧
    (critH ξ < H ∧ H ≤ critH1 ξ → ∃! z ∈ Ico (zCrit1 ξ) (zCrit ξ),
      H = Real.log (psiBranch1Deriv ξ z) ∧
        phiCont ξ H = psiMainBranch ξ z + deltaBranch1 ξ z - z * psiBranch1Deriv ξ z) ∧
    (critH1 ξ < H ∧ H ≤ critH2 ξ → ∃! z ∈ Ioc (zCrit1 ξ) (zCrit2 ξ),
      H = Real.log (psiBranch2Deriv ξ z) ∧
        phiCont ξ H = psiMainBranch ξ z + deltaBranch2 ξ z - z * psiBranch2Deriv ξ z) ∧
    (critH2 ξ < H → ∃! z ∈ Iio (zCrit2 ξ),
      H = Real.log (psiBranch3Deriv ξ z) ∧
        phiCont ξ H = psiMainBranch ξ z + deltaBranch3 ξ z - z * psiBranch3Deriv ξ z) := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hc := critZ_chain_of_gt_xi1 hξ
  have hzc1_lt : zCrit1 ξ < zCrit ξ := zCrit1_lt_zCrit hξ
  have hzc2_le : zCrit2 ξ ≤ zCrit ξ := (eq_or_lt_of_le hξ2).elim
    (fun h ↦ h ▸ zCrit2_eq_zCrit_at_xi2.le) (fun h ↦ (zCrit2_lt_zCrit_of_lt_xi2 hξ h).le)
  have hanti1 := strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ
  refine ⟨fun hle ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun hgt ↦ ?_⟩
  · rw [critH_def] at hle
    have hZ_le : Real.exp H ≤ critZ ξ := (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hc.1)
    have hZ : Real.exp H ∈ Ioc 0 (critZ1 ξ) := ⟨Real.exp_pos H, hZ_le.trans hc.2.1.le⟩
    obtain ⟨z, ⟨hz1, hz_eq⟩, huniq⟩ := existsUnique_psiBranch1Deriv_of_gt_xi1 hξ hZ
    have hz_ge : zCrit ξ ≤ z := by
      by_contra hlt; push Not at hlt
      linarith [hanti1 hz1 hzc1_lt.le hlt, hz_eq, critZ_def ξ]
    refine ⟨z, ⟨hz_ge, ?_, ?_⟩, fun y ⟨hy_ge, hyH, _⟩ ↦ huniq y ⟨hzc1_lt.le.trans hy_ge, ?_⟩⟩
    · rw [← psiBranch1Deriv_of_ge_zCrit hξ0 hz_ge, hz_eq, Real.log_exp]
    · rw [phiCont_def, ← hz_eq, phiHatCont_psiBranch1_of_gt_xi1 hξ hz1,
        psiBranch1_of_ge_zCrit hξ0 hz_ge, psiBranch1Deriv_of_ge_zCrit hξ0 hz_ge]
    · rw [psiBranch1Deriv_of_ge_zCrit hξ0 hy_ge,
        ← Real.exp_log (deriv_psiMainBranch_pos_of_ge_zCrit hξ0 hy_ge), ← hyH]
  · rw [critH_def] at h1; rw [critH1_def] at h2
    have hZ : Real.exp H ∈ Ioc 0 (critZ1 ξ) :=
      ⟨Real.exp_pos H, (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log (hc.1.trans hc.2.1))⟩
    obtain ⟨z, ⟨hz1, hz_eq⟩, huniq⟩ := existsUnique_psiBranch1Deriv_of_gt_xi1 hξ hZ
    have hZ_gt : critZ ξ < Real.exp H := (Real.exp_log hc.1).symm ▸ Real.exp_lt_exp.mpr h1
    have hz_lt : z < zCrit ξ := by
      by_contra hge; push Not at hge
      linarith [hanti1.antitoneOn hzc1_lt.le hz1 hge, hz_eq, critZ_def ξ]
    refine ⟨z, ⟨⟨hz1, hz_lt⟩, ?_, ?_⟩, fun y ⟨⟨hy1, _⟩, hyH, _⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    · rw [hz_eq, Real.log_exp]
    · rw [phiCont_def, ← hz_eq, phiHatCont_psiBranch1_of_gt_xi1 hξ hz1,
        psiBranch1_of_le_zCrit hξ0 hz_lt.le]
    · rw [← Real.exp_log (psiBranch1Deriv_pos_of_gt_xi1 hξ hy1), ← hyH]
  · rw [critH1_def] at h1; rw [critH2_def] at h2
    have hZ : Real.exp H ∈ Ioc (critZ1 ξ) (critZ2 ξ) :=
      ⟨(Real.exp_log (hc.1.trans hc.2.1)).symm ▸ Real.exp_lt_exp.mpr h1,
        (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log (hc.1.trans (hc.2.1.trans hc.2.2.1)))⟩
    obtain ⟨z, ⟨hz12, hz_eq⟩, huniq⟩ := existsUnique_psiBranch2Deriv hξ hZ
    refine ⟨z, ⟨hz12, ?_, ?_⟩, fun y ⟨hy12, hyH, _⟩ ↦ huniq y ⟨hy12, ?_⟩⟩
    · rw [hz_eq, Real.log_exp]
    · rw [phiCont_def, ← hz_eq, phiHatCont_psiBranch2 hξ hz12.1.le hz12.2,
        psiBranch2_of_le_zCrit hξ0 (hz12.2.trans hzc2_le)]
    · rw [← Real.exp_log (psiBranch2Deriv_pos hξ hy12.1.le hy12.2), ← hyH]
  · rw [critH2_def] at hgt
    have hZ : Real.exp H ∈ Ioo (critZ2 ξ) 1 :=
      ⟨(Real.exp_log (hc.1.trans (hc.2.1.trans hc.2.2.1))).symm ▸ Real.exp_lt_exp.mpr hgt,
        Real.exp_lt_one_iff.mpr hH⟩
    obtain ⟨z, ⟨hz2, hz_eq⟩, huniq⟩ := existsUnique_psiBranch3Deriv hξ hZ
    refine ⟨z, ⟨hz2, ?_, ?_⟩, fun y ⟨hy2, hyH, _⟩ ↦ huniq y ⟨hy2, ?_⟩⟩
    · rw [hz_eq, Real.log_exp]
    · rw [phiCont_def, ← hz_eq, phiHatCont_psiBranch3 hξ (mem_Iio.mp hz2).le,
        psiBranch3_of_le_zCrit hξ0 ((mem_Iio.mp hz2).le.trans hzc2_le)]
    · rw [← Real.exp_log (psiBranch3Deriv_pos hξ (mem_Iio.mp hy2).le), ← hyH]

/-- Supercritical (`ξ₂ < ξ`) six-regime piecewise bijection and parametric evaluation of
`Φ_ξ(H)` for all `H < 0`, matching `B₁, B₁, B₂, B₂, B₃, B₃` across `(-∞, H_c]`,
`(H_c, H_{c1}]`, `(H_{c1}, H_{c11}]`, `(H_{c11}, H_{c2}]`, `(H_{c2}, H_{c21}]`, and `(H_{c21}, 0)`
(with `H_{c1} = H_{c10}` and `H_{c2} = H_{c20}`). -/
theorem table5_supercritical_branches {ξ H : ℝ} (hξ : xi2 < ξ) (hH : H < 0) :
    (H ≤ critH ξ → ∃! z ∈ Ici (zCrit ξ),
      H = Real.log (deriv (psiMainBranch ξ) z) ∧
        phiCont ξ H = psiMainBranch ξ z - z * deriv (psiMainBranch ξ) z) ∧
    (critH ξ < H ∧ H ≤ critH1 ξ → ∃! z ∈ Ico (zCrit1 ξ) (zCrit ξ),
      H = Real.log (psiBranch1Deriv ξ z) ∧
        phiCont ξ H = psiMainBranch ξ z + deltaBranch1 ξ z - z * psiBranch1Deriv ξ z) ∧
    (critH1 ξ < H ∧ H ≤ critH11 ξ → ∃! z ∈ Ioc (zCrit1 ξ) (zCrit ξ),
      H = Real.log (psiBranch2Deriv ξ z) ∧
        phiCont ξ H = psiMainBranch ξ z + deltaBranch2 ξ z - z * psiBranch2Deriv ξ z) ∧
    (critH11 ξ < H ∧ H ≤ critH2 ξ → ∃! z ∈ Ioc (zCrit ξ) (zCrit2 ξ),
      H = Real.log (psiBranch2Deriv ξ z) ∧
        phiCont ξ H =
          psiMainBranch ξ z + deltaBranch2 ξ z - deltaBranch1 ξ z - z * psiBranch2Deriv ξ z) ∧
    (critH2 ξ < H ∧ H ≤ critH21 ξ → ∃! z ∈ Ico (zCrit ξ) (zCrit2 ξ),
      H = Real.log (psiBranch3Deriv ξ z) ∧
        phiCont ξ H =
          psiMainBranch ξ z + deltaBranch3 ξ z - deltaBranch1 ξ z - z * psiBranch3Deriv ξ z) ∧
    (critH21 ξ < H → ∃! z ∈ Iio (zCrit ξ),
      H = Real.log (psiBranch3Deriv ξ z) ∧
        phiCont ξ H = psiMainBranch ξ z + deltaBranch3 ξ z - z * psiBranch3Deriv ξ z) := by
  have hξ1 : xi1 < ξ := xi2_gt_xi1.trans hξ
  have hξ0 : 0 < ξ := xi1_pos.trans hξ1
  have hc := critZ_chain_of_gt_xi2 hξ
  have hzc1 : zCrit1 ξ < zCrit ξ := zCrit1_lt_zCrit hξ1
  have hzc2 : zCrit ξ < zCrit2 ξ := zCrit_lt_zCrit2_of_gt_xi2 hξ
  have hanti1 := strictAntiOn_psiBranch1Deriv_of_gt_xi1 hξ1
  have hmono2 := strictMonoOn_psiBranch2Deriv hξ1
  have hanti3 := strictAntiOn_psiBranch3Deriv hξ1
  have hz1_pos : 0 < critZ1 ξ := hc.1.trans hc.2.1
  have hz11_pos : 0 < critZ11 ξ := hz1_pos.trans hc.2.2.1
  have hz2_pos : 0 < critZ2 ξ := hz11_pos.trans hc.2.2.2.1
  have hz21_pos : 0 < critZ21 ξ := hz2_pos.trans hc.2.2.2.2.1
  refine ⟨fun hle ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_,
    fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun hgt ↦ ?_⟩
  · rw [critH_def] at hle
    have hZ_le : Real.exp H ≤ critZ ξ := (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hc.1)
    have hZ : Real.exp H ∈ Ioc 0 (critZ1 ξ) := ⟨Real.exp_pos H, hZ_le.trans hc.2.1.le⟩
    obtain ⟨z, ⟨hz1, hz_eq⟩, huniq⟩ := existsUnique_psiBranch1Deriv_of_gt_xi1 hξ1 hZ
    have hz_ge : zCrit ξ ≤ z := by
      by_contra hlt; push Not at hlt
      linarith [hanti1 hz1 hzc1.le hlt, hz_eq, critZ_def ξ]
    refine ⟨z, ⟨hz_ge, ?_, ?_⟩, fun y ⟨hy_ge, hyH, _⟩ ↦ huniq y ⟨hzc1.le.trans hy_ge, ?_⟩⟩
    · rw [← psiBranch1Deriv_of_ge_zCrit hξ0 hz_ge, hz_eq, Real.log_exp]
    · rw [phiCont_def, ← hz_eq, phiHatCont_psiBranch1_of_gt_xi1 hξ1 hz1,
        psiBranch1_of_ge_zCrit hξ0 hz_ge, psiBranch1Deriv_of_ge_zCrit hξ0 hz_ge]
    · rw [psiBranch1Deriv_of_ge_zCrit hξ0 hy_ge,
        ← Real.exp_log (deriv_psiMainBranch_pos_of_ge_zCrit hξ0 hy_ge), ← hyH]
  · rw [critH_def] at h1; rw [critH1_def] at h2
    have hZ : Real.exp H ∈ Ioc 0 (critZ1 ξ) :=
      ⟨Real.exp_pos H, (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hz1_pos)⟩
    obtain ⟨z, ⟨hz1, hz_eq⟩, huniq⟩ := existsUnique_psiBranch1Deriv_of_gt_xi1 hξ1 hZ
    have hZ_gt : critZ ξ < Real.exp H := (Real.exp_log hc.1).symm ▸ Real.exp_lt_exp.mpr h1
    have hz_lt : z < zCrit ξ := by
      by_contra hge; push Not at hge
      linarith [hanti1.antitoneOn hzc1.le hz1 hge, hz_eq, critZ_def ξ]
    refine ⟨z, ⟨⟨hz1, hz_lt⟩, ?_, ?_⟩, fun y ⟨⟨hy1, _⟩, hyH, _⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    · rw [hz_eq, Real.log_exp]
    · rw [phiCont_def, ← hz_eq, phiHatCont_psiBranch1_of_gt_xi1 hξ1 hz1,
        psiBranch1_of_le_zCrit hξ0 hz_lt.le]
    · rw [← Real.exp_log (psiBranch1Deriv_pos_of_gt_xi1 hξ1 hy1), ← hyH]
  · rw [critH1_def] at h1; rw [critH11_def] at h2
    have hZ_le : Real.exp H ≤ critZ11 ξ := (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hz11_pos)
    have hZ : Real.exp H ∈ Ioc (critZ1 ξ) (critZ2 ξ) :=
      ⟨(Real.exp_log hz1_pos).symm ▸ Real.exp_lt_exp.mpr h1, hZ_le.trans hc.2.2.2.1.le⟩
    obtain ⟨z, ⟨hz12, hz_eq⟩, huniq⟩ := existsUnique_psiBranch2Deriv hξ1 hZ
    have hz_le : z ≤ zCrit ξ := by
      by_contra hlt; push Not at hlt
      linarith [hmono2 ⟨hzc1.le, hzc2.le⟩ ⟨hz12.1.le, hz12.2⟩ hlt, hz_eq, critZ11_def ξ]
    refine ⟨z, ⟨⟨hz12.1, hz_le⟩, ?_, ?_⟩, fun y ⟨⟨hy1, hyc⟩, hyH, _⟩ ↦
      huniq y ⟨⟨hy1, hyc.trans hzc2.le⟩, ?_⟩⟩
    · rw [hz_eq, Real.log_exp]
    · rw [phiCont_def, ← hz_eq, phiHatCont_psiBranch2 hξ1 hz12.1.le hz12.2,
        psiBranch2_of_le_zCrit hξ0 hz_le]
    · rw [← Real.exp_log (psiBranch2Deriv_pos hξ1 hy1.le (hyc.trans hzc2.le)), ← hyH]
  · rw [critH11_def] at h1; rw [critH2_def] at h2
    have hZ_gt : critZ11 ξ < Real.exp H := (Real.exp_log hz11_pos).symm ▸ Real.exp_lt_exp.mpr h1
    have hZ : Real.exp H ∈ Ioc (critZ1 ξ) (critZ2 ξ) :=
      ⟨hc.2.2.1.trans hZ_gt, (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hz2_pos)⟩
    obtain ⟨z, ⟨hz12, hz_eq⟩, huniq⟩ := existsUnique_psiBranch2Deriv hξ1 hZ
    have hz_gt : zCrit ξ < z := by
      by_contra hle; push Not at hle
      linarith [hmono2.monotoneOn ⟨hz12.1.le, hz12.2⟩ ⟨hzc1.le, hzc2.le⟩ hle, hz_eq,
        critZ11_def ξ]
    refine ⟨z, ⟨⟨hz_gt, hz12.2⟩, ?_, ?_⟩, fun y ⟨⟨hyc, hy2⟩, hyH, _⟩ ↦
      huniq y ⟨⟨hzc1.trans hyc, hy2⟩, ?_⟩⟩
    · rw [hz_eq, Real.log_exp]
    · rw [phiCont_def, ← hz_eq, phiHatCont_psiBranch2 hξ1 hz12.1.le hz12.2,
        psiBranch2_of_ge_zCrit hz_gt.le]
    · rw [← Real.exp_log (psiBranch2Deriv_pos hξ1 (hzc1.le.trans hyc.le) hy2), ← hyH]
  · rw [critH2_def] at h1; rw [critH21_def] at h2
    have hZ : Real.exp H ∈ Ioo (critZ2 ξ) 1 :=
      ⟨(Real.exp_log hz2_pos).symm ▸ Real.exp_lt_exp.mpr h1, Real.exp_lt_one_iff.mpr hH⟩
    obtain ⟨z, ⟨hz2, hz_eq⟩, huniq⟩ := existsUnique_psiBranch3Deriv hξ1 hZ
    have hZ_le : Real.exp H ≤ critZ21 ξ := (Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hz21_pos)
    have hz_ge : zCrit ξ ≤ z := by
      by_contra hlt; push Not at hlt
      linarith [hanti3 (mem_Iio.mp hz2).le hzc2.le hlt, hz_eq, critZ21_def ξ]
    refine ⟨z, ⟨⟨hz_ge, hz2⟩, ?_, ?_⟩, fun y ⟨⟨_, hy2⟩, hyH, _⟩ ↦ huniq y ⟨hy2, ?_⟩⟩
    · rw [hz_eq, Real.log_exp]
    · rw [phiCont_def, ← hz_eq, phiHatCont_psiBranch3 hξ1 (mem_Iio.mp hz2).le,
        psiBranch3_of_ge_zCrit hz_ge]
    · rw [← Real.exp_log (psiBranch3Deriv_pos hξ1 (mem_Iio.mp hy2).le), ← hyH]
  · rw [critH21_def] at hgt
    have hZ_gt : critZ21 ξ < Real.exp H := (Real.exp_log hz21_pos).symm ▸ Real.exp_lt_exp.mpr hgt
    have hZ : Real.exp H ∈ Ioo (critZ2 ξ) 1 :=
      ⟨hc.2.2.2.2.1.trans hZ_gt, Real.exp_lt_one_iff.mpr hH⟩
    obtain ⟨z, ⟨hz2, hz_eq⟩, huniq⟩ := existsUnique_psiBranch3Deriv hξ1 hZ
    have hz_lt : z < zCrit ξ := by
      by_contra hge; push Not at hge
      linarith [hanti3.antitoneOn hzc2.le (mem_Iio.mp hz2).le hge, hz_eq, critZ21_def ξ]
    refine ⟨z, ⟨hz_lt, ?_, ?_⟩, fun y ⟨hyc, hyH, _⟩ ↦ huniq y ⟨hyc.trans hzc2, ?_⟩⟩
    · rw [hz_eq, Real.log_exp]
    · rw [phiCont_def, ← hz_eq, phiHatCont_psiBranch3 hξ1 (mem_Iio.mp hz2).le,
        psiBranch3_of_le_zCrit hξ0 hz_lt.le]
    · rw [← Real.exp_log (psiBranch3Deriv_pos hξ1 (hyc.le.trans hzc2.le)), ← hyH]

end Papers.arxiv_2307_15041
end
