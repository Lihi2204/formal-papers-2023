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

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2305_08983.TransportMoments

/-!
# Reduced-Memory FSM Approximations, Minmod SR-SL Reconstruction, and Rate-of-Change $\beta$ Schemes

Formalization under standard Lean axioms of the five between-step first spatial moment (FSM)
approximation and reconstruction schemes in Section 4 of Paye, Anistratov, Morel, and Warsa
(arXiv:2305.08983v1) for the 1D slab LD-BE Boltzmann transport discretization.

## Main declarations

* `zeroSlopeFSM`, `p1FSM`: zero-slope and $P_1$ FSM approximations, `cellFSM_p1Angular_eq_p1FSM`,
  moment identities (`discScalarMoment_zeroSlopeFSM`, `discCurrentMoment_zeroSlopeFSM`,
  `discSecondMomentFactor_zeroSlopeFSM`, `discScalarMoment_p1FSM`, `discCurrentMoment_p1FSM`,
  `discSecondMomentFactor_p1FSM`), `abs_p1FSM_le`, and `exists_anisotropic_p1FSM_ne`.
* `extCellAvg`, `srCornerLeft`, `srCornerRight`, `srUnlimitedFSM`, `paperMinmod3`, `srLeftDiff`,
  `srRightDiff`, `srSlFSM`: ghost-extended averages, interior/boundary formulas, equivalence
  `paperMinmod3_eq_minmod3`, `srSlFSM_eq_minmod`, affine exactness (`srSlFSM_affine_interior`),
  extremum clipping, contraction bounds, and TVD/nonnegativity bounds.
* `betaPhiBarFactor`, `betaPhiBarFSM`, `betaRightFactor`, `betaLeftFactor`, `betaLRFSM`:
  rate-of-change FSM approximations, `betaLRFSM_eq_modal`, `betaLRFSM_eq_betaPhiBarFSM`, temporal
  scaling exactness, `exists_cornerScaled_betaLR_exact_betaPhiBar_ne`, `discScalarMoment_betaLRFSM`.

## Source correspondence

* Section 4.1, Eqs. (15)–(16) (lines 376–393): `zeroSlopeFSM`, `p1FSM`,
  `cellFSM_p1Angular_eq_p1FSM`, `discScalarMoment_p1FSM`, `discCurrentMoment_p1FSM`,
  `discSecondMomentFactor_p1FSM`, `abs_p1FSM_le`, `exists_anisotropic_p1FSM_ne`.
* Section 4.2, Eqs. (17)–(25),
  `\label{minmod-sl}` (lines 395–480): `extCellAvg`, `srCornerLeft`, `srCornerRight`,
  `srUnlimitedFSM`, `paperMinmod3`, `paperMinmod3_eq_minmod3`, `srSlFSM`, `srSlFSM_eq_minmod`,
  `srSlFSM_affine_interior`, `cornerLeft_srSlFSM_mem_Icc`, `cornerRight_srSlFSM_mem_Icc`.
* Section 4.3, Eqs. (26)–(29),
  `\label{beta-LR}` (lines 482–521): `betaPhiBarFactor`, `betaPhiBarFSM`, `betaRightFactor`,
  `betaLeftFactor`, `betaLRFSM`, `betaLRFSM_eq_modal`, `betaLRFSM_corner_temporal_scaling`,
  `exists_cornerScaled_betaLR_exact_betaPhiBar_ne`, `discScalarMoment_betaLRFSM`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_08983

/-! ### Section 4.1: Zero-slope and $P_1$ approximations of the angular-flux FSM -/

/-- Zero-slope approximation $\hat{\psi}_{m,i}^{\star,n-1} = 0$ of the previous-step angular FSM. -/
def zeroSlopeFSM {M I : ℕ} (_m : Fin M) (_i : Fin I) : ℝ := 0
theorem zeroSlopeFSM_def {M I : ℕ} : zeroSlopeFSM (M := M) (I := I) = fun _ _ ↦ 0 := rfl
@[simp, grind =] theorem zeroSlopeFSM_apply {M I : ℕ} (m : Fin M) (i : Fin I) :
    zeroSlopeFSM m i = 0 := rfl

/-- The discrete zeroth angular moment of `zeroSlopeFSM` vanishes identically. -/
theorem discScalarMoment_zeroSlopeFSM {M I : ℕ} (quad : AngularQuadrature M) (i : Fin I) :
    discScalarMoment quad (fun m ↦ zeroSlopeFSM m i) = 0 := by simp [discScalarMoment_apply]

/-- The discrete first angular moment of `zeroSlopeFSM` vanishes identically. -/
theorem discCurrentMoment_zeroSlopeFSM {M I : ℕ} (quad : AngularQuadrature M) (i : Fin I) :
    discCurrentMoment quad (fun m ↦ zeroSlopeFSM m i) = 0 := by simp [discCurrentMoment_apply]

/-- The discrete second-moment closure factor of `zeroSlopeFSM` vanishes identically. -/
theorem discSecondMomentFactor_zeroSlopeFSM {M I : ℕ}
    (quad : AngularQuadrature M) (i : Fin I) :
    discSecondMomentFactor quad (fun m ↦ zeroSlopeFSM m i) = 0 := by
  simp [discSecondMomentFactor_apply]

/-- Exactness of `zeroSlopeFSM` on spatially constant cell profiles. -/
theorem cellFSM_const_eq_zeroSlopeFSM {M I : ℕ} (mesh : SlabMesh I) (c : Fin M → ℝ)
    (m : Fin M) (i : Fin I) : cellFSM mesh i (fun _ ↦ c m) = zeroSlopeFSM m i := by
  rw [cellFSM_const, zeroSlopeFSM_apply]

/-- Linearly anisotropic $P_1$ approximation
$\hat{\psi}_{m,i}^{\star,n-1} = \frac{1}{2}(\hat{\phi}_i^{n-1} + 3\mu_m \hat{J}_i^{n-1})$. -/
noncomputable def p1FSM {M I : ℕ} (quad : AngularQuadrature M)
    (phiHatPrev JHatPrev : Fin I → ℝ) (m : Fin M) (i : Fin I) : ℝ :=
  (1 / 2) * (phiHatPrev i + 3 * quad.ordinate m * JHatPrev i)
theorem p1FSM_def {M I : ℕ} (quad : AngularQuadrature M) (phiHatPrev JHatPrev : Fin I → ℝ) :
    p1FSM quad phiHatPrev JHatPrev =
      fun m i ↦ (1 / 2) * (phiHatPrev i + 3 * quad.ordinate m * JHatPrev i) := rfl
@[simp, grind =] theorem p1FSM_apply {M I : ℕ} (quad : AngularQuadrature M)
    (phiHatPrev JHatPrev : Fin I → ℝ) (m : Fin M) (i : Fin I) :
    p1FSM quad phiHatPrev JHatPrev m i =
      (1 / 2) * (phiHatPrev i + 3 * quad.ordinate m * JHatPrev i) := rfl

private theorem intervalIntegrable_sub_mid_mul {I : ℕ} (mesh : SlabMesh I) (i : Fin I) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume (mesh.cellLeft i) (mesh.cellRight i))
    (hxg : IntervalIntegrable (fun x ↦ x * g x) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i)) :
    IntervalIntegrable (fun x ↦ (x - mesh.cellMid i) * g x) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i) := by
  rw [show (fun x ↦ (x - mesh.cellMid i) * g x) =
      fun x ↦ x * g x - mesh.cellMid i * g x by ext x; ring]
  exact hxg.sub (hg.const_mul (mesh.cellMid i))

/-- Taking `cellFSM` of a continuous $P_1$ angular expansion yields `p1FSM` of the cell FSMs. -/
theorem cellFSM_p1Angular_eq_p1FSM {M I : ℕ} (mesh : SlabMesh I) (quad : AngularQuadrature M)
    {phi J : ℝ → ℝ → ℝ} {t : ℝ} (m : Fin M) (i : Fin I)
    (hphi : IntervalIntegrable (fun x ↦ phi x t) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i))
    (hxphi : IntervalIntegrable (fun x ↦ x * phi x t) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i))
    (hJ : IntervalIntegrable (fun x ↦ J x t) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i))
    (hxJ : IntervalIntegrable (fun x ↦ x * J x t) MeasureTheory.volume
      (mesh.cellLeft i) (mesh.cellRight i)) :
    cellFSM mesh i (fun x ↦ p1Angular phi J x (quad.ordinate m) t) =
      p1FSM quad (fun j ↦ cellFSM mesh j (fun x ↦ phi x t))
        (fun j ↦ cellFSM mesh j (fun x ↦ J x t)) m i := by
  have hmphi := intervalIntegrable_sub_mid_mul mesh i hphi hxphi
  have hmJ := intervalIntegrable_sub_mid_mul mesh i hJ hxJ
  simp only [cellFSM_apply, p1Angular_apply, p1FSM_apply]
  rw [show (fun x ↦ (x - mesh.cellMid i) * ((1 / 2) * (phi x t + 3 * quad.ordinate m * J x t))) =
      fun x ↦ (1 / 2) * ((x - mesh.cellMid i) * phi x t) +
        ((3 / 2) * quad.ordinate m) * ((x - mesh.cellMid i) * J x t) by ext x; ring,
    intervalIntegral.integral_add (hmphi.const_mul _) (hmJ.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

/-- The discrete zeroth angular moment of `p1FSM` recovers $\hat{\phi}_i$. -/
theorem discScalarMoment_p1FSM {M I : ℕ} (quad : AngularQuadrature M)
    (phiHatPrev JHatPrev : Fin I → ℝ) (i : Fin I) :
    discScalarMoment quad (fun m ↦ p1FSM quad phiHatPrev JHatPrev m i) = phiHatPrev i :=
  discScalarMoment_p1 quad (phiHatPrev i) (JHatPrev i)

/-- The discrete first angular moment of `p1FSM` recovers $\hat{J}_i$. -/
theorem discCurrentMoment_p1FSM {M I : ℕ} (quad : AngularQuadrature M)
    (phiHatPrev JHatPrev : Fin I → ℝ) (i : Fin I) :
    discCurrentMoment quad (fun m ↦ p1FSM quad phiHatPrev JHatPrev m i) = JHatPrev i :=
  discCurrentMoment_p1 quad (phiHatPrev i) (JHatPrev i)

/-- The discrete second-moment closure factor of `p1FSM` vanishes identically. -/
theorem discSecondMomentFactor_p1FSM {M I : ℕ} (quad : AngularQuadrature M)
    (phiHatPrev JHatPrev : Fin I → ℝ) (i : Fin I) :
    discSecondMomentFactor quad (fun m ↦ p1FSM quad phiHatPrev JHatPrev m i) = 0 :=
  discSecondMomentFactor_p1 quad (phiHatPrev i) (JHatPrev i)

/-- Uniform angle-independent bound $|\hat{\psi}_{m,i}^{P_1}| \le \frac{1}{2}(|\hat{\phi}_i| +
3|\hat{J}_i|)$. -/
theorem abs_p1FSM_le {M I : ℕ} (quad : AngularQuadrature M)
    (phiHatPrev JHatPrev : Fin I → ℝ) (m : Fin M) (i : Fin I) :
    |p1FSM quad phiHatPrev JHatPrev m i| ≤ (1 / 2) * (|phiHatPrev i| + 3 * |JHatPrev i|) := by
  have hμ : |quad.ordinate m| ≤ 1 := abs_le.mpr (quad.ordinate_mem_Icc m)
  rw [p1FSM_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; gcongr
  calc |phiHatPrev i + 3 * quad.ordinate m * JHatPrev i|
      ≤ |phiHatPrev i| + |3 * quad.ordinate m * JHatPrev i| := abs_add_le _ _
    _ = |phiHatPrev i| + 3 * |quad.ordinate m| * |JHatPrev i| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ |phiHatPrev i| + 3 * 1 * |JHatPrev i| := by gcongr
    _ = |phiHatPrev i| + 3 * |JHatPrev i| := by ring

/-- Limitation witness for `p1FSM` on `doubleS4Quadrature`: $u_m = 3\mu_m^2 - 1$ has zero discrete
scalar-flux and current moments (`p1FSM = 0`), yet $u$ is not identically zero. -/
theorem exists_anisotropic_p1FSM_ne {I : ℕ} (i : Fin I) :
    let u : Fin 8 → ℝ := fun m ↦ 3 * (doubleS4Quadrature.ordinate m) ^ 2 - 1
    discScalarMoment doubleS4Quadrature u = 0 ∧ discCurrentMoment doubleS4Quadrature u = 0 ∧
      (∀ m : Fin 8, p1FSM doubleS4Quadrature 0 0 m i = 0) ∧ ∃ m : Fin 8, u m ≠ 0 := by
  intro u; refine ⟨?_, ?_, fun m ↦ by simp [p1FSM_apply], ?_⟩
  · simp only [discScalarMoment_apply, u]
    have hexp : ∀ m : Fin 8,
        doubleS4Quadrature.weight m * (3 * (doubleS4Quadrature.ordinate m) ^ 2 - 1) =
          3 * (doubleS4Quadrature.weight m * (doubleS4Quadrature.ordinate m) ^ 2) -
            doubleS4Quadrature.weight m := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum,
      doubleS4Quadrature.sum_weight_mul_ordinate_sq, doubleS4Quadrature.sum_weight]; norm_num
  · simp only [discCurrentMoment_apply, u]
    have hexp : ∀ m : Fin 8,
        doubleS4Quadrature.weight m * doubleS4Quadrature.ordinate m *
            (3 * (doubleS4Quadrature.ordinate m) ^ 2 - 1) =
          3 * (doubleS4Quadrature.weight m * (doubleS4Quadrature.ordinate m) ^ 3) -
            doubleS4Quadrature.weight m * doubleS4Quadrature.ordinate m := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum,
      doubleS4Quadrature.sum_weight_mul_ordinate_cube,
      doubleS4Quadrature.sum_weight_mul_ordinate]; norm_num
  · by_contra hno; push Not at hno
    have hmono : StrictMono doubleS4Quadrature.ordinate := by
      rw [doubleS4Quadrature_def]; exact strictMono_ordinate_doubleGaussLegendre 3 (by omega)
    have h01 : (doubleS4Quadrature.ordinate 0 + doubleS4Quadrature.ordinate 1) *
        (doubleS4Quadrature.ordinate 0 - doubleS4Quadrature.ordinate 1) = 0 := by
      linarith [hno 0, hno 1]
    have h12 : (doubleS4Quadrature.ordinate 1 + doubleS4Quadrature.ordinate 2) *
        (doubleS4Quadrature.ordinate 1 - doubleS4Quadrature.ordinate 2) = 0 := by
      linarith [hno 1, hno 2]
    have hlt01 : doubleS4Quadrature.ordinate 0 < doubleS4Quadrature.ordinate 1 :=
      hmono (by decide : (0 : Fin 8) < 1)
    have hlt12 : doubleS4Quadrature.ordinate 1 < doubleS4Quadrature.ordinate 2 :=
      hmono (by decide : (1 : Fin 8) < 2)
    linarith [(mul_eq_zero.mp h01).resolve_right (sub_ne_zero.mpr hlt01.ne),
      (mul_eq_zero.mp h12).resolve_right (sub_ne_zero.mpr hlt12.ne)]

/-! ### Section 4.2: FSM slope reconstruction and `minmod` slope limiting (SR-SL) -/

/-- Extended cell-average stencil $\tilde{\psi}_{m,k}$ (`k : Fin (I + 2)`) with upwind-aware ghost
boundary entries at $k = 0$ and $k = I + 1$. -/
noncomputable def extCellAvg {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ)
    (m : Fin M) (k : Fin (I + 2)) : ℝ :=
  if hI : 0 < I then
    if _ : k.val = 0 then if 0 < quad.ordinate m then inflowLeft m else psiBar m ⟨0, hI⟩
    else if _ : k.val ≤ I then psiBar m ⟨k.val - 1, by omega⟩
    else if 0 < quad.ordinate m then psiBar m ⟨I - 1, by omega⟩ else inflowRight m
  else 0
theorem extCellAvg_def {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) :
    extCellAvg quad inflowLeft inflowRight psiBar = fun m k ↦
      if hI : 0 < I then
        if _ : k.val = 0 then if 0 < quad.ordinate m then inflowLeft m else psiBar m ⟨0, hI⟩
        else if _ : k.val ≤ I then psiBar m ⟨k.val - 1, by omega⟩
        else if 0 < quad.ordinate m then psiBar m ⟨I - 1, by omega⟩ else inflowRight m
      else 0 := rfl
@[grind =] theorem extCellAvg_apply {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ)
    (m : Fin M) (k : Fin (I + 2)) :
    extCellAvg quad inflowLeft inflowRight psiBar m k =
      if hI : 0 < I then
        if _ : k.val = 0 then if 0 < quad.ordinate m then inflowLeft m else psiBar m ⟨0, hI⟩
        else if _ : k.val ≤ I then psiBar m ⟨k.val - 1, by omega⟩
        else if 0 < quad.ordinate m then psiBar m ⟨I - 1, by omega⟩ else inflowRight m
      else 0 := rfl

/-- Left ghost entry ($k = 0$) of `extCellAvg` when $I > 0$. -/
theorem extCellAvg_zero {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (hI : 0 < I) :
    extCellAvg quad inflowLeft inflowRight psiBar m ⟨0, by omega⟩ =
      if 0 < quad.ordinate m then inflowLeft m else psiBar m ⟨0, hI⟩ := by
  simp [extCellAvg_apply, hI]

/-- Interior shift identity: `extCellAvg` at index $i + 1$ equals $\bar{\psi}_{m,i}$. -/
@[simp, grind =] theorem extCellAvg_succ {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 1, by omega⟩ = psiBar m i := by
  have hI : 0 < I := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hle : i.val + 1 ≤ I := by omega
  simp [extCellAvg_apply, hI, hle]

/-- Right ghost entry ($k = I + 1$) of `extCellAvg` when $I > 0$. -/
theorem extCellAvg_last {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (hI : 0 < I) :
    extCellAvg quad inflowLeft inflowRight psiBar m ⟨I + 1, by omega⟩ =
      if 0 < quad.ordinate m then psiBar m ⟨I - 1, by omega⟩ else inflowRight m := by
  have hnotle : ¬ (I + 1 ≤ I) := by omega
  simp [extCellAvg_apply, hI, hnotle]

/-- Left entry `extCellAvg ... ⟨i.val, _⟩` evaluated at an interior cell $i > 0$. -/
theorem extCellAvg_cast_of_pos {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ)
    (m : Fin M) (i : Fin I) (hi : 0 < i.val) :
    extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩ =
      psiBar m ⟨i.val - 1, by omega⟩ := by
  have hI : 0 < I := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hne : i.val ≠ 0 := by omega
  have hle : i.val ≤ I := by omega
  simp [extCellAvg_apply, hI, hne, hle]

/-- Right entry `extCellAvg ... ⟨i.val + 2, _⟩` evaluated when $i + 1 < I$. -/
theorem extCellAvg_add_two_of_lt {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ)
    (m : Fin M) (i : Fin I) (hi : i.val + 1 < I) :
    extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩ =
      psiBar m ⟨i.val + 1, hi⟩ := by
  have hI : 0 < I := by omega
  have hle : i.val + 2 ≤ I := by omega
  simp [extCellAvg_apply, hI, hle]

/-- Reconstructed approximate left-edge corner angular flux $\psi_{L,m,i}^{\star\star,n-1}$. -/
noncomputable def srCornerLeft {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) : ℝ :=
  if hi : 0 < i.val then (1 / 2) * (psiBar m i + psiBar m ⟨i.val - 1, by omega⟩)
  else if 0 < quad.ordinate m then (1 / 2) * (psiBar m i + inflowLeft m) else psiBar m i
theorem srCornerLeft_def {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) :
    srCornerLeft quad inflowLeft psiBar = fun m i ↦
      if hi : 0 < i.val then (1 / 2) * (psiBar m i + psiBar m ⟨i.val - 1, by omega⟩)
      else if 0 < quad.ordinate m then (1 / 2) * (psiBar m i + inflowLeft m)
      else psiBar m i := rfl
@[simp, grind =] theorem srCornerLeft_apply {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srCornerLeft quad inflowLeft psiBar m i =
      if hi : 0 < i.val then (1 / 2) * (psiBar m i + psiBar m ⟨i.val - 1, by omega⟩)
      else if 0 < quad.ordinate m then (1 / 2) * (psiBar m i + inflowLeft m)
      else psiBar m i := rfl

/-- Reconstructed approximate right-edge corner angular flux $\psi_{R,m,i}^{\star\star,n-1}$. -/
noncomputable def srCornerRight {M I : ℕ} (quad : AngularQuadrature M)
    (inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) : ℝ :=
  if hi : i.val + 1 < I then (1 / 2) * (psiBar m ⟨i.val + 1, hi⟩ + psiBar m i)
  else if 0 < quad.ordinate m then psiBar m i else (1 / 2) * (psiBar m i + inflowRight m)
theorem srCornerRight_def {M I : ℕ} (quad : AngularQuadrature M)
    (inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) :
    srCornerRight quad inflowRight psiBar = fun m i ↦
      if hi : i.val + 1 < I then (1 / 2) * (psiBar m ⟨i.val + 1, hi⟩ + psiBar m i)
      else if 0 < quad.ordinate m then psiBar m i
      else (1 / 2) * (psiBar m i + inflowRight m) := rfl
@[simp, grind =] theorem srCornerRight_apply {M I : ℕ} (quad : AngularQuadrature M)
    (inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srCornerRight quad inflowRight psiBar m i =
      if hi : i.val + 1 < I then (1 / 2) * (psiBar m ⟨i.val + 1, hi⟩ + psiBar m i)
      else if 0 < quad.ordinate m then psiBar m i
      else (1 / 2) * (psiBar m i + inflowRight m) := rfl

/-- Uniform ghost-stencil representation of `srCornerLeft`. -/
theorem srCornerLeft_eq_extCellAvg {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srCornerLeft quad inflowLeft psiBar m i =
      (1 / 2) * (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 1, by omega⟩ +
        extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩) := by
  have hI : 0 < I := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [extCellAvg_succ, srCornerLeft_apply]; split_ifs with hi hμ
  · rw [extCellAvg_cast_of_pos _ _ _ _ _ _ hi]
  · have hidx : (⟨i.val, by omega⟩ : Fin (I + 2)) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx, extCellAvg_zero _ _ _ _ _ hI, ite_eq_left hμ]
  · have hi0 : i = ⟨0, hI⟩ := Fin.ext (by simp; omega)
    have hidx : (⟨i.val, by omega⟩ : Fin (I + 2)) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx, extCellAvg_zero _ _ _ _ _ hI, ite_eq_right hμ, ← hi0]; ring

/-- Uniform ghost-stencil representation of `srCornerRight`. -/
theorem srCornerRight_eq_extCellAvg {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srCornerRight quad inflowRight psiBar m i =
      (1 / 2) * (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩ +
        extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 1, by omega⟩) := by
  have hI : 0 < I := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hilt : i.val < I := i.isLt
  rw [extCellAvg_succ, srCornerRight_apply]; split_ifs with hi hμ
  · rw [extCellAvg_add_two_of_lt _ _ _ _ _ _ hi]
  · have hiI : i = ⟨I - 1, by omega⟩ := Fin.ext (by simp; omega)
    have hidx : (⟨i.val + 2, by omega⟩ : Fin (I + 2)) = ⟨I + 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hidx, extCellAvg_last _ _ _ _ _ hI, ite_eq_left hμ, ← hiI]; ring
  · have hidx : (⟨i.val + 2, by omega⟩ : Fin (I + 2)) = ⟨I + 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hidx, extCellAvg_last _ _ _ _ _ hI, ite_eq_right hμ]; ring

/-- Unlimited reconstructed FSM
$\hat{\psi}_{m,i}^{\star\star,n-1} =
\frac{1}{2}(\psi_{R,m,i}^{\star\star,n-1} - \psi_{L,m,i}^{\star\star,n-1})$. -/
noncomputable def srUnlimitedFSM {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) : ℝ :=
  (1 / 2) * (srCornerRight quad inflowRight psiBar m i - srCornerLeft quad inflowLeft psiBar m i)
theorem srUnlimitedFSM_def {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) :
    srUnlimitedFSM quad inflowLeft inflowRight psiBar = fun m i ↦
      (1 / 2) * (srCornerRight quad inflowRight psiBar m i -
        srCornerLeft quad inflowLeft psiBar m i) := rfl
@[simp, grind =] theorem srUnlimitedFSM_apply {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srUnlimitedFSM quad inflowLeft inflowRight psiBar m i =
      (1 / 2) * (srCornerRight quad inflowRight psiBar m i -
        srCornerLeft quad inflowLeft psiBar m i) := rfl

/-- Uniform ghost-stencil central-difference formula for `srUnlimitedFSM`. -/
theorem srUnlimitedFSM_eq_extCellAvg {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srUnlimitedFSM quad inflowLeft inflowRight psiBar m i =
      (1 / 4) * (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩ -
        extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩) := by
  rw [srUnlimitedFSM_apply, srCornerRight_eq_extCellAvg quad inflowLeft inflowRight,
    srCornerLeft_eq_extCellAvg quad inflowLeft inflowRight]; ring

/-- Interior-cell formula for `srUnlimitedFSM`: equals
$\frac{1}{4}(\bar{\psi}_{m,i+1}^{n-1} - \bar{\psi}_{m,i-1}^{n-1})$ for $0 < i$ and $i + 1 < I$. -/
theorem srUnlimitedFSM_interior {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ)
    (m : Fin M) (i : Fin I) (hi0 : 0 < i.val) (hi1 : i.val + 1 < I) :
    srUnlimitedFSM quad inflowLeft inflowRight psiBar m i =
      (1 / 4) * (psiBar m ⟨i.val + 1, hi1⟩ - psiBar m ⟨i.val - 1, by omega⟩) := by
  rw [srUnlimitedFSM_eq_extCellAvg, extCellAvg_add_two_of_lt _ _ _ _ _ _ hi1,
    extCellAvg_cast_of_pos _ _ _ _ _ _ hi0]

/-- Left boundary-cell formula for `srUnlimitedFSM` at cell $0$ when $I \ge 2$. -/
theorem srUnlimitedFSM_left_boundary {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (hI : 2 ≤ I) :
    srUnlimitedFSM quad inflowLeft inflowRight psiBar m ⟨0, by omega⟩ =
      if 0 < quad.ordinate m then (1 / 4) * (psiBar m ⟨1, by omega⟩ - inflowLeft m)
      else (1 / 4) * (psiBar m ⟨1, by omega⟩ - psiBar m ⟨0, by omega⟩) := by
  rw [srUnlimitedFSM_eq_extCellAvg,
    extCellAvg_add_two_of_lt _ _ _ _ _ ⟨0, by omega⟩ (by simp; omega),
    extCellAvg_zero _ _ _ _ _ (by omega)]
  split_ifs <;> rfl

/-- Right boundary-cell formula for `srUnlimitedFSM` at cell $I - 1$ when $I \ge 2$. -/
theorem srUnlimitedFSM_right_boundary {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (hI : 2 ≤ I) :
    srUnlimitedFSM quad inflowLeft inflowRight psiBar m ⟨I - 1, by omega⟩ =
      if 0 < quad.ordinate m then
        (1 / 4) * (psiBar m ⟨I - 1, by omega⟩ - psiBar m ⟨I - 2, by omega⟩)
      else (1 / 4) * (inflowRight m - psiBar m ⟨I - 2, by omega⟩) := by
  rw [srUnlimitedFSM_eq_extCellAvg]
  have hlast : (⟨(⟨I - 1, by omega⟩ : Fin I).val + 2, by omega⟩ : Fin (I + 2)) =
      ⟨I + 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [hlast, extCellAvg_last _ _ _ _ _ (by omega),
    extCellAvg_cast_of_pos _ _ _ _ _ ⟨I - 1, by omega⟩ (by simp; omega)]
  have hidx : (⟨(⟨I - 1, by omega⟩ : Fin I).val - 1, by omega⟩ : Fin I) = ⟨I - 2, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [hidx]; split_ifs <;> rfl

/-- Sign-based three-argument `minmod` formula $\mathrm{sign}(f_1)\min(|f_1|, |f_2|, |f_3|)$ when
all three signs agree and $0$ otherwise. -/
noncomputable def paperMinmod3 (f₁ f₂ f₃ : ℝ) : ℝ :=
  if Real.sign f₁ = Real.sign f₂ ∧ Real.sign f₂ = Real.sign f₃ then
    Real.sign f₁ * min |f₁| (min |f₂| |f₃|)
  else 0
theorem paperMinmod3_def (f₁ f₂ f₃ : ℝ) :
    paperMinmod3 f₁ f₂ f₃ =
      if Real.sign f₁ = Real.sign f₂ ∧ Real.sign f₂ = Real.sign f₃ then
        Real.sign f₁ * min |f₁| (min |f₂| |f₃|)
      else 0 := rfl
@[simp, grind =] theorem paperMinmod3_apply (f₁ f₂ f₃ : ℝ) :
    paperMinmod3 f₁ f₂ f₃ =
      if Real.sign f₁ = Real.sign f₂ ∧ Real.sign f₂ = Real.sign f₃ then
        Real.sign f₁ * min |f₁| (min |f₂| |f₃|)
      else 0 := rfl

/-- Exact equivalence between `paperMinmod3` and `NumericalAnalysis.FiniteVolume.minmod3` across
all real triples $(f_1, f_2, f_3) \in \mathbb{R}^3$ (including zero and mixed-sign cases). -/
theorem paperMinmod3_eq_minmod3 (f₁ f₂ f₃ : ℝ) :
    paperMinmod3 f₁ f₂ f₃ = NumericalAnalysis.FiniteVolume.minmod3 f₁ f₂ f₃ := by
  rw [paperMinmod3_apply, NumericalAnalysis.FiniteVolume.minmod3_eq_ite]
  have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases lt_trichotomy f₁ 0 with hf₁ | rfl | hf₁
  · have hs₁ : Real.sign f₁ = -1 := Real.sign_of_neg hf₁
    rcases lt_trichotomy f₂ 0 with hf₂ | rfl | hf₂
    · have hs₂ : Real.sign f₂ = -1 := Real.sign_of_neg hf₂
      rcases lt_trichotomy f₃ 0 with hf₃ | rfl | hf₃
      · have hs₃ : Real.sign f₃ = -1 := Real.sign_of_neg hf₃
        simp only [hs₁, hs₂, hs₃, and_self, ↓reduceIte, not_lt.mpr hf₁.le, false_and, hf₁, hf₂,
          hf₃, abs_of_neg hf₁, abs_of_neg hf₂, abs_of_neg hf₃, neg_one_mul]
        have hmin1 : min (-f₂) (-f₃) = -max f₂ f₃ := by
          rcases le_total f₂ f₃ with h | h
          · rw [min_eq_right (neg_le_neg h), max_eq_right h]
          · rw [min_eq_left (neg_le_neg h), max_eq_left h]
        rw [hmin1]
        rcases le_total f₁ (max f₂ f₃) with h | h
        · rw [min_eq_right (neg_le_neg h), max_eq_right h, neg_neg]
        · rw [min_eq_left (neg_le_neg h), max_eq_left h, neg_neg]
      · simp [hs₁, hs₂, not_lt.mpr hf₁.le]
      · simp [hs₁, hs₂, Real.sign_of_pos hf₃, h1ne, not_lt.mpr hf₁.le, not_lt.mpr hf₃.le]
    · simp [hs₁, not_lt.mpr hf₁.le]
    · simp [hs₁, Real.sign_of_pos hf₂, h1ne, not_lt.mpr hf₁.le, not_lt.mpr hf₂.le]
  · simp
  · have hs₁ : Real.sign f₁ = 1 := Real.sign_of_pos hf₁
    rcases lt_trichotomy f₂ 0 with hf₂ | rfl | hf₂
    · simp [hs₁, Real.sign_of_neg hf₂, h1ne.symm, not_lt.mpr hf₂.le, not_lt.mpr hf₁.le]
    · simp [hs₁]
    · have hs₂ : Real.sign f₂ = 1 := Real.sign_of_pos hf₂
      rcases lt_trichotomy f₃ 0 with hf₃ | rfl | hf₃
      · simp [hs₁, hs₂, Real.sign_of_neg hf₃, h1ne.symm, not_lt.mpr hf₃.le, not_lt.mpr hf₁.le]
      · simp [hs₁, hs₂]
      · simp [hs₁, hs₂, Real.sign_of_pos hf₃, hf₁, hf₂, hf₃, abs_of_pos hf₁, abs_of_pos hf₂,
          abs_of_pos hf₃]

/-- Left cell-average half-difference $\frac{1}{2}(\tilde{\psi}_{m,i+1} - \tilde{\psi}_{m,i})$. -/
noncomputable def srLeftDiff {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) : ℝ :=
  (1 / 2) * (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 1, by omega⟩ -
    extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩)
theorem srLeftDiff_def {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) :
    srLeftDiff quad inflowLeft inflowRight psiBar = fun m i ↦
      (1 / 2) * (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 1, by omega⟩ -
        extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩) := rfl
@[simp, grind =] theorem srLeftDiff_apply {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srLeftDiff quad inflowLeft inflowRight psiBar m i =
      (1 / 2) * (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 1, by omega⟩ -
        extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩) := rfl

/-- Right cell-average half-difference $\frac{1}{2}(\tilde{\psi}_{m,i+2} - \tilde{\psi}_{m,i+1})$.
-/
noncomputable def srRightDiff {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) : ℝ :=
  (1 / 2) * (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩ -
    extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 1, by omega⟩)
theorem srRightDiff_def {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) :
    srRightDiff quad inflowLeft inflowRight psiBar = fun m i ↦
      (1 / 2) * (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩ -
        extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 1, by omega⟩) := rfl
@[simp, grind =] theorem srRightDiff_apply {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srRightDiff quad inflowLeft inflowRight psiBar m i =
      (1 / 2) * (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩ -
        extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 1, by omega⟩) := rfl

/-- Interior evaluation of `srLeftDiff`: equals $\frac{1}{2}(\bar{\psi}_{m,i} -
\bar{\psi}_{m,i-1})$ for $i > 0$. -/
theorem srLeftDiff_interior {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ)
    (m : Fin M) (i : Fin I) (hi : 0 < i.val) :
    srLeftDiff quad inflowLeft inflowRight psiBar m i =
      (1 / 2) * (psiBar m i - psiBar m ⟨i.val - 1, by omega⟩) := by
  rw [srLeftDiff_apply, extCellAvg_succ, extCellAvg_cast_of_pos _ _ _ _ _ _ hi]

/-- Interior evaluation of `srRightDiff`: equals $\frac{1}{2}(\bar{\psi}_{m,i+1} -
\bar{\psi}_{m,i})$ for $i + 1 < I$. -/
theorem srRightDiff_interior {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ)
    (m : Fin M) (i : Fin I) (hi : i.val + 1 < I) :
    srRightDiff quad inflowLeft inflowRight psiBar m i =
      (1 / 2) * (psiBar m ⟨i.val + 1, hi⟩ - psiBar m i) := by
  rw [srRightDiff_apply, extCellAvg_add_two_of_lt _ _ _ _ _ _ hi, extCellAvg_succ]

/-- `srUnlimitedFSM` is the arithmetic mean of `srLeftDiff` and `srRightDiff` in every cell. -/
theorem srUnlimitedFSM_eq_avg_diffs {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srUnlimitedFSM quad inflowLeft inflowRight psiBar m i =
      (srLeftDiff quad inflowLeft inflowRight psiBar m i +
        srRightDiff quad inflowLeft inflowRight psiBar m i) / 2 := by
  rw [srUnlimitedFSM_eq_extCellAvg, srLeftDiff_apply, srRightDiff_apply]; ring

/-- Slope-reconstructed, slope-limited (SR-SL) FSM approximation $\hat{\psi}_{m,i}^{\star,n-1}$. -/
noncomputable def srSlFSM {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) : ℝ :=
  NumericalAnalysis.FiniteVolume.minmod3
    (srUnlimitedFSM quad inflowLeft inflowRight psiBar m i)
    (srLeftDiff quad inflowLeft inflowRight psiBar m i)
    (srRightDiff quad inflowLeft inflowRight psiBar m i)
theorem srSlFSM_def {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) :
    srSlFSM quad inflowLeft inflowRight psiBar = fun m i ↦ NumericalAnalysis.FiniteVolume.minmod3
      (srUnlimitedFSM quad inflowLeft inflowRight psiBar m i)
      (srLeftDiff quad inflowLeft inflowRight psiBar m i)
      (srRightDiff quad inflowLeft inflowRight psiBar m i) := rfl
@[simp, grind =] theorem srSlFSM_apply {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srSlFSM quad inflowLeft inflowRight psiBar m i = NumericalAnalysis.FiniteVolume.minmod3
      (srUnlimitedFSM quad inflowLeft inflowRight psiBar m i)
      (srLeftDiff quad inflowLeft inflowRight psiBar m i)
      (srRightDiff quad inflowLeft inflowRight psiBar m i) := rfl

/-- Formulation of `srSlFSM` directly in terms of `paperMinmod3`. -/
theorem srSlFSM_eq_paperMinmod3 {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srSlFSM quad inflowLeft inflowRight psiBar m i =
      paperMinmod3 (srUnlimitedFSM quad inflowLeft inflowRight psiBar m i)
        (srLeftDiff quad inflowLeft inflowRight psiBar m i)
        (srRightDiff quad inflowLeft inflowRight psiBar m i) := by
  rw [paperMinmod3_eq_minmod3, srSlFSM_apply]

/-- Interior-cell formula for `srSlFSM` ($0 < i$, $i + 1 < I$). -/
theorem srSlFSM_interior {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ)
    (m : Fin M) (i : Fin I) (hi0 : 0 < i.val) (hi1 : i.val + 1 < I) :
    srSlFSM quad inflowLeft inflowRight psiBar m i = NumericalAnalysis.FiniteVolume.minmod3
      (srUnlimitedFSM quad inflowLeft inflowRight psiBar m i)
      ((1 / 2) * (psiBar m i - psiBar m ⟨i.val - 1, by omega⟩))
      ((1 / 2) * (psiBar m ⟨i.val + 1, hi1⟩ - psiBar m i)) := by
  rw [srSlFSM_apply, srLeftDiff_interior _ _ _ _ _ _ hi0, srRightDiff_interior _ _ _ _ _ _ hi1]

/-- Left boundary-cell formula for `srSlFSM` at cell $0$ when $I \ge 2$. -/
theorem srSlFSM_left_boundary {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (hI : 2 ≤ I) :
    srSlFSM quad inflowLeft inflowRight psiBar m ⟨0, by omega⟩ =
      NumericalAnalysis.FiniteVolume.minmod3
        (srUnlimitedFSM quad inflowLeft inflowRight psiBar m ⟨0, by omega⟩)
        (if 0 < quad.ordinate m then (1 / 2) * (psiBar m ⟨0, by omega⟩ - inflowLeft m) else 0)
        ((1 / 2) * (psiBar m ⟨1, by omega⟩ - psiBar m ⟨0, by omega⟩)) := by
  rw [srSlFSM_apply, srLeftDiff_apply,
    srRightDiff_interior _ _ _ _ _ ⟨0, by omega⟩ (by simp; omega),
    extCellAvg_succ, extCellAvg_zero _ _ _ _ _ (by omega)]
  split_ifs <;> ring

/-- Right boundary-cell formula for `srSlFSM` at cell $I - 1$ when $I \ge 2$. -/
theorem srSlFSM_right_boundary {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (hI : 2 ≤ I) :
    srSlFSM quad inflowLeft inflowRight psiBar m ⟨I - 1, by omega⟩ =
      NumericalAnalysis.FiniteVolume.minmod3
        (srUnlimitedFSM quad inflowLeft inflowRight psiBar m ⟨I - 1, by omega⟩)
        ((1 / 2) * (psiBar m ⟨I - 1, by omega⟩ - psiBar m ⟨I - 2, by omega⟩))
        (if 0 < quad.ordinate m then 0
          else (1 / 2) * (inflowRight m - psiBar m ⟨I - 1, by omega⟩)) := by
  rw [srSlFSM_apply, srLeftDiff_interior _ _ _ _ _ ⟨I - 1, by omega⟩ (by simp; omega),
    srRightDiff_apply, extCellAvg_succ]
  have hidx : (⟨(⟨I - 1, by omega⟩ : Fin I).val - 1, by omega⟩ : Fin I) = ⟨I - 2, by omega⟩ :=
    Fin.ext (by simp; omega)
  have hlast : (⟨(⟨I - 1, by omega⟩ : Fin I).val + 2, by omega⟩ : Fin (I + 2)) =
      ⟨I + 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [hidx, hlast, extCellAvg_last _ _ _ _ _ (by omega)]
  split_ifs <;> ring

private theorem minmod3_avg_first (b c : ℝ) :
    NumericalAnalysis.FiniteVolume.minmod3 ((b + c) / 2) b c =
      NumericalAnalysis.FiniteVolume.minmod b c := by
  rw [NumericalAnalysis.FiniteVolume.minmod3_eq_ite, NumericalAnalysis.FiniteVolume.minmod_def]
  by_cases hp : 0 < b ∧ 0 < c
  · have hp3 : 0 < (b + c) / 2 ∧ 0 < b ∧ 0 < c := ⟨by linarith [hp.1, hp.2], hp.1, hp.2⟩
    rw [ite_eq_left hp3, ite_eq_left hp]
    exact min_eq_right (by rcases le_total b c with h | h <;> simp [h] <;> linarith)
  · rw [ite_eq_right (fun h ↦ hp h.2), ite_eq_right hp]
    by_cases hn : b < 0 ∧ c < 0
    · have hn3 : (b + c) / 2 < 0 ∧ b < 0 ∧ c < 0 := ⟨by linarith [hn.1, hn.2], hn.1, hn.2⟩
      rw [ite_eq_left hn3, ite_eq_left hn]
      exact max_eq_right (by rcases le_total b c with h | h <;> simp [h] <;> linarith)
    · rw [ite_eq_right (fun h ↦ hn h.2), ite_eq_right hn]

/-- Reduction of `srSlFSM` to `minmod` on `srLeftDiff` and `srRightDiff`. -/
theorem srSlFSM_eq_minmod {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    srSlFSM quad inflowLeft inflowRight psiBar m i = NumericalAnalysis.FiniteVolume.minmod
      (srLeftDiff quad inflowLeft inflowRight psiBar m i)
      (srRightDiff quad inflowLeft inflowRight psiBar m i) := by
  rw [srSlFSM_apply, srUnlimitedFSM_eq_avg_diffs, minmod3_avg_first]

/-- Constant-profile exactness of `srUnlimitedFSM`. -/
theorem srUnlimitedFSM_const {M I : ℕ} (quad : AngularQuadrature M) (c : Fin M → ℝ)
    (m : Fin M) (i : Fin I) : srUnlimitedFSM quad c c (fun m' _ ↦ c m') m i = 0 := by
  have hext : ∀ k : Fin (I + 2), extCellAvg quad c c (fun m' _ ↦ c m') m k = c m := fun k ↦ by
    have hI : 0 < I := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    simp only [extCellAvg_apply, hI, ↓reduceDIte]; split_ifs <;> rfl
  rw [srUnlimitedFSM_eq_extCellAvg, hext, hext, sub_self, mul_zero]

/-- Constant-profile exactness of `srSlFSM`. -/
theorem srSlFSM_const {M I : ℕ} (quad : AngularQuadrature M) (c : Fin M → ℝ)
    (m : Fin M) (i : Fin I) : srSlFSM quad c c (fun m' _ ↦ c m') m i = 0 := by
  rw [srSlFSM_apply, srUnlimitedFSM_const, NumericalAnalysis.FiniteVolume.minmod3_zero_left]

private theorem cellMid_succ_sub {I : ℕ} {mesh : SlabMesh I} {h : ℝ}
    (hunif : mesh.IsUniform h) (i : Fin I) (hi1 : i.val + 1 < I) :
    mesh.cellMid ⟨i.val + 1, hi1⟩ - mesh.cellMid i = h := by
  have hw_curr : mesh.cellRight i - mesh.cellLeft i = h := by
    rw [← SlabMesh.cellWidth_apply, hunif i]
  have hw_next : mesh.cellRight ⟨i.val + 1, hi1⟩ - mesh.cellLeft ⟨i.val + 1, hi1⟩ = h := by
    rw [← SlabMesh.cellWidth_apply, hunif ⟨i.val + 1, hi1⟩]
  have hadj : mesh.cellLeft ⟨i.val + 1, hi1⟩ = mesh.cellRight i := by
    simp only [SlabMesh.cellLeft_apply, SlabMesh.cellRight_apply]; congr 1
  rw [SlabMesh.cellMid_apply, SlabMesh.cellMid_apply]; linarith

private theorem cellMid_sub_pred {I : ℕ} {mesh : SlabMesh I} {h : ℝ}
    (hunif : mesh.IsUniform h) (i : Fin I) (hi0 : 0 < i.val) :
    mesh.cellMid i - mesh.cellMid ⟨i.val - 1, by omega⟩ = h := by
  let j : Fin I := ⟨i.val - 1, by omega⟩
  have hj1 : j.val + 1 < I := by dsimp only [j]; omega
  have heq : (⟨j.val + 1, hj1⟩ : Fin I) = i := Fin.ext (by dsimp only [j]; omega)
  have hstep := cellMid_succ_sub hunif j hj1
  rwa [heq] at hstep

/-- Exactness of `srUnlimitedFSM` on affine spatial profiles $f(x) = a + b x$ in every interior
cell of a uniform mesh `mesh.IsUniform h`. -/
theorem srUnlimitedFSM_affine_interior {M I : ℕ} {mesh : SlabMesh I} {h : ℝ}
    (hunif : mesh.IsUniform h) (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (a b : Fin M → ℝ)
    (m : Fin M) (i : Fin I) (hi0 : 0 < i.val) (hi1 : i.val + 1 < I) :
    srUnlimitedFSM quad inflowLeft inflowRight
        (fun m' j ↦ cellAvg mesh j (fun x ↦ a m' + b m' * x)) m i =
      cellFSM mesh i (fun x ↦ a m + b m * x) := by
  rw [srUnlimitedFSM_interior _ _ _ _ _ _ hi0 hi1, cellAvg_affine, cellAvg_affine, cellFSM_affine,
    hunif i]
  have hspan : mesh.cellMid ⟨i.val + 1, hi1⟩ - mesh.cellMid ⟨i.val - 1, by omega⟩ = 2 * h := by
    linarith [cellMid_succ_sub hunif i hi1, cellMid_sub_pred hunif i hi0]
  calc (1 / 4) * (a m + b m * mesh.cellMid ⟨i.val + 1, hi1⟩ -
        (a m + b m * mesh.cellMid ⟨i.val - 1, by omega⟩))
      = (1 / 4) * (b m * (mesh.cellMid ⟨i.val + 1, hi1⟩ -
          mesh.cellMid ⟨i.val - 1, by omega⟩)) := by ring
    _ = b m * h / 2 := by rw [hspan]; ring

/-- **Second-order affine exactness of `srSlFSM`**: on any uniform mesh `mesh.IsUniform h`, for
every affine spatial profile $f_m(x) = a_m + b_m x$ and every interior cell ($0 < i$, $i + 1 < I$),
the slope-limited SR-SL reconstruction recovers the exact `cellFSM` without clipping error. -/
theorem srSlFSM_affine_interior {M I : ℕ} {mesh : SlabMesh I} {h : ℝ}
    (hunif : mesh.IsUniform h) (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (a b : Fin M → ℝ)
    (m : Fin M) (i : Fin I) (hi0 : 0 < i.val) (hi1 : i.val + 1 < I) :
    srSlFSM quad inflowLeft inflowRight
        (fun m' j ↦ cellAvg mesh j (fun x ↦ a m' + b m' * x)) m i =
      cellFSM mesh i (fun x ↦ a m + b m * x) := by
  rw [srSlFSM_eq_minmod, srLeftDiff_interior _ _ _ _ _ _ hi0,
    srRightDiff_interior _ _ _ _ _ _ hi1, cellAvg_affine, cellAvg_affine, cellAvg_affine,
    cellFSM_affine, hunif i]
  have hL : (1 / 2) * (a m + b m * mesh.cellMid i -
      (a m + b m * mesh.cellMid ⟨i.val - 1, by omega⟩)) = b m * h / 2 := by
    calc (1 / 2) * (a m + b m * mesh.cellMid i -
          (a m + b m * mesh.cellMid ⟨i.val - 1, by omega⟩))
        = (1 / 2) * (b m * (mesh.cellMid i - mesh.cellMid ⟨i.val - 1, by omega⟩)) := by ring
      _ = b m * h / 2 := by rw [cellMid_sub_pred hunif i hi0]; ring
  have hR : (1 / 2) * (a m + b m * mesh.cellMid ⟨i.val + 1, hi1⟩ -
      (a m + b m * mesh.cellMid i)) = b m * h / 2 := by
    calc (1 / 2) * (a m + b m * mesh.cellMid ⟨i.val + 1, hi1⟩ - (a m + b m * mesh.cellMid i))
        = (1 / 2) * (b m * (mesh.cellMid ⟨i.val + 1, hi1⟩ - mesh.cellMid i)) := by ring
      _ = b m * h / 2 := by rw [cellMid_succ_sub hunif i hi1]; ring
  rw [hL, hR, NumericalAnalysis.FiniteVolume.minmod_self]

/-- Extremum clipping of `srSlFSM`: vanishes whenever `srLeftDiff * srRightDiff ≤ 0`. -/
theorem srSlFSM_eq_zero_of_extremum {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I)
    (hext : srLeftDiff quad inflowLeft inflowRight psiBar m i *
      srRightDiff quad inflowLeft inflowRight psiBar m i ≤ 0) :
    srSlFSM quad inflowLeft inflowRight psiBar m i = 0 := by
  rw [srSlFSM_eq_minmod]; exact NumericalAnalysis.FiniteVolume.minmod_eq_zero_of_mul_nonpos hext

/-- Interior extremum clipping of `srSlFSM`. -/
theorem srSlFSM_eq_zero_of_interior_extremum {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ)
    (m : Fin M) (i : Fin I) (hi0 : 0 < i.val) (hi1 : i.val + 1 < I)
    (hext : (psiBar m i - psiBar m ⟨i.val - 1, by omega⟩) *
      (psiBar m ⟨i.val + 1, hi1⟩ - psiBar m i) ≤ 0) :
    srSlFSM quad inflowLeft inflowRight psiBar m i = 0 := by
  apply srSlFSM_eq_zero_of_extremum
  rw [srLeftDiff_interior _ _ _ _ _ _ hi0, srRightDiff_interior _ _ _ _ _ _ hi1]; nlinarith

/-- Contraction bound on `srSlFSM` against the unlimited reconstruction and one-sided differences.
-/
theorem abs_srSlFSM_le_min {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    |srSlFSM quad inflowLeft inflowRight psiBar m i| ≤
      min |srUnlimitedFSM quad inflowLeft inflowRight psiBar m i|
        (min |srLeftDiff quad inflowLeft inflowRight psiBar m i|
          |srRightDiff quad inflowLeft inflowRight psiBar m i|) := by
  rw [srSlFSM_apply]; exact NumericalAnalysis.FiniteVolume.abs_minmod3_le _ _ _

/-- Uniform $L^\infty$ bound on `srSlFSM` in terms of `psiBar` and neighbor/ghost averages. -/
theorem abs_srSlFSM_le {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    |srSlFSM quad inflowLeft inflowRight psiBar m i| ≤
      (1 / 2) * (|psiBar m i| +
        min |extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩|
          |extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩|) := by
  rw [srSlFSM_eq_minmod]
  have hmin := NumericalAnalysis.FiniteVolume.abs_minmod_le_min
    (srLeftDiff quad inflowLeft inflowRight psiBar m i)
    (srRightDiff quad inflowLeft inflowRight psiBar m i)
  have hL : |srLeftDiff quad inflowLeft inflowRight psiBar m i| ≤
      (1 / 2) * (|psiBar m i| +
        |extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩|) := by
    rw [srLeftDiff_apply, extCellAvg_succ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr; exact abs_sub _ _
  have hR : |srRightDiff quad inflowLeft inflowRight psiBar m i| ≤
      (1 / 2) * (|psiBar m i| +
        |extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩|) := by
    rw [srRightDiff_apply, extCellAvg_succ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr
    exact (abs_sub _ _).trans_eq (add_comm _ _)
  refine hmin.trans ?_
  rcases le_total |extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩|
      |extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩| with hle | hle
  · rw [min_eq_left hle]; exact (min_le_left _ _).trans hL
  · rw [min_eq_right hle]; exact (min_le_right _ _).trans hR

/-- The left LD corner reconstructed by `srSlFSM` equals `musclLeftPlus` on the extended stencil. -/
theorem cornerLeft_srSlFSM_eq_musclLeftPlus {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    cornerLeft (psiBar m i) (srSlFSM quad inflowLeft inflowRight psiBar m i) =
      NumericalAnalysis.FiniteVolume.musclLeftPlus
        (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩) (psiBar m i)
        (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩) := by
  rw [cornerLeft_apply, srSlFSM_eq_minmod, srLeftDiff_apply, srRightDiff_apply, extCellAvg_succ,
    NumericalAnalysis.FiniteVolume.musclLeftPlus_def,
    ← NumericalAnalysis.FiniteVolume.minmod_mul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- The right LD corner reconstructed by `srSlFSM` equals `musclRightMinus` on the extended
stencil. -/
theorem cornerRight_srSlFSM_eq_musclRightMinus {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    cornerRight (psiBar m i) (srSlFSM quad inflowLeft inflowRight psiBar m i) =
      NumericalAnalysis.FiniteVolume.musclRightMinus
        (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩) (psiBar m i)
        (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩) := by
  rw [cornerRight_apply, srSlFSM_eq_minmod, srLeftDiff_apply, srRightDiff_apply, extCellAvg_succ,
    NumericalAnalysis.FiniteVolume.musclRightMinus_def,
    ← NumericalAnalysis.FiniteVolume.minmod_mul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- **Local maximum/minimum principle for the SR-SL left corner**. -/
theorem cornerLeft_srSlFSM_mem_Icc {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    cornerLeft (psiBar m i) (srSlFSM quad inflowLeft inflowRight psiBar m i) ∈
      Set.Icc (min (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩)
          (min (psiBar m i)
            (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩)))
        (max (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩)
          (max (psiBar m i)
            (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩))) := by
  rw [cornerLeft_srSlFSM_eq_musclLeftPlus, Set.mem_Icc]
  exact NumericalAnalysis.FiniteVolume.musclLeftPlus_mem_range _ _ _

/-- **Local maximum/minimum principle for the SR-SL right corner**. -/
theorem cornerRight_srSlFSM_mem_Icc {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    cornerRight (psiBar m i) (srSlFSM quad inflowLeft inflowRight psiBar m i) ∈
      Set.Icc (min (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩)
          (min (psiBar m i)
            (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩)))
        (max (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val, by omega⟩)
          (max (psiBar m i)
            (extCellAvg quad inflowLeft inflowRight psiBar m ⟨i.val + 2, by omega⟩))) := by
  rw [cornerRight_srSlFSM_eq_musclRightMinus, Set.mem_Icc]
  exact NumericalAnalysis.FiniteVolume.musclRightMinus_mem_range _ _ _

/-- Interior TVD bounds for `srSlFSM`: in every interior cell ($0 < i$, $i + 1 < I$), both
reconstructed corners lie in $[\min(\bar{\psi}_{i-1}, \bar{\psi}_i, \bar{\psi}_{i+1}),
\max(\bar{\psi}_{i-1}, \bar{\psi}_i, \bar{\psi}_{i+1})]$. -/
theorem corners_srSlFSM_interior_mem_Icc {M I : ℕ} (quad : AngularQuadrature M)
    (inflowLeft inflowRight : Fin M → ℝ) (psiBar : Fin M → Fin I → ℝ)
    (m : Fin M) (i : Fin I) (hi0 : 0 < i.val) (hi1 : i.val + 1 < I) :
    cornerLeft (psiBar m i) (srSlFSM quad inflowLeft inflowRight psiBar m i) ∈
      Set.Icc (min (psiBar m ⟨i.val - 1, by omega⟩) (min (psiBar m i) (psiBar m ⟨i.val + 1, hi1⟩)))
        (max (psiBar m ⟨i.val - 1, by omega⟩) (max (psiBar m i) (psiBar m ⟨i.val + 1, hi1⟩))) ∧
    cornerRight (psiBar m i) (srSlFSM quad inflowLeft inflowRight psiBar m i) ∈
      Set.Icc (min (psiBar m ⟨i.val - 1, by omega⟩) (min (psiBar m i) (psiBar m ⟨i.val + 1, hi1⟩)))
        (max (psiBar m ⟨i.val - 1, by omega⟩) (max (psiBar m i) (psiBar m ⟨i.val + 1, hi1⟩))) := by
  have hL := cornerLeft_srSlFSM_mem_Icc quad inflowLeft inflowRight psiBar m i
  have hR := cornerRight_srSlFSM_mem_Icc quad inflowLeft inflowRight psiBar m i
  rw [extCellAvg_cast_of_pos _ _ _ _ _ _ hi0, extCellAvg_add_two_of_lt _ _ _ _ _ _ hi1] at hL hR
  exact ⟨hL, hR⟩

private theorem extCellAvg_nonneg {M I : ℕ} (quad : AngularQuadrature M)
    {inflowLeft inflowRight : Fin M → ℝ} {psiBar : Fin M → Fin I → ℝ} {m : Fin M}
    (hinL : 0 ≤ inflowLeft m) (hinR : 0 ≤ inflowRight m) (hpsi : ∀ j, 0 ≤ psiBar m j)
    (k : Fin (I + 2)) : 0 ≤ extCellAvg quad inflowLeft inflowRight psiBar m k := by
  rw [extCellAvg_apply]; split_ifs <;> first | exact hinL | exact hinR | exact hpsi _ | exact le_rfl

/-- **Nonnegativity preservation of the SR-SL left corner**. -/
theorem cornerLeft_srSlFSM_nonneg {M I : ℕ} (quad : AngularQuadrature M)
    {inflowLeft inflowRight : Fin M → ℝ} {psiBar : Fin M → Fin I → ℝ} {m : Fin M}
    (hinL : 0 ≤ inflowLeft m) (hinR : 0 ≤ inflowRight m) (hpsi : ∀ j, 0 ≤ psiBar m j) (i : Fin I) :
    0 ≤ cornerLeft (psiBar m i) (srSlFSM quad inflowLeft inflowRight psiBar m i) := by
  rw [cornerLeft_srSlFSM_eq_musclLeftPlus]
  exact NumericalAnalysis.FiniteVolume.musclLeftPlus_nonneg
    (extCellAvg_nonneg quad hinL hinR hpsi _) (hpsi i) _

/-- **Nonnegativity preservation of the SR-SL right corner**. -/
theorem cornerRight_srSlFSM_nonneg {M I : ℕ} (quad : AngularQuadrature M)
    {inflowLeft inflowRight : Fin M → ℝ} {psiBar : Fin M → Fin I → ℝ} {m : Fin M}
    (hinL : 0 ≤ inflowLeft m) (hinR : 0 ≤ inflowRight m) (hpsi : ∀ j, 0 ≤ psiBar m j) (i : Fin I) :
    0 ≤ cornerRight (psiBar m i) (srSlFSM quad inflowLeft inflowRight psiBar m i) := by
  rw [cornerRight_srSlFSM_eq_musclRightMinus]
  exact NumericalAnalysis.FiniteVolume.musclRightMinus_nonneg _ (hpsi i)
    (extCellAvg_nonneg quad hinL hinR hpsi _)

/-! ### Section 4.3: Rate-of-change $\beta_{\bar{\phi}}$ and $\beta_{LR}$ FSM approximations -/

/-- Cell-average scalar-flux temporal rate-of-change factor $\beta_i^n = \bar{\phi}_i^{n-1} /
\bar{\phi}_i^n$. -/
noncomputable def betaPhiBarFactor {I : ℕ} (phiBarPrev phiBarCurr : Fin I → ℝ) (i : Fin I) : ℝ :=
  phiBarPrev i / phiBarCurr i
theorem betaPhiBarFactor_def {I : ℕ} (phiBarPrev phiBarCurr : Fin I → ℝ) :
    betaPhiBarFactor phiBarPrev phiBarCurr = fun i ↦ phiBarPrev i / phiBarCurr i := rfl
@[simp, grind =] theorem betaPhiBarFactor_apply {I : ℕ} (phiBarPrev phiBarCurr : Fin I → ℝ)
    (i : Fin I) : betaPhiBarFactor phiBarPrev phiBarCurr i = phiBarPrev i / phiBarCurr i := rfl

/-- The $\beta_{\bar{\phi}}$ FSM approximation $\hat{\psi}_{m,i}^{\star,n-1} = \beta_i^n
\hat{\psi}_{m,i}^n$. -/
noncomputable def betaPhiBarFSM {M I : ℕ} (phiBarPrev phiBarCurr : Fin I → ℝ)
    (psiHatCurr : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) : ℝ :=
  betaPhiBarFactor phiBarPrev phiBarCurr i * psiHatCurr m i
theorem betaPhiBarFSM_def {M I : ℕ} (phiBarPrev phiBarCurr : Fin I → ℝ)
    (psiHatCurr : Fin M → Fin I → ℝ) :
    betaPhiBarFSM phiBarPrev phiBarCurr psiHatCurr =
      fun m i ↦ betaPhiBarFactor phiBarPrev phiBarCurr i * psiHatCurr m i := rfl
@[simp, grind =] theorem betaPhiBarFSM_apply {M I : ℕ} (phiBarPrev phiBarCurr : Fin I → ℝ)
    (psiHatCurr : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    betaPhiBarFSM phiBarPrev phiBarCurr psiHatCurr m i =
      (phiBarPrev i / phiBarCurr i) * psiHatCurr m i := rfl

/-- Modified time-derivative term $(1 - \beta_i^n)\hat{\psi}_{m,i}^n$ under `betaPhiBarFSM`. -/
theorem sub_betaPhiBarFSM_eq {M I : ℕ} (phiBarPrev phiBarCurr : Fin I → ℝ)
    (psiHatCurr : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    psiHatCurr m i - betaPhiBarFSM phiBarPrev phiBarCurr psiHatCurr m i =
      (1 - betaPhiBarFactor phiBarPrev phiBarCurr i) * psiHatCurr m i := by
  rw [betaPhiBarFSM_apply, betaPhiBarFactor_apply]; ring

/-- Steady-state identity: $\bar{\phi}_i^{n-1} = \bar{\phi}_i^n \ne 0 \implies \beta_i^n = 1$. -/
theorem betaPhiBarFactor_steady {I : ℕ} {phiBarPrev phiBarCurr : Fin I → ℝ} {i : Fin I}
    (heq : phiBarPrev i = phiBarCurr i) (hne : phiBarCurr i ≠ 0) :
    betaPhiBarFactor phiBarPrev phiBarCurr i = 1 := by
  rw [betaPhiBarFactor_apply, heq, div_self hne]

/-- Steady-state exactness of `betaPhiBarFSM`. -/
theorem betaPhiBarFSM_steady {M I : ℕ} {phiBarPrev phiBarCurr : Fin I → ℝ}
    (psiHatCurr : Fin M → Fin I → ℝ) (m : Fin M) {i : Fin I}
    (heq : phiBarPrev i = phiBarCurr i) (hne : phiBarCurr i ≠ 0) :
    betaPhiBarFSM phiBarPrev phiBarCurr psiHatCurr m i = psiHatCurr m i := by
  rw [betaPhiBarFSM_apply, heq, div_self hne, one_mul]

/-- Right-corner scalar-flux temporal rate-of-change factor $\beta_{R,i}^n = \phi_{R,i}^{n-1} /
\phi_{R,i}^n$. -/
noncomputable def betaRightFactor {I : ℕ} (phiRPrev phiRCurr : Fin I → ℝ) (i : Fin I) : ℝ :=
  phiRPrev i / phiRCurr i
theorem betaRightFactor_def {I : ℕ} (phiRPrev phiRCurr : Fin I → ℝ) :
    betaRightFactor phiRPrev phiRCurr = fun i ↦ phiRPrev i / phiRCurr i := rfl
@[simp, grind =] theorem betaRightFactor_apply {I : ℕ} (phiRPrev phiRCurr : Fin I → ℝ)
    (i : Fin I) : betaRightFactor phiRPrev phiRCurr i = phiRPrev i / phiRCurr i := rfl

/-- Left-corner scalar-flux temporal rate-of-change factor $\beta_{L,i}^n = \phi_{L,i}^{n-1} /
\phi_{L,i}^n$. -/
noncomputable def betaLeftFactor {I : ℕ} (phiLPrev phiLCurr : Fin I → ℝ) (i : Fin I) : ℝ :=
  phiLPrev i / phiLCurr i
theorem betaLeftFactor_def {I : ℕ} (phiLPrev phiLCurr : Fin I → ℝ) :
    betaLeftFactor phiLPrev phiLCurr = fun i ↦ phiLPrev i / phiLCurr i := rfl
@[simp, grind =] theorem betaLeftFactor_apply {I : ℕ} (phiLPrev phiLCurr : Fin I → ℝ)
    (i : Fin I) : betaLeftFactor phiLPrev phiLCurr i = phiLPrev i / phiLCurr i := rfl

/-- The $\beta_{LR}$ FSM approximation $\hat{\psi}_{m,i}^{\star,n-1} = \frac{1}{2}(\beta_{R,i}^n
\psi_{R,m,i}^n - \beta_{L,i}^n \psi_{L,m,i}^n)$. -/
noncomputable def betaLRFSM {M I : ℕ} (phiLPrev phiLCurr phiRPrev phiRCurr : Fin I → ℝ)
    (psiBarCurr psiHatCurr : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) : ℝ :=
  (1 / 2) * (betaRightFactor phiRPrev phiRCurr i * cornerRight (psiBarCurr m i) (psiHatCurr m i) -
    betaLeftFactor phiLPrev phiLCurr i * cornerLeft (psiBarCurr m i) (psiHatCurr m i))
theorem betaLRFSM_def {M I : ℕ} (phiLPrev phiLCurr phiRPrev phiRCurr : Fin I → ℝ)
    (psiBarCurr psiHatCurr : Fin M → Fin I → ℝ) :
    betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBarCurr psiHatCurr = fun m i ↦ (1 / 2) *
      (betaRightFactor phiRPrev phiRCurr i * cornerRight (psiBarCurr m i) (psiHatCurr m i) -
        betaLeftFactor phiLPrev phiLCurr i * cornerLeft (psiBarCurr m i) (psiHatCurr m i)) := rfl
@[simp, grind =] theorem betaLRFSM_apply {M I : ℕ} (phiLPrev phiLCurr phiRPrev phiRCurr : Fin I → ℝ)
    (psiBarCurr psiHatCurr : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBarCurr psiHatCurr m i = (1 / 2) *
      (betaRightFactor phiRPrev phiRCurr i * cornerRight (psiBarCurr m i) (psiHatCurr m i) -
        betaLeftFactor phiLPrev phiLCurr i * cornerLeft (psiBarCurr m i) (psiHatCurr m i)) := rfl

/-- Modal decomposition of `betaLRFSM` into cell-average and FSM components. -/
theorem betaLRFSM_eq_modal {M I : ℕ} (phiLPrev phiLCurr phiRPrev phiRCurr : Fin I → ℝ)
    (psiBarCurr psiHatCurr : Fin M → Fin I → ℝ) (m : Fin M) (i : Fin I) :
    betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBarCurr psiHatCurr m i =
      ((betaRightFactor phiRPrev phiRCurr i - betaLeftFactor phiLPrev phiLCurr i) / 2) *
        psiBarCurr m i +
      ((betaRightFactor phiRPrev phiRCurr i + betaLeftFactor phiLPrev phiLCurr i) / 2) *
        psiHatCurr m i := by
  rw [betaLRFSM_apply, cornerRight_apply, cornerLeft_apply]; ring

/-- Reduction of `betaLRFSM` to `betaPhiBarFSM` when both corner factors equal `betaPhiBarFactor`.
-/
theorem betaLRFSM_eq_betaPhiBarFSM {M I : ℕ}
    {phiBarPrev phiBarCurr phiLPrev phiLCurr phiRPrev phiRCurr : Fin I → ℝ}
    (psiBarCurr psiHatCurr : Fin M → Fin I → ℝ) (m : Fin M) {i : Fin I}
    (hL : betaLeftFactor phiLPrev phiLCurr i = betaPhiBarFactor phiBarPrev phiBarCurr i)
    (hR : betaRightFactor phiRPrev phiRCurr i = betaPhiBarFactor phiBarPrev phiBarCurr i) :
    betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBarCurr psiHatCurr m i =
      betaPhiBarFSM phiBarPrev phiBarCurr psiHatCurr m i := by
  rw [betaLRFSM_eq_modal, hL, hR, betaPhiBarFSM_apply, betaPhiBarFactor_apply]; ring

/-- Steady-state exactness of `betaLRFSM`. -/
theorem betaLRFSM_steady {M I : ℕ} {phiLPrev phiLCurr phiRPrev phiRCurr : Fin I → ℝ}
    (psiBarCurr psiHatCurr : Fin M → Fin I → ℝ) (m : Fin M) {i : Fin I}
    (hLeq : phiLPrev i = phiLCurr i) (hLne : phiLCurr i ≠ 0)
    (hReq : phiRPrev i = phiRCurr i) (hRne : phiRCurr i ≠ 0) :
    betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBarCurr psiHatCurr m i = psiHatCurr m i := by
  rw [betaLRFSM_eq_modal, betaLeftFactor_apply, betaRightFactor_apply, hLeq, hReq,
    div_self hLne, div_self hRne]; ring

/-- **Exactness of `betaPhiBarFSM` under separable cellwise temporal scaling**. -/
theorem betaPhiBarFSM_temporal_scaling {M I : ℕ} (quad : AngularQuadrature M)
    {phiBarPrev phiBarCurr : Fin I → ℝ}
    {psiBarPrev psiBarCurr psiHatPrev psiHatCurr : Fin M → Fin I → ℝ}
    {γ : Fin I → ℝ} (m : Fin M) {i : Fin I}
    (hbar_scale : ∀ m', psiBarPrev m' i = γ i * psiBarCurr m' i)
    (hhat_scale : psiHatPrev m i = γ i * psiHatCurr m i)
    (hphiPrev : phiBarPrev i = discScalarMoment quad (fun m' ↦ psiBarPrev m' i))
    (hphiCurr : phiBarCurr i = discScalarMoment quad (fun m' ↦ psiBarCurr m' i))
    (hne : phiBarCurr i ≠ 0) :
    betaPhiBarFSM phiBarPrev phiBarCurr psiHatCurr m i = psiHatPrev m i := by
  have hratio : phiBarPrev i = γ i * phiBarCurr i := by
    rw [hphiPrev, hphiCurr, discScalarMoment_apply, discScalarMoment_apply]
    simp_rw [hbar_scale]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [betaPhiBarFSM_apply, hratio, mul_div_cancel_right₀ _ hne, hhat_scale]

/-- **Exactness of `betaLRFSM` under independent left/right corner temporal scaling**. -/
theorem betaLRFSM_corner_temporal_scaling {M I : ℕ} (quad : AngularQuadrature M)
    {phiLPrev phiLCurr phiRPrev phiRCurr : Fin I → ℝ}
    {psiBarPrev psiHatPrev psiBarCurr psiHatCurr : Fin M → Fin I → ℝ}
    {γL γR : Fin I → ℝ} (m : Fin M) {i : Fin I}
    (hL_scale : ∀ m', cornerLeft (psiBarPrev m' i) (psiHatPrev m' i) =
      γL i * cornerLeft (psiBarCurr m' i) (psiHatCurr m' i))
    (hR_scale : ∀ m', cornerRight (psiBarPrev m' i) (psiHatPrev m' i) =
      γR i * cornerRight (psiBarCurr m' i) (psiHatCurr m' i))
    (hphiLPrev : phiLPrev i =
      discScalarMoment quad (fun m' ↦ cornerLeft (psiBarPrev m' i) (psiHatPrev m' i)))
    (hphiLCurr : phiLCurr i =
      discScalarMoment quad (fun m' ↦ cornerLeft (psiBarCurr m' i) (psiHatCurr m' i)))
    (hphiRPrev : phiRPrev i =
      discScalarMoment quad (fun m' ↦ cornerRight (psiBarPrev m' i) (psiHatPrev m' i)))
    (hphiRCurr : phiRCurr i =
      discScalarMoment quad (fun m' ↦ cornerRight (psiBarCurr m' i) (psiHatCurr m' i)))
    (hLne : phiLCurr i ≠ 0) (hRne : phiRCurr i ≠ 0) :
    betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBarCurr psiHatCurr m i = psiHatPrev m i := by
  have hLratio : phiLPrev i = γL i * phiLCurr i := by
    rw [hphiLPrev, hphiLCurr, discScalarMoment_apply, discScalarMoment_apply]
    simp_rw [hL_scale]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRratio : phiRPrev i = γR i * phiRCurr i := by
    rw [hphiRPrev, hphiRCurr, discScalarMoment_apply, discScalarMoment_apply]
    simp_rw [hR_scale]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [betaLRFSM_apply, betaLeftFactor_apply, betaRightFactor_apply,
    hLratio, hRratio, mul_div_cancel_right₀ _ hLne, mul_div_cancel_right₀ _ hRne,
    ← hR_scale m, ← hL_scale m, cornerRight_sub_cornerLeft]; ring

/-- **Strict accuracy separation between $\beta_{LR}$ and $\beta_{\bar{\phi}}$** on
`doubleS4Quadrature`: under unequal corner temporal scaling ($\gamma_L = 1, \gamma_R = 2$),
`betaLRFSM` has zero error in every direction while `betaPhiBarFSM` has strictly nonzero error. -/
theorem exists_cornerScaled_betaLR_exact_betaPhiBar_ne {I : ℕ} (i : Fin I) :
    ∃ (psiBarPrev psiHatPrev psiBarCurr psiHatCurr : Fin 8 → Fin I → ℝ)
      (phiBarPrev phiBarCurr phiLPrev phiLCurr phiRPrev phiRCurr : Fin I → ℝ),
      (∀ m, 0 < cornerLeft (psiBarCurr m i) (psiHatCurr m i) ∧
        0 < cornerRight (psiBarCurr m i) (psiHatCurr m i)) ∧
      phiBarPrev i = discScalarMoment doubleS4Quadrature (fun m ↦ psiBarPrev m i) ∧
      phiBarCurr i = discScalarMoment doubleS4Quadrature (fun m ↦ psiBarCurr m i) ∧
      phiLPrev i = discScalarMoment doubleS4Quadrature
        (fun m ↦ cornerLeft (psiBarPrev m i) (psiHatPrev m i)) ∧
      phiLCurr i = discScalarMoment doubleS4Quadrature
        (fun m ↦ cornerLeft (psiBarCurr m i) (psiHatCurr m i)) ∧
      phiRPrev i = discScalarMoment doubleS4Quadrature
        (fun m ↦ cornerRight (psiBarPrev m i) (psiHatPrev m i)) ∧
      phiRCurr i = discScalarMoment doubleS4Quadrature
        (fun m ↦ cornerRight (psiBarCurr m i) (psiHatCurr m i)) ∧
      (∀ m, betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBarCurr psiHatCurr m i =
        psiHatPrev m i) ∧
      (∀ m, betaPhiBarFSM phiBarPrev phiBarCurr psiHatCurr m i ≠ psiHatPrev m i) := by
  have hconst : ∀ c : ℝ, discScalarMoment doubleS4Quadrature (fun _ ↦ c) = 2 * c := fun c ↦ by
    rw [discScalarMoment_apply, ← Finset.sum_mul, doubleS4Quadrature.sum_weight]
  refine ⟨fun _ _ ↦ 7 / 2, fun _ _ ↦ 5 / 2, fun _ _ ↦ 2, fun _ _ ↦ 1,
    fun _ ↦ 7, fun _ ↦ 4, fun _ ↦ 2, fun _ ↦ 2, fun _ ↦ 12, fun _ ↦ 6,
    fun _ ↦ by simp only [cornerLeft_apply, cornerRight_apply]; norm_num,
    by simp only [hconst]; norm_num, by simp only [hconst]; norm_num,
    by simp only [cornerLeft_apply, hconst]; norm_num,
    by simp only [cornerLeft_apply, hconst]; norm_num,
    by simp only [cornerRight_apply, hconst]; norm_num,
    by simp only [cornerRight_apply, hconst]; norm_num,
    fun _ ↦ by simp only [betaLRFSM_apply, betaRightFactor_apply, betaLeftFactor_apply,
      cornerRight_apply, cornerLeft_apply]; norm_num,
    fun _ ↦ by simp only [betaPhiBarFSM_apply]; norm_num⟩

/-- **Discrete scalar-flux FSM preservation of `betaLRFSM`**: equals $(\phi_{R,i}^{n-1} -
\phi_{L,i}^{n-1}) / 2$ whenever current angular corners integrate to $\phi_{L,i}^n, \phi_{R,i}^n$.
-/
theorem discScalarMoment_betaLRFSM {M I : ℕ} (quad : AngularQuadrature M)
    {phiLPrev phiLCurr phiRPrev phiRCurr : Fin I → ℝ} {psiBarCurr psiHatCurr : Fin M → Fin I → ℝ}
    {i : Fin I} (hLne : phiLCurr i ≠ 0) (hRne : phiRCurr i ≠ 0)
    (hLCons : discScalarMoment quad (fun m ↦ cornerLeft (psiBarCurr m i) (psiHatCurr m i)) =
      phiLCurr i)
    (hRCons : discScalarMoment quad (fun m ↦ cornerRight (psiBarCurr m i) (psiHatCurr m i)) =
      phiRCurr i) :
    discScalarMoment quad
      (fun m ↦ betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBarCurr psiHatCurr m i) =
      (phiRPrev i - phiLPrev i) / 2 := by
  simp only [discScalarMoment_apply, betaLRFSM_apply]
  have hexp : ∀ m : Fin M,
      quad.weight m * ((1 / 2) *
        (betaRightFactor phiRPrev phiRCurr i * cornerRight (psiBarCurr m i) (psiHatCurr m i) -
          betaLeftFactor phiLPrev phiLCurr i * cornerLeft (psiBarCurr m i) (psiHatCurr m i))) =
        ((1 / 2) * betaRightFactor phiRPrev phiRCurr i) *
          (quad.weight m * cornerRight (psiBarCurr m i) (psiHatCurr m i)) -
        ((1 / 2) * betaLeftFactor phiLPrev phiLCurr i) *
          (quad.weight m * cornerLeft (psiBarCurr m i) (psiHatCurr m i)) := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [discScalarMoment_apply] at hLCons hRCons
  rw [hRCons, hLCons, betaRightFactor_apply, betaLeftFactor_apply]; field_simp [hRne, hLne]

/-- When $\phi_{L,i}^{n-1}, \phi_{R,i}^{n-1}$ are the LD corners of $(\bar{\phi}_i^{n-1},
\hat{\phi}_i^{n-1})$, `discScalarMoment` of `betaLRFSM` recovers $\hat{\phi}_i^{n-1}$. -/
theorem discScalarMoment_betaLRFSM_eq_phiHatPrev {M I : ℕ} (quad : AngularQuadrature M)
    {phiBarPrev phiHatPrev phiLPrev phiLCurr phiRPrev phiRCurr : Fin I → ℝ}
    {psiBarCurr psiHatCurr : Fin M → Fin I → ℝ} {i : Fin I}
    (hLne : phiLCurr i ≠ 0) (hRne : phiRCurr i ≠ 0)
    (hLCons : discScalarMoment quad (fun m ↦ cornerLeft (psiBarCurr m i) (psiHatCurr m i)) =
      phiLCurr i)
    (hRCons : discScalarMoment quad (fun m ↦ cornerRight (psiBarCurr m i) (psiHatCurr m i)) =
      phiRCurr i)
    (hLPrev : phiLPrev i = cornerLeft (phiBarPrev i) (phiHatPrev i))
    (hRPrev : phiRPrev i = cornerRight (phiBarPrev i) (phiHatPrev i)) :
    discScalarMoment quad
      (fun m ↦ betaLRFSM phiLPrev phiLCurr phiRPrev phiRCurr psiBarCurr psiHatCurr m i) =
      phiHatPrev i := by
  rw [discScalarMoment_betaLRFSM quad hLne hRne hLCons hRCons, hRPrev, hLPrev,
    cornerRight_sub_cornerLeft_div_two]

end Papers.arxiv_2305_08983
