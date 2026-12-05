module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kin Cheong Sou, Henrik Sandberg, "Resilient
   Scheduling of Control Software Updates in Radial Power Distribution Systems",
   arXiv:2307.12277 (v1), https://arxiv.org/abs/2307.12277v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12277.BestFitDecreasing
public import Papers.arxiv_2307_12277.SafetyMatrices
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear DistFlow Current and Voltage Safety Constraints

Proves the worst-case DistFlow branch-current and bus-voltage safety bounds, the
Kronecker-vectorized polygonal line-current upper-limit constraints, the lossless upper and
loss-compensated lower bus voltage constraints, the per-slot grid-code safety guarantee of
`hbMat *ᵥ indicatorVec I ≤ hbVec`, trigonometric zero-sum cancellation and update-size
nonnegativity, strict column positivity for positive-capacity buses, and the linearized DistFlow
constraint relaxation from Kin Cheong Sou and Henrik Sandberg, *Resilient Scheduling of Control
Software Updates in Radial Power Distribution Systems* (`arXiv:2307.12277v1`), under standard Lean
axioms.

## Source correspondence

- `\label{sec:l_UB}`, `\label{eqn:In_UB}`–`\label{eqn:iub_lin}` (`main.tex` L323–365):
  `isGreatest_nodal_apparentPower`, `iub1_affine_apply`, `isGreatest_kcl_descendant_sum`,
  `sqrt_current_le_iub1`, `iub1Vec_nonneg`, and `iub1Mat_nonneg`.
- `\label{sec:l_UB}`, `\label{eqn:iub_inexact1}`–`\label{eqn:iub_con}` (`main.tex` L367–458):
  `sqrt_current_le_inexact_sum`, `dsMaxVal_le_norm_add_radius`, `sqrt_current_le_polygonal_sum`,
  `polygonal_sum_le_iff_iub2_con`, and `current_le_lMax_of_iub2_con`.
- `\label{sec:v_UB}`, `\label{eqn:vub0}`–`\label{eqn:vub_con}` (`main.tex` L460–506):
  `isGreatest_lossless_voltage_upper`, `voltage_le_vub`, `voltage_le_νMax_of_vub_con`, and
  `vubMat_nonneg`.
- `\label{sec:v_LB}`, `\label{eqn:vlb1}`–`\label{eqn:vlb_con}` (`main.tex` L511–551):
  `isLeast_lossless_voltage_lower`, `vlb_le_voltage`, `νMin_le_voltage_of_vlb_con`,
  `vlbTildeMat_nonneg`, `vlbTildeMat_le_vlbMat`, and `vlbMat_nonneg`.
- `\label{sec:formulation}`, `\label{opt:bin_packing_LDF}`
  (`main.tex` L568–636, L724–740): `isGridCodeSafe_of_hbMat_mulVec_le_hbVec`,
  `sum_polyCosVec_eq_zero`, `sum_polySinVec_eq_zero`, `sum_iub2Mat_col_eq`,
  `bfdUpdateSize_hbMat_nonneg`, `exists_pos_hbMat_col_of_capacity_pos`,
  `bfdRawRun_hbMat_eq_bfdRun`, `hbMat_col_eq_zero_of_capacity_zero`,
  `ldfHbMat_mulVec_le_of_hbMat_mulVec_le`, `isVectorBinPackingFeasible_ldf_of_hb`, and
  `isSingletonFeasible_ldf_of_hb`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_12277

open Matrix Optimization

/-! ### 1. Affine Kirchhoff Current-Law Upper Bound -/

/-- Exact attainment of `sStarVec pL qL C m` over inverter-feasible active and reactive power
generations at bus `m`. -/
theorem isGreatest_nodal_apparentPower {N : ℕ} (pL qL C : Fin N → ℝ) (m : Fin N) (hC : 0 ≤ C m) :
    IsGreatest ((fun pg : ℝ × ℝ ↦
        ‖((pL m : ℂ) + Complex.I * (qL m : ℂ)) - ((pg.1 : ℂ) + Complex.I * (pg.2 : ℂ))‖) ''
      {pg : ℝ × ℝ | 0 ≤ pg.1 ∧ ‖(pg.1 : ℂ) + Complex.I * (pg.2 : ℂ)‖ ≤ C m})
      (sStarVec pL qL C m) := by
  rw [sStarVec_apply]; exact isGreatest_halfDisk_dist (pL m) (qL m) hC

private lemma sum_sdiff_add_sum_inter {N : ℕ} (S I : Finset (Fin N)) (f g : Fin N → ℝ) :
    (∑ m ∈ S \ I, f m) + (∑ m ∈ S ∩ I, g m) = ∑ m ∈ S, if m ∈ I then g m else f m := by
  rw [← Finset.filter_notMem_eq_sdiff, ← Finset.filter_mem_eq_inter, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : m ∈ I <;> simp [hm]

/-- Coordinate expansion of `iub1Vec + iub1Mat *ᵥ indicatorVec I` into nominal terms outside `I`
and worst-case apparent-power terms inside `I` across `T.descendantSet n`. -/
theorem iub1_affine_apply {N : ℕ} (T : RadialTreeTopology N)
    (vHatL pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    (iub1Vec T vHatL pL qL pGNom qGNom +
        iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ indicatorVec I) n =
      (∑ m ∈ T.descendantSet n \ I, sNomVec pL qL pGNom qGNom m / vHatL m) +
        ∑ m ∈ T.descendantSet n ∩ I, sStarVec pL qL C m / vHatL m := by
  rw [sum_sdiff_add_sum_inter, Pi.add_apply, iub1Vec_def, iub1Mat_def, ← Matrix.mulVec_mulVec,
    T.descendantMatrix_mulVec_apply, T.descendantMatrix_mulVec_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [diagonal_mulVec_indicatorVec]
  by_cases hm : m ∈ I <;> simp [hm, div_eq_inv_mul]; ring

/-- Exact maximum over `failureInjectionSet pL qL pGNom qGNom C I` of the descendant weighted
apparent-power sum, attained at `iub1Vec + iub1Mat *ᵥ indicatorVec I`. -/
theorem isGreatest_kcl_descendant_sum {N : ℕ} (T : RadialTreeTopology N)
    (vHatL pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N)
    (hv : ∀ m : Fin N, 0 < vHatL m) (hC : ∀ m ∈ I, 0 ≤ C m) :
    IsGreatest ((fun pq : (Fin N → ℝ) × (Fin N → ℝ) ↦
        ∑ m ∈ T.descendantSet n, ‖(pq.1 m : ℂ) + Complex.I * (pq.2 m : ℂ)‖ / vHatL m) ''
      failureInjectionSet pL qL pGNom qGNom C I)
      ((iub1Vec T vHatL pL qL pGNom qGNom +
        iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ indicatorVec I) n) := by
  classical
  have hex : ∀ m : Fin N, ∃ pg : ℝ × ℝ,
      m ∈ I → (0 ≤ pg.1 ∧ ‖(pg.1 : ℂ) + Complex.I * (pg.2 : ℂ)‖ ≤ C m) ∧
        ‖((pL m : ℂ) + Complex.I * (qL m : ℂ)) - ((pg.1 : ℂ) + Complex.I * (pg.2 : ℂ))‖ =
          sStarVec pL qL C m := fun m ↦ by
    by_cases hm : m ∈ I
    · obtain ⟨p, q, hp, hpq, heq⟩ := exists_halfDisk_eq_halfDiskMaxVal (pL m) (qL m) (hC m hm)
      exact ⟨(p, q), fun _ ↦ ⟨⟨hp, hpq⟩, heq.trans (sStarVec_apply pL qL C m).symm⟩⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hm⟩
  choose pgStar hpgStar using hex
  let pG : Fin N → ℝ := fun m ↦ if m ∈ I then (pgStar m).1 else pGNom m
  let qG : Fin N → ℝ := fun m ↦ if m ∈ I then (pgStar m).2 else qGNom m
  have hmem : (pG - pL, qG - qL) ∈ failureInjectionSet pL qL pGNom qGNom C I := by
    rw [mem_failureInjectionSet_iff]
    exact ⟨pG, qG, rfl, rfl, fun m hm ↦ by simpa [pG, qG, hm] using (hpgStar m hm).1,
      fun m hm ↦ by simp [pG, qG, hm]⟩
  have hnorm_neg : ∀ a b c d : ℝ, ‖((a - c : ℝ) : ℂ) + Complex.I * ((b - d : ℝ) : ℂ)‖ =
      ‖((c : ℂ) + Complex.I * (d : ℂ)) - ((a : ℂ) + Complex.I * (b : ℂ))‖ := fun a b c d ↦ by
    rw [← norm_neg]; congr 1; push_cast; ring
  refine ⟨⟨(pG - pL, qG - qL), hmem, ?_⟩, ?_⟩
  · dsimp only; rw [iub1_affine_apply, sum_sdiff_add_sum_inter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m ∈ I
    · simp only [Pi.sub_apply, pG, qG, hm, ↓reduceIte, hnorm_neg, (hpgStar m hm).2]
    · simp only [Pi.sub_apply, pG, qG, hm, ↓reduceIte, sNomVec_apply]
  · rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
    rcases mem_failureInjectionSet_iff.mp hpq with ⟨pG', qG', rfl, rfl, hin, hout⟩
    dsimp only; rw [iub1_affine_apply, sum_sdiff_add_sum_inter]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hm : m ∈ I
    · simp only [Pi.sub_apply, hm, ↓reduceIte, hnorm_neg, sStarVec_apply]
      exact div_le_div_of_nonneg_right
        (le_halfDiskMaxVal_of_pair (hin m hm).1 (hin m hm).2) (hv m).le
    · rcases hout m hm with ⟨hp', hq'⟩
      simp only [Pi.sub_apply, hm, ↓reduceIte, hp', hq', sNomVec_apply, le_rfl]

/-- Kirchhoff current-law affine upper bound on `√(l n)` over `failureInjectionSet` for any
positive-voltage radial DistFlow solution satisfying `0 < vHatL m ≤ √(ν m)`. -/
theorem sqrt_current_le_iub1 {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x p q P Q ν l vHatL pL qL pGNom qGNom C : Fin N → ℝ} {I : Finset (Fin N)}
    (hv₀ : 0 < v₀) (hv : ∀ m : Fin N, 0 < ν m) (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l)
    (hpq : (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I)
    (hvHat : ∀ m : Fin N, 0 < vHatL m ∧ vHatL m ≤ Real.sqrt (ν m)) (n : Fin N) :
    Real.sqrt (l n) ≤ (iub1Vec T vHatL pL qL pGNom qGNom +
        iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ indicatorVec I) n := by
  have hC : ∀ m ∈ I, 0 ≤ C m := failureInjectionSet_nonempty_iff.mp ⟨(p, q), hpq⟩
  calc Real.sqrt (l n)
      ≤ ∑ m ∈ T.descendantSet n, ‖(p m : ℂ) + Complex.I * (q m : ℂ)‖ / Real.sqrt (ν m) :=
        isRadialDistFlow_sqrt_current_le_sum_descendants hv₀ hv hrad n
    _ ≤ ∑ m ∈ T.descendantSet n, ‖(p m : ℂ) + Complex.I * (q m : ℂ)‖ / vHatL m :=
        Finset.sum_le_sum fun m _ ↦
          div_le_div_of_nonneg_left (norm_nonneg _) (hvHat m).1 (hvHat m).2
    _ ≤ (iub1Vec T vHatL pL qL pGNom qGNom +
          iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ indicatorVec I) n :=
        (isGreatest_kcl_descendant_sum T vHatL pL qL pGNom qGNom C I n
          (fun m ↦ (hvHat m).1) hC).2 ⟨(p, q), hpq, rfl⟩

/-- Entrywise nonnegativity of `iub1Vec` when `0 ≤ vHatL`. -/
theorem iub1Vec_nonneg {N : ℕ} (T : RadialTreeTopology N) {vHatL : Fin N → ℝ}
    (hv : ∀ m : Fin N, 0 ≤ vHatL m) (pL qL pGNom qGNom : Fin N → ℝ) (n : Fin N) :
    0 ≤ iub1Vec T vHatL pL qL pGNom qGNom n := by
  rw [iub1Vec_def, T.descendantMatrix_mulVec_apply]
  exact Finset.sum_nonneg fun m _ ↦
    mul_nonneg (inv_nonneg.mpr (hv m)) (by rw [sNomVec_apply]; exact norm_nonneg _)

/-- Entrywise nonnegativity of `iub1Mat` whenever `0 ≤ vHatL` and nominal generation is feasible. -/
theorem iub1Mat_nonneg {N : ℕ} (T : RadialTreeTopology N)
    {vHatL pL qL pGNom qGNom C : Fin N → ℝ}
    (hv : ∀ m : Fin N, 0 ≤ vHatL m) (hnom : IsInverterFeasible C pGNom qGNom) (n m : Fin N) :
    0 ≤ iub1Mat T vHatL pL qL pGNom qGNom C n m := by
  rw [iub1Mat_apply]
  exact mul_nonneg (T.descendantMatrix_nonneg n m)
    (mul_nonneg (inv_nonneg.mpr (hv m)) (sub_nonneg.mpr (sNomVec_le_sStarVec hnom m)))

/-! ### 2. Polygonal and Kronecker Branch-Current Upper-Limit Constraints -/

private lemma norm_ofReal_add_I_eq_sqrt (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]

private lemma fpLossTerm_mono {N : ℕ} (T : RadialTreeTopology N)
    {r x ell₁ ell₂ : Fin N → ℝ} (hr : ∀ m, 0 ≤ r m) (hx : ∀ m, 0 ≤ x m)
    (h0 : ∀ m, 0 ≤ ell₁ m) (hle : ∀ m, ell₁ m ≤ ell₂ m) (n : Fin N) :
    fpLossTerm T r x ell₁ n ≤ fpLossTerm T r x ell₂ n := by
  rw [fpLossTerm_eq_norm_real_im, fpLossTerm_eq_norm_real_im, norm_ofReal_add_I_eq_sqrt,
    norm_ofReal_add_I_eq_sqrt]
  have hterm : ∀ (d : Fin N → ℝ), (∀ m, 0 ≤ d m) →
      0 ≤ (((T.descendantMatrix - 1) * Matrix.diagonal d) *ᵥ ell₁) n ∧
        (((T.descendantMatrix - 1) * Matrix.diagonal d) *ᵥ ell₁) n ≤
          (((T.descendantMatrix - 1) * Matrix.diagonal d) *ᵥ ell₂) n := fun d hd ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact ⟨Finset.sum_nonneg fun m _ ↦
        mul_nonneg (T.descendantMatrix_sub_one_mul_diagonal_nonneg hd n m) (h0 m),
      Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hle m) (T.descendantMatrix_sub_one_mul_diagonal_nonneg hd n m)⟩
  obtain ⟨hr0, hrle⟩ := hterm r hr; obtain ⟨hx0, hxle⟩ := hterm x hx
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Eliminated-DistFlow branch-current magnitude bound separating `descendantApparentPower` and the
downstream impedance-loss term bounded with `iHatU * √l`. -/
theorem sqrt_current_le_inexact_sum {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x p q P Q ν l vHatL iHatU : Fin N → ℝ} (hv₀ : 0 < v₀)
    (hr : ∀ m, 0 ≤ r m) (hx : ∀ m, 0 ≤ x m) (hv : ∀ m, 0 < ν m)
    (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l) (n : Fin N)
    (hvHat_pos : 0 < vHatL n) (hvHat_le : vHatL n ≤ Real.sqrt (ν n))
    (hiHat : ∀ m, Real.sqrt (l m) ≤ iHatU m) :
    Real.sqrt (l n) ≤ (vHatL n)⁻¹ * descendantApparentPower T p q n +
        (vHatL n)⁻¹ * fpLossTerm T r x (fun m ↦ iHatU m * Real.sqrt (l m)) n := by
  have helim := isRadialDistFlow_elim hv₀.ne' (fun m ↦ (hv m).ne') hrad
  have hl_nn : ∀ m, 0 ≤ l m := hrad.nonneg_current hv₀ hv
  let sTerm : ℂ := ((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ
      fun m ↦ (p m : ℂ) + Complex.I * (q m : ℂ)) : Fin N → ℂ) n
  let lossTerm : ℂ := (((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) -
      (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
      fun m ↦ ((r m : ℂ) + Complex.I * (x m : ℂ)) * (l m : ℂ)) : Fin N → ℂ) n
  have hln_eq : l n = ((Real.sqrt (ν n))⁻¹ * ‖sTerm - lossTerm‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (hv n).le]; exact helim.l_eq n
  have hsqrt_ln : Real.sqrt (l n) = (Real.sqrt (ν n))⁻¹ * ‖sTerm - lossTerm‖ := by
    rw [hln_eq, Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))]
  have htri : ‖sTerm - lossTerm‖ ≤ descendantApparentPower T p q n + fpLossTerm T r x l n := by
    rw [descendantApparentPower_apply, fpLossTerm_apply]; exact norm_sub_le sTerm lossTerm
  have hloss_mono : fpLossTerm T r x l n ≤
      fpLossTerm T r x (fun m ↦ iHatU m * Real.sqrt (l m)) n :=
    fpLossTerm_mono T hr hx hl_nn (fun m ↦ (Real.mul_self_sqrt (hl_nn m)).symm.trans_le
      (mul_le_mul_of_nonneg_right (hiHat m) (Real.sqrt_nonneg _))) n
  calc Real.sqrt (l n)
      ≤ (vHatL n)⁻¹ * ‖sTerm - lossTerm‖ :=
        hsqrt_ln ▸ mul_le_mul_of_nonneg_right (inv_anti₀ hvHat_pos hvHat_le) (norm_nonneg _)
    _ ≤ (vHatL n)⁻¹ * (descendantApparentPower T p q n +
          fpLossTerm T r x (fun m ↦ iHatU m * Real.sqrt (l m)) n) :=
        mul_le_mul_of_nonneg_left (htri.trans (by linarith)) (inv_nonneg.mpr hvHat_pos.le)
    _ = (vHatL n)⁻¹ * descendantApparentPower T p q n +
          (vHatL n)⁻¹ * fpLossTerm T r x (fun m ↦ iHatU m * Real.sqrt (l m)) n := by ring

private lemma dsMaxParam_eq_mulVec {N : ℕ} (T : RadialTreeTopology N)
    (uL uGNom : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    (T.descendantMatrix *ᵥ fun m ↦ uL m - (1 - indicatorVec I m) * uGNom m) n =
      (T.descendantMatrix *ᵥ (uL - uGNom)) n +
        ((T.descendantMatrix * Matrix.diagonal uGNom) *ᵥ indicatorVec I) n := by
  rw [← Matrix.mulVec_mulVec, ← Pi.add_apply, ← Matrix.mulVec_add]
  congr 2; ext m; simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal]; ring

private lemma dsMaxParamR_eq_mulVec {N : ℕ} (T : RadialTreeTopology N)
    (C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    dsMaxParamR T C I n = ((T.descendantMatrix * Matrix.diagonal C) *ᵥ indicatorVec I) n := by
  rw [dsMaxParamR_apply, ← Matrix.mulVec_mulVec]
  congr 2; ext m; simp only [Matrix.mulVec_diagonal, mul_comm]

/-- Triangle-inequality upper bound on `dsMaxVal` separating the complex aggregate center norm and
the summed inverter-capacity radius. -/
theorem dsMaxVal_le_norm_add_radius {N : ℕ} (T : RadialTreeTopology N)
    (pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) (hC : ∀ m ∈ I, 0 ≤ C m) :
    dsMaxVal T pL qL pGNom qGNom C I n ≤
      ‖(((T.descendantMatrix *ᵥ (pL - pGNom)) n +
            ((T.descendantMatrix * Matrix.diagonal pGNom) *ᵥ indicatorVec I) n : ℝ) : ℂ) +
          Complex.I * (((T.descendantMatrix *ᵥ (qL - qGNom)) n +
            ((T.descendantMatrix * Matrix.diagonal qGNom) *ᵥ indicatorVec I) n : ℝ) : ℂ)‖ +
        ((T.descendantMatrix * Matrix.diagonal C) *ᵥ indicatorVec I) n := by
  have hr_nn : 0 ≤ dsMaxParamR T C I n := by
    rw [dsMaxParamR_apply, T.descendantMatrix_mulVec_apply]
    exact Finset.sum_nonneg fun m _ ↦ by by_cases hm : m ∈ I <;> simp [hm, hC m]
  rw [dsMaxVal_def]
  obtain ⟨⟨w, hw, heq⟩, _⟩ := isGreatest_halfDisk_dist_complex
    (dsMaxParamA T pL pGNom I n) (dsMaxParamB T qL qGNom I n) hr_nn
  rw [← heq]
  have htri := (norm_sub_le ((dsMaxParamA T pL pGNom I n : ℂ) +
    Complex.I * (dsMaxParamB T qL qGNom I n : ℂ)) w).trans
    (add_le_add le_rfl (mem_halfDisk_iff.mp hw).2)
  dsimp only
  rw [dsMaxParamA_apply, dsMaxParam_eq_mulVec, dsMaxParamB_apply, dsMaxParam_eq_mulVec] at htri ⊢
  rw [dsMaxParamR_eq_mulVec] at htri
  exact htri

private lemma sub_one_diag_mul_eq {N : ℕ} (T : RadialTreeTopology N)
    (d iHatU u : Fin N → ℝ) (n : Fin N) :
    (((T.descendantMatrix - 1) * Matrix.diagonal d) *ᵥ (fun m ↦ iHatU m * u m)) n =
      (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ d m * iHatU m)) *ᵥ u) n := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine congrArg (fun v ↦ ((T.descendantMatrix - 1) *ᵥ v) n) (funext fun m ↦ ?_)
  simp only [Matrix.mulVec_diagonal]; ring

/-- Outer polygonal upper bound on `√(l n)` across all failure injections in
`failureInjectionSet pL qL pGNom qGNom C I` for `4 ≤ N'` and `4 ≤ N''`. -/
theorem sqrt_current_le_polygonal_sum {N N' N'' : ℕ} (hN' : 4 ≤ N') (hN'' : 4 ≤ N'')
    (hne' : (Finset.univ : Finset (Fin N')).Nonempty)
    (hne'' : (Finset.univ : Finset (Fin N'')).Nonempty)
    {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x p q P Q ν l vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ} {I : Finset (Fin N)}
    (hv₀ : 0 < v₀) (hr : ∀ m, 0 ≤ r m) (hx : ∀ m, 0 ≤ x m) (hv : ∀ m, 0 < ν m)
    (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l)
    (hpq : (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I)
    (hvHat : ∀ m, 0 < vHatL m ∧ vHatL m ≤ Real.sqrt (ν m))
    (hiHat : ∀ m, Real.sqrt (l m) ≤ iHatU m) (n : Fin N) :
    Real.sqrt (l n) ≤
      ((vHatL n)⁻¹ * Finset.univ.sup' hne' (fun k' : Fin N' ↦
          polyCosVec N' k' * ((T.descendantMatrix *ᵥ (pL - pGNom)) n +
              ((T.descendantMatrix * Matrix.diagonal pGNom) *ᵥ indicatorVec I) n) +
          polySinVec N' k' * ((T.descendantMatrix *ᵥ (qL - qGNom)) n +
              ((T.descendantMatrix * Matrix.diagonal qGNom) *ᵥ indicatorVec I) n)) +
        (vHatL n)⁻¹ * ((T.descendantMatrix * Matrix.diagonal C) *ᵥ indicatorVec I) n) +
      (vHatL n)⁻¹ * Finset.univ.sup' hne'' (fun k'' : Fin N'' ↦
        polyCosVec N'' k'' *
          (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ r m * iHatU m)) *ᵥ
            (iub1Vec T vHatL pL qL pGNom qGNom +
              iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ indicatorVec I)) n +
        polySinVec N'' k'' *
          (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ x m * iHatU m)) *ᵥ
            (iub1Vec T vHatL pL qL pGNom qGNom +
              iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ indicatorVec I)) n) := by
  have hC : ∀ m ∈ I, 0 ≤ C m := failureInjectionSet_nonempty_iff.mp ⟨(p, q), hpq⟩
  have hv_inv_nn : 0 ≤ (vHatL n)⁻¹ := inv_nonneg.mpr (hvHat n).1.le
  have hstep1 := sqrt_current_le_inexact_sum hv₀ hr hx hv hrad n (hvHat n).1 (hvHat n).2 hiHat
  have hds_le : descendantApparentPower T p q n ≤ dsMaxVal T pL qL pGNom qGNom C I n :=
    (isGreatest_descendant_apparentPower T pL qL pGNom qGNom C I n hC).2 ⟨(p, q), hpq, rfl⟩
  have hfirst_poly := (dsMaxVal_le_norm_add_radius T pL qL pGNom qGNom C I n hC).trans
    (add_le_add (norm_complex_le_polygonal hN' hne' _ _) le_rfl)
  let iub1Aff := iub1Vec T vHatL pL qL pGNom qGNom +
    iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ indicatorVec I
  have hloss_le : fpLossTerm T r x (fun m ↦ iHatU m * Real.sqrt (l m)) n ≤
      fpLossTerm T r x (fun m ↦ iHatU m * iub1Aff m) n :=
    fpLossTerm_mono T hr hx
      (fun m ↦ mul_nonneg ((Real.sqrt_nonneg _).trans (hiHat m)) (Real.sqrt_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_left (sqrt_current_le_iub1 hv₀ hv hrad hpq hvHat m)
        ((Real.sqrt_nonneg _).trans (hiHat m))) n
  have hloss_poly : fpLossTerm T r x (fun m ↦ iHatU m * iub1Aff m) n ≤
      Finset.univ.sup' hne'' (fun k'' : Fin N'' ↦
        polyCosVec N'' k'' *
          (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ r m * iHatU m)) *ᵥ iub1Aff) n +
        polySinVec N'' k'' *
          (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ x m * iHatU m)) *ᵥ iub1Aff) n) := by
    rw [fpLossTerm_eq_norm_real_im, sub_one_diag_mul_eq, sub_one_diag_mul_eq]
    exact norm_complex_le_polygonal hN'' hne'' _ _
  have h1 := mul_le_mul_of_nonneg_left (hds_le.trans hfirst_poly) hv_inv_nn
  have h2 := mul_le_mul_of_nonneg_left (hloss_le.trans hloss_poly) hv_inv_nn
  linarith

private lemma diag_mul_mulVec_apply {N : ℕ} (d u : Fin N → ℝ)
    (A B : Matrix (Fin N) (Fin N) ℝ) (n : Fin N) :
    ((Matrix.diagonal d * A * B) *ᵥ u) n = d n * ((A * B) *ᵥ u) n := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

private lemma diag_sub_one_diag_mul_mulVec {N : ℕ} (d w u : Fin N → ℝ)
    (A B : Matrix (Fin N) (Fin N) ℝ) (n : Fin N) :
    ((Matrix.diagonal d * A * Matrix.diagonal w * B) *ᵥ u) n =
      d n * (((A * Matrix.diagonal w) *ᵥ (B *ᵥ u)) n) := by
  rw [← Matrix.mulVec_mulVec, Matrix.mul_assoc (Matrix.diagonal d) A (Matrix.diagonal w),
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

private lemma iub2_affine_apply {N N' N'' : ℕ} (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom C u : Fin N → ℝ)
    (k'' : Fin N'') (k' : Fin N') (n : Fin N) :
    (iub2Vec N' N'' T r x vHatL iHatU pL qL pGNom qGNom +
        iub2Mat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ u) (k'', (k', n)) =
      ((vHatL n)⁻¹ * (polyCosVec N' k' * ((T.descendantMatrix *ᵥ (pL - pGNom)) n +
              ((T.descendantMatrix * Matrix.diagonal pGNom) *ᵥ u) n) +
          polySinVec N' k' * ((T.descendantMatrix *ᵥ (qL - qGNom)) n +
              ((T.descendantMatrix * Matrix.diagonal qGNom) *ᵥ u) n)) +
        (vHatL n)⁻¹ * ((T.descendantMatrix * Matrix.diagonal C) *ᵥ u) n) +
      (vHatL n)⁻¹ * (polyCosVec N'' k'' *
          (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ r m * iHatU m)) *ᵥ
            (iub1Vec T vHatL pL qL pGNom qGNom +
              iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ u)) n +
        polySinVec N'' k'' *
          (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ x m * iHatU m)) *ᵥ
            (iub1Vec T vHatL pL qL pGNom qGNom +
              iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ u)) n) := by
  let dv := Matrix.diagonal fun m ↦ (vHatL m)⁻¹
  let w1 := iub1Mat T vHatL pL qL pGNom qGNom C
  have hmul : (iub2Mat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ u) (k'', (k', n)) =
      polyCosVec N' k' * (((dv * T.descendantMatrix * Matrix.diagonal pGNom) *ᵥ u) n) +
        polySinVec N' k' * (((dv * T.descendantMatrix * Matrix.diagonal qGNom) *ᵥ u) n) +
        ((dv * T.descendantMatrix * Matrix.diagonal C) *ᵥ u) n +
        polyCosVec N'' k'' * (((dv * (T.descendantMatrix - 1) *
          Matrix.diagonal (fun m ↦ r m * iHatU m) * w1) *ᵥ u) n) +
        polySinVec N'' k'' * (((dv * (T.descendantMatrix - 1) *
          Matrix.diagonal (fun m ↦ x m * iHatU m) * w1) *ᵥ u) n) := by
    rw [Matrix.mulVec, dotProduct]
    simp only [iub2Mat_apply, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [Pi.add_apply, iub2Vec_apply, hmul,
    diag_mul_mulVec_apply _ u T.descendantMatrix (Matrix.diagonal pGNom),
    diag_mul_mulVec_apply _ u T.descendantMatrix (Matrix.diagonal qGNom),
    diag_mul_mulVec_apply _ u T.descendantMatrix (Matrix.diagonal C),
    diag_sub_one_diag_mul_mulVec _ _ u (T.descendantMatrix - 1) w1,
    diag_sub_one_diag_mul_mulVec _ _ u (T.descendantMatrix - 1) w1,
    Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
  ring

private lemma mul_sup'_eq {α : Type*} {s : Finset α} (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (f : α → ℝ) : c * s.sup' hs f = s.sup' hs (fun a ↦ c * f a) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun a ha ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f ha) hc)
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rcases hs with ⟨a₀, ha₀⟩; simpa using Finset.le_sup' (fun a ↦ (0 : ℝ) * f a) ha₀
  · rw [← le_div_iff₀' hc_pos, Finset.sup'_le_iff]
    exact fun a ha ↦ (le_div_iff₀' hc_pos).mpr (Finset.le_sup' (fun b ↦ c * f b) ha)

private lemma sup'_add_const_eq {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) (d : ℝ) :
    s.sup' hs f + d = s.sup' hs (fun a ↦ f a + d) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun a ha ↦ by linarith [Finset.le_sup' f ha])
  rw [← le_sub_iff_add_le, Finset.sup'_le_iff]
  exact fun a ha ↦ by linarith [Finset.le_sup' (fun b ↦ f b + d) ha]

/-- Equivalence between the nodal polygonal max-sum inequalities across all branches `n` and the
Kronecker-vectorized linear system `iub2Vec + iub2Mat *ᵥ u ≤ 1 ⊗ (1 ⊗ √lMax)`. -/
theorem polygonal_sum_le_iff_iub2_con {N N' N'' : ℕ}
    (hne' : (Finset.univ : Finset (Fin N')).Nonempty)
    (hne'' : (Finset.univ : Finset (Fin N'')).Nonempty)
    (T : RadialTreeTopology N) {vHatL : Fin N → ℝ} (hvHat : ∀ n, 0 ≤ vHatL n)
    (r x iHatU pL qL pGNom qGNom C lMax u : Fin N → ℝ) :
    (∀ n : Fin N,
      ((vHatL n)⁻¹ * Finset.univ.sup' hne' (fun k' : Fin N' ↦
          polyCosVec N' k' * ((T.descendantMatrix *ᵥ (pL - pGNom)) n +
              ((T.descendantMatrix * Matrix.diagonal pGNom) *ᵥ u) n) +
          polySinVec N' k' * ((T.descendantMatrix *ᵥ (qL - qGNom)) n +
              ((T.descendantMatrix * Matrix.diagonal qGNom) *ᵥ u) n)) +
        (vHatL n)⁻¹ * ((T.descendantMatrix * Matrix.diagonal C) *ᵥ u) n) +
      (vHatL n)⁻¹ * Finset.univ.sup' hne'' (fun k'' : Fin N'' ↦
        polyCosVec N'' k'' *
          (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ r m * iHatU m)) *ᵥ
            (iub1Vec T vHatL pL qL pGNom qGNom +
              iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ u)) n +
        polySinVec N'' k'' *
          (((T.descendantMatrix - 1) * Matrix.diagonal (fun m ↦ x m * iHatU m)) *ᵥ
            (iub1Vec T vHatL pL qL pGNom qGNom +
              iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ u)) n) ≤
        Real.sqrt (lMax n)) ↔
      iub2Vec N' N'' T r x vHatL iHatU pL qL pGNom qGNom +
        iub2Mat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ u ≤
        kroneckerVec (fun _ : Fin N'' ↦ (1 : ℝ))
          (kroneckerVec (fun _ : Fin N' ↦ (1 : ℝ)) (fun n ↦ Real.sqrt (lMax n))) := by
  have hiff : ∀ n : Fin N, ∀ {A B : Fin N' → ℝ}, A = B → _ := fun _ _ => id
  clear hiff
  trans ∀ (n : Fin N) (k'' : Fin N'') (k' : Fin N'),
      (iub2Vec N' N'' T r x vHatL iHatU pL qL pGNom qGNom +
        iub2Mat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ u) (k'', (k', n)) ≤
        Real.sqrt (lMax n)
  · refine forall_congr' fun n ↦ ?_
    have hv_nn : 0 ≤ (vHatL n)⁻¹ := inv_nonneg.mpr (hvHat n)
    rw [mul_sup'_eq hne' hv_nn, sup'_add_const_eq hne', mul_sup'_eq hne'' hv_nn,
      sup_add_sup_le_iff_forall hne' hne'']
    exact forall_congr' fun k'' ↦ forall_congr' fun k' ↦ by rw [iub2_affine_apply]
  · exact ⟨fun h ⟨k'', k', n⟩ ↦ by simpa [kroneckerVec_apply] using h n k'' k',
      fun h n k'' k' ↦ by simpa [kroneckerVec_apply] using h (k'', (k', n))⟩

/-- Branch-current safety theorem: under `4 ≤ N'`, `4 ≤ N''`, `0 ≤ lMax`, and
`iub2Vec + iub2Mat *ᵥ indicatorVec I ≤ 1 ⊗ (1 ⊗ √lMax)`, every positive-voltage radial DistFlow
solution under `failureInjectionSet` satisfying `vHatL m ≤ √(ν m)` and `√(l m) ≤ iHatU m` obeys
`0 ≤ l n ∧ l n ≤ lMax n` on every line `n`. -/
theorem current_le_lMax_of_iub2_con {N N' N'' : ℕ} (hN' : 4 ≤ N') (hN'' : 4 ≤ N'')
    {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x p q P Q ν l vHatL iHatU pL qL pGNom qGNom C lMax : Fin N → ℝ} {I : Finset (Fin N)}
    (hv₀ : 0 < v₀) (hr : ∀ m, 0 ≤ r m) (hx : ∀ m, 0 ≤ x m) (hlMax : ∀ n, 0 ≤ lMax n)
    (hvHatL : ∀ m, 0 < vHatL m)
    (hcon : iub2Vec N' N'' T r x vHatL iHatU pL qL pGNom qGNom +
        iub2Mat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ indicatorVec I ≤
        kroneckerVec (fun _ : Fin N'' ↦ (1 : ℝ))
          (kroneckerVec (fun _ : Fin N' ↦ (1 : ℝ)) (fun n ↦ Real.sqrt (lMax n))))
    (hpq : (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I)
    (hv : ∀ m, 0 < ν m) (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l)
    (hvi : ∀ m, vHatL m ≤ Real.sqrt (ν m) ∧ Real.sqrt (l m) ≤ iHatU m) (n : Fin N) :
    0 ≤ l n ∧ l n ≤ lMax n := by
  have hne' : (Finset.univ : Finset (Fin N')).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hne'' : (Finset.univ : Finset (Fin N'')).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hl_nn : 0 ≤ l n := hrad.nonneg_current hv₀ hv n
  have hsqrt_le : Real.sqrt (l n) ≤ Real.sqrt (lMax n) :=
    (sqrt_current_le_polygonal_sum hN' hN'' hne' hne'' hv₀ hr hx hv hrad hpq
      (fun m ↦ ⟨hvHatL m, (hvi m).1⟩) (fun m ↦ (hvi m).2) n).trans
      ((polygonal_sum_le_iff_iub2_con hne' hne'' T (fun m ↦ (hvHatL m).le) r x iHatU pL qL
        pGNom qGNom C lMax (indicatorVec I)).mpr hcon n)
  refine ⟨hl_nn, ?_⟩
  rw [← Real.sq_sqrt hl_nn, ← Real.sq_sqrt (hlMax n)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2

/-! ### 3. Voltage Upper-Limit Constraint -/

private lemma lossless_voltage_decomp {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom pG qG : Fin N → ℝ) (I : Finset (Fin N))
    (hout : ∀ i, i ∉ I → pG i = pGNom i ∧ qG i = qGNom i) (n : Fin N) :
    v₀ + 2 * (T.resistanceMatrix r *ᵥ (pG - pL)) n + 2 * (T.reactanceMatrix x *ᵥ (qG - qL)) n =
      vNomVec T v₀ r x pL qL pGNom qGNom n +
        ∑ i ∈ I, ((2 * T.resistanceMatrix r n i * pG i + 2 * T.reactanceMatrix x n i * qG i) -
          (2 * T.resistanceMatrix r n i * pGNom i + 2 * T.reactanceMatrix x n i * qGNom i)) := by
  have hlin : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (uL uG uNom : Fin N → ℝ),
      (∀ i, i ∉ I → uG i = uNom i) → 2 * (M *ᵥ (uG - uL)) n =
        2 * (M *ᵥ (uNom - uL)) n + ∑ i ∈ I, (2 * M n i * uG i - 2 * M n i * uNom i) := by
    intro M uL uG uNom hu
    have hdiff : 2 * (M *ᵥ (uG - uL)) n - 2 * (M *ᵥ (uNom - uL)) n =
        ∑ i : Fin N, (2 * M n i * uG i - 2 * M n i * uNom i) := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsub : ∑ i : Fin N, (2 * M n i * uG i - 2 * M n i * uNom i) =
        ∑ i ∈ I, (2 * M n i * uG i - 2 * M n i * uNom i) :=
      (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by rw [hu i hi, sub_self]).symm
    linarith
  rw [vNomVec_apply, hlin (T.resistanceMatrix r) pL pG pGNom (fun i hi ↦ (hout i hi).1),
    hlin (T.reactanceMatrix x) qL qG qGNom (fun i hi ↦ (hout i hi).2)]
  have hsum : (∑ i ∈ I, (2 * T.resistanceMatrix r n i * pG i -
        2 * T.resistanceMatrix r n i * pGNom i)) +
      (∑ i ∈ I, (2 * T.reactanceMatrix x n i * qG i -
        2 * T.reactanceMatrix x n i * qGNom i)) =
      ∑ i ∈ I, ((2 * T.resistanceMatrix r n i * pG i + 2 * T.reactanceMatrix x n i * qG i) -
        (2 * T.resistanceMatrix r n i * pGNom i + 2 * T.reactanceMatrix x n i * qGNom i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Exact maximum over `failureInjectionSet pL qL pGNom qGNom C I` of the lossless linearized
DistFlow squared voltage `v₀ + 2 (R p)_n + 2 (X q)_n`, attained at
`(vNomVec + vubMat *ᵥ indicatorVec I) n`. -/
theorem isGreatest_lossless_voltage_upper {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N)
    (hr : ∀ k, 0 ≤ r k) (hC : ∀ m ∈ I, 0 ≤ C m) :
    IsGreatest ((fun pq : (Fin N → ℝ) × (Fin N → ℝ) ↦
        v₀ + 2 * (T.resistanceMatrix r *ᵥ pq.1) n + 2 * (T.reactanceMatrix x *ᵥ pq.2) n) ''
      failureInjectionSet pL qL pGNom qGNom C I)
      ((vNomVec T v₀ r x pL qL pGNom qGNom + vubMat T r x pGNom qGNom C *ᵥ indicatorVec I) n) := by
  classical
  have hex : ∀ i : Fin N, ∃ pg : ℝ × ℝ,
      i ∈ I → (0 ≤ pg.1 ∧ ‖(pg.1 : ℂ) + Complex.I * (pg.2 : ℂ)‖ ≤ C i) ∧
        2 * T.resistanceMatrix r n i * pg.1 + 2 * T.reactanceMatrix x n i * pg.2 =
          2 * (impedanceMagMat T r x n i * C i) := fun i ↦ by
    by_cases hi : i ∈ I
    · obtain ⟨⟨pg, hmem, heq⟩, _⟩ := isGreatest_halfDisk_linear (X := T.reactanceMatrix x n i)
        (T.resistanceMatrix_nonneg hr n i) (hC i hi)
      refine ⟨pg, fun _ ↦ ⟨hmem, ?_⟩⟩
      rw [impedanceMagMat_apply]; dsimp only at heq; linarith
    · exact ⟨(0, 0), fun h ↦ absurd h hi⟩
  choose pgStar hpgStar using hex
  let pG : Fin N → ℝ := fun i ↦ if i ∈ I then (pgStar i).1 else pGNom i
  let qG : Fin N → ℝ := fun i ↦ if i ∈ I then (pgStar i).2 else qGNom i
  have hmem_S : (pG - pL, qG - qL) ∈ failureInjectionSet pL qL pGNom qGNom C I := by
    rw [mem_failureInjectionSet_iff]
    exact ⟨pG, qG, rfl, rfl, fun i hi ↦ by simpa [pG, qG, hi] using (hpgStar i hi).1,
      fun i hi ↦ by simp [pG, qG, hi]⟩
  refine ⟨⟨(pG - pL, qG - qL), hmem_S, ?_⟩, ?_⟩
  · dsimp only
    rw [lossless_voltage_decomp T v₀ r x pL qL pGNom qGNom pG qG I
      (fun i hi ↦ by simp [pG, qG, hi]) n, Pi.add_apply, mulVec_indicatorVec]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [pG, qG, hi, ↓reduceIte, vubMat_apply]; linarith [(hpgStar i hi).2]
  · rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
    rcases mem_failureInjectionSet_iff.mp hpq with ⟨pG', qG', rfl, rfl, hin, hout⟩
    dsimp only
    rw [lossless_voltage_decomp T v₀ r x pL qL pGNom qGNom pG' qG' I hout n, Pi.add_apply,
      mulVec_indicatorVec]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [vubMat_apply, impedanceMagMat_apply]
    linarith [two_mul_add_le_two_mul_sqrt (R := T.resistanceMatrix r n i)
      (X := T.reactanceMatrix x n i) (hin i hi).2]

/-- Worst-case bus squared-voltage upper bound over `failureInjectionSet pL qL pGNom qGNom C I` for
any positive-voltage radial DistFlow solution. -/
theorem voltage_le_vub {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x p q P Q ν l pL qL pGNom qGNom C : Fin N → ℝ} {I : Finset (Fin N)}
    (hv₀ : 0 < v₀) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hpq : (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I)
    (hv : ∀ m, 0 < ν m) (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l) :
    ν ≤ vNomVec T v₀ r x pL qL pGNom qGNom + vubMat T r x pGNom qGNom C *ᵥ indicatorVec I := by
  have hC : ∀ m ∈ I, 0 ≤ C m := failureInjectionSet_nonempty_iff.mp ⟨(p, q), hpq⟩
  have helim := isRadialDistFlow_elim hv₀.ne' (fun m ↦ (hv m).ne') hrad
  have hl_nn : ∀ m, 0 ≤ l m := hrad.nonneg_current hv₀ hv
  intro n
  have hvn := congrFun helim.v_eq n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hvn
  have hloss_nonpos : (T.lossVoltageMatrix r x *ᵥ l) n ≤ 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonpos fun m _ ↦
      mul_nonpos_of_nonpos_of_nonneg (T.lossVoltageMatrix_nonpos hr hx n m) (hl_nn m)
  have hlin_le :=
    (isGreatest_lossless_voltage_upper T v₀ r x pL qL pGNom qGNom C I n hr hC).2 ⟨(p, q), hpq, rfl⟩
  dsimp only at hlin_le; linarith

/-- If `vNomVec + vubMat *ᵥ indicatorVec I ≤ νMax` holds, then every positive-voltage radial
DistFlow solution under `failureInjectionSet` obeys `ν ≤ νMax`. -/
theorem voltage_le_νMax_of_vub_con {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x p q P Q ν l pL qL pGNom qGNom C νMax : Fin N → ℝ} {I : Finset (Fin N)}
    (hv₀ : 0 < v₀) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hcon : vNomVec T v₀ r x pL qL pGNom qGNom +
        vubMat T r x pGNom qGNom C *ᵥ indicatorVec I ≤ νMax)
    (hpq : (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I)
    (hv : ∀ m, 0 < ν m) (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l) :
    ν ≤ νMax :=
  (voltage_le_vub hv₀ hr hx hpq hv hrad).trans hcon

/-- Entrywise nonnegativity of `vubMat` whenever nominal generation is inverter-feasible. -/
theorem vubMat_nonneg {N : ℕ} (T : RadialTreeTopology N)
    {r x pGNom qGNom C : Fin N → ℝ} (hnom : IsInverterFeasible C pGNom qGNom) (n i : Fin N) :
    0 ≤ vubMat T r x pGNom qGNom C n i := by
  rw [vubMat_apply, impedanceMagMat_apply]
  linarith [two_mul_add_le_two_mul_sqrt (R := T.resistanceMatrix r n i)
    (X := T.reactanceMatrix x n i) ((isInverterFeasible_iff.mp hnom) i).2]

/-! ### 4. Voltage Lower-Limit Constraint -/

/-- Exact minimum over `failureInjectionSet pL qL pGNom qGNom C I` of the lossless linearized
DistFlow squared voltage `v₀ + 2 (R p)_n + 2 (X q)_n`, attained at
`(vNomVec - vlbTildeMat *ᵥ indicatorVec I) n`. -/
theorem isLeast_lossless_voltage_lower {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N)
    (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k) (hC : ∀ m ∈ I, 0 ≤ C m) :
    IsLeast ((fun pq : (Fin N → ℝ) × (Fin N → ℝ) ↦
        v₀ + 2 * (T.resistanceMatrix r *ᵥ pq.1) n + 2 * (T.reactanceMatrix x *ᵥ pq.2) n) ''
      failureInjectionSet pL qL pGNom qGNom C I)
      ((vNomVec T v₀ r x pL qL pGNom qGNom -
        vlbTildeMat T r x pGNom qGNom C *ᵥ indicatorVec I) n) := by
  let pG : Fin N → ℝ := fun i ↦ if i ∈ I then 0 else pGNom i
  let qG : Fin N → ℝ := fun i ↦ if i ∈ I then -C i else qGNom i
  have hmem_S : (pG - pL, qG - qL) ∈ failureInjectionSet pL qL pGNom qGNom C I := by
    rw [mem_failureInjectionSet_iff]
    refine ⟨pG, qG, rfl, rfl, fun i hi ↦ ?_, fun i hi ↦ by simp [pG, qG, hi]⟩
    simp only [pG, qG, hi, ↓reduceIte, le_refl, true_and, norm_ofReal_add_I_eq_sqrt]
    rw [show (0 : ℝ) ^ 2 + (-C i) ^ 2 = (C i) ^ 2 by ring, Real.sqrt_sq (hC i hi)]
  refine ⟨⟨(pG - pL, qG - qL), hmem_S, ?_⟩, ?_⟩
  · dsimp only
    rw [lossless_voltage_decomp T v₀ r x pL qL pGNom qGNom pG qG I
      (fun i hi ↦ by simp [pG, qG, hi]) n, Pi.sub_apply, sub_eq_add_neg, mulVec_indicatorVec,
      ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [pG, qG, hi, ↓reduceIte, vlbTildeMat_apply]; ring
  · rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
    rcases mem_failureInjectionSet_iff.mp hpq with ⟨pG', qG', rfl, rfl, hin, hout⟩
    dsimp only
    rw [lossless_voltage_decomp T v₀ r x pL qL pGNom qGNom pG' qG' I hout n, Pi.sub_apply,
      sub_eq_add_neg, mulVec_indicatorVec, ← Finset.sum_neg_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [vlbTildeMat_apply]
    linarith [neg_two_mul_le_two_mul_add (T.resistanceMatrix_nonneg hr n i)
      (T.reactanceMatrix_nonneg hx n i) (hin i hi).1 (hin i hi).2]

/-- Worst-case bus squared-voltage lower bound over `failureInjectionSet` for any positive-voltage
radial DistFlow solution satisfying `vHatL m ≤ √(ν m)` and `√(l m) ≤ iHatU m`. -/
theorem vlb_le_voltage {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x p q P Q ν l vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ} {I : Finset (Fin N)}
    (hv₀ : 0 < v₀) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k) (hvHatL : ∀ m, 0 < vHatL m)
    (hpq : (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I)
    (hv : ∀ m, 0 < ν m) (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l)
    (hvi : ∀ m, vHatL m ≤ Real.sqrt (ν m) ∧ Real.sqrt (l m) ≤ iHatU m) :
    vNomVec T v₀ r x pL qL pGNom qGNom +
        (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * iub1Vec T vHatL pL qL pGNom qGNom m) -
        vlbMat T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ indicatorVec I ≤ ν := by
  have hC : ∀ m ∈ I, 0 ≤ C m := failureInjectionSet_nonempty_iff.mp ⟨(p, q), hpq⟩
  have helim := isRadialDistFlow_elim hv₀.ne' (fun m ↦ (hv m).ne') hrad
  have hl_nn : ∀ m, 0 ≤ l m := hrad.nonneg_current hv₀ hv
  let iub1Aff := iub1Vec T vHatL pL qL pGNom qGNom +
    iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ indicatorVec I
  have hl_ub : ∀ m, l m ≤ iHatU m * iub1Aff m := fun m ↦
    (Real.mul_self_sqrt (hl_nn m)).symm.trans_le (mul_le_mul (hvi m).2
      (sqrt_current_le_iub1 hv₀ hv hrad hpq (fun k ↦ ⟨hvHatL k, (hvi k).1⟩) m)
      (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hvi m).2))
  intro n
  have hvn := congrFun helim.v_eq n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hvn
  have hlin_ge := (isLeast_lossless_voltage_lower T v₀ r x pL qL pGNom qGNom C I n hr hx hC).2
    ⟨(p, q), hpq, rfl⟩
  dsimp only at hlin_ge
  have hloss_ge : (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * iub1Aff m) n ≤
      (T.lossVoltageMatrix r x *ᵥ l) n := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonpos_left (hl_ub m) (T.lossVoltageMatrix_nonpos hr hx n m)
  have hloss_split : (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * iub1Aff m) n =
      (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * iub1Vec T vHatL pL qL pGNom qGNom m) n +
        ((T.lossVoltageMatrix r x * Matrix.diagonal iHatU *
          iub1Mat T vHatL pL qL pGNom qGNom C) *ᵥ indicatorVec I) n := by
    have hvec : (fun m ↦ iHatU m * iub1Aff m) =
        (fun m ↦ iHatU m * iub1Vec T vHatL pL qL pGNom qGNom m) +
          Matrix.diagonal iHatU *ᵥ (iub1Mat T vHatL pL qL pGNom qGNom C *ᵥ indicatorVec I) := by
      ext m; simp only [iub1Aff, Pi.add_apply, Matrix.mulVec_diagonal]; ring
    rw [hvec, Matrix.mulVec_add, Pi.add_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hvlb_split : (vlbMat T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ indicatorVec I) n =
      (vlbTildeMat T r x pGNom qGNom C *ᵥ indicatorVec I) n -
        ((T.lossVoltageMatrix r x * Matrix.diagonal iHatU *
          iub1Mat T vHatL pL qL pGNom qGNom C) *ᵥ indicatorVec I) n := by
    rw [vlbMat_def, Matrix.sub_mulVec, Pi.sub_apply]
  simp only [Pi.add_apply, Pi.sub_apply] at hlin_ge ⊢; linarith

/-- If `νMin ≤ vNomVec + M (iHatU ⊙ iub1Vec) - vlbMat *ᵥ indicatorVec I` holds, then every
positive-voltage radial DistFlow solution under `failureInjectionSet` satisfying `vHatL m ≤ √(ν m)`
and `√(l m) ≤ iHatU m` obeys `νMin ≤ ν`. -/
theorem νMin_le_voltage_of_vlb_con {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x p q P Q ν l vHatL iHatU pL qL pGNom qGNom C νMin : Fin N → ℝ} {I : Finset (Fin N)}
    (hv₀ : 0 < v₀) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k) (hvHatL : ∀ m, 0 < vHatL m)
    (hcon : νMin ≤ vNomVec T v₀ r x pL qL pGNom qGNom +
        (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * iub1Vec T vHatL pL qL pGNom qGNom m) -
        vlbMat T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ indicatorVec I)
    (hpq : (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I)
    (hv : ∀ m, 0 < ν m) (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l)
    (hvi : ∀ m, vHatL m ≤ Real.sqrt (ν m) ∧ Real.sqrt (l m) ≤ iHatU m) :
    νMin ≤ ν :=
  hcon.trans (vlb_le_voltage hv₀ hr hx hvHatL hpq hv hrad hvi)

/-- Entrywise nonnegativity of `vlbTildeMat` under feasible nominal generation and nonnegative
impedances. -/
theorem vlbTildeMat_nonneg {N : ℕ} (T : RadialTreeTopology N)
    {r x pGNom qGNom C : Fin N → ℝ} (hnom : IsInverterFeasible C pGNom qGNom)
    (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k) (n i : Fin N) :
    0 ≤ vlbTildeMat T r x pGNom qGNom C n i := by
  rw [vlbTildeMat_apply]
  have hi := (isInverterFeasible_iff.mp hnom) i
  linarith [neg_two_mul_le_two_mul_add (T.resistanceMatrix_nonneg hr n i)
    (T.reactanceMatrix_nonneg hx n i) hi.1 hi.2]

/-- Entrywise dominance `vlbTildeMat ≤ vlbMat` under nonnegative operating bounds. -/
theorem vlbTildeMat_le_vlbMat {N : ℕ} (T : RadialTreeTopology N) (pL qL : Fin N → ℝ)
    {r x vHatL iHatU pGNom qGNom C : Fin N → ℝ}
    (hnom : IsInverterFeasible C pGNom qGNom) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hv : ∀ m, 0 ≤ vHatL m) (hi : ∀ m, 0 ≤ iHatU m) (n i : Fin N) :
    vlbTildeMat T r x pGNom qGNom C n i ≤
      vlbMat T r x vHatL iHatU pL qL pGNom qGNom C n i := by
  rw [vlbMat_apply]
  have hnonpos : (T.lossVoltageMatrix r x * Matrix.diagonal iHatU *
      iub1Mat T vHatL pL qL pGNom qGNom C) n i ≤ 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_nonpos fun m _ ↦ ?_
    rw [Matrix.mul_diagonal]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (T.lossVoltageMatrix_nonpos hr hx n m) (hi m))
      (iub1Mat_nonneg T hv hnom m i)
  linarith

/-- Entrywise nonnegativity of `vlbMat`. -/
theorem vlbMat_nonneg {N : ℕ} (T : RadialTreeTopology N) (pL qL : Fin N → ℝ)
    {r x vHatL iHatU pGNom qGNom C : Fin N → ℝ}
    (hnom : IsInverterFeasible C pGNom qGNom) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hv : ∀ m, 0 ≤ vHatL m) (hi : ∀ m, 0 ≤ iHatU m) (n i : Fin N) :
    0 ≤ vlbMat T r x vHatL iHatU pL qL pGNom qGNom C n i :=
  (vlbTildeMat_nonneg T hnom hr hx n i).trans (vlbTildeMat_le_vlbMat T pL qL hnom hr hx hv hi n i)

/-! ### 5. Stacked Per-Slot Grid-Code Safety, Column Positivity, and LinDistFlow Relaxation -/

/-- Stacked per-slot grid-code safety guarantee: if `hbMat *ᵥ indicatorVec I ≤ hbVec`, then every
positive-voltage radial DistFlow solution under `failureInjectionSet` satisfying `vHatL m ≤ √(ν m)`
and `√(l m) ≤ iHatU m` satisfies `IsGridCodeSafe νMin νMax lMax ν l`. -/
theorem isGridCodeSafe_of_hbMat_mulVec_le_hbVec {N N' N'' : ℕ} (hN' : 4 ≤ N') (hN'' : 4 ≤ N'')
    {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x p q P Q ν l vHatL iHatU pL qL pGNom qGNom C νMin νMax lMax : Fin N → ℝ}
    {I : Finset (Fin N)}
    (hv₀ : 0 < v₀) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k) (hlMax : ∀ n, 0 ≤ lMax n)
    (hvHatL : ∀ m, 0 < vHatL m)
    (hHb : hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ indicatorVec I ≤
      hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax)
    (hpq : (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I)
    (hv : ∀ m, 0 < ν m) (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l)
    (hvi : ∀ m, vHatL m ≤ Real.sqrt (ν m) ∧ Real.sqrt (l m) ≤ iHatU m) :
    IsGridCodeSafe νMin νMax lMax ν l := by
  obtain ⟨hiub2, hvub, hvlb⟩ := (hbMat_mulVec_le_hbVec_iff N' N'' T v₀ r x vHatL iHatU pL qL
    pGNom qGNom C νMin νMax lMax (indicatorVec I)).mp hHb
  have hv_ub := voltage_le_νMax_of_vub_con hv₀ hr hx hvub hpq hv hrad
  have hv_lb := νMin_le_voltage_of_vlb_con hv₀ hr hx hvHatL hvlb hpq hv hrad hvi
  rw [isGridCodeSafe_iff, isVoltageBounded_iff]
  exact ⟨fun n ↦ ⟨hv_lb n, hv_ub n⟩,
    current_le_lMax_of_iub2_con hN' hN'' hv₀ hr hx hlMax hvHatL hiub2 hpq hv hrad hvi⟩

private lemma sum_complex_roots_shifted_eq_zero {M : ℕ} (hM : 2 ≤ M) :
    ∑ k : Fin M,
      Complex.exp ((((2 * ((k : ℕ) : ℝ) + 1) * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by
  let θ : ℝ := 2 * Real.pi / (M : ℝ)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let w : ℂ := Complex.exp (((Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I)
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rcases eq_or_lt_of_le hM with rfl | hM3
    · have hre := congrArg Complex.re h1
      have hθ2 : θ = Real.pi := by dsimp [θ]; norm_num
      simp only [ζ, hθ2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero, Real.cos_pi,
        Complex.one_re] at hre
      norm_num at hre
    · have him := congrArg Complex.im h1
      have hθ_lt : θ < Real.pi := by
        dsimp [θ]; rw [div_lt_iff₀ (by positivity)]
        have h3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity) hθ_lt
      simp only [ζ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.one_im] at him
      linarith
  have hζ_pow : ζ ^ M = 1 := by
    dsimp [ζ, θ]; rw [← Complex.exp_nat_mul]
    have hexp_arg : (M : ℂ) * (((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by push_cast; field_simp [hM_ne]
    rw [hexp_arg, Complex.exp_two_pi_mul_I]
  have hgeom : ∑ k ∈ Finset.range M, ζ ^ k = 0 := by
    rw [geom_sum_eq hζ_ne M, hζ_pow, sub_self, zero_div]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    Complex.exp ((((2 * (k : ℝ) + 1) * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I))]
  have hterm : ∀ k : ℕ,
      Complex.exp ((((2 * (k : ℝ) + 1) * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I) = w * ζ ^ k := by
    intro k; dsimp [w, ζ, θ]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hM_ne]; ring
  simp_rw [hterm, ← Finset.mul_sum, hgeom, mul_zero]

/-- For every polygon order `2 ≤ M`, the cosine weight vector `polyCosVec M` sums to zero. -/
theorem sum_polyCosVec_eq_zero {M : ℕ} (hM : 2 ≤ M) : ∑ k : Fin M, polyCosVec M k = 0 := by
  have hre := congrArg Complex.re (sum_complex_roots_shifted_eq_zero hM)
  simp only [Complex.re_sum, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero, Complex.zero_re] at hre
  simp_rw [polyCosVec_apply, ← Finset.sum_div]; rw [hre, zero_div]

/-- For every polygon order `2 ≤ M`, the sine weight vector `polySinVec M` sums to zero. -/
theorem sum_polySinVec_eq_zero {M : ℕ} (hM : 2 ≤ M) : ∑ k : Fin M, polySinVec M k = 0 := by
  have him := congrArg Complex.im (sum_complex_roots_shifted_eq_zero hM)
  simp only [Complex.im_sum, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at him
  simp_rw [polySinVec_apply, ← Finset.sum_div]; rw [him, zero_div]

/-- Closed-form column sum of `iub2Mat` for `2 ≤ N'` and `2 ≤ N''`: all four oscillating polygonal
cosine and sine terms cancel identically, leaving only the capacity-radius contribution. -/
theorem sum_iub2Mat_col_eq {N N' N'' : ℕ} (hN' : 2 ≤ N') (hN'' : 2 ≤ N'')
    (T : RadialTreeTopology N) (r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ) (i : Fin N) :
    (∑ p : Fin N'' × (Fin N' × Fin N),
        iub2Mat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C p i) =
      (N'' : ℝ) * (N' : ℝ) * ∑ n : Fin N, (vHatL n)⁻¹ * T.descendantMatrix n i * C i := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, iub2Mat_apply, Finset.sum_add_distrib]
  have h1 : ∀ (v : Fin N' → ℝ), ∑ x : Fin N', v x = 0 → ∀ f : Fin N → ℝ,
      (∑ _ : Fin N'', ∑ k' : Fin N', ∑ n : Fin N, v k' * f n) = 0 := fun v hv f ↦ by
    have hin : (∑ k' : Fin N', ∑ n : Fin N, v k' * f n) = 0 := by
      calc ∑ k' : Fin N', ∑ n : Fin N, v k' * f n
          = ∑ k' : Fin N', v k' * ∑ n : Fin N, f n :=
              Finset.sum_congr rfl fun k' _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ k' : Fin N', v k') * ∑ n : Fin N, f n := (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [hv, zero_mul]
    simp [hin]
  have h2 : ∀ (v : Fin N'' → ℝ), ∑ x : Fin N'', v x = 0 → ∀ f : Fin N → ℝ,
      (∑ k'' : Fin N'', ∑ _ : Fin N', ∑ n : Fin N, v k'' * f n) = 0 := fun v hv f ↦ by
    calc ∑ k'' : Fin N'', ∑ _ : Fin N', ∑ n : Fin N, v k'' * f n
        = ∑ k'' : Fin N'', ((N' : ℝ) * (v k'' * ∑ n : Fin N, f n)) := by
            refine Finset.sum_congr rfl fun k'' _ ↦ ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
      _ = ∑ k'' : Fin N'', v k'' * ((N' : ℝ) * ∑ n : Fin N, f n) :=
            Finset.sum_congr rfl fun k'' _ ↦ by ring
      _ = (∑ k'' : Fin N'', v k'') * ((N' : ℝ) * ∑ n : Fin N, f n) :=
            (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [hv, zero_mul]
  rw [h1 _ (sum_polyCosVec_eq_zero hN'), h1 _ (sum_polySinVec_eq_zero hN'),
    h2 _ (sum_polyCosVec_eq_zero hN''), h2 _ (sum_polySinVec_eq_zero hN''),
    zero_add, zero_add, add_zero, add_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Nonnegativity of `bfdUpdateSize (hbMat N' N'' ...) i` for `2 ≤ N'` and `2 ≤ N''` under feasible
nominal generation and nonnegative parameters. -/
theorem bfdUpdateSize_hbMat_nonneg {N N' N'' : ℕ} (hN' : 2 ≤ N') (hN'' : 2 ≤ N'')
    (T : RadialTreeTopology N) {r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ}
    (hnom : IsInverterFeasible C pGNom qGNom) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hv : ∀ m, 0 ≤ vHatL m) (hi : ∀ m, 0 ≤ iHatU m) (i : Fin N) :
    0 ≤ bfdUpdateSize (hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C) i := by
  rw [bfdUpdateSize_apply, ← Equiv.sum_comp (hbRowEquiv N N' N'')]
  simp only [Fintype.sum_sum_type, hbMat_iub2, hbMat_vub, hbMat_vlb,
    sum_iub2Mat_col_eq hN' hN'' T r x vHatL iHatU pL qL pGNom qGNom C i]
  have h1 : 0 ≤ (N'' : ℝ) * (N' : ℝ) * ∑ n : Fin N, (vHatL n)⁻¹ * T.descendantMatrix n i * C i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (hv n)) (T.descendantMatrix_nonneg n i))
        (hnom.nonneg_capacity i))
  have h2 : 0 ≤ ∑ n : Fin N, vubMat T r x pGNom qGNom C n i :=
    Finset.sum_nonneg fun n _ ↦ vubMat_nonneg T hnom n i
  have h3 : 0 ≤ ∑ n : Fin N, vlbMat T r x vHatL iHatU pL qL pGNom qGNom C n i :=
    Finset.sum_nonneg fun n _ ↦ vlbMat_nonneg T pL qL hnom hr hx hv hi n i
  linarith

private lemma self_le_resistanceMatrix_diag {N : ℕ} (T : RadialTreeTopology N)
    {d : Fin N → ℝ} (hd : ∀ k, 0 ≤ d k) (i : Fin N) :
    d i ≤ (T.descendantMatrixᵀ * Matrix.diagonal d * T.descendantMatrix) i i := by
  rw [← T.resistanceMatrix_def, T.resistanceMatrix_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hself : T.descendantMatrix i i * d i * T.descendantMatrix i i = d i := by
    rw [T.descendantMatrix_diag i]; ring
  have hrest : 0 ≤ ∑ m ∈ Finset.univ.erase i,
      T.descendantMatrix m i * d m * T.descendantMatrix m i :=
    Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (T.descendantMatrix_nonneg m i) (hd m)) (T.descendantMatrix_nonneg m i)
  linarith

/-- Strict column positivity of `hbMat`: whenever bus `i` has `0 < C i` and `0 < r i ∨ 0 < x i`,
column `i` of `hbMat` has at least one strictly positive entry. -/
theorem exists_pos_hbMat_col_of_capacity_pos {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N)
    {r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ} {i : Fin N}
    (hnom : IsInverterFeasible C pGNom qGNom) (hrx_pos : 0 < r i ∨ 0 < x i) (hCi : 0 < C i)
    (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hv : ∀ m, 0 ≤ vHatL m) (hi : ∀ m, 0 ≤ iHatU m) :
    ∃ k : Fin (N'' * (N' * N) + (N + N)),
      0 < hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C k i := by
  have hR_ge : r i ≤ T.resistanceMatrix r i i := by
    rw [T.resistanceMatrix_def]; exact self_le_resistanceMatrix_diag T hr i
  have hX_ge : x i ≤ T.reactanceMatrix x i i := by
    rw [T.reactanceMatrix_def]; exact self_le_resistanceMatrix_diag T hx i
  have hX_nn : 0 ≤ T.reactanceMatrix x i i := T.reactanceMatrix_nonneg hx i i
  have hZX_pos : 0 < impedanceMagMat T r x i i + T.reactanceMatrix x i i := by
    rw [impedanceMagMat_apply]
    rcases hrx_pos with hri | hxi
    · have hR_pos : 0 < T.resistanceMatrix r i i := hri.trans_le hR_ge
      have hZ_pos : 0 < Real.sqrt ((T.resistanceMatrix r i i) ^ 2 +
          (T.reactanceMatrix x i i) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith
    · linarith [Real.sqrt_nonneg ((T.resistanceMatrix r i i) ^ 2 + (T.reactanceMatrix x i i) ^ 2),
        hxi.trans_le hX_ge]
  have hsum_tilde : vubMat T r x pGNom qGNom C i i + vlbTildeMat T r x pGNom qGNom C i i =
      2 * (impedanceMagMat T r x i i + T.reactanceMatrix x i i) * C i := by
    rw [vubMat_apply, vlbTildeMat_apply]; ring
  have hsum_pos : 0 < vubMat T r x pGNom qGNom C i i +
      vlbMat T r x vHatL iHatU pL qL pGNom qGNom C i i := by
    have hle := vlbTildeMat_le_vlbMat T pL qL hnom hr hx hv hi i i
    have hprod_pos : 0 < 2 * (impedanceMagMat T r x i i + T.reactanceMatrix x i i) * C i := by
      positivity
    linarith
  by_cases hvub : 0 < vubMat T r x pGNom qGNom C i i
  · exact ⟨hbRowEquiv N N' N'' (Sum.inr (Sum.inl i)), by rwa [hbMat_vub]⟩
  · exact ⟨hbRowEquiv N N' N'' (Sum.inr (Sum.inr i)), by rw [hbMat_vlb]; linarith⟩

/-- Whenever every non-reference bus has `0 < C i` and `0 < r i ∨ 0 < x i`, the un-guarded greedy
loop `bfdRawRun` on `hbMat` coincides identically with `bfdRun`. -/
theorem bfdRawRun_hbMat_eq_bfdRun {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N)
    {r x vHatL iHatU pL qL pGNom qGNom C : Fin N → ℝ}
    (b : Fin (N'' * (N' * N) + (N + N)) → ℝ) (hnom : IsInverterFeasible C pGNom qGNom)
    (hrx_pos : ∀ i : Fin N, 0 < r i ∨ 0 < x i) (hC_pos : ∀ i : Fin N, 0 < C i)
    (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k) (hv : ∀ m, 0 ≤ vHatL m) (hi : ∀ m, 0 ≤ iHatU m) :
    bfdRawRun (hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C) b =
      bfdRun (hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C) b :=
  bfdRawRun_eq_bfdRun_of_exists_pos fun i ↦
    exists_pos_hbMat_col_of_capacity_pos N' N'' T hnom (hrx_pos i) (hC_pos i) hr hx hv hi

/-- Zero-capacity column vanishing: if nominal generation is feasible and `C i = 0`, then column
`i` of `hbMat` vanishes identically. -/
theorem hbMat_col_eq_zero_of_capacity_zero {N : ℕ} (N' N'' : ℕ) (T : RadialTreeTopology N)
    (r x vHatL iHatU pL qL pGNom qGNom : Fin N → ℝ) {C : Fin N → ℝ} {i : Fin N}
    (hnom : IsInverterFeasible C pGNom qGNom) (hCi : C i = 0)
    (k : Fin (N'' * (N' * N) + (N + N))) :
    hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C k i = 0 := by
  have hc0 : (pGNom i : ℂ) + Complex.I * (qGNom i : ℂ) = 0 :=
    norm_le_zero_iff.mp (hCi ▸ ((isInverterFeasible_iff.mp hnom) i).2)
  have hp0 : pGNom i = 0 := by simpa using congrArg Complex.re hc0
  have hq0 : qGNom i = 0 := by simpa using congrArg Complex.im hc0
  have hs_diff : sStarVec pL qL C i - sNomVec pL qL pGNom qGNom i = 0 := by
    rw [sStarVec_apply, sNomVec_apply, hCi, hp0, hq0, halfDiskMaxVal_zero_right]
    have hneg : ((0 - pL i : ℝ) : ℂ) + Complex.I * ((0 - qL i : ℝ) : ℂ) =
        -((pL i : ℂ) + Complex.I * (qL i : ℂ)) := by push_cast; ring
    rw [hneg, norm_neg, sub_self]
  have hiub1_zero : ∀ m : Fin N, iub1Mat T vHatL pL qL pGNom qGNom C m i = 0 := fun m ↦ by
    rw [iub1Mat_apply, hs_diff, mul_zero, mul_zero]
  have hmul_zero : ∀ A : Matrix (Fin N) (Fin N) ℝ, ∀ n : Fin N,
      (A * iub1Mat T vHatL pL qL pGNom qGNom C) n i = 0 := fun A n ↦ by
    rw [Matrix.mul_apply]; simp only [hiub1_zero, mul_zero, Finset.sum_const_zero]
  obtain ⟨s, rfl⟩ := (hbRowEquiv N N' N'').surjective k
  rcases s with ⟨k'', k', n⟩ | (n | n)
  · rw [hbMat_iub2, iub2Mat_apply, hmul_zero, hmul_zero]
    simp [Matrix.mul_diagonal, hp0, hq0, hCi]
  · rw [hbMat_vub, vubMat_apply, hCi, hp0, hq0]; ring
  · rw [hbMat_vlb, vlbMat_apply, vlbTildeMat_apply, hCi, hp0, hq0, hmul_zero]; ring

private lemma ldfHbMat_mulVec_le_of_hbMat_mulVec_le_of_nonneg {N N' N'' : ℕ}
    {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x vHatL iHatU pL qL pGNom qGNom C νMin νMax lMax u : Fin N → ℝ}
    (hnom : IsInverterFeasible C pGNom qGNom) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hv : ∀ m, 0 ≤ vHatL m) (hi : ∀ m, 0 ≤ iHatU m) (hu : ∀ i, 0 ≤ u i)
    (hHb : hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ u ≤
      hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax) :
    ldfHbMat T r x pGNom qGNom C *ᵥ u ≤ ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax := by
  obtain ⟨_, hvub, hvlb⟩ := (hbMat_mulVec_le_hbVec_iff N' N'' T v₀ r x vHatL iHatU pL qL
    pGNom qGNom C νMin νMax lMax u).mp hHb
  rw [ldfHbMat_mulVec_le_ldfHbVec_iff]
  refine ⟨hvub, fun n ↦ ?_⟩
  have hn := hvlb n; simp only [Pi.add_apply, Pi.sub_apply] at hn ⊢
  have htilde_le : (vlbTildeMat T r x pGNom qGNom C *ᵥ u) n ≤
      (vlbMat T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ u) n := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (vlbTildeMat_le_vlbMat T pL qL hnom hr hx hv hi n i) (hu i)
  have hloss_nonpos :
      (T.lossVoltageMatrix r x *ᵥ fun m ↦ iHatU m * iub1Vec T vHatL pL qL pGNom qGNom m) n ≤ 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonpos fun m _ ↦
      mul_nonpos_of_nonpos_of_nonneg (T.lossVoltageMatrix_nonpos hr hx n m)
        (mul_nonneg (hi m) (iub1Vec_nonneg T hv pL qL pGNom qGNom m))
  linarith

/-- Linearized DistFlow per-slot constraint relaxation: every update subset `I` feasible for
`(hbMat, hbVec)` is also feasible for `(ldfHbMat, ldfHbVec)`. -/
theorem ldfHbMat_mulVec_le_of_hbMat_mulVec_le {N N' N'' : ℕ}
    {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x vHatL iHatU pL qL pGNom qGNom C νMin νMax lMax : Fin N → ℝ} {I : Finset (Fin N)}
    (hnom : IsInverterFeasible C pGNom qGNom) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hv : ∀ m, 0 ≤ vHatL m) (hi : ∀ m, 0 ≤ iHatU m)
    (hHb : hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ indicatorVec I ≤
      hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax) :
    ldfHbMat T r x pGNom qGNom C *ᵥ indicatorVec I ≤
      ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax :=
  ldfHbMat_mulVec_le_of_hbMat_mulVec_le_of_nonneg hnom hr hx hv hi (indicatorVec_nonneg I) hHb

/-- Every vector bin packing schedule feasible for `(hbMat, hbVec)` is also feasible for the
linearized DistFlow baseline `(ldfHbMat, ldfHbVec)`. -/
theorem isVectorBinPackingFeasible_ldf_of_hb {N N' N'' T_slots : ℕ}
    {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x vHatL iHatU pL qL pGNom qGNom C νMin νMax lMax : Fin N → ℝ}
    {bins : Fin T_slots → Finset (Fin N)}
    (hnom : IsInverterFeasible C pGNom qGNom) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hv : ∀ m, 0 ≤ vHatL m) (hi : ∀ m, 0 ≤ iHatU m)
    (hfeas : IsVectorBinPackingFeasible
      (hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C)
      (hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax) bins) :
    IsVectorBinPackingFeasible (ldfHbMat T r x pGNom qGNom C)
      (ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax) bins := by
  rw [isVectorBinPackingFeasible_iff] at hfeas ⊢
  exact ⟨hfeas.1, fun j ↦ ldfHbMat_mulVec_le_of_hbMat_mulVec_le hnom hr hx hv hi (hfeas.2 j)⟩

/-- Singleton feasibility of `(hbMat, hbVec)` implies singleton feasibility of
`(ldfHbMat, ldfHbVec)`. -/
theorem isSingletonFeasible_ldf_of_hb {N N' N'' : ℕ}
    {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x vHatL iHatU pL qL pGNom qGNom C νMin νMax lMax : Fin N → ℝ}
    (hnom : IsInverterFeasible C pGNom qGNom) (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hv : ∀ m, 0 ≤ vHatL m) (hi : ∀ m, 0 ≤ iHatU m)
    (hfeas : IsSingletonFeasible
      (hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C)
      (hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax)) :
    IsSingletonFeasible (ldfHbMat T r x pGNom qGNom C)
      (ldfHbVec T v₀ r x pL qL pGNom qGNom νMin νMax) := by
  rw [isSingletonFeasible_iff] at hfeas ⊢
  intro i
  have hcol : hbMat N' N'' T r x vHatL iHatU pL qL pGNom qGNom C *ᵥ indicatorVec {i} ≤
      hbVec N' N'' T v₀ r x vHatL iHatU pL qL pGNom qGNom νMin νMax lMax := by
    rw [mulVec_indicatorVec_singleton]; exact hfeas i
  have hldf := ldfHbMat_mulVec_le_of_hbMat_mulVec_le hnom hr hx hv hi hcol
  rwa [mulVec_indicatorVec_singleton] at hldf

end Papers.arxiv_2307_12277
