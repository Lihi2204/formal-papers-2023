module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_16585.BoseCondensation
public import Papers.arxiv_2312_16585.MomentSystem

import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Cell-Wise Hermite Macroscopic Recovery and Critical Bose / BEC Hermite Moments

Formalization of the truncated-Hermite cell distribution and macroscopic variable recovery
(`\eqref{eq:exp-macro}` in Step 2.3 of `Algorithm 1`), together with the critical Bose,
Bose–Einstein condensate measure (`boseCondensateMeasure`), and classical Maxwellian
(`MeasureTheory.globalMaxwellian`) Hermite moment identities used in `Algorithm 1` of
Li, Lu, and Wang (`arXiv:2312.16585v1`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* Truncated cell distribution & Step 2.3 macroscopic recovery (`\eqref{eq:exp-macro}`):
  `multiIndexSingle`, `extendMomentZero_single`, `integrable_norm_sub_sq_mul_of_moments`,
  `hermiteCellDist`, `hermiteMacroDensity`, `hermiteMacroVelocity`, `hermiteMacroInternalEnergy`,
  `macroDensity_hermiteCellDist`, `macroVelocity_hermiteCellDist`,
  `macroInternalEnergy_hermiteCellDist`, `macro_eq_hermiteMacro_of_hermiteCoeff_eq`,
  `hermiteCoeff_conserved_eq_of_macro_eq`, `macro_eq_of_matchesMacroMoments`.
* Critical Bose and BEC Hermite expansion:
  `integrable_criticalBoseMaxwellian_mul_hermitePolyMV`, `hermiteCoeff_criticalBoseMaxwellian`,
  `hermiteCoeff_quantumMaxwellian_of_le`, `boseCondensateHermiteCoeff`,
  `boseCondensateHermiteCoeff_eq_sum_monomialMoment`,
  `boseCondensateHermiteCoeff_zero_mass_eq_critical`,
  `matchesCondensateMoments_hermiteCellDist_iff`, `boseCondensateHermiteCoeff_conserved_eq`.
* Classical Maxwellian moments: `classical_globalMaxwellian_moments`.

## Source correspondence

* `article_model.tex`: `\eqref{eq:exp-macro}` (lines 57–68), Step 2.3 of `\label{algo:algBGK}`
  (line 168), and `\eqref{eq:M_q_q}` (line 223).
* `article_ansatz.tex`: `\eqref{eq:condensation}` (lines 83–86) and `\eqref{eq:c_Maxwellian}`
  (lines 88–91).

## Formalization Notes

None (uses the repaired macroscopic internal energy formula in `\eqref{eq:exp-macro}` and the
repaired `(\alpha!)⁻¹` prefactor in `\eqref{eq:M_q_q}`; see `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Polynomial
open scoped Nat

namespace Papers.arxiv_2312_16585

private lemma sum_single_nat_eq {D : ℕ} (k : Fin D) (m : ℕ) :
    (∑ j : Fin D, (Pi.single k m : Fin D → ℕ) j) = m := by
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]

private lemma sum_single_one_le {D M : ℕ} (hM : 1 ≤ M) (k : Fin D) :
    (∑ j : Fin D, (Pi.single k 1 : Fin D → ℕ) j) ≤ M := by
  rw [sum_single_nat_eq]; exact hM

private lemma sum_single_two_le {D M : ℕ} (hM : 2 ≤ M) (k : Fin D) :
    (∑ j : Fin D, (Pi.single k 2 : Fin D → ℕ) j) ≤ M := by
  rw [sum_single_nat_eq]; exact hM

/-- Canonical single-coordinate multi-index $m e_k$ inside `MultiIndexBound D M` when $m \le M$.
-/
def multiIndexSingle {D M : ℕ} (k : Fin D) (m : ℕ) (hm : m ≤ M) : MultiIndexBound D M :=
  ⟨Pi.single k m, by rw [sum_single_nat_eq]; exact hm⟩

/-- Underlying function coercion of `multiIndexSingle`. -/
@[simp, grind =]
lemma multiIndexSingle_coe {D M : ℕ} (k : Fin D) (m : ℕ) (hm : m ≤ M) :
    (multiIndexSingle k m hm : Fin D → ℕ) = Pi.single k m := by rfl

/-- Evaluation of `extendMomentZero` at single-coordinate multi-index `Pi.single k m` (`m ≤ M`).
-/
lemma extendMomentZero_single {D M : ℕ} (fCoeffs : MultiIndexBound D M → ℝ) (k : Fin D) (m : ℕ)
    (hm : m ≤ M) :
    extendMomentZero M fCoeffs (Pi.single k m) = fCoeffs (multiIndexSingle k m hm) :=
  extendMomentZero_of_le fCoeffs (by rw [sum_single_nat_eq]; exact hm)

private lemma integrable_smul_of_coord_mul {D : ℕ} {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hgv : ∀ d : Fin D, Integrable (fun v ↦ v d * g v)) :
    Integrable (fun v ↦ g v • v) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin D) ↦ g v • v) =
      fun v ↦ ∑ d : Fin D, (v d * g v) • EuclideanSpace.single d (1 : ℝ) := by
    ext v j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single j (fun d _ hdj ↦ by simp [hdj.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [mul_comm]
  rw [heq]; exact integrable_finsetSum Finset.univ fun d _ ↦ (hgv d).smul_const _

/-- Centered second-moment integrability `v ↦ ‖v - u‖^2 * g v` from degree `0, 1, 2`
coordinate moments. -/
lemma integrable_norm_sub_sq_mul_of_moments {D : ℕ} {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : Integrable g) (hgv : ∀ d : Fin D, Integrable (fun v ↦ v d * g v))
    (hgv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * g v))
    (u : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun v ↦ ‖v - u‖ ^ 2 * g v) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin D) ↦ ‖v - u‖ ^ 2 * g v) =
      fun v ↦ ∑ d : Fin D, ((v d) ^ 2 * g v - 2 * u d * (v d * g v) + (u d) ^ 2 * g v) := by
    ext v; rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun d _ ↦
    ((hgv2 d).sub ((hgv d).const_mul _)).add (hg.const_mul _)

/-! ### Section 1: Cell Hermite Distribution and Step 2.3 Recovery (`\eqref{eq:exp-macro}`) -/

section CellRecovery

variable {D : ℕ}

/-- Velocity distribution in a cell reconstructed from its truncated Hermite moment vector
`fCoeffs : MultiIndexBound D M → ℝ`:
$f_M(\mathbf{v}) = \sum_{|\alpha| \le M} f_\alpha \mathcal{H}_\alpha^{\overline{\mathbf{u}},
\overline{T}}(\mathbf{v})$. -/
noncomputable def hermiteCellDist (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (M : ℕ)
    (fCoeffs : MultiIndexBound D M → ℝ) (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  hermiteSynthesis uBar TBar M (fun _ _ ↦ fCoeffs) 0 0 v

/-- Definitional unfolding of `hermiteCellDist`. -/
theorem hermiteCellDist_def (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (M : ℕ)
    (fCoeffs : MultiIndexBound D M → ℝ) :
    hermiteCellDist uBar TBar M fCoeffs =
      fun v ↦ hermiteSynthesis uBar TBar M (fun _ _ ↦ fCoeffs) 0 0 v := by rfl

/-- Pointwise evaluation of `hermiteCellDist`. -/
@[simp, grind =]
lemma hermiteCellDist_apply (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (M : ℕ)
    (fCoeffs : MultiIndexBound D M → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    hermiteCellDist uBar TBar M fCoeffs v =
      ∑ α : MultiIndexBound D M, fCoeffs α * hermiteBasisFun α.1 uBar TBar v :=
  hermiteSynthesis_apply uBar TBar M (fun _ _ ↦ fCoeffs) 0 0 v

/-- Exact Hermite coefficient recovery for `hermiteCellDist` whenever `0 < TBar`. -/
theorem hermiteCoeff_hermiteCellDist (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ}
    (hT : 0 < TBar) (M : ℕ) (fCoeffs : MultiIndexBound D M → ℝ) (β : Fin D → ℕ) :
    hermiteCoeff uBar TBar (hermiteCellDist uBar TBar M fCoeffs) β =
      extendMomentZero M fCoeffs β :=
  hermiteCoeff_hermiteSynthesis uBar hT M (fun _ _ ↦ fCoeffs) 0 0 β

/-- Macroscopic density $\rho = f_{\mathbf{0}}$ read directly from a truncated Hermite coefficient
vector (`\eqref{eq:exp-macro}`). -/
def hermiteMacroDensity {M : ℕ} (fCoeffs : MultiIndexBound D M → ℝ) : ℝ :=
  extendMomentZero M fCoeffs 0

/-- Definitional unfolding of `hermiteMacroDensity`. -/
theorem hermiteMacroDensity_def {M : ℕ} (fCoeffs : MultiIndexBound D M → ℝ) :
    hermiteMacroDensity fCoeffs = extendMomentZero M fCoeffs 0 := by rfl

/-- Pointwise evaluation of `hermiteMacroDensity`. -/
@[simp, grind =]
lemma hermiteMacroDensity_apply {M : ℕ} (fCoeffs : MultiIndexBound D M → ℝ) :
    hermiteMacroDensity fCoeffs = fCoeffs ⟨0, by simp⟩ := by
  rw [hermiteMacroDensity_def, extendMomentZero_of_le _ (by simp)]

/-- Macroscopic bulk velocity
$u_k = \overline{u}_k + (\sqrt{\overline{T}} / \rho) f_{e_k}$ computed directly from a
truncated Hermite coefficient vector (`\eqref{eq:exp-macro}`). -/
noncomputable def hermiteMacroVelocity {M : ℕ} (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (fCoeffs : MultiIndexBound D M → ℝ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun k : Fin D ↦
    uBar k + (Real.sqrt TBar / hermiteMacroDensity fCoeffs) *
      extendMomentZero M fCoeffs (Pi.single k 1)

/-- Definitional unfolding of `hermiteMacroVelocity`. -/
theorem hermiteMacroVelocity_def {M : ℕ} (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (fCoeffs : MultiIndexBound D M → ℝ) :
    hermiteMacroVelocity uBar TBar fCoeffs =
      WithLp.toLp 2 fun k : Fin D ↦
        uBar k + (Real.sqrt TBar / hermiteMacroDensity fCoeffs) *
          extendMomentZero M fCoeffs (Pi.single k 1) := by rfl

/-- Coordinatewise evaluation of `hermiteMacroVelocity`. -/
@[simp, grind =]
lemma hermiteMacroVelocity_apply {M : ℕ} (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (fCoeffs : MultiIndexBound D M → ℝ) (k : Fin D) :
    hermiteMacroVelocity uBar TBar fCoeffs k =
      uBar k + (Real.sqrt TBar / hermiteMacroDensity fCoeffs) *
        extendMomentZero M fCoeffs (Pi.single k 1) := by rfl

/-- Repaired macroscopic internal energy
$e_0 = \frac{\overline{T}}{\rho} \sum_{k=1}^D f_{2e_k} + \frac{D}{2} \overline{T} -
\frac{1}{2} \lVert \mathbf{u} - \overline{\mathbf{u}} \rVert^2$ computed directly from a
truncated Hermite coefficient vector (`\eqref{eq:exp-macro}`). -/
noncomputable def hermiteMacroInternalEnergy (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (fCoeffs : MultiIndexBound D M → ℝ) : ℝ :=
  (TBar / hermiteMacroDensity fCoeffs) *
      (∑ k : Fin D, extendMomentZero M fCoeffs (Pi.single k 2)) +
    ((D : ℝ) / 2) * TBar - (1 / 2 : ℝ) * ‖hermiteMacroVelocity uBar TBar fCoeffs - uBar‖ ^ 2

/-- Definitional unfolding of `hermiteMacroInternalEnergy`. -/
theorem hermiteMacroInternalEnergy_def (D M : ℕ) (uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (fCoeffs : MultiIndexBound D M → ℝ) :
    hermiteMacroInternalEnergy D M uBar TBar fCoeffs =
      (TBar / hermiteMacroDensity fCoeffs) *
          (∑ k : Fin D, extendMomentZero M fCoeffs (Pi.single k 2)) +
        ((D : ℝ) / 2) * TBar -
        (1 / 2 : ℝ) * ‖hermiteMacroVelocity uBar TBar fCoeffs - uBar‖ ^ 2 := by rfl

/-- Integrability of `hermiteCellDist uBar TBar M fCoeffs` on `ℝ^D` for `0 < TBar`. -/
theorem integrable_hermiteCellDist (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar)
    (M : ℕ) (fCoeffs : MultiIndexBound D M → ℝ) :
    Integrable (hermiteCellDist uBar TBar M fCoeffs) := by
  have heq : hermiteCellDist uBar TBar M fCoeffs = fun v ↦
      ∑ α : MultiIndexBound D M, fCoeffs α *
        (hermitePolyMV α.1 uBar TBar v * hermitePolyMV 0 uBar TBar v *
          globalMaxwellian 1 uBar TBar v) := by
    ext v; rw [hermiteCellDist_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hermiteBasisFun_apply, hermitePolyMV_zero, mul_one]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun α _ ↦
    (integrable_hermitePolyMV_mul_globalMaxwellian α.1 0 uBar hT 1).const_mul _

/-- Integrability of coordinate momentum `v ↦ v d * hermiteCellDist ... v` for `0 < TBar`. -/
theorem integrable_coord_mul_hermiteCellDist (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ}
    (hT : 0 < TBar) (M : ℕ) (fCoeffs : MultiIndexBound D M → ℝ) (d : Fin D) :
    Integrable (fun v ↦ v d * hermiteCellDist uBar TBar M fCoeffs v) := by
  have hvd : ∀ v : EuclideanSpace ℝ (Fin D),
      v d = Real.sqrt TBar * hermitePolyMV (Pi.single d 1) uBar TBar v +
        uBar d * hermitePolyMV 0 uBar TBar v := fun v ↦ by
    rw [hermitePolyMV_single, hermitePolyMV_zero, Polynomial.hermite_one, aeval_X, mul_one]
    have hsq : Real.sqrt TBar ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    field_simp [hsq]; ring
  have heq : (fun v ↦ v d * hermiteCellDist uBar TBar M fCoeffs v) = fun v ↦
      ∑ α : MultiIndexBound D M, (fCoeffs α * Real.sqrt TBar) *
        (hermitePolyMV (Pi.single d 1) uBar TBar v * hermitePolyMV α.1 uBar TBar v *
          globalMaxwellian 1 uBar TBar v) +
      ∑ α : MultiIndexBound D M, (fCoeffs α * uBar d) *
        (hermitePolyMV 0 uBar TBar v * hermitePolyMV α.1 uBar TBar v *
          globalMaxwellian 1 uBar TBar v) := by
    ext v
    rw [hermiteCellDist_apply, hvd v, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hermiteBasisFun_apply]; ring
  rw [heq]
  refine (integrable_finsetSum Finset.univ fun α _ ↦
    (integrable_hermitePolyMV_mul_globalMaxwellian (Pi.single d 1) α.1 uBar hT 1).const_mul
      _).add
    (integrable_finsetSum Finset.univ fun α _ ↦
      (integrable_hermitePolyMV_mul_globalMaxwellian 0 α.1 uBar hT 1).const_mul _)

/-- Vector momentum integrability `v ↦ hermiteCellDist ... v • v` for `0 < TBar`. -/
theorem integrable_smul_hermiteCellDist (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ}
    (hT : 0 < TBar) (M : ℕ) (fCoeffs : MultiIndexBound D M → ℝ) :
    Integrable (fun v ↦ hermiteCellDist uBar TBar M fCoeffs v • v) :=
  integrable_smul_of_coord_mul (integrable_coord_mul_hermiteCellDist uBar hT M fCoeffs)

/-- Integrability of `v ↦ (v d)^2 * hermiteCellDist ... v` for `0 < TBar`. -/
theorem integrable_coord_sq_mul_hermiteCellDist (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ}
    (hT : 0 < TBar) (M : ℕ) (fCoeffs : MultiIndexBound D M → ℝ) (d : Fin D) :
    Integrable (fun v ↦ (v d) ^ 2 * hermiteCellDist uBar TBar M fCoeffs v) := by
  have hherm2 : Polynomial.hermite 2 = X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ 1, Polynomial.hermite_succ 0]; simp [Polynomial.derivative_X]; ring
  have hvd2 : ∀ v : EuclideanSpace ℝ (Fin D),
      (v d) ^ 2 = TBar * hermitePolyMV (Pi.single d 2) uBar TBar v +
        2 * uBar d * Real.sqrt TBar * hermitePolyMV (Pi.single d 1) uBar TBar v +
        (TBar + (uBar d) ^ 2) * hermitePolyMV 0 uBar TBar v := fun v ↦ by
    rw [hermitePolyMV_single, hermitePolyMV_single, hermitePolyMV_zero, hherm2,
      Polynomial.hermite_one, mul_one]
    simp only [map_sub, map_pow, map_one, aeval_X, div_pow, Real.sq_sqrt hT.le]
    have hs : Real.sqrt TBar ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    field_simp [hT.ne', hs]; ring
  have heq : (fun v ↦ (v d) ^ 2 * hermiteCellDist uBar TBar M fCoeffs v) = fun v ↦
      (∑ α : MultiIndexBound D M, (fCoeffs α * TBar) *
        (hermitePolyMV (Pi.single d 2) uBar TBar v * hermitePolyMV α.1 uBar TBar v *
          globalMaxwellian 1 uBar TBar v)) +
      (∑ α : MultiIndexBound D M, (fCoeffs α * (2 * uBar d * Real.sqrt TBar)) *
        (hermitePolyMV (Pi.single d 1) uBar TBar v * hermitePolyMV α.1 uBar TBar v *
          globalMaxwellian 1 uBar TBar v)) +
      (∑ α : MultiIndexBound D M, (fCoeffs α * (TBar + (uBar d) ^ 2)) *
        (hermitePolyMV 0 uBar TBar v * hermitePolyMV α.1 uBar TBar v *
          globalMaxwellian 1 uBar TBar v)) := by
    ext v
    rw [hermiteCellDist_apply, hvd2 v, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hermiteBasisFun_apply]; ring
  rw [heq]
  exact ((integrable_finsetSum Finset.univ fun α _ ↦
      (integrable_hermitePolyMV_mul_globalMaxwellian (Pi.single d 2) α.1 uBar hT 1).const_mul
        _).add
    (integrable_finsetSum Finset.univ fun α _ ↦
      (integrable_hermitePolyMV_mul_globalMaxwellian (Pi.single d 1) α.1 uBar hT 1).const_mul
        _)).add
    (integrable_finsetSum Finset.univ fun α _ ↦
      (integrable_hermitePolyMV_mul_globalMaxwellian 0 α.1 uBar hT 1).const_mul _)

/-- Integrability of `v ↦ ‖v - u‖^2 * hermiteCellDist ... v` for any `u` and `0 < TBar`. -/
theorem integrable_norm_sub_sq_mul_hermiteCellDist (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ}
    (hT : 0 < TBar) (M : ℕ) (fCoeffs : MultiIndexBound D M → ℝ)
    (u : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun v ↦ ‖v - u‖ ^ 2 * hermiteCellDist uBar TBar M fCoeffs v) :=
  integrable_norm_sub_sq_mul_of_moments (integrable_hermiteCellDist uBar hT M fCoeffs)
    (integrable_coord_mul_hermiteCellDist uBar hT M fCoeffs)
    (integrable_coord_sq_mul_hermiteCellDist uBar hT M fCoeffs) u

/-- Macroscopic density of `hermiteCellDist uBar TBar M fCoeffs` equals
`hermiteMacroDensity fCoeffs`. -/
theorem macroDensity_hermiteCellDist (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar)
    (M : ℕ) (fCoeffs : MultiIndexBound D M → ℝ) :
    macroDensity (hermiteCellDist uBar TBar M fCoeffs) = hermiteMacroDensity fCoeffs := by
  rw [macroDensity_eq_hermiteCoeff_zero uBar TBar, hermiteCoeff_hermiteCellDist uBar hT,
    hermiteMacroDensity_def]

/-- Macroscopic bulk velocity of `hermiteCellDist uBar TBar M fCoeffs` equals
`hermiteMacroVelocity uBar TBar fCoeffs` whenever `0 < TBar` and `hermiteMacroDensity ≠ 0`. -/
theorem macroVelocity_hermiteCellDist (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ} (hT : 0 < TBar)
    (M : ℕ) {fCoeffs : MultiIndexBound D M → ℝ} (hρ : hermiteMacroDensity fCoeffs ≠ 0) :
    macroVelocity (hermiteCellDist uBar TBar M fCoeffs) =
      hermiteMacroVelocity uBar TBar fCoeffs := by
  have hρc : macroDensity (hermiteCellDist uBar TBar M fCoeffs) ≠ 0 := by
    rwa [macroDensity_hermiteCellDist uBar hT M fCoeffs]
  ext k
  rw [macroVelocity_eq_hermiteCoeff (uBar := uBar) hT hρc
      (integrable_hermiteCellDist uBar hT M fCoeffs)
      (integrable_coord_mul_hermiteCellDist uBar hT M fCoeffs) k,
    macroDensity_hermiteCellDist uBar hT M fCoeffs,
    hermiteCoeff_hermiteCellDist uBar hT M fCoeffs, hermiteMacroVelocity_apply]

/-- Macroscopic internal energy of `hermiteCellDist uBar TBar M fCoeffs` equals
`hermiteMacroInternalEnergy D M uBar TBar fCoeffs` whenever `0 < TBar` and
`hermiteMacroDensity ≠ 0`. -/
theorem macroInternalEnergy_hermiteCellDist (uBar : EuclideanSpace ℝ (Fin D)) {TBar : ℝ}
    (hT : 0 < TBar) (M : ℕ) {fCoeffs : MultiIndexBound D M → ℝ}
    (hρ : hermiteMacroDensity fCoeffs ≠ 0) :
    macroInternalEnergy (hermiteCellDist uBar TBar M fCoeffs) =
      hermiteMacroInternalEnergy D M uBar TBar fCoeffs := by
  have hρc : macroDensity (hermiteCellDist uBar TBar M fCoeffs) ≠ 0 := by
    rwa [macroDensity_hermiteCellDist uBar hT M fCoeffs]
  rw [macroInternalEnergy_eq_hermiteCoeff (uBar := uBar) hT hρc
      (integrable_hermiteCellDist uBar hT M fCoeffs)
      (integrable_coord_mul_hermiteCellDist uBar hT M fCoeffs)
      (integrable_coord_sq_mul_hermiteCellDist uBar hT M fCoeffs),
    macroDensity_hermiteCellDist uBar hT M fCoeffs,
    macroVelocity_hermiteCellDist uBar hT M hρ, hermiteMacroInternalEnergy_def]
  simp_rw [hermiteCoeff_hermiteCellDist uBar hT M fCoeffs]

/-- Any integrable velocity profile `g` whose degree `≤ 2` Hermite coefficients match `fCoeffs`
(`2 ≤ M`) has identical macroscopic `(ρ, u, e₀)` to Step 2.3 (`hermiteMacro*`). -/
theorem macro_eq_hermiteMacro_of_hermiteCoeff_eq {uBar : EuclideanSpace ℝ (Fin D)} {TBar : ℝ}
    (hT : 0 < TBar) {M : ℕ} (hM : 2 ≤ M) {fCoeffs : MultiIndexBound D M → ℝ}
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : Integrable g)
    (hgv : ∀ d : Fin D, Integrable (fun v ↦ v d * g v))
    (hgv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * g v)) (hρ : macroDensity g ≠ 0)
    (hmatch : ∀ α : MultiIndexBound D M, ∑ d : Fin D, α.1 d ≤ 2 →
      fCoeffs α = hermiteCoeff uBar TBar g α.1) :
    macroDensity g = hermiteMacroDensity fCoeffs ∧
      macroVelocity g = hermiteMacroVelocity uBar TBar fCoeffs ∧
      macroInternalEnergy g = hermiteMacroInternalEnergy D M uBar TBar fCoeffs := by
  have hc0 : hermiteMacroDensity fCoeffs = macroDensity g := by
    rw [hermiteMacroDensity_apply, hmatch ⟨0, by simp⟩ (by simp),
      ← macroDensity_eq_hermiteCoeff_zero uBar TBar g]
  have hc1 : ∀ k : Fin D, extendMomentZero M fCoeffs (Pi.single k 1) =
      hermiteCoeff uBar TBar g (Pi.single k 1) := fun k ↦ by
    have hs1 := sum_single_one_le (by omega : 1 ≤ M) k
    rw [extendMomentZero_of_le fCoeffs hs1,
      hmatch ⟨Pi.single k 1, hs1⟩ (by rw [sum_single_nat_eq]; omega)]
  have hc2 : ∀ k : Fin D, extendMomentZero M fCoeffs (Pi.single k 2) =
      hermiteCoeff uBar TBar g (Pi.single k 2) := fun k ↦ by
    have hs2 := sum_single_two_le hM k
    rw [extendMomentZero_of_le fCoeffs hs2,
      hmatch ⟨Pi.single k 2, hs2⟩ (by rw [sum_single_nat_eq])]
  have hu : macroVelocity g = hermiteMacroVelocity uBar TBar fCoeffs := by
    ext k
    rw [macroVelocity_eq_hermiteCoeff (uBar := uBar) hT hρ hg hgv k, hermiteMacroVelocity_apply,
      hc0, hc1 k]
  refine ⟨hc0.symm, hu, ?_⟩
  rw [macroInternalEnergy_eq_hermiteCoeff (uBar := uBar) hT hρ hg hgv hgv2,
    hermiteMacroInternalEnergy_def, hc0, hu]
  simp_rw [hc2]

/-- Equivalence of conserved moments between an integrable velocity profile `g` and `fCoeffs`
(`0`, `e_d`, `∑ 2e_d`) from matching macroscopic variables `(ρ, u, e₀)` (`2 ≤ M`). -/
theorem hermiteCoeff_conserved_eq_of_macro_eq {uBar : EuclideanSpace ℝ (Fin D)} {TBar : ℝ}
    (hT : 0 < TBar) {M : ℕ} (hM : 2 ≤ M) {fCoeffs : MultiIndexBound D M → ℝ}
    (hρ_ne : hermiteMacroDensity fCoeffs ≠ 0) {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : Integrable g) (hgv : ∀ d : Fin D, Integrable (fun v ↦ v d * g v))
    (hgv2 : ∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * g v))
    (hρ : macroDensity g = hermiteMacroDensity fCoeffs)
    (hu : macroVelocity g = hermiteMacroVelocity uBar TBar fCoeffs)
    (he₀ : macroInternalEnergy g = hermiteMacroInternalEnergy D M uBar TBar fCoeffs) :
    hermiteCoeff uBar TBar g 0 = fCoeffs ⟨0, by simp⟩ ∧
      (∀ d : Fin D, hermiteCoeff uBar TBar g (Pi.single d 1) =
        fCoeffs (multiIndexSingle d 1 (by omega))) ∧
      (∑ d : Fin D, hermiteCoeff uBar TBar g (Pi.single d 2)) =
        ∑ d : Fin D, fCoeffs (multiIndexSingle d 2 hM) := by
  have hgρ_ne : macroDensity g ≠ 0 := by rwa [hρ]
  have hs_ne : Real.sqrt TBar ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [← macroDensity_eq_hermiteCoeff_zero uBar TBar g, hρ, hermiteMacroDensity_apply]
  · intro d
    have hvd := congrFun (congrArg WithLp.ofLp hu) d
    change macroVelocity g d = hermiteMacroVelocity uBar TBar fCoeffs d at hvd
    rw [macroVelocity_eq_hermiteCoeff (uBar := uBar) hT hgρ_ne hg hgv d,
      hermiteMacroVelocity_apply, hρ, extendMomentZero_single (hm := (by omega : 1 ≤ M))] at hvd
    have hmul : (Real.sqrt TBar / hermiteMacroDensity fCoeffs) *
        hermiteCoeff uBar TBar g (Pi.single d 1) =
        (Real.sqrt TBar / hermiteMacroDensity fCoeffs) *
          fCoeffs (multiIndexSingle d 1 (by omega)) := by linarith
    exact mul_left_cancel₀ (div_ne_zero hs_ne hρ_ne) hmul
  · have he := he₀
    rw [macroInternalEnergy_eq_hermiteCoeff (uBar := uBar) hT hgρ_ne hg hgv hgv2,
      hermiteMacroInternalEnergy_def, hρ, hu] at he
    have hmul : (TBar / hermiteMacroDensity fCoeffs) *
        (∑ d : Fin D, hermiteCoeff uBar TBar g (Pi.single d 2)) =
        (TBar / hermiteMacroDensity fCoeffs) *
          ∑ d : Fin D, extendMomentZero M fCoeffs (Pi.single d 2) := by linarith
    rw [mul_left_cancel₀ (div_ne_zero hT.ne' hρ_ne) hmul]
    simp_rw [extendMomentZero_single (hm := hM)]

/-- Moment matching `MatchesMacroMoments Mq g` implies exact equality of `macroDensity`,
`macroVelocity`, and `macroInternalEnergy`. -/
lemma macro_eq_of_matchesMacroMoments {Mq g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hmom : MatchesMacroMoments Mq g) :
    macroDensity Mq = macroDensity g ∧
      macroVelocity Mq = macroVelocity g ∧
      macroInternalEnergy Mq = macroInternalEnergy g := by
  have hρ : macroDensity Mq = macroDensity g := by rw [macroDensity_def, macroDensity_def, hmom.1]
  have hu : macroVelocity Mq = macroVelocity g := by
    rw [macroVelocity_def, macroVelocity_def, hρ, hmom.2.1]
  refine ⟨hρ, hu, ?_⟩
  rw [macroInternalEnergy_def, macroInternalEnergy_def, hρ, hu, hmom.2.2]

end CellRecovery

/-! ### Section 2: Critical Bose & Condensate Equilibrium Hermite Coefficients -/

section CriticalAndCondensateHermite

variable {D : ℕ}

/-- Bochner integrability of `criticalBoseMaxwellian u T θ₀ * hermitePolyMV α uBar TBar` on
`ℝ^D` for `3 ≤ D`, `0 < T`, and `θ₀ < 0`. -/
theorem integrable_criticalBoseMaxwellian_mul_hermitePolyMV (hD : 3 ≤ D) {T θ₀ : ℝ}
    (hT : 0 < T) (hθ : θ₀ < 0) (u uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ)
    (α : Fin D → ℕ) :
    Integrable (fun v ↦ criticalBoseMaxwellian u T θ₀ v * hermitePolyMV α uBar TBar v) := by
  have hz : 0 < -θ₀⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hθ)
  have hcrit : (-θ₀⁻¹) * θ₀ = -1 := by rw [neg_mul, inv_mul_cancel₀ hθ.ne]
  let G : EuclideanSpace ℝ (Fin D) → ℝ := fun w ↦
    ∑ β ∈ multiIndexBox α, hermiteShiftCoeff (uBar - u) TBar α β *
      (quantumMaxwellian (-θ₀⁻¹) 0 T θ₀ w * velocityMonomial β w)
  have hG_int : Integrable G volume := integrable_finsetSum _ fun β _ ↦
    (integrable_quantumMaxwellian_mul_velocityMonomial_of_bose_critical hz hT hcrit
      (by omega : 2 < (∑ d : Fin D, β d) + D)).const_mul _
  have hsh : (fun v ↦ criticalBoseMaxwellian u T θ₀ v * hermitePolyMV α uBar TBar v) =
      fun v ↦ G (v - u) := by
    ext v; dsimp only [G]
    rw [criticalBoseMaxwellian_apply, quantumMaxwellian_def, quantumMaxwellian_def, sub_zero,
      hermitePolyMV_sub α uBar u, hermitePolyMV_eq_sum_velocityMonomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hsh]; exact hG_int.comp_sub_right u

/-- Exact Hermite expansion of `criticalBoseMaxwellian u T θ₀` (`z = -θ₀⁻¹`) on `ℝ^D` for
`3 ≤ D`, `0 < T`, and `θ₀ < 0`. -/
theorem hermiteCoeff_criticalBoseMaxwellian (hD : 3 ≤ D) {T θ₀ : ℝ} (hT : 0 < T) (hθ : θ₀ < 0)
    (u uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (α : Fin D → ℕ) :
    hermiteCoeff uBar TBar (criticalBoseMaxwellian u T θ₀) α =
      (∏ d : Fin D, ((α d)! : ℝ))⁻¹ * ∑ β ∈ multiIndexBox α,
        hermiteShiftCoeff (uBar - u) TBar α β * maxwellianMonomialMoment (-θ₀⁻¹) 0 T θ₀ β := by
  have hz : 0 < -θ₀⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hθ)
  have hcrit : (-θ₀⁻¹) * θ₀ = -1 := by rw [neg_mul, inv_mul_cancel₀ hθ.ne]
  rw [hermiteCoeff_apply]; congr 1
  let G : EuclideanSpace ℝ (Fin D) → ℝ := fun w ↦
    quantumMaxwellian (-θ₀⁻¹) 0 T θ₀ w * hermitePolyMV α (uBar - u) TBar w
  have hshift : (fun v ↦ criticalBoseMaxwellian u T θ₀ v * hermitePolyMV α uBar TBar v) =
      fun v ↦ G (v - u) := by
    ext v; dsimp only [G]
    rw [criticalBoseMaxwellian_apply, quantumMaxwellian_def, quantumMaxwellian_def, sub_zero,
      hermitePolyMV_sub α uBar u]
  rw [hshift, integral_sub_right_eq_self G u]
  have hexp : G = fun w ↦ ∑ β ∈ multiIndexBox α, hermiteShiftCoeff (uBar - u) TBar α β *
      (quantumMaxwellian (-θ₀⁻¹) 0 T θ₀ w * velocityMonomial β w) := by
    ext w; dsimp only [G]
    rw [hermitePolyMV_eq_sum_velocityMonomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  have hbox_int : ∀ β ∈ multiIndexBox α, Integrable
      (fun w ↦ hermiteShiftCoeff (uBar - u) TBar α β *
        (quantumMaxwellian (-θ₀⁻¹) 0 T θ₀ w * velocityMonomial β w)) volume := fun β _ ↦
    (integrable_quantumMaxwellian_mul_velocityMonomial_of_bose_critical hz hT hcrit
      (by omega : 2 < (∑ d : Fin D, β d) + D)).const_mul _
  rw [hexp, integral_finsetSum _ hbox_int]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [integral_const_mul, maxwellianMonomialMoment_def]

/-- Unified Hermite coefficient formula `\eqref{eq:M_q_q}` for `quantumMaxwellian z u T θ₀`
covering both subcritical `-1 < z * θ₀` (any `D`) and critical Bose `z * θ₀ = -1` (`3 ≤ D`). -/
theorem hermiteCoeff_quantumMaxwellian_of_le {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hdom : -1 < z * θ₀ ∨ (z * θ₀ = -1 ∧ 3 ≤ D))
    (u uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (α : Fin D → ℕ) :
    hermiteCoeff uBar TBar (quantumMaxwellian z u T θ₀) α =
      (∏ d : Fin D, ((α d)! : ℝ))⁻¹ * ∑ β ∈ multiIndexBox α,
        hermiteShiftCoeff (uBar - u) TBar α β * maxwellianMonomialMoment z 0 T θ₀ β := by
  rcases hdom with hsub | ⟨hcrit, hD3⟩
  · have hθz : 0 < z⁻¹ + θ₀ := by
      have : z * (z⁻¹ + θ₀) = 1 + z * θ₀ := by rw [mul_add, mul_inv_cancel₀ hz.ne']
      nlinarith
    exact hermiteCoeff_quantumMaxwellian hz hT hθz u uBar TBar α
  · have hθn : θ₀ < 0 := by nlinarith
    have hz_eq : z = -θ₀⁻¹ := by field_simp [hθn.ne]; linarith
    subst hz_eq
    simpa only [criticalBoseMaxwellian_def] using
      hermiteCoeff_criticalBoseMaxwellian hD3 hT hθn u uBar TBar α

/-- Hermite moment coefficient $\tilde{\mathcal{M}}_{q,\alpha} =
(\alpha!)^{-1} \int_{\mathbb{R}^D} H_\alpha^{\overline{\mathbf{u}}, \overline{T}}(\mathbf{v})
\,\mathrm{d}\tilde{\mathcal{M}}_q(\mathbf{v})$ of the measure-valued BEC steady state
`boseCondensateMeasure m₀ u T θ₀`. -/
noncomputable def boseCondensateHermiteCoeff (uBar : EuclideanSpace ℝ (Fin D)) (TBar m₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ) (α : Fin D → ℕ) : ℝ :=
  (∏ d : Fin D, ((α d)! : ℝ))⁻¹ *
    ∫ v, hermitePolyMV α uBar TBar v ∂boseCondensateMeasure m₀ u T θ₀

/-- Definitional unfolding of `boseCondensateHermiteCoeff`. -/
theorem boseCondensateHermiteCoeff_def (uBar : EuclideanSpace ℝ (Fin D)) (TBar m₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ) (α : Fin D → ℕ) :
    boseCondensateHermiteCoeff uBar TBar m₀ u T θ₀ α =
      (∏ d : Fin D, ((α d)! : ℝ))⁻¹ *
        ∫ v, hermitePolyMV α uBar TBar v ∂boseCondensateMeasure m₀ u T θ₀ := by rfl

/-- Pointwise evaluation of `boseCondensateHermiteCoeff`. -/
@[simp, grind =]
lemma boseCondensateHermiteCoeff_apply (uBar : EuclideanSpace ℝ (Fin D)) (TBar m₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ) (α : Fin D → ℕ) :
    boseCondensateHermiteCoeff uBar TBar m₀ u T θ₀ α =
      (∏ d : Fin D, ((α d)! : ℝ))⁻¹ *
        ∫ v, hermitePolyMV α uBar TBar v ∂boseCondensateMeasure m₀ u T θ₀ := by rfl

/-- Closed-form monomial evaluation of `boseCondensateHermiteCoeff` separating the condensate
Dirac contribution `m₀ * H_α(u)` and thermal critical-Bose polylogarithm moments (`3 ≤ D`). -/
theorem boseCondensateHermiteCoeff_eq_sum_monomialMoment (hD : 3 ≤ D) {m₀ T θ₀ : ℝ}
    (hm₀ : 0 ≤ m₀) (hT : 0 < T) (hθ : θ₀ < 0) (u uBar : EuclideanSpace ℝ (Fin D))
    (TBar : ℝ) (α : Fin D → ℕ) :
    boseCondensateHermiteCoeff uBar TBar m₀ u T θ₀ α =
      (∏ d : Fin D, ((α d)! : ℝ))⁻¹ * (m₀ * hermitePolyMV α uBar TBar u +
        ∑ β ∈ multiIndexBox α, hermiteShiftCoeff (uBar - u) TBar α β *
          maxwellianMonomialMoment (-θ₀⁻¹) 0 T θ₀ β) := by
  have hint : Integrable (fun v ↦ hermitePolyMV α uBar TBar v *
      criticalBoseMaxwellian u T θ₀ v) volume := by
    simpa only [mul_comm] using integrable_criticalBoseMaxwellian_mul_hermitePolyMV hD hT hθ u
      uBar TBar α
  rw [boseCondensateHermiteCoeff_apply, integral_boseCondensateMeasure hm₀ hT hθ u hint]
  have hcrit := hermiteCoeff_criticalBoseMaxwellian hD hT hθ u uBar TBar α
  rw [hermiteCoeff_apply] at hcrit
  have hfac : (∏ d : Fin D, ((α d)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun d _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have heq : (∫ v, hermitePolyMV α uBar TBar v * criticalBoseMaxwellian u T θ₀ v) =
      ∑ β ∈ multiIndexBox α, hermiteShiftCoeff (uBar - u) TBar α β *
        maxwellianMonomialMoment (-θ₀⁻¹) 0 T θ₀ β := by
    have hmul := congrArg ((∏ d : Fin D, ((α d)! : ℝ)) * ·) hcrit
    rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul, ← mul_assoc, mul_inv_cancel₀ hfac,
      one_mul] at hmul
    simpa only [mul_comm] using hmul
  rw [heq]

/-- Consistency at zero condensate mass: `boseCondensateHermiteCoeff uBar TBar 0 u T θ₀ α`
reduces identically to `hermiteCoeff uBar TBar (criticalBoseMaxwellian u T θ₀) α`. -/
theorem boseCondensateHermiteCoeff_zero_mass_eq_critical (hD : 3 ≤ D) {T θ₀ : ℝ} (hT : 0 < T)
    (hθ : θ₀ < 0) (u uBar : EuclideanSpace ℝ (Fin D)) (TBar : ℝ) (α : Fin D → ℕ) :
    boseCondensateHermiteCoeff uBar TBar 0 u T θ₀ α =
      hermiteCoeff uBar TBar (criticalBoseMaxwellian u T θ₀) α := by
  rw [boseCondensateHermiteCoeff_eq_sum_monomialMoment hD le_rfl hT hθ u uBar TBar α, zero_mul,
    zero_add, hermiteCoeff_criticalBoseMaxwellian hD hT hθ u uBar TBar α]

/-- Moment-matching equivalence between `boseCondensateMeasure m₀ u T θ₀` (with
`u = hermiteMacroVelocity uBar TBar fCoeffs`) and `hermiteCellDist uBar TBar M fCoeffs`. -/
theorem matchesCondensateMoments_hermiteCellDist_iff (hD : 3 ≤ D) {m₀ T θ₀ TBar : ℝ}
    (hm₀ : 0 ≤ m₀) (hT : 0 < T) (hθ : θ₀ < 0) (hTBar : 0 < TBar) {M : ℕ}
    (uBar : EuclideanSpace ℝ (Fin D)) (fCoeffs : MultiIndexBound D M → ℝ)
    (hρ : hermiteMacroDensity fCoeffs ≠ 0) :
    let u := hermiteMacroVelocity uBar TBar fCoeffs
    let ρ := hermiteMacroDensity fCoeffs
    let e₀ := hermiteMacroInternalEnergy D M uBar TBar fCoeffs
    MatchesCondensateMoments m₀ u T θ₀ (hermiteCellDist uBar TBar M fCoeffs) ↔
      (∫ _v, (1 : ℝ) ∂boseCondensateMeasure m₀ u T θ₀) = ρ ∧
        (∫ v, ‖v - u‖ ^ 2 ∂boseCondensateMeasure m₀ u T θ₀) = 2 * ρ * e₀ := by
  intro u ρ e₀
  let fDist := hermiteCellDist uBar TBar M fCoeffs
  have hρ_eq : macroDensity fDist = ρ := macroDensity_hermiteCellDist uBar hTBar M fCoeffs
  have hu_eq : macroVelocity fDist = u := macroVelocity_hermiteCellDist uBar hTBar M hρ
  have hf_ρ : (∫ v, fDist v) = ρ := by rw [← macroDensity_def, hρ_eq]
  have hf_v : (∫ v, fDist v • v) = ρ • u := by
    rw [← hρ_eq, ← hu_eq, macroVelocity_def, smul_smul,
      mul_inv_cancel₀ (by rwa [hρ_eq]), one_smul]
  have hf_e : (∫ v, ‖v - u‖ ^ 2 * fDist v) = 2 * ρ * e₀ := by
    have he := macroInternalEnergy_hermiteCellDist uBar hTBar M hρ
    change macroInternalEnergy fDist = e₀ at he
    rw [macroInternalEnergy_def, hρ_eq, hu_eq] at he
    have hρ' : ρ ≠ 0 := hρ
    have hdiv : (2 * ρ) * ((2 * ρ)⁻¹ * ∫ v, ‖v - u‖ ^ 2 * fDist v) =
        ∫ v, ‖v - u‖ ^ 2 * fDist v := by field_simp [hρ']
    calc (∫ v, ‖v - u‖ ^ 2 * fDist v) = (2 * ρ) * ((2 * ρ)⁻¹ * ∫ v, ‖v - u‖ ^ 2 * fDist v) :=
          hdiv.symm
      _ = 2 * ρ * e₀ := by rw [he]
  have h1_eq : (boseCondensateMeasure m₀ u T θ₀).real Set.univ =
      ∫ _v, (1 : ℝ) ∂boseCondensateMeasure m₀ u T θ₀ := by
    rw [integral_const, smul_eq_mul, mul_one]
  have hid_eq : (∫ v, v ∂boseCondensateMeasure m₀ u T θ₀) =
      (∫ _v, (1 : ℝ) ∂boseCondensateMeasure m₀ u T θ₀) • u := by
    rw [integral_id_boseCondensateMeasure hD hm₀ hT hθ u,
      integral_one_boseCondensateMeasure hD hm₀ hT hθ u]
  rw [matchesCondensateMoments_iff, h1_eq, hf_ρ, hf_v, hf_e]
  constructor
  · exact fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩
  · exact fun ⟨h1, h3⟩ ↦ ⟨h1, by rw [hid_eq, h1], h3⟩

/-- Conserved Hermite moments (`0`, `e_d`, `∑ 2e_d`) of `boseCondensateHermiteCoeff` match
`fCoeffs` identically whenever `(m₀, T)` matches `(ρ, e₀)` of `fCoeffs` (`3 ≤ D`, `2 ≤ M`). -/
theorem boseCondensateHermiteCoeff_conserved_eq (hD : 3 ≤ D) {m₀ T θ₀ TBar : ℝ}
    (hm₀ : 0 ≤ m₀) (hT : 0 < T) (hθ : θ₀ < 0) (hTBar : 0 < TBar) {M : ℕ} (hM : 2 ≤ M)
    (uBar : EuclideanSpace ℝ (Fin D)) (fCoeffs : MultiIndexBound D M → ℝ)
    (hρ : hermiteMacroDensity fCoeffs ≠ 0)
    (hmass : (∫ _v, (1 : ℝ) ∂boseCondensateMeasure m₀
      (hermiteMacroVelocity uBar TBar fCoeffs) T θ₀) = hermiteMacroDensity fCoeffs)
    (henergy : (∫ v, ‖v - hermiteMacroVelocity uBar TBar fCoeffs‖ ^ 2
      ∂boseCondensateMeasure m₀ (hermiteMacroVelocity uBar TBar fCoeffs) T θ₀) =
      2 * hermiteMacroDensity fCoeffs * hermiteMacroInternalEnergy D M uBar TBar fCoeffs) :
    let u := hermiteMacroVelocity uBar TBar fCoeffs
    MatchesCondensateMoments m₀ u T θ₀ (hermiteCellDist uBar TBar M fCoeffs) ∧
      boseCondensateHermiteCoeff uBar TBar m₀ u T θ₀ 0 = fCoeffs ⟨0, by simp⟩ ∧
      (∀ d : Fin D, boseCondensateHermiteCoeff uBar TBar m₀ u T θ₀ (Pi.single d 1) =
        fCoeffs (multiIndexSingle d 1 (by omega))) ∧
      (∑ d : Fin D, boseCondensateHermiteCoeff uBar TBar m₀ u T θ₀ (Pi.single d 2)) =
        ∑ d : Fin D, fCoeffs (multiIndexSingle d 2 hM) := by
  intro u
  let ρ := hermiteMacroDensity fCoeffs
  let e₀ := hermiteMacroInternalEnergy D M uBar TBar fCoeffs
  let μ := boseCondensateMeasure m₀ u T θ₀
  have hmom : MatchesCondensateMoments m₀ u T θ₀ (hermiteCellDist uBar TBar M fCoeffs) :=
    (matchesCondensateMoments_hermiteCellDist_iff hD hm₀ hT hθ hTBar uBar fCoeffs hρ).mpr
      ⟨hmass, henergy⟩
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_boseCondensateMeasure hD m₀ u hT hθ
  have hid_int : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ v) μ := by
    rw [integrable_boseCondensateMeasure_iff hT hθ u]
    exact integrable_smul_criticalBoseMaxwellian hD hT hθ u
  have hnorm_sub_int : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ ‖v - u‖ ^ 2) μ := by
    rw [integrable_boseCondensateMeasure_iff hT hθ u]
    simpa only [smul_eq_mul, mul_comm] using
      integrable_norm_sub_sq_mul_criticalBoseMaxwellian hD hT hθ u
  have hnorm_uBar_int : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ ‖v - uBar‖ ^ 2) μ := by
    have heq : (fun v : EuclideanSpace ℝ (Fin D) ↦ ‖v - uBar‖ ^ 2) = fun v ↦
        ‖v - u‖ ^ 2 + 2 * inner ℝ (u - uBar) (v - u) + ‖u - uBar‖ ^ 2 := by
      ext v
      have hsplit : v - uBar = (v - u) + (u - uBar) := by abel
      rw [hsplit, norm_add_sq_real, real_inner_comm]
    rw [heq]
    have hsub_v : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ v - u) μ :=
      hid_int.sub (integrable_const u)
    have hlin : Integrable (fun v ↦ 2 * inner ℝ (u - uBar) (v - u)) μ :=
      ((innerSL ℝ (u - uBar)).integrable_comp hsub_v).const_mul 2
    exact (hnorm_sub_int.add hlin).add (integrable_const _)
  have hmass' : (∫ _v, (1 : ℝ) ∂μ) = ρ := hmass
  have hμ_univ : μ.real Set.univ = ρ := by simpa using hmass'
  have henergy' : (∫ v, ‖v - u‖ ^ 2 ∂μ) = 2 * ρ * e₀ := henergy
  have h0 : boseCondensateHermiteCoeff uBar TBar m₀ u T θ₀ 0 = fCoeffs ⟨0, by simp⟩ := by
    rw [boseCondensateHermiteCoeff_apply]
    simp only [Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, inv_one,
      one_mul, hermitePolyMV_zero]
    exact hmass'.trans (hermiteMacroDensity_apply fCoeffs)
  have h1 : ∀ d : Fin D, boseCondensateHermiteCoeff uBar TBar m₀ u T θ₀ (Pi.single d 1) =
      fCoeffs (multiIndexSingle d 1 (by omega)) := fun d ↦ by
    have hfac1 : (∏ j : Fin D, (((Pi.single d 1 : Fin D → ℕ) j)! : ℝ)) = 1 := by
      rw [Finset.prod_eq_single d (fun j _ hjd ↦ by simp [Pi.single_eq_of_ne hjd])
        (fun hd ↦ absurd (Finset.mem_univ d) hd)]
      simp
    have hcoord_int : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ v d) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) d).integrable_comp hid_int
    have hcoord_val : (∫ v : EuclideanSpace ℝ (Fin D), v d ∂μ) = ρ * u d := by
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) d).integral_comp_comm hid_int
      have hid_val : (∫ v, v ∂μ) = ρ • u := by
        rw [integral_id_boseCondensateMeasure hD hm₀ hT hθ u,
          ← integral_one_boseCondensateMeasure hD hm₀ hT hθ u, hmass']
      rw [hid_val] at hc
      simpa [PiLp.smul_apply, smul_eq_mul] using hc
    have hpt : (fun v : EuclideanSpace ℝ (Fin D) ↦
          hermitePolyMV (Pi.single d 1) uBar TBar v) =
        fun v ↦ (Real.sqrt TBar)⁻¹ * (v d - uBar d) := by
      ext v; rw [hermitePolyMV_single, Polynomial.hermite_one, aeval_X, div_eq_inv_mul]
    rw [boseCondensateHermiteCoeff_apply, hfac1, inv_one, one_mul, hpt, integral_const_mul,
      integral_sub hcoord_int (integrable_const _), integral_const, smul_eq_mul, hμ_univ,
      hcoord_val]
    have hu_eq : u d = uBar d + (Real.sqrt TBar / ρ) *
        fCoeffs (multiIndexSingle d 1 (by omega)) := by
      dsimp [u, ρ]
      rw [hermiteMacroVelocity_apply, extendMomentZero_single]
    have hs : Real.sqrt TBar ≠ 0 := (Real.sqrt_pos.mpr hTBar).ne'
    have hρ' : ρ ≠ 0 := hρ
    rw [hu_eq]; field_simp [hs, hρ']; ring
  have h2 : (∑ d : Fin D, boseCondensateHermiteCoeff uBar TBar m₀ u T θ₀ (Pi.single d 2)) =
      ∑ d : Fin D, fCoeffs (multiIndexSingle d 2 hM) := by
    have hfac2 : ∀ d : Fin D,
        (∏ j : Fin D, (((Pi.single d 2 : Fin D → ℕ) j)! : ℝ)) = 2 := fun d ↦ by
      rw [Finset.prod_eq_single d (fun j _ hjd ↦ by simp [Pi.single_eq_of_ne hjd])
        (fun hd ↦ absurd (Finset.mem_univ d) hd)]
      norm_num [Nat.factorial]
    have hherm2 : Polynomial.hermite 2 = X ^ 2 - 1 := by
      rw [Polynomial.hermite_succ 1, Polynomial.hermite_succ 0]
      simp [Polynomial.derivative_X]; ring
    have hd_int : ∀ d : Fin D,
        Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦
          hermitePolyMV (Pi.single d 2) uBar TBar v) μ := fun d ↦ by
      have hle : ∀ v : EuclideanSpace ℝ (Fin D),
          |hermitePolyMV (Pi.single d 2) uBar TBar v| ≤ TBar⁻¹ * ‖v - uBar‖ ^ 2 + 1 :=
        fun v ↦ by
          rw [hermitePolyMV_single, hherm2]
          simp only [map_sub, map_pow, map_one, aeval_X, div_pow, Real.sq_sqrt hTBar.le]
          have hsq : (v d - uBar d) ^ 2 ≤ ‖v - uBar‖ ^ 2 := by
            have := PiLp.norm_apply_le (v - uBar) d
            have h1' := pow_le_pow_left₀ (abs_nonneg _) (by simpa using this) 2
            simpa [sq_abs] using h1'
          have hbound := abs_sub ((v d - uBar d) ^ 2 / TBar) (1 : ℝ)
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hTBar.le), abs_one] at hbound
          refine hbound.trans ?_
          rw [div_eq_inv_mul]
          linarith [mul_le_mul_of_nonneg_left hsq (inv_pos.mpr hTBar).le]
      have hm : AEStronglyMeasurable
          (fun v : EuclideanSpace ℝ (Fin D) ↦ hermitePolyMV (Pi.single d 2) uBar TBar v) μ :=
        (continuous_hermitePolyMV (Pi.single d 2) uBar TBar).aestronglyMeasurable
      exact ((hnorm_uBar_int.const_mul TBar⁻¹).add (integrable_const 1)).mono' hm
        (Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hle v)
    have hsum_pt : (fun v : EuclideanSpace ℝ (Fin D) ↦
          ∑ d : Fin D, hermitePolyMV (Pi.single d 2) uBar TBar v) =
        fun v ↦ (TBar⁻¹ * ‖v - u‖ ^ 2 + 2 * TBar⁻¹ * inner ℝ (u - uBar) (v - u) +
          (TBar⁻¹ * ‖u - uBar‖ ^ 2 - (D : ℝ))) := by
      ext v
      have heach : ∀ d : Fin D, hermitePolyMV (Pi.single d 2) uBar TBar v =
          (v d - uBar d) ^ 2 / TBar - 1 := fun d ↦ by
        rw [hermitePolyMV_single, hherm2]
        simp only [map_sub, map_pow, map_one, aeval_X, div_pow, Real.sq_sqrt hTBar.le]
      simp_rw [heach, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hnorm : (∑ d : Fin D, (v d - uBar d) ^ 2) = ‖v - uBar‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun d _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      have hsplit : v - uBar = (v - u) + (u - uBar) := by abel
      rw [hnorm, hsplit, norm_add_sq_real, real_inner_comm]
      field_simp [hTBar.ne']; ring
    have hsub_v : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ v - u) μ :=
      hid_int.sub (integrable_const u)
    have hsub_int0 : (∫ v : EuclideanSpace ℝ (Fin D), v - u ∂μ) = 0 := by
      have hid_val : (∫ v, v ∂μ) = ρ • u := by
        rw [integral_id_boseCondensateMeasure hD hm₀ hT hθ u,
          ← integral_one_boseCondensateMeasure hD hm₀ hT hθ u, hmass']
      rw [integral_sub hid_int (integrable_const u), integral_const, hμ_univ, hid_val,
        sub_self]
    have hinner_zero : (∫ v : EuclideanSpace ℝ (Fin D),
        2 * TBar⁻¹ * inner ℝ (u - uBar) (v - u) ∂μ) = 0 := by
      have hin : (∫ v : EuclideanSpace ℝ (Fin D), inner ℝ (u - uBar) (v - u) ∂μ) = 0 := by
        have hc := (innerSL ℝ (u - uBar)).integral_comp_comm hsub_v
        rw [hsub_int0, map_zero] at hc
        exact hc
      rw [integral_const_mul, hin, mul_zero]
    have hnorm_sub_c : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ TBar⁻¹ * ‖v - u‖ ^ 2) μ :=
      hnorm_sub_int.const_mul TBar⁻¹
    have hlin_c : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦
        2 * TBar⁻¹ * inner ℝ (u - uBar) (v - u)) μ :=
      ((innerSL ℝ (u - uBar)).integrable_comp hsub_v).const_mul _
    simp_rw [boseCondensateHermiteCoeff_apply, hfac2, ← Finset.mul_sum]
    rw [← integral_finsetSum Finset.univ fun d _ ↦ hd_int d, hsum_pt,
      integral_add (f := fun v ↦ TBar⁻¹ * ‖v - u‖ ^ 2 + 2 * TBar⁻¹ * inner ℝ (u - uBar) (v - u))
        (g := fun _ ↦ TBar⁻¹ * ‖u - uBar‖ ^ 2 - (D : ℝ))
        (hnorm_sub_c.add hlin_c) (integrable_const _),
      integral_add (f := fun v ↦ TBar⁻¹ * ‖v - u‖ ^ 2)
        (g := fun v ↦ 2 * TBar⁻¹ * inner ℝ (u - uBar) (v - u))
        hnorm_sub_c hlin_c,
      integral_const_mul, integral_const, smul_eq_mul, hinner_zero, add_zero, hμ_univ, henergy']
    have he_eq : e₀ = (TBar / ρ) * (∑ d : Fin D, fCoeffs (multiIndexSingle d 2 hM)) +
        ((D : ℝ) / 2) * TBar - (1 / 2 : ℝ) * ‖u - uBar‖ ^ 2 := by
      dsimp [e₀, ρ, u]
      rw [hermiteMacroInternalEnergy_def]
      simp_rw [extendMomentZero_single (hm := hM)]
    have hρ' : ρ ≠ 0 := hρ
    rw [he_eq]; field_simp [hTBar.ne', hρ']; ring
  exact ⟨hmom, h0, h1, h2⟩

end CriticalAndCondensateHermite

/-! ### Section 3: Classical Maxwellian Moments -/

section ClassicalMoments

/-- Exact macroscopic moments, Hermite integrability, and uniqueness for the classical Maxwellian
`MeasureTheory.globalMaxwellian ρ u T` (`θ₀ = 0`, `T = 2 e₀ / D`, `z = ρ (2π T)^{-D/2}`). -/
theorem classical_globalMaxwellian_moments {D : ℕ} (hD : 0 < D) {ρ e₀ : ℝ} (hρ : 0 < ρ)
    (he₀ : 0 < e₀) (u : EuclideanSpace ℝ (Fin D)) :
    let T := (2 / (D : ℝ)) * e₀
    let z := ρ * (2 * Real.pi * T) ^ (-(D : ℝ) / 2)
    0 < T ∧ 0 < z ∧
      quantumMaxwellian z u T 0 = MeasureTheory.globalMaxwellian ρ u T ∧
      Integrable (MeasureTheory.globalMaxwellian ρ u T) ∧
      (∀ d : Fin D, Integrable (fun v ↦ v d * MeasureTheory.globalMaxwellian ρ u T v)) ∧
      (∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * MeasureTheory.globalMaxwellian ρ u T v)) ∧
      macroDensity (MeasureTheory.globalMaxwellian ρ u T) = ρ ∧
      macroVelocity (MeasureTheory.globalMaxwellian ρ u T) = u ∧
      macroInternalEnergy (MeasureTheory.globalMaxwellian ρ u T) = e₀ ∧
      (∀ {g : EuclideanSpace ℝ (Fin D) → ℝ},
        macroDensity g = ρ → macroVelocity g = u → macroInternalEnergy g = e₀ →
        MatchesMacroMoments (MeasureTheory.globalMaxwellian ρ u T) g) ∧
      (∀ {ρ' T' : ℝ} {u' : EuclideanSpace ℝ (Fin D)}, 0 < ρ' → 0 < T' →
        macroDensity (MeasureTheory.globalMaxwellian ρ' u' T') = ρ →
        macroVelocity (MeasureTheory.globalMaxwellian ρ' u' T') = u →
        macroInternalEnergy (MeasureTheory.globalMaxwellian ρ' u' T') = e₀ →
        ρ' = ρ ∧ u' = u ∧ T' = T) := by
  intro T z
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hT_pos : 0 < T := mul_pos (div_pos two_pos hD_pos) he₀
  have hz_pos : 0 < z := mul_pos hρ (Real.rpow_pos_of_pos (by positivity) _)
  have hM_eq : quantumMaxwellian z u T 0 = MeasureTheory.globalMaxwellian ρ u T :=
    funext (quantumMaxwellian_zero_eq_globalMaxwellian ρ u T)
  have hm_moments : ∀ {ρ' T' : ℝ} {u' : EuclideanSpace ℝ (Fin D)}, 0 < ρ' → 0 < T' →
      Integrable (MeasureTheory.globalMaxwellian ρ' u' T') ∧
      (∀ d : Fin D, Integrable (fun v ↦ v d * MeasureTheory.globalMaxwellian ρ' u' T' v)) ∧
      (∀ d : Fin D, Integrable (fun v ↦ (v d) ^ 2 * MeasureTheory.globalMaxwellian ρ' u' T' v)) ∧
      macroDensity (MeasureTheory.globalMaxwellian ρ' u' T') = ρ' ∧
      macroVelocity (MeasureTheory.globalMaxwellian ρ' u' T') = u' ∧
      macroInternalEnergy (MeasureTheory.globalMaxwellian ρ' u' T') =
        ((D : ℝ) / 2) * T' := fun {ρ' T'} {u'} hρ' hT' ↦ by
    let z' := ρ' * (2 * Real.pi * T') ^ (-(D : ℝ) / 2)
    have hz' : 0 < z' := mul_pos hρ' (Real.rpow_pos_of_pos (by positivity) _)
    have hθz' : 0 < z'⁻¹ + (0 : ℝ) := by positivity
    have hMq' : quantumMaxwellian z' u' T' 0 = MeasureTheory.globalMaxwellian ρ' u' T' :=
      funext (quantumMaxwellian_zero_eq_globalMaxwellian ρ' u' T')
    have h0' : Integrable (MeasureTheory.globalMaxwellian ρ' u' T') := by
      rw [← hMq']; exact integrable_quantumMaxwellian hz' hT' hθz' u'
    have h1' : ∀ d : Fin D,
        Integrable (fun v ↦ v d * MeasureTheory.globalMaxwellian ρ' u' T' v) := fun d ↦ by
      have hcongr : (fun v ↦ v d * MeasureTheory.globalMaxwellian ρ' u' T' v) =
          fun v ↦ quantumMaxwellian z' u' T' 0 v * velocityMonomial (Pi.single d 1) v := by
        ext v; rw [hMq', velocityMonomial_single, pow_one, mul_comm]
      rw [hcongr]
      exact integrable_quantumMaxwellian_mul_velocityMonomial hz' hT' hθz' u' (Pi.single d 1)
    have h2' : ∀ d : Fin D,
        Integrable (fun v ↦ (v d) ^ 2 * MeasureTheory.globalMaxwellian ρ' u' T' v) := fun d ↦ by
      have hcongr : (fun v ↦ (v d) ^ 2 * MeasureTheory.globalMaxwellian ρ' u' T' v) =
          fun v ↦ quantumMaxwellian z' u' T' 0 v * velocityMonomial (Pi.single d 2) v := by
        ext v; rw [hMq', velocityMonomial_single, mul_comm]
      rw [hcongr]
      exact integrable_quantumMaxwellian_mul_velocityMonomial hz' hT' hθz' u' (Pi.single d 2)
    have hρ_val : macroDensity (MeasureTheory.globalMaxwellian ρ' u' T') = ρ' := by
      have ho := integral_hermitePolyMV_mul_hermitePolyMV_mul_globalMaxwellian
        (0 : Fin D → ℕ) 0 u' hT' ρ'
      simpa [macroDensity_def, hermitePolyMV_zero] using ho
    have hu_val : macroVelocity (MeasureTheory.globalMaxwellian ρ' u' T') = u' := by
      rw [← hMq']; exact macroVelocity_quantumMaxwellian hz' hT' hθz' u'
    have he_val : macroInternalEnergy (MeasureTheory.globalMaxwellian ρ' u' T') =
        ((D : ℝ) / 2) * T' := by
      rw [macroInternalEnergy_eq_hermiteCoeff (uBar := u') hT' (by rw [hρ_val]; exact hρ'.ne')
          h0' h1' h2', hρ_val, hu_val, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
        sub_zero]
      have hc0 : ∀ k : Fin D, hermiteCoeff u' T' (MeasureTheory.globalMaxwellian ρ' u' T')
          (Pi.single k 2) = 0 := fun k ↦ by
        rw [hermiteCoeff_apply]
        have ho := integral_hermitePolyMV_mul_hermitePolyMV_mul_globalMaxwellian
          (0 : Fin D → ℕ) (Pi.single k 2) u' hT' ρ'
        have hne : (0 : Fin D → ℕ) ≠ Pi.single k 2 := fun h ↦ by
          have hk := congrFun h k; simp at hk
        simp only [hermitePolyMV_zero, one_mul, hne, ↓reduceIte] at ho
        have hcongr : (fun v ↦ MeasureTheory.globalMaxwellian ρ' u' T' v *
              hermitePolyMV (Pi.single k 2) u' T' v) =
            fun v ↦ hermitePolyMV (Pi.single k 2) u' T' v *
              MeasureTheory.globalMaxwellian ρ' u' T' v := funext fun v ↦ mul_comm _ _
        rw [hcongr, ho, mul_zero]
      have hsum0 : (∑ k : Fin D, hermiteCoeff u' T' (MeasureTheory.globalMaxwellian ρ' u' T')
          (Pi.single k 2)) = 0 := Finset.sum_eq_zero fun k _ ↦ hc0 k
      rw [hsum0, mul_zero, zero_add]
    exact ⟨h0', h1', h2', hρ_val, hu_val, he_val⟩
  obtain ⟨h0, h1, h2, hρ_val, hu_val, he_val⟩ := hm_moments hρ hT_pos
  have he_eq : macroInternalEnergy (MeasureTheory.globalMaxwellian ρ u T) = e₀ := by
    rw [he_val]; dsimp [T]; field_simp [hD_pos.ne']
  refine ⟨hT_pos, hz_pos, hM_eq, h0, h1, h2, hρ_val, hu_val, he_eq, ?_, ?_⟩
  · intro g hgρ hgu hge
    rw [matchesMacroMoments_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← macroDensity_def, ← macroDensity_def, hρ_val, hgρ]
    · have hM_v : (∫ v, MeasureTheory.globalMaxwellian ρ u T v • v) = ρ • u := by
        have hvel := macroVelocity_def (MeasureTheory.globalMaxwellian ρ u T)
        rw [hρ_val, hu_val] at hvel
        have hs := congrArg (ρ • ·) hvel
        rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul] at hs
        exact hs.symm
      have hg_v : (∫ v, g v • v) = ρ • u := by
        have hvel := macroVelocity_def g
        rw [hgρ, hgu] at hvel
        have hs := congrArg (ρ • ·) hvel
        rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul] at hs
        exact hs.symm
      exact hM_v.trans hg_v.symm
    · have hM_2 : (∫ v, ‖v - macroVelocity g‖ ^ 2 * MeasureTheory.globalMaxwellian ρ u T v) =
          2 * ρ * e₀ := by
        have he := he_eq
        rw [macroInternalEnergy_def, hρ_val, hu_val] at he
        rw [hgu]
        have hmul : (2 * ρ) * ((2 * ρ)⁻¹ * ∫ v, ‖v - u‖ ^ 2 *
            MeasureTheory.globalMaxwellian ρ u T v) =
            ∫ v, ‖v - u‖ ^ 2 * MeasureTheory.globalMaxwellian ρ u T v := by
          field_simp [hρ.ne']
        calc (∫ v, ‖v - u‖ ^ 2 * MeasureTheory.globalMaxwellian ρ u T v) =
              (2 * ρ) * ((2 * ρ)⁻¹ * ∫ v, ‖v - u‖ ^ 2 * MeasureTheory.globalMaxwellian ρ u T v) :=
            hmul.symm
          _ = 2 * ρ * e₀ := by rw [he]
      have hg_2 : (∫ v, ‖v - macroVelocity g‖ ^ 2 * g v) = 2 * ρ * e₀ := by
        have he := hge
        rw [macroInternalEnergy_def, hgρ] at he
        have hmul : (2 * ρ) * ((2 * ρ)⁻¹ * ∫ v, ‖v - macroVelocity g‖ ^ 2 * g v) =
            ∫ v, ‖v - macroVelocity g‖ ^ 2 * g v := by field_simp [hρ.ne']
        calc (∫ v, ‖v - macroVelocity g‖ ^ 2 * g v) =
              (2 * ρ) * ((2 * ρ)⁻¹ * ∫ v, ‖v - macroVelocity g‖ ^ 2 * g v) := hmul.symm
          _ = 2 * ρ * e₀ := by rw [he]
      exact hM_2.trans hg_2.symm
  · intro ρ' T' u' hρ' hT' hgρ hgu hge
    obtain ⟨_, _, _, hρ'v, hu'v, he'v⟩ := hm_moments hρ' hT'
    refine ⟨hρ'v.symm.trans hgρ, hu'v.symm.trans hgu, ?_⟩
    have he' : ((D : ℝ) / 2) * T' = e₀ := he'v.symm.trans hge
    dsimp [T]; field_simp [hD_pos.ne'] at he' ⊢; linarith

end ClassicalMoments

end Papers.arxiv_2312_16585
