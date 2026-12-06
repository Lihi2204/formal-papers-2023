module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Brown, Thomas M. Bendall, Ian Boutle,
   Thomas Melvin, Ben Shipway, "Physics-Dynamics-Chemistry Coupling Across Different Meshes in
   LFRic-Atmosphere: Formulation and Idealised Tests", arXiv:2310.01255,
   https://arxiv.org/abs/2310.01255. Original paper copyright (c) 2023 the author(s) and Crown
   Copyright, Met Office, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
import Papers.arxiv_2310_01255.RecoveryOperators
public import Papers.arxiv_2310_01255.ScalarAndWindOperators
public import Papers.arxiv_2310_01255.ShiftedMeshOperators
public import Papers.arxiv_2310_01255.MoistureOperators
public import Papers.arxiv_2310_01255.MoistureConservationAndLimiter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.5 Interior Nonnegativity, Errata Counterexamples, and Joint Witnesses

This module formalizes sharp interior nonnegativity guarantees, counterexamples to the unguarded
boundary and limiter claims in Section 4.5, and non-degenerate joint non-vacuity witnesses for the
moisture coupling operators of Brown, Bendall, Boutle, Melvin, and Shipway (`arXiv:2310.01255`),
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2310_01255.moistureRestriction_int_nonneg`,
  `Papers.arxiv_2310_01255.moistureIdentification_int_nonneg`: Nonnegativity of $\mathcal{A}_m$
  and $\mathcal{I}_m$ at all strictly interior vertical levels $0 < k < N_k$.
- `Papers.arxiv_2310_01255.unShiftMixingRatioOp_neg_at_boundary`,
  `Papers.arxiv_2310_01255.moistureRestriction_neg_of_nonneg`,
  `Papers.arxiv_2310_01255.moistureIdentification_neg_of_nonneg`: Counterexamples showing that
  without boundary clamping, linear extrapolation in $\mathcal{M}^{-1}$, $\mathcal{A}_m$, and
  $\mathcal{I}_m$ can produce negative boundary mixing ratios from nonnegative inputs.
- `Papers.arxiv_2310_01255.moistureRestriction_prolongation_fails_of_varying_lambda`,
  `Papers.arxiv_2310_01255.moistureProlongation_limited_fails_reversibility`: Counterexamples
  showing that vertically varying $\lambda$ (including the cellwise positivity factor Eq. (51))
  violates reversibility and local moisture mass conservation at boundary levels.
- `Papers.arxiv_2310_01255.moistureProlongation_const_fails_of_nonzero_lambda`: Counterexample
  showing that $\mathcal{B}_m$ with $\lambda > 0$ fails constant preservation when
  $\widehat{\rho}_d = \mathcal{B}_\rho[\rho_d] \neq \mathcal{I}_\rho[\rho_d]$.
- `Papers.arxiv_2310_01255.moistureOperators_joint_witness`: Joint non-vacuity instantiation of
  moisture reversibility, conservation, positivity limiting, and multi-species correlation.

## Source correspondence

- Section 4.5 (`main.tex:684-748`) and Section 4.5.3 (Eq. (51), `main.tex:749-805`).

## Formalization Notes

- Section 4.5, lines 684–686 and 719–720: linear $\mathcal{M}^{-1}$, $\mathcal{A}_m$, and
  $\mathcal{I}_m$ preserve nonnegativity on interior levels $0 < k < N_k$ but can become negative
  at boundary levels $k \in \{0, N_k\}$ without nonlinear boundary clamping.
- Section 4.5, lines 741–742: vertically varying $\lambda$ breaks reversibility and boundary-level
  local moisture mass conservation of $\mathcal{B}_m$; sharp validity requires boundary-coupled
  $\lambda$ (`lam i 0 = lam i 1` and `lam i (N_k - 1) = lam i N_k`).
- Section 4.5, lines 704 and 748: constant and affine preservation under nonzero $\lambda$ require
  $\mathcal{Q}[\widehat{\rho}_d] = \mathcal{I}_\rho[\mathcal{Q}[\rho_d]]$.
-/

public section

namespace Papers.arxiv_2310_01255

section InteriorNonnegativity

variable {ι : Type*}

/-- At every strictly interior shifted level $0 < k < N_k$, `moistureRestriction` ($\mathcal{A}_m$)
preserves nonnegativity when volumes, shifted volumes, fine dry density, and fine mixing ratios are
nonnegative and restricted shifted dry density is positive. -/
theorem moistureRestriction_int_nonneg {N_j N_k : ℕ}
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ} {mHat : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    (hVcT : ∀ i k, 0 < VcTilde i k) (hVf : ∀ i r j, 0 ≤ Vf i r j)
    (hVfT : ∀ i k j, 0 < VfTilde i k j) (hrho : ∀ i r j, 0 ≤ rhoHat_d i r j)
    (hmHat : ∀ i k j, 0 ≤ mHat i k j)
    (hQrho : ∀ i k, 0 < shiftedDensityOp Vc VcTilde (densityRestriction Vc Vf rhoHat_d) i k)
    {i : ι} {k : Fin (N_k + 1)} (hk0 : 0 < k.val) (hkN : k.val < N_k) :
    0 ≤ moistureRestriction Vc VcTilde Vf VfTilde rhoHat_d mHat i k := by
  rw [moistureRestriction_apply, unShiftMixingRatioOp_int_k _ i hk0 hkN]
  refine div_nonneg ?_ (hQrho i k).le
  rw [densityRestriction_apply]
  refine mul_nonneg (inv_nonneg.mpr (hVcT i k).le) (Finset.sum_nonneg (fun j _ => ?_))
  refine mul_nonneg (mul_nonneg ?_ ?_) (hVfT i k j).le
  · exact shiftMixingRatioOp_nonneg (fun ij r => hmHat ij.1 r ij.2) (i, j) k
  · exact shiftedDensityOp_nonneg (fun ij r => hVf ij.1 r ij.2) (fun ij k' => hVfT ij.1 k' ij.2)
      (fun ij r => hrho ij.1 r ij.2) (i, j) k

/-- At every strictly interior shifted level $0 < k < N_k$, `moistureIdentification`
($\mathcal{I}_m$) preserves nonnegativity when volumes, shifted volumes, coarse dry density, and
coarse mixing ratios are nonnegative and fine shifted dry density is positive. -/
theorem moistureIdentification_int_nonneg {N_j N_k : ℕ}
    {Vc : ι → Fin N_k → ℝ} {VcTilde : ι → Fin (N_k + 1) → ℝ}
    {Vf : ι → Fin N_k → Fin N_j → ℝ} {VfTilde : ι → Fin (N_k + 1) → Fin N_j → ℝ}
    {rho_d : ι → Fin N_k → ℝ} {rhoHat_d : ι → Fin N_k → Fin N_j → ℝ}
    {m : ι → Fin (N_k + 1) → ℝ}
    (hVc : ∀ i r, 0 ≤ Vc i r) (hVcT : ∀ i k, 0 < VcTilde i k)
    (hVfT : ∀ i k j, 0 < VfTilde i k j) (hrho : ∀ i r, 0 ≤ rho_d i r)
    (hm : ∀ i k, 0 ≤ m i k)
    (hQrhoF : ∀ i k j, 0 < shiftedDensityOp (fun (ij : ι × Fin N_j) r => Vf ij.1 r ij.2)
      (fun (ij : ι × Fin N_j) k' => VfTilde ij.1 k' ij.2)
      (fun (ij : ι × Fin N_j) r => rhoHat_d ij.1 r ij.2) (i, j) k)
    {i : ι} {k : Fin (N_k + 1)} (hk0 : 0 < k.val) (hkN : k.val < N_k) (j : Fin N_j) :
    0 ≤ moistureIdentification N_j Vc VcTilde Vf VfTilde rho_d rhoHat_d m i k j := by
  rw [moistureIdentification_apply, unShiftMixingRatioOp_int_k _ (i, j) hk0 hkN]
  refine div_nonneg ?_ (hQrhoF i k j).le
  rw [densityIdentification_apply]
  refine mul_nonneg
    (div_nonneg (hVcT i k).le (mul_nonneg (Nat.cast_nonneg N_j) (hVfT i k j).le))
    (mul_nonneg (shiftMixingRatioOp_nonneg hm i k) ?_)
  exact shiftedDensityOp_nonneg hVc hVcT hrho i k

end InteriorNonnegativity

section Section45Errata

/-- Two-layer unit coarse cell volumes used in Section 4.5 counterexamples and joint witnesses. -/
@[expose] def errVc : Unit → Fin 2 → ℝ := fun _ => ![1, 1]

/-- Nested fine cell volumes ($N_j = 2$) summing to `errVc`. -/
@[expose] noncomputable def errVf : Unit → Fin 2 → Fin 2 → ℝ := fun _ _ => ![1 / 2, 1 / 2]

/-- Consistent midpoint shifted coarse cell volumes for `errVc`. -/
@[expose] noncomputable def errVcT : Unit → Fin 3 → ℝ := fun _ => ![1 / 2, 1, 1 / 2]

/-- Consistent midpoint shifted fine cell volumes for `errVf`. -/
@[expose] noncomputable def errVfT : Unit → Fin 3 → Fin 2 → ℝ :=
  fun _ k _ => if k.val = 1 then 1 / 2 else 1 / 4

/-- Zero-preserving linear dry-density reconstruction operator for the 2-layer nested column. -/
@[expose] def errRRho : (Unit → Fin 2 → ℝ) →ₗ[ℝ] (Unit → Fin 2 → Fin 2 → ℝ) where
  toFun rho i r j :=
    rho i r + if r.val = 1 then (if j.val = 0 then -(rho i 1 - rho i 0) else rho i 1 - rho i 0)
      else 0
  map_add' f g := by ext i r j; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c f := by
    ext i r j; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Constant-preserving linear mixing-ratio reconstruction operator for the 2-layer column. -/
@[expose] def errRTheta : (Unit → Fin 3 → ℝ) →ₗ[ℝ] (Unit → Fin 3 → Fin 2 → ℝ) where
  toFun m i k j :=
    m i k + if k.val = 0 then (if j.val = 0 then -3 * (m i 0 - m i 1) else 3 * (m i 0 - m i 1))
      else 0
  map_add' f g := by ext i k j; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c f := by
    ext i k j; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Section 4.5 Erratum (contra lines 684–686, 719–720): linear extrapolation in
`unShiftMixingRatioOp` ($\mathcal{M}^{-1}$) can generate a negative boundary value from a
nonnegative shifted field. -/
theorem unShiftMixingRatioOp_neg_at_boundary :
    let mt : Unit → Fin 3 → ℝ := fun _ => ![0, 1, 0]
    (∀ k : Fin 3, 0 ≤ mt () k) ∧ unShiftMixingRatioOp 2 mt () 0 < 0 := by
  intro mt
  refine ⟨fun k => by fin_cases k <;> norm_num [mt], ?_⟩
  simp [unShiftMixingRatioOp_apply, mt]

/-- Section 4.5 Erratum (contra lines 719–720): with linear $\mathcal{M}^{-1}$,
`moistureRestriction` ($\mathcal{A}_m$) can produce a negative boundary mixing ratio from
nonnegative fine mixing ratios $\widehat{m}_r \ge 0$ and strictly positive fine dry density
$\widehat{\rho}_d > 0$ on consistent nested volumes. -/
theorem moistureRestriction_neg_of_nonneg :
    let rhoHat_d : Unit → Fin 2 → Fin 2 → ℝ := fun _ r => if r = 0 then ![1, 1] else ![1, 5]
    let mHat : Unit → Fin 3 → Fin 2 → ℝ := fun _ k => if k = 1 then ![0, 2] else ![0, 0]
    (∀ r j, 0 < rhoHat_d () r j) ∧ (∀ k j, 0 ≤ mHat () k j) ∧
      moistureRestriction errVc errVcT errVf errVfT rhoHat_d mHat () 0 < 0 := by
  intro rhoHat_d mHat
  refine ⟨fun r j => by fin_cases r <;> fin_cases j <;> norm_num [rhoHat_d],
    fun k j => by fin_cases k <;> fin_cases j <;> norm_num [mHat], ?_⟩
  rw [moistureRestriction_apply]
  simp [unShiftMixingRatioOp_apply, densityRestriction_apply, shiftMixingRatioOp_apply,
    Fin.sum_univ_two, errVc, errVcT, errVf, errVfT, rhoHat_d, mHat]
  norm_num

/-- Section 4.5 Erratum (contra lines 719–720): with linear $\mathcal{M}^{-1}$ and
$\widehat{\rho}_d = \mathcal{B}_\rho[\rho_d] > 0$, `moistureIdentification` ($\mathcal{I}_m$) can
produce negative boundary mixing ratios from a nonnegative coarse field $m \ge 0$ and positive
dry density $\rho_d > 0$. -/
theorem moistureIdentification_neg_of_nonneg :
    let rho_d : Unit → Fin 2 → ℝ := fun _ => ![1, 2]
    let rhoHat_d := densityProlongation 2 errVc errVf errRRho rho_d
    let m : Unit → Fin 3 → ℝ := fun _ => ![0, 1, 0]
    (∀ r j, 0 < rhoHat_d () r j) ∧ (∀ k, 0 ≤ m () k) ∧
      moistureIdentification 2 errVc errVcT errVf errVfT rho_d rhoHat_d m () 0 0 < 0 := by
  intro rho_d rhoHat_d m
  have hrho : ∀ r j, 0 < rhoHat_d () r j := fun r j => by
    fin_cases r <;> fin_cases j <;>
      simp [rhoHat_d, densityProlongation_apply, Fin.sum_univ_two, errVc, errVf, errRRho,
        rho_d] <;>
      norm_num
  refine ⟨hrho, fun k => by fin_cases k <;> norm_num [m], ?_⟩
  rw [moistureIdentification_apply]
  simp [unShiftMixingRatioOp_apply, densityIdentification_apply, densityProlongation_apply,
    shiftMixingRatioOp_apply, Fin.sum_univ_two, errVc, errVcT, errVf, errVfT, errRRho, rho_d,
    rhoHat_d, m]
  norm_num

/-- Section 4.5 Erratum (contra lines 741–742): on a genuine 2-layer nested column with positive
dry density $\rho_d = (1, 2)$, positive $\widehat{\rho}_d = \mathcal{B}_\rho[\rho_d]$, positive
mixing ratio $m = (2, 1, 1)$, and vertically varying $\lambda = (2/5, 0, 0) \in [0, 1]$,
$\mathcal{B}_m$ violates both reversibility $\mathcal{A}_m[\mathcal{B}_m[m]] = m$ and local
moisture mass conservation at level $k = 0$. -/
theorem moistureRestriction_prolongation_fails_of_varying_lambda :
    let rho_d : Unit → Fin 2 → ℝ := fun _ => ![1, 2]
    let rhoHat_d := densityProlongation 2 errVc errVf errRRho rho_d
    let m : Unit → Fin 3 → ℝ := fun _ => ![2, 1, 1]
    let lam : Unit → Fin 3 → ℝ := fun _ => ![2 / 5, 0, 0]
    (∀ r j, 0 < rhoHat_d () r j) ∧ (∀ k, lam () k ∈ Set.Icc 0 1) ∧
      moistureRestriction errVc errVcT errVf errVfT rhoHat_d
        (moistureProlongation 2 errVc errVcT errVf errVfT rho_d rhoHat_d errRTheta lam m) () 0 ≠
        m () 0 ∧
      (∑ j : Fin 2,
        shiftMixingRatioOp 2
            (fun (ij : Unit × Fin 2) r =>
              moistureProlongation 2 errVc errVcT errVf errVfT rho_d rhoHat_d errRTheta lam m
                ij.1 r ij.2) ((), j) 0 *
          shiftedDensityOp (fun (ij : Unit × Fin 2) r => errVf ij.1 r ij.2)
            (fun (ij : Unit × Fin 2) k' => errVfT ij.1 k' ij.2)
            (fun (ij : Unit × Fin 2) r => rhoHat_d ij.1 r ij.2) ((), j) 0 * errVfT () 0 j) ≠
        shiftMixingRatioOp 2 m () 0 * shiftedDensityOp errVc errVcT rho_d () 0 * errVcT () 0 := by
  intro rho_d rhoHat_d m lam
  have hrhoHat : rhoHat_d = fun _ r j => if r.val = 0 then 1 else if j.val = 0 then 1 else 3 := by
    ext _ r j
    fin_cases r <;> fin_cases j <;>
      simp [rhoHat_d, densityProlongation_apply, Fin.sum_univ_two, errVc, errVf, errRRho,
        rho_d] <;>
      norm_num
  have hrho : ∀ r j, 0 < rhoHat_d () r j := fun r j => by
    rw [hrhoHat]; dsimp only; split_ifs <;> norm_num
  have hmPlus :
      moistureIdentification 2 errVc errVcT errVf errVfT rho_d rhoHat_d m =
        fun _ k j =>
          if j.val = 0 then (if k.val = 0 then 3 / 2 else if k.val = 1 then 3 / 2 else 5 / 2)
          else (if k.val = 0 then 9 / 4 else if k.val = 1 then 3 / 4 else 7 / 12) := by
    rw [hrhoHat]
    ext _ k j
    fin_cases k <;> fin_cases j <;>
      simp [moistureIdentification_apply, unShiftMixingRatioOp_apply, densityIdentification_apply,
        shiftMixingRatioOp_apply, errVc, errVcT, errVf, errVfT, rho_d, m] <;>
      norm_num
  have hAmR : moistureRestriction errVc errVcT errVf errVfT rhoHat_d (errRTheta m) = m := by
    rw [hrhoHat]
    ext _ k
    fin_cases k <;>
      simp [moistureRestriction_apply, unShiftMixingRatioOp_apply, densityRestriction_apply,
        shiftMixingRatioOp_apply, Fin.sum_univ_two, errVc, errVcT, errVf, errVfT, errRTheta,
        m] <;>
      norm_num
  have hmMinus :
      moistureProlongationRaw 2 errVc errVcT errVf errVfT rho_d rhoHat_d errRTheta m =
        fun _ k j => if k.val = 0 then (if j.val = 0 then -1 else 5) else 1 := by
    ext _ k j
    rw [moistureProlongationRaw_apply, hAmR, sub_add_cancel]
    fin_cases k <;> fin_cases j <;> simp [errRTheta, m] <;> norm_num
  have hmProl :
      moistureProlongation 2 errVc errVcT errVf errVfT rho_d rhoHat_d errRTheta lam m =
        fun _ k j => if k.val = 0 then (if j.val = 0 then 0 else 39 / 10) else 1 := by
    ext _ k j
    rw [moistureProlongation_apply, hmMinus, hmPlus]
    fin_cases k <;> fin_cases j <;> simp [lam] <;> norm_num
  refine ⟨hrho, fun k => by fin_cases k <;> norm_num [lam], ?_, ?_⟩
  · rw [hmProl, hrhoHat, moistureRestriction_apply]
    simp [unShiftMixingRatioOp_apply, densityRestriction_apply, shiftMixingRatioOp_apply,
      Fin.sum_univ_two, errVc, errVcT, errVf, errVfT, m]
    norm_num
  · rw [hmProl, hrhoHat]
    simp [shiftMixingRatioOp_apply, shiftedDensityOp_apply, Fin.sum_univ_two, errVc, errVcT,
      errVf, errVfT, rho_d, m]
    norm_num

/-- Section 4.5 Erratum (contra lines 741–742 using Eq. (51)): even when $\lambda$ is the exact
cellwise positivity factor `positivityFactor` in `moistureProlongationLimited`, `lam` can vanish
at $k = 1$ while taking a positive value at $k = 0$, causing
$\mathcal{A}_m[\mathcal{B}_m^{\mathrm{lim}}[m]] \neq m$ at $k = 0$. -/
theorem moistureProlongation_limited_fails_reversibility :
    let rho_d : Unit → Fin 2 → ℝ := fun _ => ![1, 2]
    let rhoHat_d := densityProlongation 2 errVc errVf errRRho rho_d
    let m : Unit → Fin 3 → ℝ := fun _ => ![2, 1, 1]
    (∀ r j, 0 < rhoHat_d () r j) ∧ (∀ k, 0 ≤ m () k) ∧
      moistureRestriction errVc errVcT errVf errVfT rhoHat_d
        (moistureProlongationLimited 2 errVc errVcT errVf errVfT rho_d rhoHat_d errRTheta m)
        () 0 ≠ m () 0 := by
  intro rho_d rhoHat_d m
  have hrhoHat : rhoHat_d = fun _ r j => if r.val = 0 then 1 else if j.val = 0 then 1 else 3 := by
    ext _ r j
    fin_cases r <;> fin_cases j <;>
      simp [rhoHat_d, densityProlongation_apply, Fin.sum_univ_two, errVc, errVf, errRRho,
        rho_d] <;>
      norm_num
  have hrho : ∀ r j, 0 < rhoHat_d () r j := fun r j => by
    rw [hrhoHat]; dsimp only; split_ifs <;> norm_num
  set mMinus := moistureProlongationRaw 2 errVc errVcT errVf errVfT rho_d rhoHat_d errRTheta m
  set mPlus := moistureIdentification 2 errVc errVcT errVf errVfT rho_d rhoHat_d m
  have hmPlus :
      mPlus = fun _ k j =>
        if j.val = 0 then (if k.val = 0 then 3 / 2 else if k.val = 1 then 3 / 2 else 5 / 2)
        else (if k.val = 0 then 9 / 4 else if k.val = 1 then 3 / 4 else 7 / 12) := by
    dsimp only [mPlus]
    rw [hrhoHat]
    ext _ k j
    fin_cases k <;> fin_cases j <;>
      simp [moistureIdentification_apply, unShiftMixingRatioOp_apply, densityIdentification_apply,
        shiftMixingRatioOp_apply, errVc, errVcT, errVf, errVfT, rho_d, m] <;>
      norm_num
  have hAmR : moistureRestriction errVc errVcT errVf errVfT rhoHat_d (errRTheta m) = m := by
    rw [hrhoHat]
    ext _ k
    fin_cases k <;>
      simp [moistureRestriction_apply, unShiftMixingRatioOp_apply, densityRestriction_apply,
        shiftMixingRatioOp_apply, Fin.sum_univ_two, errVc, errVcT, errVf, errVfT, errRTheta,
        m] <;>
      norm_num
  have hmMinus :
      mMinus = fun _ k j => if k.val = 0 then (if j.val = 0 then -1 else 5) else 1 := by
    ext _ k j
    dsimp only [mMinus]
    rw [moistureProlongationRaw_apply, hAmR, sub_add_cancel]
    fin_cases k <;> fin_cases j <;> simp [errRTheta, m] <;> norm_num
  have hlam0 : positivityFactor mMinus mPlus () 0 = 2 / 5 := by
    classical
    rw [positivityFactor_eq_ite]
    dsimp only
    have hs : Finset.univ.filter (fun j : Fin 2 => mMinus () 0 j < 0) = {0} := by
      ext j; fin_cases j <;> simp [hmMinus]
    rw [hs]
    simp [hmMinus, hmPlus]
    norm_num
  have hlam1 : positivityFactor mMinus mPlus () 1 = 0 := by
    refine positivityFactor_eq_zero_of_nonneg (fun j => ?_)
    fin_cases j <;> simp [hmMinus]
  have hlam2 : positivityFactor mMinus mPlus () 2 = 0 := by
    refine positivityFactor_eq_zero_of_nonneg (fun j => ?_)
    fin_cases j <;> simp [hmMinus]
  have hlam : ∀ k : Fin 3, positivityFactor mMinus mPlus () k = if k.val = 0 then 2 / 5 else 0 := by
    intro k
    fin_cases k
    · exact hlam0
    · exact hlam1
    · exact hlam2
  have hmLim :
      moistureProlongationLimited 2 errVc errVcT errVf errVfT rho_d rhoHat_d errRTheta m =
        fun _ k j => if k.val = 0 then (if j.val = 0 then 0 else 39 / 10) else 1 := by
    ext _ k j
    rw [moistureProlongationLimited_def]
    dsimp only
    change moistureProlongation 2 errVc errVcT errVf errVfT rho_d rhoHat_d errRTheta
      (positivityFactor mMinus mPlus) m () k j = _
    rw [moistureProlongation_apply]
    change (1 - positivityFactor mMinus mPlus () k) * mMinus () k j +
      positivityFactor mMinus mPlus () k * mPlus () k j = _
    rw [hlam k, hmMinus, hmPlus]
    fin_cases k <;> fin_cases j <;> simp <;> norm_num
  refine ⟨hrho, fun k => by fin_cases k <;> norm_num [m], ?_⟩
  rw [hmLim, hrhoHat, moistureRestriction_apply]
  simp [unShiftMixingRatioOp_apply, densityRestriction_apply, shiftMixingRatioOp_apply,
    Fin.sum_univ_two, errVc, errVcT, errVf, errVfT, m]
  norm_num

/-- Section 4.5 Erratum (contra lines 704 and 748 for general fixed $\lambda$): whenever
$\mathcal{B}_\rho[\rho_d] \neq \mathcal{I}_\rho[\rho_d]$, $\mathcal{I}_m[C] \neq C$ and
a fixed nonzero $\lambda > 0$ causes $\mathcal{B}_m[C] \neq C$ on nonzero constant mixing
ratios. -/
theorem moistureProlongation_const_fails_of_nonzero_lambda :
    let rho_d : Unit → Fin 2 → ℝ := fun _ => ![1, 2]
    let rhoHat_d := densityProlongation 2 errVc errVf errRRho rho_d
    let lam : Unit → Fin 3 → ℝ := fun _ _ => 1 / 2
    rhoHat_d ≠ densityIdentification 2 errVc errVf rho_d ∧
      moistureIdentification 2 errVc errVcT errVf errVfT rho_d rhoHat_d (fun _ _ => 1) () 0 0 ≠
        1 ∧
      moistureProlongation 2 errVc errVcT errVf errVfT rho_d rhoHat_d errRTheta lam
        (fun _ _ => 1) () 0 0 ≠ 1 := by
  intro rho_d rhoHat_d lam
  have hrhoHat : rhoHat_d = fun _ r j => if r.val = 0 then 1 else if j.val = 0 then 1 else 3 := by
    ext _ r j
    fin_cases r <;> fin_cases j <;>
      simp [rhoHat_d, densityProlongation_apply, Fin.sum_univ_two, errVc, errVf, errRRho,
        rho_d] <;>
      norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun (congrFun (congrFun h ()) 1) 0
    rw [hrhoHat] at h1
    simp [densityIdentification_apply, errVc, errVf, rho_d] at h1
  · rw [hrhoHat]
    simp [moistureIdentification_apply, unShiftMixingRatioOp_apply, densityIdentification_apply,
      shiftMixingRatioOp_apply, errVc, errVcT, errVf, errVfT, rho_d]
    norm_num
  · rw [hrhoHat, moistureProlongation_apply, moistureProlongationRaw_apply]
    simp [moistureIdentification_apply, moistureRestriction_apply, unShiftMixingRatioOp_apply,
      densityIdentification_apply, densityRestriction_apply, shiftMixingRatioOp_apply,
      Fin.sum_univ_two, errVc, errVcT, errVf, errVfT, errRTheta, rho_d, lam]
    norm_num

end Section45Errata

section MoistureJointWitnesses

/-- Joint non-vacuity witness for the Section 4.5 moisture coupling theorems on two distinct
horizontal 2-layer nested columns (`ι = Fin 2`, $N_k = 2$, $N_j = 2$) with non-constant dry density
`rho_d`, $\widehat{\rho}_d = \mathcal{I}_\rho[\rho_d]$, boundary-coupled limiter `lam`, and
affinely correlated species $m_1 = 2 m_2 + 1$: simultaneously verifies Requirement 1
($\mathcal{A}_m \circ \mathcal{I}_m = \mathrm{id}$), Property 1
($\mathcal{A}_m \circ \mathcal{B}_m = \mathrm{id}$), Property 5 (column moisture mass conservation),
Property 6 ($\mathcal{B}_m[C] = C$), Property 7 (limited nonnegativity), Property 8 (shared
multi-species linear correlation), and Property 2 (steady-state preservation). -/
theorem moistureOperators_joint_witness :
    let Vc : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
    let Vf : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ => 1 / 2
    let VcT : Fin 2 → Fin 3 → ℝ := fun _ k => if k.val = 1 then 1 else 1 / 2
    let VfT : Fin 2 → Fin 3 → Fin 2 → ℝ := fun _ k _ => if k.val = 1 then 1 / 2 else 1 / 4
    let R_theta : (Fin 2 → Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → Fin 3 → Fin 2 → ℝ) :=
      { toFun := fun m i k j => m i k + if k.val = 0 then
            (if j.val = 0 then -3 * (m i 0 - m i 1) else 3 * (m i 0 - m i 1)) else 0
        map_add' := fun f g => by ext i k j; dsimp only [Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun c f => by
          ext i k j; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    let rho_d : Fin 2 → Fin 2 → ℝ := fun i => if i = 0 then ![1, 2] else ![2, 3]
    let rhoHat_d := densityIdentification 2 Vc Vf rho_d
    let lam : Fin 2 → Fin 3 → ℝ :=
      fun i => if i = 0 then ![1 / 4, 1 / 4, 1 / 4] else ![1 / 2, 1 / 2, 1 / 2]
    let mSpecies : Fin 2 → Fin 2 → Fin 3 → ℝ := fun r i =>
      if r = 0 then (if i = 0 then ![3, 2, 4] else ![5, 3, 7])
      else (if i = 0 then ![1, 1 / 2, 3 / 2] else ![2, 1, 3])
    rho_d 0 ≠ rho_d 1 ∧ lam 0 ≠ lam 1 ∧
      (∀ i r j, 0 < rhoHat_d i r j) ∧
      (∀ i k, lam i k ∈ Set.Icc 0 1) ∧
      moistureRestriction Vc VcT Vf VfT rhoHat_d
        (moistureIdentification 2 Vc VcT Vf VfT rho_d rhoHat_d (mSpecies 1)) = mSpecies 1 ∧
      moistureRestriction Vc VcT Vf VfT rhoHat_d
        (moistureProlongation 2 Vc VcT Vf VfT rho_d rhoHat_d R_theta lam (mSpecies 1)) =
        mSpecies 1 ∧
      (∀ i : Fin 2, ∑ j : Fin 2, fineColumnMoistMass Vf VfT rhoHat_d
          (moistureProlongation 2 Vc VcT Vf VfT rho_d rhoHat_d R_theta lam (mSpecies 1)) i j =
        coarseColumnMoistMass Vc VcT rho_d (mSpecies 1) i) ∧
      moistureProlongation 2 Vc VcT Vf VfT rho_d rhoHat_d R_theta lam (fun _ _ => 3) =
        (fun _ _ _ => 3) ∧
      (∀ (i : Fin 2) (r : Fin 2) (k : Fin 3) (j : Fin 2),
        0 ≤ moistureProlongationShared 2 2 Vc VcT Vf VfT rho_d rhoHat_d R_theta mSpecies r i k j) ∧
      moistureProlongationShared 2 2 Vc VcT Vf VfT rho_d rhoHat_d R_theta mSpecies 0 =
        (fun i k j => 2 * moistureProlongationShared 2 2 Vc VcT Vf VfT rho_d rhoHat_d R_theta
          mSpecies 1 i k j + 1) ∧
      fineMoisturePhysicsStep 2 Vc VcT Vf VfT rho_d rhoHat_d R_theta id (mSpecies 1) =
        mSpecies 1 := by
  intro Vc Vf VcT VfT R_theta rho_d rhoHat_d lam mSpecies
  have hVc : ∀ i r, Vc i r ≠ 0 := fun _ _ => by norm_num [Vc]
  have hVf : ∀ i r j, Vf i r j ≠ 0 := fun _ _ _ => by norm_num [Vf]
  have hVcT : ∀ i k, VcT i k ≠ 0 := fun _ k => by fin_cases k <;> norm_num [VcT]
  have hVfT : ∀ i k j, VfT i k j ≠ 0 := fun _ k _ => by fin_cases k <;> norm_num [VfT]
  have hQrhoC : ∀ i k, shiftedDensityOp Vc VcT rho_d i k ≠ 0 := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [shiftedDensityOp_apply, Vc, VcT, rho_d] <;> norm_num
  have hQrhoF : ∀ i k j, shiftedDensityOp (fun (ij : Fin 2 × Fin 2) r => Vf ij.1 r ij.2)
      (fun (ij : Fin 2 × Fin 2) k' => VfT ij.1 k' ij.2)
      (fun (ij : Fin 2 × Fin 2) r => rhoHat_d ij.1 r ij.2) (i, j) k ≠ 0 := by
    intro i k j
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [shiftedDensityOp_apply, rhoHat_d, densityIdentification_apply, Vc, Vf, VfT, rho_d] <;>
      norm_num
  have hRho : densityRestriction Vc Vf rhoHat_d = rho_d :=
    densityRestriction_identification (by decide) hVc hVf rho_d
  have hlam0 : ∀ i, lam i ⟨0, by decide⟩ = lam i ⟨1, by decide⟩ := fun i => by
    fin_cases i <;> norm_num [lam]
  have hlamN : ∀ i, lam i ⟨2 - 1, by decide⟩ = lam i ⟨2, by decide⟩ := fun i => by
    fin_cases i <;> norm_num [lam]
  have hR1 : R_theta (fun _ _ => 1) = fun _ _ _ => 1 := by
    ext i k j; simp [R_theta]
  have hR3 : R_theta (fun _ _ => 3) = fun _ _ _ => 3 := by
    ext i k j; simp [R_theta]
  have hcorr : mSpecies 0 = fun i k => 2 * mSpecies 1 i k + 1 := by
    ext i k; fin_cases i <;> fin_cases k <;> norm_num [mSpecies]
  have hmPlus : ∀ (i : Fin 2) (k : Fin 3) (r : Fin 2) (j : Fin 2),
      0 ≤ moistureIdentification 2 Vc VcT Vf VfT rho_d rhoHat_d (mSpecies r) i k j := by
    intro i k r j
    fin_cases i <;> fin_cases k <;> fin_cases r <;> fin_cases j <;>
      simp [moistureIdentification_apply, unShiftMixingRatioOp_apply, densityIdentification_apply,
        shiftedDensityOp_apply, shiftMixingRatioOp_apply, rhoHat_d, Vc, VcT, Vf, VfT,
        rho_d, mSpecies] <;> norm_num
  refine ⟨by intro h; have h0 := congrFun h 0; norm_num [rho_d] at h0,
    by intro h; have h0 := congrFun h 0; norm_num [lam] at h0,
    fun i r j => by
      fin_cases i <;> fin_cases r <;> fin_cases j <;>
        simp [rhoHat_d, densityIdentification_apply, Vc, Vf, rho_d],
    fun i k => by fin_cases i <;> fin_cases k <;> norm_num [lam],
    moistureRestriction_identification_of_eq (by decide) (by decide) hVcT hVfT hRho hQrhoC hQrhoF
      (mSpecies 1),
    moistureRestriction_prolongation_of_col_const (by decide) (by decide) hVcT hVfT hRho hQrhoC
      hQrhoF R_theta hlam0 hlamN (mSpecies 1),
    fun i => moistureProlongation_column_mass_conservation_of_col_const (by decide) (by decide) hRho
      R_theta hlam0 hlamN (mSpecies 1) (hVcT i) (hVfT i) (hQrhoC i) (hQrhoF i),
    moistureProlongation_const (by decide) hVc hVf hVcT hVfT rho_d hQrhoC R_theta lam hR3,
    fun i r k j => moistureProlongationShared_nonneg 2 2 Vc VcT Vf VfT rho_d rhoHat_d R_theta
      mSpecies (hmPlus i k) r j,
    moistureProlongationShared_linear_corr (by decide) hVc hVf hVcT hVfT rho_d hQrhoC R_theta
      mSpecies hR1 hcorr,
    fineMoisturePhysicsStep_steady_state 2 Vc VcT Vf VfT rho_d rhoHat_d R_theta id
      (mSpecies 1) rfl⟩

end MoistureJointWitnesses

end Papers.arxiv_2310_01255
