module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Verbiest, Julian Koellermeier,
   "Capturing vertical information in radially symmetric flow using hyperbolic shallow water
   moment equations", arXiv:2302.07952 (v2), https://arxiv.org/abs/2302.07952v2, DOI:
   https://doi.org/10.4208/cicp.OA-2024-0047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07952.SystemMatrices
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Low-Order ASWME Matrices, Polar-Divergence Forcing, Hyperbolicity Breakdown, and Source
Discrepancies

Formalizes in Lean under standard Lean axioms Sections 2.1–2.3, Section 3, Section 4.2 (radial
dam break initial velocity profile), and Appendix B of
`axisymmetric/{HASWME,Numerics,Appendix}.tex`
(`arXiv:2302.07952v2`), together with verified errata counterexamples on physical parameters
(`0 < h, g, ρ, r`):

1. **Polar-divergence geometrical forcing $\overline{G}(V)$**: `forcingVecGBar`
   (`HASWME.tex:142-155`), `_def`/`_apply` API, and `forcingVecGBar_eq_forcingVecG_add_radial`
   showing `forcingVecG + (fluxRadial - nonconsMatQ *ᵥ consVar)` matches `forcingVecGBar` in
   every row except `idxVr`, where `F_r^0` adds the hydrostatic pressure term `(g / 2) * h ^ 2`.
2. **Exact `(2, 0)` and `(2, 2)` ASWME matrices and primitive similarity**:
   `aswmeMatrix_two_zero_apply`, `primJacobianInv_mul_aswmeMatrix_two_zero_mul_primJacobian`, and
   `aswmeMatrix_two_two_apply`.
3. **Characteristic polynomials and general $\gamma$-independence**: Block-triangular reduction
   `charpoly_aswmeMatrix_indep_gamma` for all `(Nr, Nt)`, explicit factorizations
   `charpoly_aswmeMatrix_one_one`, `charpoly_aswmeMatrix_two_zero`, `charpoly_aswmeMatrix_two_two`,
   expanded unit polynomial `neg_charpoly_aswmeMatrix_two_two_eq_expanded_unit` matching
   `eq:charpol22` (`HASWME.tex:282-288`), and $\alpha_2 = 0$ specializations
   `charpoly_aswmeMatrix_two_two_alpha2_zero` and
   `charpoly_aswmeMatrix_two_two_alpha2_zero_unit_roots` (`HASWME.tex:303-308`).
4. **Hyperbolicity breakdown for `(2, 0)` and `(2, 2)` ASWME**: Algebraic proof that at
   `h = 1, g = 1, vrm = 0, α₁ = 4, α₂ = -5, vθm = 0, γ = 0`, the radial quartic does not split
   over `ℝ` (`not_splits_charpoly_aswmeMatrix_*`, `not_isDiagonalizable_aswmeMatrix_*`,
   `not_globally_hyperbolic_aswmeMatrix_*`).
5. **Radial dam break initial velocity**: `radialDamBreak_initial_vel` (`Numerics.tex:185`).
6. **Verified source discrepancies (`arXiv:2302.07952v2`)**:
   - `HASWME.tex:138, 146, 164`: `systemFormCylindrical2`/`3` print `+ Q_r` and `+ Q_θ` on LHS
     instead of `- Q_r` and `- Q_θ`, and $\overline{G}(V)$ omits `+(g/2) h^2` in row `idxVr`
     (`erratum_systemFormCylindrical2_pressure_and_sign`).
   - `HASWME.tex:300-310`: setting `α₂ = 0` in `eq:charpol22` yields seven roots `0, ±√(1+α₁²),
     ±√(1/5)α₁, ±√(3/5)α₁` (`0, ±√2, ±√(1/5), ±√(3/5)` at `α₁ = 1`) rather than the five `(1, 1)`
     ASWME eigenvalues `vrm, vrm ± √(gh + α₁²), vrm ± √(1/3)α₁` (`0, ±√2, ±√(1/3)` at `α₁ = 1`)
     (`erratum_one_one_alpha2_zero_roots`).
   - `Appendix.tex:447`: `(2, 0)` entry `d₂` of $A_A^{(2,2)}$ is printed as `-vrm - 4/5 * α₁ * α₂`
     instead of `-2 * vrm * α₁ - 4/5 * α₁ * α₂` (`erratum_two_two_d2`).
   - `HASWME.tex:361, 363`: superdiagonal `(i, i+1)` entries of $\mathbf{B}^{(N, N)}$ are printed
     as `(i+1)/(2i+3) * γ₁` (`2/5 * γ₁` and `N/(2N+1) * γ₁`) instead of `1/(2i+3) * γ₁`
     (`erratum_haswme_NN_B_superdiag`).
   - `HASWME.tex:13, 17`: vertical hydrostatic balance prints `0 = -(1/ρ) ∂_z p + g e_z`, giving
     `2 g e_z ≠ 0` for `p = (h_s - z) ρ g e_z` (`erratum_hydrostaticPressure_z_sign`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_07952

open Polynomial
open scoped BigOperators Matrix

-- ## 1. Polar-divergence geometrical forcing `forcingVecGBar`

/-- Polar-divergence geometrical forcing vector $r \cdot \overline{G}(V)$ (`HASWME.tex:142-155`,
omitting the hydrostatic pressure term `(g / 2) * h ^ 2` in row `idxVr`). Uses the `(if i ≤ Nt ...)`
and `(if i ≤ Nr ...)` truncation guards consistent with `forcingVecG`, matching `HASWME.tex:142-155`
verbatim whenever `Nr = Nt`. -/
def forcingVecGBar (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    Fin (Nr + Nt + 3) → ℝ := fun row ↦
  if row.1 = 0 then 0
  else if row.1 = 1 then h * (vθm ^ 2 + ∑ j ∈ Finset.Icc 1 Nt, (γ j) ^ 2 / (2 * (j : ℝ) + 1))
  else if row.1 ≤ Nr + 1 then let i := row.1 - 1;
    h * ((if i ≤ Nt then 2 * vθm * γ i else 0) +
      ∑ j ∈ Finset.Icc 1 Nt, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * γ j * γ k)
  else if row.1 = Nr + 2 then
    -h * (vrm * vθm + ∑ j ∈ Finset.Icc 1 (min Nr Nt), α j * γ j / (2 * (j : ℝ) + 1))
  else let i := row.1 - (Nr + 2);
    -h * (vrm * γ i + (if i ≤ Nr then vθm * α i else 0) +
      ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * α j * γ k)

/-- Definitional unfolding of `forcingVecGBar`. -/
lemma forcingVecGBar_def (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    forcingVecGBar Nr Nt h vrm α vθm γ = fun row ↦
      if row.1 = 0 then 0
      else if row.1 = 1 then h * (vθm ^ 2 + ∑ j ∈ Finset.Icc 1 Nt, (γ j) ^ 2 / (2 * (j : ℝ) + 1))
      else if row.1 ≤ Nr + 1 then let i := row.1 - 1;
        h * ((if i ≤ Nt then 2 * vθm * γ i else 0) +
          ∑ j ∈ Finset.Icc 1 Nt, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * γ j * γ k)
      else if row.1 = Nr + 2 then
        -h * (vrm * vθm + ∑ j ∈ Finset.Icc 1 (min Nr Nt), α j * γ j / (2 * (j : ℝ) + 1))
      else let i := row.1 - (Nr + 2);
        -h * (vrm * γ i + (if i ≤ Nr then vθm * α i else 0) +
          ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * α j * γ k) := rfl

/-- Entrywise evaluation of `forcingVecGBar`. -/
@[grind =] lemma forcingVecGBar_apply (Nr Nt : ℕ) (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ)
    (γ : ℕ → ℝ) (row : Fin (Nr + Nt + 3)) :
    forcingVecGBar Nr Nt h vrm α vθm γ row =
      if row.1 = 0 then 0
      else if row.1 = 1 then h * (vθm ^ 2 + ∑ j ∈ Finset.Icc 1 Nt, (γ j) ^ 2 / (2 * (j : ℝ) + 1))
      else if row.1 ≤ Nr + 1 then let i := row.1 - 1;
        h * ((if i ≤ Nt then 2 * vθm * γ i else 0) +
          ∑ j ∈ Finset.Icc 1 Nt, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * γ j * γ k)
      else if row.1 = Nr + 2 then
        -h * (vrm * vθm + ∑ j ∈ Finset.Icc 1 (min Nr Nt), α j * γ j / (2 * (j : ℝ) + 1))
      else let i := row.1 - (Nr + 2);
        -h * (vrm * γ i + (if i ≤ Nr then vθm * α i else 0) +
          ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * α j * γ k) := rfl

private lemma sum_range_shift_eq_sum_Icc (n : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Finset.range n, f (x + 1)) = ∑ j ∈ Finset.Icc 1 n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, hIcc, Finset.sum_insert (by simp), ih, add_comm]

private lemma sum_fin_shift_alpha (Nr Nt : ℕ) (f : ℕ → ℝ) :
    (∑ col : Fin (Nr + Nt + 3),
        if 2 ≤ col.1 ∧ col.1 ≤ Nr + 1 then f (col.1 - 1) else 0) =
      ∑ j ∈ Finset.Icc 1 Nr, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ if 2 ≤ x ∧ x ≤ Nr + 1 then f (x - 1) else 0),
    show Nr + Nt + 3 = (2 + Nr) + (Nt + 1) by omega, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : (∑ x ∈ Finset.range 2, if 2 ≤ x ∧ x ≤ Nr + 1 then f (x - 1) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hp ↦
      absurd hp.1 (by have := Finset.mem_range.mp hx; omega)
  have h2 : (∑ x ∈ Finset.range Nr,
      if 2 ≤ 2 + x ∧ 2 + x ≤ Nr + 1 then f (2 + x - 1) else 0) =
      ∑ x ∈ Finset.range Nr, f (x + 1) := Finset.sum_congr rfl fun x hx ↦ by
    have hx' := Finset.mem_range.mp hx
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : 2 ≤ 2 + x ∧ 2 + x ≤ Nr + 1) hn),
      show 2 + x - 1 = x + 1 by omega]
  have h3 : (∑ x ∈ Finset.range (Nt + 1),
      if 2 ≤ 2 + Nr + x ∧ 2 + Nr + x ≤ Nr + 1 then f (2 + Nr + x - 1) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp.2 (by omega)
  rw [h1, zero_add, h2, h3, add_zero, sum_range_shift_eq_sum_Icc]

private lemma nonconsMatQ_mulVec_consVar_zero {Nr Nt : ℕ} {h vrm : ℝ} {α : ℕ → ℝ} {vθm : ℝ}
    {γ : ℕ → ℝ} {row : Fin (Nr + Nt + 3)} (hrow : row.1 = 0 ∨ row.1 = 1 ∨ row.1 = Nr + 2) :
    (nonconsMatQ Nr Nt vrm α vθm γ *ᵥ consVar Nr Nt h vrm α vθm γ) row = 0 := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun col _ ↦ by
    rw [nonconsMatQ_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hrow hn), zero_mul]

private lemma nonconsMatQ_sum_alpha (Nr i N : ℕ) (hi1 : 1 ≤ i) (v h : ℝ) (α c : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 Nr, ((if i = j then v else 0) -
        ∑ k ∈ Finset.Icc 1 N, coeffB i j k * c k) * (h * α j)) =
      h * ((if i ≤ Nr then v * α i else 0) -
        ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 N, coeffB i j k * α j * c k) := by
  have hsub : (∑ j ∈ Finset.Icc 1 Nr, ((if i = j then v else 0) -
      ∑ k ∈ Finset.Icc 1 N, coeffB i j k * c k) * (h * α j)) =
      (∑ j ∈ Finset.Icc 1 Nr, (if i = j then v else 0) * (h * α j)) -
        ∑ j ∈ Finset.Icc 1 Nr, (∑ k ∈ Finset.Icc 1 N, coeffB i j k * c k) * (h * α j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
  have h1 : (∑ j ∈ Finset.Icc 1 Nr, (if i = j then v else 0) * (h * α j)) =
      h * (if i ≤ Nr then v * α i else 0) := by
    by_cases hiNr : i ≤ Nr
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hiNr hn), Finset.sum_eq_single i
        (fun j _ hj ↦ by rw [ite_eq_right_iff.mpr (fun he ↦ absurd he.symm hj), zero_mul])
        (fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨hi1, hiNr⟩) hm),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]; ring
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hiNr), mul_zero]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hj' := (Finset.mem_Icc.mp hj).2
        rw [ite_eq_right_iff.mpr (fun he ↦ absurd he (by omega)), zero_mul]
  have h2 : (∑ j ∈ Finset.Icc 1 Nr, (∑ k ∈ Finset.Icc 1 N, coeffB i j k * c k) * (h * α j)) =
      h * ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 N, coeffB i j k * α j * c k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsub, h1, h2]; ring

private lemma nonconsMatQ_mulVec_consVar_of_row (Nr Nt i N : ℕ) (hi1 : 1 ≤ i) (v h vrm : ℝ)
    (α : ℕ → ℝ) (vθm : ℝ) (γ c : ℕ → ℝ) (row : Fin (Nr + Nt + 3))
    (hrow : ∀ col : Fin (Nr + Nt + 3), nonconsMatQ Nr Nt vrm α vθm γ row col =
      if 2 ≤ col.1 ∧ col.1 ≤ Nr + 1 then
        (if i = col.1 - 1 then v else 0) - ∑ k ∈ Finset.Icc 1 N, coeffB i (col.1 - 1) k * c k
      else 0) :
    (nonconsMatQ Nr Nt vrm α vθm γ *ᵥ consVar Nr Nt h vrm α vθm γ) row =
      h * ((if i ≤ Nr then v * α i else 0) -
        ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 N, coeffB i j k * α j * c k) := by
  rw [Matrix.mulVec, dotProduct]
  have hcongr : ∀ col : Fin (Nr + Nt + 3),
      nonconsMatQ Nr Nt vrm α vθm γ row col * consVar Nr Nt h vrm α vθm γ col =
        if 2 ≤ col.1 ∧ col.1 ≤ Nr + 1 then
          ((if i = col.1 - 1 then v else 0) -
            ∑ k ∈ Finset.Icc 1 N, coeffB i (col.1 - 1) k * c k) * (h * α (col.1 - 1))
        else 0 := fun col ↦ by
    rw [hrow col]
    by_cases hc : 2 ≤ col.1 ∧ col.1 ≤ Nr + 1
    · have hca : consVar Nr Nt h vrm α vθm γ col = h * α (col.1 - 1) := by
        rw [consVar_apply, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
          ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 (by omega)),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hc.2 hn)]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn), hca]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hc),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp hc), zero_mul]
  rw [Finset.sum_congr rfl (fun col _ ↦ hcongr col),
    sum_fin_shift_alpha Nr Nt
      (fun j ↦ ((if i = j then v else 0) - ∑ k ∈ Finset.Icc 1 N, coeffB i j k * c k) *
        (h * α j)),
    nonconsMatQ_sum_alpha Nr i N hi1 v h α c]

private lemma nonconsMatQ_mulVec_consVar_idxAlpha (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nr)
    (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    (nonconsMatQ Nr Nt vrm α vθm γ *ᵥ consVar Nr Nt h vrm α vθm γ)
        (idxAlpha Nr Nt i hi1 hiN) =
      h * (vrm * α i -
        ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffB i j k * α k * α j) := by
  have hr := nonconsMatQ_mulVec_consVar_of_row Nr Nt i Nr hi1 vrm h vrm α vθm γ α
    (idxAlpha Nr Nt i hi1 hiN) fun col ↦ by
    rw [nonconsMatQ_apply, idxAlpha_val,
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp (by omega)),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (by omega : i + 1 ≤ Nr + 1) hn),
      show i + 1 - 1 = i by omega]
  rw [hr, ite_eq_left_iff.mpr (fun hn ↦ absurd hiN hn)]
  have hcomm : ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffB i j k * α j * α k =
      ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffB i j k * α k * α j :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomm]

private lemma nonconsMatQ_mulVec_consVar_idxGamma (Nr Nt i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ Nt)
    (h vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    (nonconsMatQ Nr Nt vrm α vθm γ *ᵥ consVar Nr Nt h vrm α vθm γ)
        (idxGamma Nr Nt i hi1 hiN) =
      h * ((if i ≤ Nr then vθm * α i else 0) -
        ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffB i j k * α j * γ k) :=
  nonconsMatQ_mulVec_consVar_of_row Nr Nt i Nt hi1 vθm h vrm α vθm γ γ
    (idxGamma Nr Nt i hi1 hiN) fun col ↦ by
    rw [nonconsMatQ_apply, idxGamma_val,
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp (by omega)),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp (by omega : ¬ (Nr + 2 + i ≤ Nr + 1))),
      show Nr + 2 + i - (Nr + 2) = i by omega]

/-- Exact algebraic relation between the cylindrical geometrical forcing `forcingVecG` and the
polar-divergence forcing `forcingVecGBar` (`HASWME.tex:137-155`): for all `(Nr, Nt)` (and in
particular `Nr = Nt`), `forcingVecG + (fluxRadial - nonconsMatQ *ᵥ consVar)` matches
`forcingVecGBar` in every row except `idxVr` (`row = 1`), where `F_r^0` adds the hydrostatic
pressure term `(g / 2) * h ^ 2`. -/
theorem forcingVecGBar_eq_forcingVecG_add_radial (Nr Nt : ℕ) (h g vrm : ℝ) (α : ℕ → ℝ)
    (vθm : ℝ) (γ : ℕ → ℝ) (row : Fin (Nr + Nt + 3)) :
    forcingVecG Nr Nt h vrm α vθm γ row +
        (fluxRadial Nr Nt g (consVar Nr Nt h vrm α vθm γ) row -
          (nonconsMatQ Nr Nt vrm α vθm γ *ᵥ consVar Nr Nt h vrm α vθm γ) row) =
      forcingVecGBar Nr Nt h vrm α vθm γ row + if row = idxVr Nr Nt then g / 2 * h ^ 2 else 0 := by
  by_cases hh : h = 0
  · subst hh
    have hcons : consVar Nr Nt 0 vrm α vθm γ = 0 := by
      ext k; rw [consVar_apply, Pi.zero_apply]; split_ifs <;> ring
    have hca0 : ∀ j, consAlpha Nr Nt 0 j = 0 := fun j ↦ by simp [consAlpha_apply]
    have hcg0 : ∀ j, consGamma Nr Nt 0 j = 0 := fun j ↦ by simp [consGamma_apply]
    have hflux : fluxRadial Nr Nt g 0 row = 0 := by simp [fluxRadial_apply, hca0, hcg0]
    have hG : forcingVecG Nr Nt 0 vrm α vθm γ row = 0 := by
      rw [forcingVecG_apply]; split_ifs <;> ring
    have hGBar : forcingVecGBar Nr Nt 0 vrm α vθm γ row = 0 := by
      rw [forcingVecGBar_apply]; split_ifs <;> ring
    rw [hcons, hflux, Matrix.mulVec_zero, Pi.zero_apply, hG, hGBar]; split_ifs <;> ring
  · have hne_vr {k : Fin (Nr + Nt + 3)} (hk : k.1 ≠ 1) : k ≠ idxVr Nr Nt := fun he ↦
      hk (by simpa [idxVr_val] using congrArg Fin.val he)
    rcases eq_or_ne row.1 0 with hr0 | hr0
    · have hrow : row = idxH Nr Nt := Fin.ext hr0; subst hrow
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (hne_vr (by simp [idxH_val]))),
        fluxRadial_consVar_idxH, nonconsMatQ_mulVec_consVar_zero (Or.inl hr0),
        forcingVecG_apply, forcingVecGBar_apply, idxH_val,
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]; ring
    · rcases eq_or_ne row.1 1 with hr1 | hr1
      · have hrow : row = idxVr Nr Nt := Fin.ext hr1; subst hrow
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), fluxRadial_consVar_idxVr Nr Nt hh,
          nonconsMatQ_mulVec_consVar_zero (Or.inr (Or.inl hr1)), forcingVecG_apply,
          forcingVecGBar_apply, idxVr_val]
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; ring
      · by_cases hrNr : row.1 ≤ Nr + 1
        · let i := row.1 - 1
          have hi1 : 1 ≤ i := by omega
          have hiN : i ≤ Nr := by omega
          have hrow : row = idxAlpha Nr Nt i hi1 hiN := Fin.ext (by simp [idxAlpha_val, i]; omega)
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (hne_vr hr1)), hrow,
            fluxRadial_consVar_idxAlpha Nr Nt i hi1 hiN hh, nonconsMatQ_mulVec_consVar_idxAlpha,
            forcingVecG_apply, forcingVecGBar_apply, idxAlpha_val]
          simp only [show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega,
            show i + 1 ≤ Nr + 1 by omega, Nat.add_sub_cancel, ↓reduceIte]; ring
        · rcases eq_or_ne row.1 (Nr + 2) with hrVt | hrVt
          · have hrow : row = idxVt Nr Nt := Fin.ext hrVt; subst hrow
            rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (hne_vr (by simp [idxVt_val]))),
              fluxRadial_consVar_idxVt Nr Nt hh,
              nonconsMatQ_mulVec_consVar_zero (Or.inr (Or.inr hrVt)),
              forcingVecG_apply, forcingVecGBar_apply, idxVt_val]
            simp only [show Nr + 2 ≠ 0 by omega, show Nr + 2 ≠ 1 by omega,
              show ¬(Nr + 2 ≤ Nr + 1) by omega, ↓reduceIte]; ring
          · let i := row.1 - (Nr + 2)
            have hi1 : 1 ≤ i := by omega
            have hiN : i ≤ Nt := by omega
            have hrow : row = idxGamma Nr Nt i hi1 hiN :=
              Fin.ext (by simp [idxGamma_val, i]; omega)
            rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (hne_vr hr1)), hrow,
              fluxRadial_consVar_idxGamma Nr Nt i hi1 hiN hh, nonconsMatQ_mulVec_consVar_idxGamma,
              forcingVecG_apply, forcingVecGBar_apply, idxGamma_val]
            simp only [show Nr + 2 + i ≠ 0 by omega, show Nr + 2 + i ≠ 1 by omega,
              show ¬(Nr + 2 + i ≤ Nr + 1) by omega, show Nr + 2 + i ≠ Nr + 2 by omega,
              Nat.add_sub_cancel_left, ↓reduceIte]
            have hsum : 2 * ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffA i j k * α j * γ k
                + ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt, coeffB i j k * α j * γ k =
                ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nt,
                  (2 * coeffA i j k + coeffB i j k) * α j * γ k := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            by_cases hNr : i ≤ Nr <;> simp only [hNr, ↓reduceIte] <;> rw [← hsum] <;> ring

-- ## 2. Low-order `(2, 0)` and `(2, 2)` ASWME matrices and primitive similarity

private lemma sum_Icc_one_two (f : ℕ → ℝ) : ∑ j ∈ Finset.Icc 1 2, f j = f 1 + f 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]

private lemma sum_Icc_one_zero (f : ℕ → ℝ) : ∑ j ∈ Finset.Icc 1 0, f j = 0 := by simp

/-- Exact entrywise formula for the $(2, 0)$ axisymmetric SWME system matrix
`aswmeMatrix 2 0 h g vrm α vθm γ`. -/
theorem aswmeMatrix_two_zero_apply (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (row col : Fin 5) :
    aswmeMatrix 2 0 h g vrm α vθm γ row col =
      match row.1, col.1 with
      | 0, 1 => 1
      | 1, 0 => g * h - vrm ^ 2 - (α 1) ^ 2 / 3 - (α 2) ^ 2 / 5
      | 1, 1 => 2 * vrm
      | 1, 2 => 2 / 3 * α 1
      | 1, 3 => 2 / 5 * α 2
      | 2, 0 => -2 * vrm * α 1 - 4 / 5 * α 1 * α 2
      | 2, 1 => 2 * α 1
      | 2, 2 => vrm + α 2
      | 2, 3 => 3 / 5 * α 1
      | 3, 0 => -2 * vrm * α 2 - 2 / 3 * (α 1) ^ 2 - 2 / 7 * (α 2) ^ 2
      | 3, 1 => 2 * α 2
      | 3, 2 => 1 / 3 * α 1
      | 3, 3 => vrm + 3 / 7 * α 2
      | 4, 0 => -vrm * vθm
      | 4, 1 => vθm
      | 4, 4 => vrm
      | _, _ => 0 := by
  rw [aswmeMatrix_apply, fluxJacobian_apply, nonconsMatQ_apply]; fin_cases row
  · fin_cases col <;> norm_num
  · fin_cases col <;> norm_num [sum_Icc_one_two] <;> ring
  · fin_cases col <;> norm_num [sum_Icc_one_two, coeffA_one_one_one, coeffA_one_one_two,
      coeffA_one_two_one, coeffA_one_two_two, coeffB_one_one_one, coeffB_one_one_two,
      coeffB_one_two_one, coeffB_one_two_two] <;> ring
  · fin_cases col <;> norm_num [sum_Icc_one_two, coeffA_two_one_one, coeffA_two_one_two,
      coeffA_two_two_one, coeffA_two_two_two, coeffB_two_one_one, coeffB_two_one_two,
      coeffB_two_two_one, coeffB_two_two_two] <;> ring
  · fin_cases col <;> norm_num [sum_Icc_one_zero]

private lemma aswmeMatrix_two_zero_mul_primJacobian (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ)
    (γ : ℕ → ℝ) (row col : Fin 5) :
    (aswmeMatrix 2 0 h g vrm α vθm γ * primJacobian 2 0 h vrm α vθm γ) row col =
      match row.1, col.1 with
      | 0, 0 => vrm
      | 0, 1 => h
      | 1, 0 => g * h + vrm ^ 2 + (α 1) ^ 2 / 3 + (α 2) ^ 2 / 5
      | 1, 1 => 2 * h * vrm
      | 1, 2 => 2 / 3 * h * α 1
      | 1, 3 => 2 / 5 * h * α 2
      | 2, 0 => vrm * α 1 + 4 / 5 * α 1 * α 2
      | 2, 1 => 2 * h * α 1
      | 2, 2 => h * (vrm + α 2)
      | 2, 3 => 3 / 5 * h * α 1
      | 3, 0 => vrm * α 2 - 1 / 3 * (α 1) ^ 2 + 1 / 7 * (α 2) ^ 2
      | 3, 1 => 2 * h * α 2
      | 3, 2 => 1 / 3 * h * α 1
      | 3, 3 => h * (vrm + 3 / 7 * α 2)
      | 4, 0 => vrm * vθm
      | 4, 1 => h * vθm
      | 4, 4 => h * vrm
      | _, _ => 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases row <;> fin_cases col <;>
    simp only [aswmeMatrix_two_zero_apply, primJacobian_apply, primVec_apply] <;> norm_num <;> ring

/-- Exact entrywise formula for the primitive-variable similarity matrix
`primJacobianInv 2 0 * aswmeMatrix 2 0 * primJacobian 2 0` when `h ≠ 0`. -/
theorem primJacobianInv_mul_aswmeMatrix_two_zero_mul_primJacobian {h : ℝ} (hh : h ≠ 0)
    (g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) (row col : Fin 5) :
    (primJacobianInv 2 0 h vrm α vθm γ * aswmeMatrix 2 0 h g vrm α vθm γ *
        primJacobian 2 0 h vrm α vθm γ) row col =
      match row.1, col.1 with
      | 0, 0 => vrm
      | 0, 1 => h
      | 1, 0 => g + (5 * (α 1) ^ 2 + 3 * (α 2) ^ 2) / (15 * h)
      | 1, 1 => vrm
      | 1, 2 => 2 / 3 * α 1
      | 1, 3 => 2 / 5 * α 2
      | 2, 0 => 4 * α 1 * α 2 / (5 * h)
      | 2, 1 => α 1
      | 2, 2 => vrm + α 2
      | 2, 3 => 3 / 5 * α 1
      | 3, 0 => (-7 * (α 1) ^ 2 + 3 * (α 2) ^ 2) / (21 * h)
      | 3, 1 => α 2
      | 3, 2 => 1 / 3 * α 1
      | 3, 3 => vrm + 3 * α 2 / 7
      | 4, 4 => vrm
      | _, _ => 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases row <;> fin_cases col <;>
    simp only [primJacobianInv_apply, primVec_apply, aswmeMatrix_two_zero_mul_primJacobian] <;>
    norm_num <;> field_simp [hh] <;> ring

/-- Exact entrywise formula for the $(2, 2)$ axisymmetric SWME system matrix
`aswmeMatrix 2 2 h g vrm α vθm γ`. -/
theorem aswmeMatrix_two_two_apply (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (row col : Fin 7) :
    aswmeMatrix 2 2 h g vrm α vθm γ row col =
      match row.1, col.1 with
      | 0, 1 => 1
      | 1, 0 => g * h - vrm ^ 2 - (α 1) ^ 2 / 3 - (α 2) ^ 2 / 5
      | 1, 1 => 2 * vrm
      | 1, 2 => 2 / 3 * α 1
      | 1, 3 => 2 / 5 * α 2
      | 2, 0 => -2 * vrm * α 1 - 4 / 5 * α 1 * α 2
      | 2, 1 => 2 * α 1
      | 2, 2 => vrm + α 2
      | 2, 3 => 3 / 5 * α 1
      | 3, 0 => -2 * vrm * α 2 - 2 / 3 * (α 1) ^ 2 - 2 / 7 * (α 2) ^ 2
      | 3, 1 => 2 * α 2
      | 3, 2 => 1 / 3 * α 1
      | 3, 3 => vrm + 3 / 7 * α 2
      | 4, 0 => -vrm * vθm - 1 / 3 * α 1 * γ 1 - 1 / 5 * α 2 * γ 2
      | 4, 1 => vθm
      | 4, 2 => 1 / 3 * γ 1
      | 4, 3 => 1 / 5 * γ 2
      | 4, 4 => vrm
      | 4, 5 => 1 / 3 * α 1
      | 4, 6 => 1 / 5 * α 2
      | 5, 0 => -vrm * γ 1 - vθm * α 1 - 2 / 5 * α 1 * γ 2 - 2 / 5 * α 2 * γ 1
      | 5, 1 => γ 1
      | 5, 2 => 3 / 5 * γ 2
      | 5, 3 => 1 / 5 * γ 1
      | 5, 4 => α 1
      | 5, 5 => vrm + 2 / 5 * α 2
      | 5, 6 => 2 / 5 * α 1
      | 6, 0 => -vrm * γ 2 - vθm * α 2 - 2 / 3 * α 1 * γ 1 - 2 / 7 * α 2 * γ 2
      | 6, 1 => γ 2
      | 6, 2 => -1 / 3 * γ 1
      | 6, 3 => 1 / 7 * γ 2
      | 6, 4 => α 2
      | 6, 5 => 2 / 3 * α 1
      | 6, 6 => vrm + 2 / 7 * α 2
      | _, _ => 0 := by
  rw [aswmeMatrix_apply, fluxJacobian_apply, nonconsMatQ_apply]; fin_cases row
  · fin_cases col <;> norm_num
  · fin_cases col <;> norm_num [sum_Icc_one_two] <;> ring
  · fin_cases col <;> norm_num [sum_Icc_one_two, coeffA_one_one_one, coeffA_one_one_two,
      coeffA_one_two_one, coeffA_one_two_two, coeffB_one_one_one, coeffB_one_one_two,
      coeffB_one_two_one, coeffB_one_two_two] <;> ring
  · fin_cases col <;> norm_num [sum_Icc_one_two, coeffA_two_one_one, coeffA_two_one_two,
      coeffA_two_two_one, coeffA_two_two_two, coeffB_two_one_one, coeffB_two_one_two,
      coeffB_two_two_one, coeffB_two_two_two] <;> ring
  · fin_cases col <;> norm_num [sum_Icc_one_two] <;> ring
  · fin_cases col <;> norm_num [sum_Icc_one_two, coeffA_one_one_one, coeffA_one_one_two,
      coeffA_one_two_one, coeffA_one_two_two, coeffB_one_one_one, coeffB_one_one_two,
      coeffB_one_two_one, coeffB_one_two_two] <;> ring
  · fin_cases col <;> norm_num [sum_Icc_one_two, coeffA_two_one_one, coeffA_two_one_two,
      coeffA_two_two_one, coeffA_two_two_two, coeffB_two_one_one, coeffB_two_one_two,
      coeffB_two_two_one, coeffB_two_two_two] <;> ring

-- ## 3. Characteristic polynomials and general `γ`-independence

private def blockSplitEquiv (Nr Nt : ℕ) : Fin (Nr + 2) ⊕ Fin (Nt + 1) ≃ Fin (Nr + Nt + 3) :=
  finSumFinEquiv.trans (finCongr (by omega))

private lemma blockSplitEquiv_inl (Nr Nt : ℕ) (i : Fin (Nr + 2)) :
    blockSplitEquiv Nr Nt (Sum.inl i) = ⟨i.1, by omega⟩ := Fin.ext (by simp [blockSplitEquiv])

private lemma blockSplitEquiv_inr (Nr Nt : ℕ) (j : Fin (Nt + 1)) :
    blockSplitEquiv Nr Nt (Sum.inr j) = ⟨Nr + 2 + j.1, by omega⟩ :=
  Fin.ext (by simp [blockSplitEquiv])

private lemma aswmeMatrix_charpoly_block (Nr Nt : ℕ) (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ)
    (γ : ℕ → ℝ) :
    let e := blockSplitEquiv Nr Nt
    let A := (aswmeMatrix Nr Nt h g vrm α vθm γ).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
    let C := (aswmeMatrix Nr Nt h g vrm α vθm γ).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    (aswmeMatrix Nr Nt h g vrm α vθm γ).charpoly = A.charpoly * C.charpoly := by
  intro e A C
  let B := (aswmeMatrix Nr Nt h g vrm α vθm γ).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  have hre : (aswmeMatrix Nr Nt h g vrm α vθm γ).reindex e.symm e.symm =
      Matrix.fromBlocks A 0 B C := by
    ext (i | i) (j | j) <;> simp only [Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Function.comp_apply, A, B, C]
    exact aswmeMatrix_upperRight_zero Nr Nt h g vrm α vθm γ
      (by have := i.isLt; dsimp [e]; rw [blockSplitEquiv_inl, Fin.val_mk]; omega)
      (by have := j.isLt; dsimp [e]; rw [blockSplitEquiv_inr, Fin.val_mk]; omega)
  rw [← Matrix.charpoly_reindex e.symm (aswmeMatrix Nr Nt h g vrm α vθm γ), hre,
    Matrix.charpoly_fromBlocks_zero₁₂]

private lemma aswmeMatrix_topLeft_eval (Nr Nt : ℕ) (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ)
    (γ : ℕ → ℝ) {row col : Fin (Nr + Nt + 3)} (hrow : row.1 ≤ Nr + 1) (hcol : col.1 ≤ Nr + 1) :
    aswmeMatrix Nr Nt h g vrm α vθm γ row col =
      (if row.1 = 0 then if col.1 = 1 then 1 else 0
      else if row.1 = 1 then
        if col.1 = 0 then g * h - vrm ^ 2 - ∑ j ∈ Finset.Icc 1 Nr, (α j) ^ 2 / (2 * j + 1)
        else if col.1 = 1 then 2 * vrm
        else 2 * α (col.1 - 1) / (2 * ((col.1 - 1 : ℕ) : ℝ) + 1)
      else
        (if col.1 = 0 then -2 * vrm * α (row.1 - 1) -
          ∑ j ∈ Finset.Icc 1 Nr, ∑ k ∈ Finset.Icc 1 Nr, coeffA (row.1 - 1) j k * α j * α k
        else if col.1 = 1 then 2 * α (row.1 - 1)
        else (if row.1 - 1 = col.1 - 1 then 2 * vrm else 0) +
          ∑ k ∈ Finset.Icc 1 Nr,
            (coeffA (row.1 - 1) (col.1 - 1) k + coeffA (row.1 - 1) k (col.1 - 1)) * α k) -
        (if 2 ≤ col.1 then
          (if row.1 - 1 = col.1 - 1 then vrm else 0) -
            ∑ k ∈ Finset.Icc 1 Nr, coeffB (row.1 - 1) (col.1 - 1) k * α k else 0)) := by
  rw [aswmeMatrix_apply, fluxJacobian_apply, nonconsMatQ_apply]
  have hrN : row.1 ≠ Nr + 2 := by omega
  rcases eq_or_ne row.1 0 with hr0 | hr0
  · simp [hr0]
  · rcases eq_or_ne row.1 1 with hr1 | hr1
    · simp [hr1, hcol]
    · simp [hr0, hr1, hrN, hrow, hcol]

private lemma aswmeMatrix_botRight_eval (Nr Nt : ℕ) (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ)
    (γ : ℕ → ℝ) {row col : Fin (Nr + Nt + 3)} (hrow : Nr + 2 ≤ row.1) (hcol : Nr + 2 ≤ col.1) :
    aswmeMatrix Nr Nt h g vrm α vθm γ row col =
      if row.1 = Nr + 2 then
        if col.1 = Nr + 2 then vrm
        else if col.1 - (Nr + 2) ≤ Nr then
          α (col.1 - (Nr + 2)) / (2 * ((col.1 - (Nr + 2) : ℕ) : ℝ) + 1) else 0
      else let i := row.1 - (Nr + 2);
        if col.1 = Nr + 2 then if i ≤ Nr then α i else 0
        else (if i = col.1 - (Nr + 2) then vrm else 0) +
          ∑ j ∈ Finset.Icc 1 Nr, coeffA i j (col.1 - (Nr + 2)) * α j := by
  rw [aswmeMatrix_apply, fluxJacobian_apply, nonconsMatQ_apply]
  have hr0 : row.1 ≠ 0 := by omega
  have hr1 : row.1 ≠ 1 := by omega
  have hrN : ¬ row.1 ≤ Nr + 1 := by omega
  have hc0 : col.1 ≠ 0 := by omega
  have hc1 : col.1 ≠ 1 := by omega
  have hcN : ¬ col.1 ≤ Nr + 1 := by omega
  rcases eq_or_ne row.1 (Nr + 2) with hrVt | hrVt
  · simp [hrVt, hc0, hc1, hcN]
  · simp [hr0, hr1, hrN, hrVt, hc0, hc1, hcN]

/-- For arbitrary `(Nr, Nt)`, the characteristic polynomial of `aswmeMatrix` is independent of
the angular moment coefficients `γ`. -/
theorem charpoly_aswmeMatrix_indep_gamma (Nr Nt : ℕ) (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ)
    (γ γ' : ℕ → ℝ) :
    (aswmeMatrix Nr Nt h g vrm α vθm γ).charpoly =
      (aswmeMatrix Nr Nt h g vrm α vθm γ').charpoly := by
  rw [aswmeMatrix_charpoly_block Nr Nt h g vrm α vθm γ,
    aswmeMatrix_charpoly_block Nr Nt h g vrm α vθm γ']
  have hA : (aswmeMatrix Nr Nt h g vrm α vθm γ).submatrix
      (blockSplitEquiv Nr Nt ∘ Sum.inl) (blockSplitEquiv Nr Nt ∘ Sum.inl) =
      (aswmeMatrix Nr Nt h g vrm α vθm γ').submatrix
      (blockSplitEquiv Nr Nt ∘ Sum.inl) (blockSplitEquiv Nr Nt ∘ Sum.inl) := by
    ext i j; simp only [Matrix.submatrix_apply, Function.comp_apply, blockSplitEquiv_inl]
    rw [aswmeMatrix_topLeft_eval Nr Nt h g vrm α vθm γ (by simp; omega) (by simp; omega),
      aswmeMatrix_topLeft_eval Nr Nt h g vrm α vθm γ' (by simp; omega) (by simp; omega)]
  have hC : (aswmeMatrix Nr Nt h g vrm α vθm γ).submatrix
      (blockSplitEquiv Nr Nt ∘ Sum.inr) (blockSplitEquiv Nr Nt ∘ Sum.inr) =
      (aswmeMatrix Nr Nt h g vrm α vθm γ').submatrix
      (blockSplitEquiv Nr Nt ∘ Sum.inr) (blockSplitEquiv Nr Nt ∘ Sum.inr) := by
    ext i j; simp only [Matrix.submatrix_apply, Function.comp_apply, blockSplitEquiv_inr]
    rw [aswmeMatrix_botRight_eval Nr Nt h g vrm α vθm γ (by simp) (by simp),
      aswmeMatrix_botRight_eval Nr Nt h g vrm α vθm γ' (by simp) (by simp)]
  rw [hA, hC]

private lemma aswmeMatrix_one_one_apply (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ)
    (row col : Fin 5) :
    aswmeMatrix 1 1 h g vrm α vθm γ row col =
      match row.1, col.1 with
      | 0, 1 => 1
      | 1, 0 => g * h - vrm ^ 2 - (α 1) ^ 2 / 3
      | 1, 1 => 2 * vrm
      | 1, 2 => 2 / 3 * α 1
      | 2, 0 => -2 * vrm * α 1
      | 2, 1 => 2 * α 1
      | 2, 2 => vrm
      | 3, 0 => -vrm * vθm - 1 / 3 * α 1 * γ 1
      | 3, 1 => vθm
      | 3, 2 => 1 / 3 * γ 1
      | 3, 3 => vrm
      | 3, 4 => 1 / 3 * α 1
      | 4, 0 => -vrm * γ 1 - vθm * α 1
      | 4, 1 => γ 1
      | 4, 3 => α 1
      | 4, 4 => vrm
      | _, _ => 0 := by
  have hIcc1 : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Icc 1 1, f j = f 1 := fun f ↦ by
    rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
  have hmin1 : min (1 : ℕ) 1 = 1 := rfl
  rw [aswmeMatrix_apply, fluxJacobian_apply, nonconsMatQ_apply]; fin_cases row
  · fin_cases col <;> norm_num
  · fin_cases col <;> norm_num [hIcc1]; ring
  · fin_cases col <;> norm_num [hIcc1, coeffA_one_one_one, coeffB_one_one_one]; ring
  · fin_cases col <;> norm_num [hmin1, hIcc1] <;> ring
  · fin_cases col <;> norm_num [hIcc1, coeffA_one_one_one, coeffB_one_one_one]; ring

/-- Exact characteristic polynomial of the `(1, 1)` ASWME system matrix `aswmeMatrix 1 1`,
yielding the five eigenvalues `vrm`, `vrm ± √(g * h + α 1 ^ 2)`, and `vrm ± √(1 / 3) * α 1`
when `0 ≤ g * h + α 1 ^ 2`. -/
theorem charpoly_aswmeMatrix_one_one (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    let x : ℝ[X] := X - C vrm;
    (aswmeMatrix 1 1 h g vrm α vθm γ).charpoly =
      x * (x ^ 2 - C (g * h + α 1 ^ 2)) * (x ^ 2 - C (1 / 3 * α 1 ^ 2)) := by
  rw [aswmeMatrix_charpoly_block 1 1 h g vrm α vθm γ]
  have hA : ((aswmeMatrix 1 1 h g vrm α vθm γ).submatrix
      (blockSplitEquiv 1 1 ∘ Sum.inl) (blockSplitEquiv 1 1 ∘ Sum.inl)).charpoly =
      (X - C vrm) * ((X - C vrm) ^ 2 - C (g * h + α 1 ^ 2)) := by
    apply Polynomial.funext; intro t; rw [Matrix.eval_charpoly]
    set B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.scalar (Fin 3) t -
      (aswmeMatrix 1 1 h g vrm α vθm γ).submatrix
        (blockSplitEquiv 1 1 ∘ Sum.inl) (blockSplitEquiv 1 1 ∘ Sum.inl)
    have hB : ∀ i j : Fin 3, B i j = Matrix.scalar (Fin 3) t i j -
        aswmeMatrix 1 1 h g vrm α vθm γ ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := fun i j ↦ by
      simp only [B, Matrix.sub_apply, Matrix.submatrix_apply, Function.comp_apply,
        blockSplitEquiv_inl]
    rw [Matrix.det_fin_three B]
    simp only [hB, Matrix.scalar_apply, Matrix.diagonal_apply, aswmeMatrix_one_one_apply,
      eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    norm_num; ring
  have hC : ((aswmeMatrix 1 1 h g vrm α vθm γ).submatrix
      (blockSplitEquiv 1 1 ∘ Sum.inr) (blockSplitEquiv 1 1 ∘ Sum.inr)).charpoly =
      (X - C vrm) ^ 2 - C (1 / 3 * α 1 ^ 2) := by
    apply Polynomial.funext; intro t; rw [Matrix.eval_charpoly]
    set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.scalar (Fin 2) t -
      (aswmeMatrix 1 1 h g vrm α vθm γ).submatrix
        (blockSplitEquiv 1 1 ∘ Sum.inr) (blockSplitEquiv 1 1 ∘ Sum.inr)
    have hB : ∀ i j : Fin 2, B i j = Matrix.scalar (Fin 2) t i j -
        aswmeMatrix 1 1 h g vrm α vθm γ ⟨3 + i.1, by omega⟩ ⟨3 + j.1, by omega⟩ := fun i j ↦ by
      simp only [B, Matrix.sub_apply, Matrix.submatrix_apply, Function.comp_apply,
        blockSplitEquiv_inr]
    rw [Matrix.det_fin_two B]
    simp only [hB, Matrix.scalar_apply, Matrix.diagonal_apply, aswmeMatrix_one_one_apply,
      eval_sub, eval_pow, eval_X, eval_C]
    norm_num; ring
  rw [hA, hC]

private lemma det_fin_four_of_row0 {M : Matrix (Fin 4) (Fin 4) ℝ} (h02 : M 0 2 = 0)
    (h03 : M 0 3 = 0) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, h02, h03]
  have hs0 : ∀ i : Fin 3, (0 : Fin 4).succAbove i = i.succ := fun _ ↦ rfl
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  simp only [hs0, hs10, hs11, hs12, Fin.val_zero, Fin.val_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl]; ring

private def aswmeTwoRadialQuartic (h g vrm : ℝ) (α : ℕ → ℝ) : ℝ[X] :=
  let x : ℝ[X] := X - C vrm; let gh : ℝ := g * h;
  x ^ 4 - C (10 / 7 * α 2) * x ^ 3 - C (gh + 6 / 5 * α 1 ^ 2 + 6 / 35 * α 2 ^ 2) * x ^ 2 -
    C (-10 / 7 * gh * α 2 + 6 / 35 * α 1 ^ 2 * α 2 - 22 / 35 * α 2 ^ 3) * x -
    C (-1 / 5 * gh * α 1 ^ 2 - 1 / 5 * α 1 ^ 4 + 3 / 7 * gh * α 2 ^ 2 +
      6 / 35 * α 1 ^ 2 * α 2 ^ 2 + 1 / 35 * α 2 ^ 4)

private def aswmeTwoAngularCubic (vrm : ℝ) (α : ℕ → ℝ) : ℝ[X] :=
  let x : ℝ[X] := X - C vrm;
  x ^ 3 - C (24 / 35 * α 2) * x ^ 2 - C (3 / 5 * α 1 ^ 2 + 3 / 35 * α 2 ^ 2) * x -
    C (6 / 35 * α 1 ^ 2 * α 2 - 2 / 25 * α 2 ^ 3)

private lemma charpoly_topLeft_two_zero (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    ((aswmeMatrix 2 0 h g vrm α vθm γ).submatrix
      (blockSplitEquiv 2 0 ∘ Sum.inl) (blockSplitEquiv 2 0 ∘ Sum.inl)).charpoly =
      aswmeTwoRadialQuartic h g vrm α := by
  apply Polynomial.funext; intro t; rw [Matrix.eval_charpoly]
  set B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.scalar (Fin 4) t -
    (aswmeMatrix 2 0 h g vrm α vθm γ).submatrix
      (blockSplitEquiv 2 0 ∘ Sum.inl) (blockSplitEquiv 2 0 ∘ Sum.inl)
  have hB : ∀ i j : Fin 4, B i j = Matrix.scalar (Fin 4) t i j -
      aswmeMatrix 2 0 h g vrm α vθm γ ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := fun i j ↦ by
    simp only [B, Matrix.sub_apply, Matrix.submatrix_apply, Function.comp_apply,
      blockSplitEquiv_inl]
  have h02 : B 0 2 = 0 := by
    rw [hB, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide), aswmeMatrix_two_zero_apply]
    norm_num
  have h03 : B 0 3 = 0 := by
    rw [hB, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide), aswmeMatrix_two_zero_apply]
    norm_num
  rw [det_fin_four_of_row0 h02 h03]
  simp only [hB, Matrix.scalar_apply, Matrix.diagonal_apply, aswmeMatrix_two_zero_apply,
    aswmeTwoRadialQuartic, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  norm_num; ring

private lemma charpoly_topLeft_two_two (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    ((aswmeMatrix 2 2 h g vrm α vθm γ).submatrix
      (blockSplitEquiv 2 2 ∘ Sum.inl) (blockSplitEquiv 2 2 ∘ Sum.inl)).charpoly =
      aswmeTwoRadialQuartic h g vrm α := by
  have hsub : (aswmeMatrix 2 2 h g vrm α vθm γ).submatrix
      (blockSplitEquiv 2 2 ∘ Sum.inl) (blockSplitEquiv 2 2 ∘ Sum.inl) =
      (aswmeMatrix 2 0 h g vrm α vθm γ).submatrix
      (blockSplitEquiv 2 0 ∘ Sum.inl) (blockSplitEquiv 2 0 ∘ Sum.inl) := by
    ext i j
    simp only [Matrix.submatrix_apply, Function.comp_apply, blockSplitEquiv_inl,
      aswmeMatrix_two_two_apply, aswmeMatrix_two_zero_apply]
    fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, charpoly_topLeft_two_zero]

private lemma charpoly_botRight_two_two (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    ((aswmeMatrix 2 2 h g vrm α vθm γ).submatrix
      (blockSplitEquiv 2 2 ∘ Sum.inr) (blockSplitEquiv 2 2 ∘ Sum.inr)).charpoly =
      aswmeTwoAngularCubic vrm α := by
  apply Polynomial.funext; intro t; rw [Matrix.eval_charpoly]
  set B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.scalar (Fin 3) t -
    (aswmeMatrix 2 2 h g vrm α vθm γ).submatrix
      (blockSplitEquiv 2 2 ∘ Sum.inr) (blockSplitEquiv 2 2 ∘ Sum.inr)
  have hB : ∀ i j : Fin 3, B i j = Matrix.scalar (Fin 3) t i j -
      aswmeMatrix 2 2 h g vrm α vθm γ ⟨4 + i.1, by omega⟩ ⟨4 + j.1, by omega⟩ := fun i j ↦ by
    simp only [B, Matrix.sub_apply, Matrix.submatrix_apply, Function.comp_apply,
      blockSplitEquiv_inr]
  rw [Matrix.det_fin_three B]
  simp only [hB, Matrix.scalar_apply, Matrix.diagonal_apply, aswmeMatrix_two_two_apply,
    aswmeTwoAngularCubic, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  norm_num; ring

/-- Exact characteristic polynomial of the `(2, 0)` ASWME system matrix `aswmeMatrix 2 0`. -/
theorem charpoly_aswmeMatrix_two_zero (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    let x : ℝ[X] := X - C vrm; let gh : ℝ := g * h;
    (aswmeMatrix 2 0 h g vrm α vθm γ).charpoly =
      x * (x ^ 4 - C (10 / 7 * α 2) * x ^ 3 - C (gh + 6 / 5 * α 1 ^ 2 + 6 / 35 * α 2 ^ 2) * x ^ 2 -
        C (-10 / 7 * gh * α 2 + 6 / 35 * α 1 ^ 2 * α 2 - 22 / 35 * α 2 ^ 3) * x -
        C (-1 / 5 * gh * α 1 ^ 2 - 1 / 5 * α 1 ^ 4 + 3 / 7 * gh * α 2 ^ 2 +
          6 / 35 * α 1 ^ 2 * α 2 ^ 2 + 1 / 35 * α 2 ^ 4)) := by
  rw [aswmeMatrix_charpoly_block 2 0 h g vrm α vθm γ, charpoly_topLeft_two_zero]
  have hC : ((aswmeMatrix 2 0 h g vrm α vθm γ).submatrix
      (blockSplitEquiv 2 0 ∘ Sum.inr) (blockSplitEquiv 2 0 ∘ Sum.inr)).charpoly = X - C vrm := by
    apply Polynomial.funext; intro t; rw [Matrix.eval_charpoly, Matrix.det_fin_one]
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Function.comp_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, blockSplitEquiv_inr, aswmeMatrix_two_zero_apply]; simp
  rw [hC, mul_comm]; apply Polynomial.funext; intro t
  simp only [aswmeTwoRadialQuartic, eval_mul, eval_sub, eval_pow, eval_X, eval_C]; ring

/-- Exact characteristic polynomial factorization of the `(2, 2)` ASWME system matrix
`aswmeMatrix 2 2` into the 4×4 radial quartic and the 3×3 angular cubic factor. -/
theorem charpoly_aswmeMatrix_two_two (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    let x : ℝ[X] := X - C vrm; let gh : ℝ := g * h;
    (aswmeMatrix 2 2 h g vrm α vθm γ).charpoly =
      (x ^ 4 - C (10 / 7 * α 2) * x ^ 3 - C (gh + 6 / 5 * α 1 ^ 2 + 6 / 35 * α 2 ^ 2) * x ^ 2 -
        C (-10 / 7 * gh * α 2 + 6 / 35 * α 1 ^ 2 * α 2 - 22 / 35 * α 2 ^ 3) * x -
        C (-1 / 5 * gh * α 1 ^ 2 - 1 / 5 * α 1 ^ 4 + 3 / 7 * gh * α 2 ^ 2 +
          6 / 35 * α 1 ^ 2 * α 2 ^ 2 + 1 / 35 * α 2 ^ 4)) *
      (x ^ 3 - C (24 / 35 * α 2) * x ^ 2 - C (3 / 5 * α 1 ^ 2 + 3 / 35 * α 2 ^ 2) * x -
        C (6 / 35 * α 1 ^ 2 * α 2 - 2 / 25 * α 2 ^ 3)) := by
  rw [aswmeMatrix_charpoly_block 2 2 h g vrm α vθm γ, charpoly_topLeft_two_two,
    charpoly_botRight_two_two]; rfl

/-- Expanded negative characteristic polynomial of `aswmeMatrix 2 2` at `vrm = 0` and `g * h = 1`,
matching `eq:charpol22` (`HASWME.tex:282-288`) term-for-term. -/
theorem neg_charpoly_aswmeMatrix_two_two_eq_expanded_unit {h g : ℝ} (hgh : g * h = 1)
    (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ) :
    -(aswmeMatrix 2 2 h g 0 α vθm γ).charpoly =
      -X ^ 7 + C (74 / 35 * α 2) * X ^ 6 +
        C (9 / 5 * α 1 ^ 2 - 177 / 245 * α 2 ^ 2 + 1) * X ^ 5 +
        C (-166 / 175 * α 2 ^ 3 - 234 / 175 * α 1 ^ 2 * α 2 - 74 / 35 * α 2) * X ^ 4 +
        C (-23 / 25 * α 1 ^ 4 - 486 / 1225 * α 2 ^ 2 * α 1 ^ 2 - 4 / 5 * α 1 ^ 2 +
          137 / 245 * α 2 ^ 4 + 324 / 245 * α 2 ^ 2) * X ^ 3 +
        C (6 / 125 * α 2 ^ 5 + 1908 / 6125 * α 1 ^ 2 * α 2 ^ 3 - 16 / 175 * α 2 ^ 3 -
          6 / 35 * α 1 ^ 4 * α 2 + 144 / 175 * α 1 ^ 2 * α 2) * X ^ 2 +
        C (3 / 25 * α 1 ^ 6 - 141 / 1225 * α 2 ^ 2 * α 1 ^ 4 + 3 / 25 * α 1 ^ 4 +
          549 / 6125 * α 2 ^ 4 * α 1 ^ 2 + 6 / 1225 * α 2 ^ 2 * α 1 ^ 2 -
          323 / 6125 * α 2 ^ 6 - 37 / 245 * α 2 ^ 4) * X +
        C (2 / 875 * α 2 ^ 7 + 54 / 6125 * α 1 ^ 2 * α 2 ^ 5 + 6 / 175 * α 2 ^ 5 -
          278 / 6125 * α 1 ^ 4 * α 2 ^ 3 - 548 / 6125 * α 1 ^ 2 * α 2 ^ 3 +
          6 / 175 * α 1 ^ 6 * α 2 + 6 / 175 * α 1 ^ 4 * α 2) := by
  rw [charpoly_aswmeMatrix_two_two]; apply Polynomial.funext; intro t
  simp only [hgh, eval_neg, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

/-- Specialization of `-(aswmeMatrix 2 2).charpoly` when `α 2 = 0`, matching `HASWME.tex:303`
for unscaled `x = X - C vrm` and `gh = g * h`. -/
theorem charpoly_aswmeMatrix_two_two_alpha2_zero (h g vrm : ℝ) {α : ℕ → ℝ} (hα2 : α 2 = 0)
    (vθm : ℝ) (γ : ℕ → ℝ) :
    let x : ℝ[X] := X - C vrm; let gh : ℝ := g * h;
    -(aswmeMatrix 2 2 h g vrm α vθm γ).charpoly =
      -x ^ 7 + C (9 / 5 * α 1 ^ 2 + gh) * x ^ 5 +
        C (-23 / 25 * α 1 ^ 4 - 4 / 5 * gh * α 1 ^ 2) * x ^ 3 +
        C (3 / 25 * α 1 ^ 6 + 3 / 25 * gh * α 1 ^ 4) * x := by
  rw [charpoly_aswmeMatrix_two_two]; apply Polynomial.funext; intro t
  simp only [hα2, eval_neg, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

private lemma diff_sq {a b t : ℝ} (h : a ^ 2 = b) : (t - a) * (t + a) = t ^ 2 - b := by
  linear_combination -h

/-- Factorization of `-(aswmeMatrix 2 2 h g 0 α vθm γ).charpoly` into seven linear factors when
`g * h = 1` and `α 2 = 0` (`HASWME.tex:303-308`). -/
theorem charpoly_aswmeMatrix_two_two_alpha2_zero_unit_roots {h g : ℝ} (hgh : g * h = 1)
    {α : ℕ → ℝ} (hα2 : α 2 = 0) (vθm : ℝ) (γ : ℕ → ℝ) :
    -(aswmeMatrix 2 2 h g 0 α vθm γ).charpoly =
      -X * (X - C (Real.sqrt (1 + α 1 ^ 2))) * (X + C (Real.sqrt (1 + α 1 ^ 2))) *
        (X - C (Real.sqrt (1 / 5) * α 1)) * (X + C (Real.sqrt (1 / 5) * α 1)) *
        (X - C (Real.sqrt (3 / 5) * α 1)) * (X + C (Real.sqrt (3 / 5) * α 1)) := by
  rw [charpoly_aswmeMatrix_two_two_alpha2_zero h g 0 hα2 vθm γ]
  apply Polynomial.funext; intro t
  simp only [hgh, sub_zero, eval_neg, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  have h1 := diff_sq (t := t) (Real.sq_sqrt (by positivity : 0 ≤ 1 + α 1 ^ 2))
  have h2 := diff_sq (t := t) (by rw [mul_pow, Real.sq_sqrt (by norm_num)] :
    (Real.sqrt (1 / 5) * α 1) ^ 2 = 1 / 5 * α 1 ^ 2)
  have h3 := diff_sq (t := t) (by rw [mul_pow, Real.sq_sqrt (by norm_num)] :
    (Real.sqrt (3 / 5) * α 1) ^ 2 = 3 / 5 * α 1 ^ 2)
  calc -t ^ 7 + (9 / 5 * α 1 ^ 2 + 1) * t ^ 5 + (-23 / 25 * α 1 ^ 4 - 4 / 5 * 1 * α 1 ^ 2) *
          t ^ 3 + (3 / 25 * α 1 ^ 6 + 3 / 25 * 1 * α 1 ^ 4) * t
      = -t * (t ^ 2 - (1 + α 1 ^ 2)) * (t ^ 2 - 1 / 5 * α 1 ^ 2) *
          (t ^ 2 - 3 / 5 * α 1 ^ 2) := by ring
    _ = -t * ((t - Real.sqrt (1 + α 1 ^ 2)) * (t + Real.sqrt (1 + α 1 ^ 2))) *
          ((t - Real.sqrt (1 / 5) * α 1) * (t + Real.sqrt (1 / 5) * α 1)) *
          ((t - Real.sqrt (3 / 5) * α 1) * (t + Real.sqrt (3 / 5) * α 1)) := by rw [h1, h2, h3]
    _ = _ := by ring

-- ## 4. Loss of hyperbolicity for `(2, 0)` and `(2, 2)` ASWME

private def lossQuartic : ℝ[X] :=
  X ^ 4 + C (50 / 7 : ℝ) * X ^ 3 - C (857 / 35 : ℝ) * X ^ 2 - C 72 * X - C (1496 / 35 : ℝ)

private lemma lossQuartic_eval (x : ℝ) :
    lossQuartic.eval x = x ^ 4 + 50 / 7 * x ^ 3 - 857 / 35 * x ^ 2 - 72 * x - 1496 / 35 := by
  simp only [lossQuartic, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]

private lemma lossQuartic_natDegree : lossQuartic.natDegree = 4 :=
  natDegree_eq_of_degree_eq_some (by dsimp [lossQuartic]; compute_degree!)

private lemma lossQuartic_monic : lossQuartic.Monic := by
  rw [Monic, leadingCoeff, lossQuartic_natDegree]; simp [lossQuartic]

private lemma lossQuartic_nextCoeff : lossQuartic.nextCoeff = 50 / 7 := by
  rw [nextCoeff_of_natDegree_pos (by rw [lossQuartic_natDegree]; omega), lossQuartic_natDegree]
  simp [lossQuartic]

private lemma lossQuartic_pos_left {x : ℝ} (hx : x ≤ -10) : 0 < lossQuartic.eval x := by
  set t : ℝ := -10 - x; have ht : 0 ≤ t := by linarith
  rw [lossQuartic_eval, show x = -10 - t by dsimp [t]; ring]
  have h : (-10 - t) ^ 4 + 50 / 7 * (-10 - t) ^ 3 - 857 / 35 * (-10 - t) ^ 2 - 72 * (-10 - t) -
      1496 / 35 = 38004 / 35 + 10076 / 7 * t + 12643 / 35 * t ^ 2 + 230 / 7 * t ^ 3 + t ^ 4 := by
    ring
  rw [h]; positivity

private lemma lossQuartic_pos_right {x : ℝ} (hx : 5 ≤ x) : 0 < lossQuartic.eval x := by
  set t : ℝ := x - 5; have ht : 0 ≤ t := by linarith
  rw [lossQuartic_eval, show x = 5 + t by dsimp [t]; ring]
  have h : (5 + t) ^ 4 + 50 / 7 * (5 + t) ^ 3 - 857 / 35 * (5 + t) ^ 2 - 72 * (5 + t) -
      1496 / 35 = 17604 / 35 + 5032 / 7 * t + 8143 / 35 * t ^ 2 + 190 / 7 * t ^ 3 + t ^ 4 := by
    ring
  rw [h]; positivity

private lemma pow_four_add_pow_four_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    0 < u ^ 4 + v ^ 4 := by
  rcases le_or_gt (1 / 2 : ℝ) u with hu2 | hu2
  · have : (1 / 4 : ℝ) ≤ u ^ 2 := by nlinarith
    have : (1 / 16 : ℝ) ≤ u ^ 4 := by nlinarith
    have : 0 ≤ v ^ 4 := by positivity
    linarith
  · have hv2 : (1 / 2 : ℝ) ≤ v := by linarith
    have : (1 / 4 : ℝ) ≤ v ^ 2 := by nlinarith
    have : (1 / 16 : ℝ) ≤ v ^ 4 := by nlinarith
    have : 0 ≤ u ^ 4 := by positivity
    linarith

private lemma lossQuartic_eval_hom (z w : ℝ) (hw : w = 1) :
    lossQuartic.eval z =
      z ^ 4 + 50 / 7 * z ^ 3 * w - 857 / 35 * z ^ 2 * w ^ 2 - 72 * z * w ^ 3 -
        1496 / 35 * w ^ 4 := by
  rw [lossQuartic_eval, hw]; ring

private lemma lossQuartic_neg_simplex {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hab : a < b)
    (h : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 → lossQuartic.eval (a * u + b * v) < 0) :
    lossQuartic.eval x < 0 := by
  set u : ℝ := (b - x) / (b - a); set v : ℝ := (x - a) / (b - a)
  have hd : 0 < b - a := sub_pos.mpr hab
  rw [show x = a * u + b * v by dsimp [u, v]; field_simp [hd.ne']; ring]
  exact h u v (div_nonneg (sub_nonneg.mpr hb) hd.le) (div_nonneg (sub_nonneg.mpr ha) hd.le)
    (by dsimp [u, v]; field_simp [hd.ne']; ring)

private lemma lossQuartic_neg_mid {x : ℝ} (hlo : -9 ≤ x) (hhi : x ≤ 4) :
    lossQuartic.eval x < 0 := by
  rcases le_or_gt x (-2) with h2 | h2
  · refine lossQuartic_neg_simplex hlo h2 (by norm_num) fun u v hu hv huv ↦ ?_
    have h4 := pow_four_add_pow_four_pos hu hv huv
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hv4 : 0 ≤ v ^ 4 := by positivity
    have htail : 0 ≤ 40444 / 7 * u ^ 3 * v + 28165 / 7 * u ^ 2 * v ^ 2 +
        24812 / 35 * u * v ^ 3 := by positivity
    have hb : lossQuartic.eval (-9 * u + -2 * v) = -(848 / 35 * u ^ 4 + 40444 / 7 * u ^ 3 * v +
        28165 / 7 * u ^ 2 * v ^ 2 + 24812 / 35 * u * v ^ 3 + 1324 / 35 * v ^ 4) := by
      rw [lossQuartic_eval_hom _ _ huv]; ring
    linarith
  · rcases le_or_gt x (-1) with h1 | h1
    · refine lossQuartic_neg_simplex h2.le h1 (by norm_num) fun u v hu hv huv ↦ ?_
      have h4 := pow_four_add_pow_four_pos hu hv huv
      have hu4 : 0 ≤ u ^ 4 := by positivity
      have hv4 : 0 ≤ v ^ 4 := by positivity
      have htail : 0 ≤ 2508 / 35 * u ^ 3 * v + 1095 / 35 * u ^ 2 * v ^ 2 +
          2 / 35 * v ^ 2 * (u - v) ^ 2 := by positivity
      have hb : lossQuartic.eval (-2 * u + -1 * v) = -(1324 / 35 * u ^ 4 + 2508 / 35 * u ^ 3 * v +
          1095 / 35 * u ^ 2 * v ^ 2 + 46 / 35 * v ^ 4 + 2 / 35 * v ^ 2 * (u - v) ^ 2) := by
        rw [lossQuartic_eval_hom _ _ huv]; ring
      linarith
    · refine lossQuartic_neg_simplex h1.le hhi (by norm_num) fun u v hu hv huv ↦ ?_
      have h4 := pow_four_add_pow_four_pos hu hv huv
      have hu4 : 0 ≤ u ^ 4 := by positivity
      have hv4 : 0 ≤ v ^ 4 := by positivity
      have htail : 0 ≤ 1172 / 35 * u ^ 3 * v + 38153 / 35 * u ^ 2 * v ^ 2 +
          59232 / 35 * u * v ^ 3 := by positivity
      have hb : lossQuartic.eval (-1 * u + 4 * v) = -(48 / 35 * u ^ 4 + 1172 / 35 * u ^ 3 * v +
          38153 / 35 * u ^ 2 * v ^ 2 + 59232 / 35 * u * v ^ 3 + 328 / 35 * v ^ 4) := by
        rw [lossQuartic_eval_hom _ _ huv]; ring
      linarith

private lemma multiset_prod_neg9_sub_sign (s : Multiset ℝ) (hs : ∀ r ∈ s, (4 : ℝ) < r) :
    (s.card % 2 = 0 → 0 < (s.map (-9 - ·)).prod) ∧
      (s.card % 2 = 1 → (s.map (-9 - ·)).prod < 0) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    obtain ⟨heven, hodd⟩ := ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    have haneg : -9 - a < 0 := by linarith [hs a (Multiset.mem_cons_self a s)]
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
    exact ⟨fun hm ↦ mul_pos_of_neg_of_neg haneg (hodd (by omega)),
      fun hm ↦ mul_neg_of_neg_of_pos haneg (heven (by omega))⟩

private lemma multiset_sum_lt_mul (s : Multiset ℝ) (hs0 : 0 < s.card) (b : ℝ)
    (hs : ∀ r ∈ s, r < b) : s.sum < (s.card : ℝ) * b := by
  induction s using Multiset.induction_on with
  | empty => simp at hs0
  | @cons a s ih =>
    have ha : a < b := hs a (Multiset.mem_cons_self a s)
    rcases Nat.eq_zero_or_pos s.card with hc | hc
    · have hse : s = 0 := Multiset.card_eq_zero.mp hc; subst hse; simpa using ha
    · have hih := ih hc fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
      simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]; linarith

private lemma multiset_mul_lt_sum (s : Multiset ℝ) (hs0 : 0 < s.card) (a : ℝ)
    (hs : ∀ r ∈ s, a < r) : (s.card : ℝ) * a < s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp at hs0
  | @cons x s ih =>
    have hx : a < x := hs x (Multiset.mem_cons_self x s)
    rcases Nat.eq_zero_or_pos s.card with hc | hc
    · have hse : s = 0 := Multiset.card_eq_zero.mp hc; subst hse; simpa using hx
    · have hih := ih hc fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
      simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]; linarith

private lemma not_splits_lossQuartic : ¬ lossQuartic.Splits := by
  intro hsp
  have hcard : lossQuartic.roots.card = 4 := by
    rw [← hsp.natDegree_eq_card_roots, lossQuartic_natDegree]
  have hmem : ∀ r ∈ lossQuartic.roots, (-10 < r ∧ r < -9) ∨ (4 < r ∧ r < 5) := by
    intro r hr
    have hroot : lossQuartic.eval r = 0 := (mem_roots lossQuartic_monic.ne_zero).mp hr
    by_contra hnot
    rcases lt_or_ge (-10) r with h10 | h10
    · rcases lt_or_ge r (-9) with h9 | h9
      · exact hnot (Or.inl ⟨h10, h9⟩)
      · rcases le_or_gt r 4 with h4 | h4
        · exact absurd hroot (lossQuartic_neg_mid h9 h4).ne
        · rcases lt_or_ge r 5 with h5 | h5
          · exact hnot (Or.inr ⟨h4, h5⟩)
          · exact absurd hroot (lossQuartic_pos_right h5).ne'
    · exact absurd hroot (lossQuartic_pos_left h10).ne'
  let Rpos := lossQuartic.roots.filter (4 < ·)
  let Rneg := lossQuartic.roots.filter (fun r ↦ ¬ (4 < r))
  have hpart : lossQuartic.roots = Rpos + Rneg := (Multiset.filter_add_not (4 < ·) _).symm
  have hcards : Rpos.card + Rneg.card = 4 := by rw [← Multiset.card_add, ← hpart, hcard]
  have hRpos : ∀ r ∈ Rpos, 4 < r ∧ r < 5 := fun r hr ↦ by
    have hm := Multiset.mem_filter.mp hr
    rcases hmem r hm.1 with h | h <;> [exact absurd hm.2 (by linarith); exact h]
  have hRneg : ∀ r ∈ Rneg, -10 < r ∧ r < -9 := fun r hr ↦ by
    have hm := Multiset.mem_filter.mp hr
    rcases hmem r hm.1 with h | h <;> [exact h; exact absurd h.1 hm.2]
  have heval9 : lossQuartic.eval (-9) = (Rpos.map (-9 - ·)).prod * (Rneg.map (-9 - ·)).prod := by
    rw [hsp.eval_eq_prod_roots_of_monic lossQuartic_monic (-9)]
    conv_lhs => rw [hpart, Multiset.map_add, Multiset.prod_add]
  have hneg9 : lossQuartic.eval (-9) < 0 := lossQuartic_neg_mid le_rfl (by norm_num)
  have hnegProd : 0 < (Rneg.map (-9 - ·)).prod := Multiset.prod_pos fun y hy ↦ by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy; linarith [(hRneg r hr).2]
  have hposProd : (Rpos.map (-9 - ·)).prod < 0 := by rw [heval9] at hneg9; nlinarith
  have hRpos_odd : Rpos.card % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one Rpos.card with he | ho
    · exfalso; linarith [(multiset_prod_neg9_sub_sign Rpos fun r hr ↦ (hRpos r hr).1).1 he]
    · exact ho
  have hsum : lossQuartic.roots.sum = -50 / 7 := by
    have hnext := hsp.nextCoeff_eq_neg_sum_roots_of_monic lossQuartic_monic
    rw [lossQuartic_nextCoeff] at hnext; linarith
  have hsum_part : lossQuartic.roots.sum = Rpos.sum + Rneg.sum := by
    rw [hpart, Multiset.sum_add]
  rcases (by omega : (Rpos.card = 1 ∧ Rneg.card = 3) ∨ (Rpos.card = 3 ∧ Rneg.card = 1)) with
      ⟨hp1, hn3⟩ | ⟨hp3, hn1⟩
  · have hs1 := multiset_sum_lt_mul Rpos (by omega) 5 fun r hr ↦ (hRpos r hr).2
    have hs2 := multiset_sum_lt_mul Rneg (by omega) (-9) fun r hr ↦ (hRneg r hr).2
    rw [hp1] at hs1; rw [hn3] at hs2; norm_num at hs1 hs2; linarith
  · have hs1 := multiset_mul_lt_sum Rpos (by omega) 4 fun r hr ↦ (hRpos r hr).1
    have hs2 := multiset_mul_lt_sum Rneg (by omega) (-10) fun r hr ↦ (hRneg r hr).1
    rw [hp3] at hs1; rw [hn1] at hs2; norm_num at hs1 hs2; linarith

private lemma isDiagonalizable_splits_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsDiagonalizable) : A.charpoly.Splits := by
  obtain ⟨u, d, hu⟩ := hA
  rw [← Matrix.charpoly_units_conj' u A, ← Matrix.coe_units_inv u, hu, Matrix.charpoly_diagonal]
  exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _

/-- At the physical parameter tuple `h = 1, g = 1, vrm = 0, α₁ = 4, α₂ = -5, vθm = 0, γ = 0`
(`0 < h, 0 < g`), the characteristic polynomial of `aswmeMatrix 2 0` does not split over `ℝ`. -/
theorem not_splits_charpoly_aswmeMatrix_two_zero :
    ¬ (aswmeMatrix 2 0 1 1 0 (fun j ↦ if j = 1 then 4 else if j = 2 then -5 else 0) 0 0
      ).charpoly.Splits := by
  intro hsp
  have hchar : (aswmeMatrix 2 0 1 1 0
      (fun j ↦ if j = 1 then 4 else if j = 2 then -5 else 0) 0 0).charpoly =
      X * lossQuartic := by
    rw [charpoly_aswmeMatrix_two_zero]; apply Polynomial.funext; intro t
    simp only [lossQuartic, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C]; norm_num
  rw [hchar] at hsp
  exact not_splits_lossQuartic
    (hsp.of_dvd (mul_ne_zero X_ne_zero lossQuartic_monic.ne_zero) (dvd_mul_left lossQuartic X))

/-- At `h = 1, g = 1, vrm = 0, α₁ = 4, α₂ = -5, vθm = 0, γ = 0`, `aswmeMatrix 2 0` is not
diagonalizable over `ℝ`. -/
theorem not_isDiagonalizable_aswmeMatrix_two_zero :
    ¬ (aswmeMatrix 2 0 1 1 0 (fun j ↦ if j = 1 then 4 else if j = 2 then -5 else 0) 0 0
      ).IsDiagonalizable :=
  fun hdiag ↦ not_splits_charpoly_aswmeMatrix_two_zero (isDiagonalizable_splits_charpoly hdiag)

/-- At `h = 1, g = 1, vrm = 0, α₁ = 4, α₂ = -5, vθm = 0, γ = 0` (`0 < h, 0 < g`), the
characteristic polynomial of `aswmeMatrix 2 2` does not split over `ℝ`. -/
theorem not_splits_charpoly_aswmeMatrix_two_two :
    ¬ (aswmeMatrix 2 2 1 1 0 (fun j ↦ if j = 1 then 4 else if j = 2 then -5 else 0) 0 0
      ).charpoly.Splits := by
  intro hsp
  let q3 : ℝ[X] := X ^ 3 + C (24 / 7 : ℝ) * X ^ 2 - C (411 / 35 : ℝ) * X + C (26 / 7 : ℝ)
  have hchar : (aswmeMatrix 2 2 1 1 0
      (fun j ↦ if j = 1 then 4 else if j = 2 then -5 else 0) 0 0).charpoly =
      lossQuartic * q3 := by
    rw [charpoly_aswmeMatrix_two_two]; apply Polynomial.funext; intro t
    simp only [lossQuartic, q3, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C]; norm_num
  have hq3_ne : q3 ≠ 0 := fun h0 ↦ by have he := congr_arg (eval 0) h0; simp [q3] at he
  rw [hchar] at hsp
  exact not_splits_lossQuartic
    (hsp.of_dvd (mul_ne_zero lossQuartic_monic.ne_zero hq3_ne) (dvd_mul_right lossQuartic q3))

/-- At `h = 1, g = 1, vrm = 0, α₁ = 4, α₂ = -5, vθm = 0, γ = 0`, `aswmeMatrix 2 2` is not
diagonalizable over `ℝ`. -/
theorem not_isDiagonalizable_aswmeMatrix_two_two :
    ¬ (aswmeMatrix 2 2 1 1 0 (fun j ↦ if j = 1 then 4 else if j = 2 then -5 else 0) 0 0
      ).IsDiagonalizable :=
  fun hdiag ↦ not_splits_charpoly_aswmeMatrix_two_two (isDiagonalizable_splits_charpoly hdiag)

/-- Loss of global hyperbolicity for `(2, 0)` ASWME on genuine physical parameters `0 < h, 0 < g`.
-/
theorem not_globally_hyperbolic_aswmeMatrix_two_zero :
    ∃ (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ),
      0 < h ∧ 0 < g ∧ ¬ (aswmeMatrix 2 0 h g vrm α vθm γ).IsDiagonalizable :=
  ⟨1, 1, 0, fun j ↦ if j = 1 then 4 else if j = 2 then -5 else 0, 0, 0,
    one_pos, one_pos, not_isDiagonalizable_aswmeMatrix_two_zero⟩

/-- Loss of global hyperbolicity for `(2, 2)` ASWME on genuine physical parameters `0 < h, 0 < g`.
-/
theorem not_globally_hyperbolic_aswmeMatrix_two_two :
    ∃ (h g vrm : ℝ) (α : ℕ → ℝ) (vθm : ℝ) (γ : ℕ → ℝ),
      0 < h ∧ 0 < g ∧ ¬ (aswmeMatrix 2 2 h g vrm α vθm γ).IsDiagonalizable :=
  ⟨1, 1, 0, fun j ↦ if j = 1 then 4 else if j = 2 then -5 else 0, 0, 0,
    one_pos, one_pos, not_isDiagonalizable_aswmeMatrix_two_two⟩

-- ## 5. Radial dam break initial velocity profile

/-- Expansion of the radial dam break initial radial velocity
`v_r(r, θ, ζ, 0) = 0.25 - 2.5 ζ + 7.5 ζ² - 5 ζ³` (`Numerics.tex:185`, Section 4.2,
`table:setup_RadialDamBreak`) in the shifted Legendre basis (`N = 3`). -/
theorem radialDamBreak_initial_vel :
    ∀ ζ : ℝ, 0.25 - 2.5 * ζ + 7.5 * ζ ^ 2 - 5 * ζ ^ 3 =
      sigmaVel 0.25 (fun j ↦ if j = 1 then -0.25 else if j = 3 then 0.25 else 0) 3 ζ := by
  intro ζ; rw [sigmaVel_apply, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
    ↓reduceIte, phi_one, phi_two, phi_three]
  norm_num; ring

-- ## 6. Verified v2 source discrepancy counterexamples (`0 < h`, `0 < g`, `0 < ρ`, `0 < r`)

private lemma not_mem_pair_cons {x a : ℝ} {s : Multiset ℝ} (hxa : x ^ 2 ≠ a ^ 2) (hs : x ∉ s) :
    x ∉ (a ::ₘ (-a) ::ₘ s) := by
  simp only [Multiset.mem_cons]
  rintro (rfl | h | h) <;> first | exact hxa rfl | exact hxa (by rw [h, neg_sq]) | exact hs h

private lemma nodup_pair_cons {a : ℝ} {s : Multiset ℝ} (ha : 0 < a) (hs : s.Nodup)
    (h1 : a ∉ s) (h2 : -a ∉ s) : (a ::ₘ (-a) ::ₘ s).Nodup :=
  Multiset.Nodup.cons
    (by simp only [Multiset.mem_cons]; rintro (h | h) <;> [linarith; exact h1 h])
    (Multiset.Nodup.cons h2 hs)

/-- Counterexample and spectral comparison for `HASWME.tex:300-310`: at physical parameters
`h = 1 > 0, g = 1 > 0, vrm = 0, α = (1, 0), vθm = 0, γ = 0`, setting `α 2 = 0` in the `(2, 2)`
characteristic polynomial yields seven distinct real roots `0, ±√2, ±√(1/5), ±√(3/5)`
(`toFinset.card = 7 ≠ 5`), whereas `(1, 1)` ASWME has five distinct eigenvalues `0, ±√2, ±√(1/3)`
(`toFinset.card = 5`); `√(1/5)` and `√(3/5)` lie in `spectrum ℝ` of `(2, 2)` but not `(1, 1)`,
while `√(1/3)` lies in `spectrum ℝ` of `(1, 1)` but not `(2, 2)`. -/
theorem erratum_one_one_alpha2_zero_roots :
    let α : ℕ → ℝ := fun j ↦ if j = 1 then 1 else 0;
    let M22 := aswmeMatrix 2 2 1 1 0 α 0 0; let M11 := aswmeMatrix 1 1 1 1 0 α 0 0;
    (0 : ℝ) < 1 ∧ α 2 = 0 ∧ α 1 ≠ 0 ∧
      M22.charpoly.roots.toFinset.card = 7 ∧ M11.charpoly.roots.toFinset.card = 5 ∧
      Real.sqrt (1 / 5) ∈ spectrum ℝ M22 ∧ Real.sqrt (1 / 5) ∉ spectrum ℝ M11 ∧
      Real.sqrt (3 / 5) ∈ spectrum ℝ M22 ∧ Real.sqrt (3 / 5) ∉ spectrum ℝ M11 ∧
      Real.sqrt (1 / 3) ∈ spectrum ℝ M11 ∧ Real.sqrt (1 / 3) ∉ spectrum ℝ M22 := by
  intro α M22 M11
  let r2 := Real.sqrt 2; let r15 := Real.sqrt (1 / 5)
  let r35 := Real.sqrt (3 / 5); let r13 := Real.sqrt (1 / 3)
  have hr2 : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr15 : r15 ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have hr35 : r35 ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hr13 : r13 ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hr2p : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
  have hr15p : 0 < r15 := Real.sqrt_pos.mpr (by norm_num)
  have hr35p : 0 < r35 := Real.sqrt_pos.mpr (by norm_num)
  have hr13p : 0 < r13 := Real.sqrt_pos.mpr (by norm_num)
  have hα1 : α 1 = 1 := by simp [α]
  have hα2 : α 2 = 0 := by simp [α]
  let rts22 : Multiset ℝ := r2 ::ₘ (-r2) ::ₘ r15 ::ₘ (-r15) ::ₘ r35 ::ₘ (-r35) ::ₘ {0}
  let rts11 : Multiset ℝ := r2 ::ₘ (-r2) ::ₘ r13 ::ₘ (-r13) ::ₘ {0}
  have hM22_prod : M22.charpoly = (rts22.map fun r ↦ X - C r).prod := by
    have h := congr_arg Neg.neg (charpoly_aswmeMatrix_two_two_alpha2_zero_unit_roots
      (by norm_num : (1 : ℝ) * 1 = 1) hα2 0 0)
    rw [neg_neg, hα1, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, mul_one] at h
    rw [h]; apply Polynomial.funext; intro t
    simp only [rts22, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, eval_neg, eval_mul, eval_add, eval_sub, eval_X, eval_C]; ring
  have hM11_prod : M11.charpoly = (rts11.map fun r ↦ X - C r).prod := by
    rw [show M11 = aswmeMatrix 1 1 1 1 0 α 0 0 from rfl, charpoly_aswmeMatrix_one_one, hα1]
    apply Polynomial.funext; intro t
    simp only [rts11, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
    have q2 : (t - r2) * (t - -r2) = t ^ 2 - 2 := by linear_combination -hr2
    have q13 : (t - r13) * (t - -r13) = t ^ 2 - 1 / 3 := by linear_combination -hr13
    rw [show (t - r2) * ((t - -r2) * ((t - r13) * ((t - -r13) * (t - 0)))) =
      (t - 0) * ((t - r2) * (t - -r2)) * ((t - r13) * (t - -r13)) by ring, q2, q13]; ring
  have hM22_roots : M22.charpoly.roots = rts22 :=
    hM22_prod ▸ Polynomial.roots_multiset_prod_X_sub_C rts22
  have hM11_roots : M11.charpoly.roots = rts11 :=
    hM11_prod ▸ Polynomial.roots_multiset_prod_X_sub_C rts11
  have hm0 {x : ℝ} (hx : 0 < x) : x ∉ ({0} : Multiset ℝ) := by
    rw [Multiset.mem_singleton]; exact hx.ne'
  have hmn0 {x : ℝ} (hx : 0 < x) : -x ∉ ({0} : Multiset ℝ) := by
    rw [Multiset.mem_singleton, neg_eq_zero]; exact hx.ne'
  have hnd35 : (r35 ::ₘ (-r35) ::ₘ {0}).Nodup :=
    nodup_pair_cons hr35p (Multiset.nodup_singleton 0) (hm0 hr35p) (hmn0 hr35p)
  have hnd15 : (r15 ::ₘ (-r15) ::ₘ r35 ::ₘ (-r35) ::ₘ {0}).Nodup := nodup_pair_cons hr15p hnd35
    (not_mem_pair_cons (by rw [hr15, hr35]; norm_num) (hm0 hr15p))
    (not_mem_pair_cons (by rw [neg_sq, hr15, hr35]; norm_num) (hmn0 hr15p))
  have hnd22 : rts22.Nodup := nodup_pair_cons hr2p hnd15
    (not_mem_pair_cons (by rw [hr2, hr15]; norm_num)
      (not_mem_pair_cons (by rw [hr2, hr35]; norm_num) (hm0 hr2p)))
    (not_mem_pair_cons (by rw [neg_sq, hr2, hr15]; norm_num)
      (not_mem_pair_cons (by rw [neg_sq, hr2, hr35]; norm_num) (hmn0 hr2p)))
  have hnd13 : (r13 ::ₘ (-r13) ::ₘ {0}).Nodup :=
    nodup_pair_cons hr13p (Multiset.nodup_singleton 0) (hm0 hr13p) (hmn0 hr13p)
  have hnd11 : rts11.Nodup := nodup_pair_cons hr2p hnd13
    (not_mem_pair_cons (by rw [hr2, hr13]; norm_num) (hm0 hr2p))
    (not_mem_pair_cons (by rw [neg_sq, hr2, hr13]; norm_num) (hmn0 hr2p))
  have hspec_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {s : Multiset ℝ}
      (hm : M.charpoly.roots = s) {x : ℝ} : x ∈ spectrum ℝ M ↔ x ∈ s := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero, hm]
  refine ⟨one_pos, hα2, by rw [hα1]; exact one_ne_zero, ?_, ?_,
    (hspec_iff hM22_roots).mpr (by simp only [rts22, Multiset.mem_cons]; right; right; left; rfl),
    mt (hspec_iff hM11_roots).mp (not_mem_pair_cons (by rw [hr15, hr2]; norm_num)
      (not_mem_pair_cons (by rw [hr15, hr13]; norm_num) (hm0 hr15p))),
    (hspec_iff hM22_roots).mpr
      (by simp only [rts22, Multiset.mem_cons]; right; right; right; right; left; rfl),
    mt (hspec_iff hM11_roots).mp (not_mem_pair_cons (by rw [hr35, hr2]; norm_num)
      (not_mem_pair_cons (by rw [hr35, hr13]; norm_num) (hm0 hr35p))),
    (hspec_iff hM11_roots).mpr (by simp only [rts11, Multiset.mem_cons]; right; right; left; rfl),
    mt (hspec_iff hM22_roots).mp (not_mem_pair_cons (by rw [hr13, hr2]; norm_num)
      (not_mem_pair_cons (by rw [hr13, hr15]; norm_num)
        (not_mem_pair_cons (by rw [hr13, hr35]; norm_num) (hm0 hr13p))))⟩
  · rw [hM22_roots, Multiset.toFinset_card_of_nodup hnd22]
    simp only [rts22, Multiset.card_cons, Multiset.card_singleton]
  · rw [hM11_roots, Multiset.toFinset_card_of_nodup hnd11]
    simp only [rts11, Multiset.card_cons, Multiset.card_singleton]

/-- Counterexample for the polar-divergence equations `systemFormCylindrical2` /
`systemFormCylindrical3` and forcing vector `\overline{G}(V)` (`HASWME.tex:138, 146, 164`):
on physical parameters `h = 1 > 0, g = 1 > 0, r = 1 > 0, vrm = 1` (`Nr = Nt = 1`) and the
differentiable perturbation
`V r' θ' = consVar 1 1 1 1 0 0 0 + (r' - 1) • e_{α₁} + θ' • e_{γ₁}` at `(r, θ) = (1, 0)`:
1. In row `idxVr` (`HASWME.tex:146`), `forcingVecG + (fluxRadial - nonconsMatQ *ᵥ consVar)` equals
   `1 / 2 = (g / 2) * h ^ 2` rather than `forcingVecGBar (...) idxVr = 0`, so subtracting
   `(1 / r) • forcingVecGBar` disagrees with `aswmeMatrix *ᵥ dVr - (1 / r) • forcingVecG` at
   `idxVr`.
2. In row `idxAlpha 1` (`HASWME.tex:138, 164`), the printed `+ Q_r` sign gives `3 ≠ 1` instead of
   `- Q_r` (`1`), and the printed `+ Q_θ` sign gives `2 ≠ 0` instead of `- Q_θ` (`0`). -/
theorem erratum_systemFormCylindrical2_pressure_and_sign :
    let eVr : Fin 5 := idxVr 1 1; let eA : Fin 5 := idxAlpha 1 1 1 le_rfl le_rfl;
    let eG : Fin 5 := idxGamma 1 1 1 le_rfl le_rfl;
    let h : ℝ := 1; let g : ℝ := 1; let r : ℝ := 1; let vrm : ℝ := 1;
    let V0 : Fin 5 → ℝ := consVar 1 1 h vrm 0 0 0;
    let V : ℝ → ℝ → Fin 5 → ℝ := fun r' θ' ↦ V0 +
      (r' - 1) • (Pi.single eA (1 : ℝ) : Fin 5 → ℝ) +
      θ' • (Pi.single eG (1 : ℝ) : Fin 5 → ℝ);
    let dVr : Fin 5 → ℝ := deriv (fun r' ↦ V r' 0) r;
    let dVθ : Fin 5 → ℝ := deriv (fun θ' ↦ V r θ') 0;
    let dr_rFr : Fin 5 → ℝ := (1 / r) • deriv (fun r' ↦ r' • fluxRadial 1 1 g (V r' 0)) r;
    let dr_rV : Fin 5 → ℝ := (1 / r) • deriv (fun r' ↦ r' • V r' 0) r;
    let dθ_Ft_a1 : ℝ := (1 / r) * deriv (fun θ' ↦ fluxTheta 1 1 g (V r θ') eA) 0;
    let Qr := nonconsMatQ 1 1 vrm 0 0 0; let Qθ := nonconsMatQTheta 1 1 vrm 0 0 0;
    let A_r := aswmeMatrix 1 1 h g vrm 0 0 0;
    let G := forcingVecG 1 1 h vrm 0 0 0; let Gbar := forcingVecGBar 1 1 h vrm 0 0 0;
    0 < h ∧ 0 < g ∧ 0 < r ∧ V r 0 = V0 ∧
      (G + (fluxRadial 1 1 g V0 - Qr *ᵥ V0)) eVr = 1 / 2 ∧ Gbar eVr = 0 ∧
      (dr_rFr - Qr *ᵥ dr_rV - (1 / r) • (Gbar + (Pi.single eVr (g / 2 * h ^ 2) : Fin 5 → ℝ))) =
        A_r *ᵥ dVr - (1 / r) • G ∧
      (dr_rFr - Qr *ᵥ dr_rV - (1 / r) • Gbar) eVr ≠ (A_r *ᵥ dVr - (1 / r) • G) eVr ∧
      (dr_rFr - Qr *ᵥ dr_rV) eA = (A_r *ᵥ dVr) eA ∧
      (dr_rFr + Qr *ᵥ dr_rV) eA ≠ (A_r *ᵥ dVr) eA ∧
      dθ_Ft_a1 - (Qθ *ᵥ ((1 / r) • dVθ)) eA = 0 ∧
      dθ_Ft_a1 + (Qθ *ᵥ ((1 / r) • dVθ)) eA ≠ 0 := by
  intro eVr eA eG h g r vrm V0 V dVr dVθ dr_rFr dr_rV dθ_Ft_a1 Qr Qθ A_r G Gbar
  have hV_at : V r 0 = V0 := by dsimp [V, r]; simp
  have hPeVr (k : Fin 5) :
      (Pi.single eVr (g / 2 * h ^ 2) : Fin 5 → ℝ) k = if k.1 = 1 then 1 / 2 else 0 := by
    rw [Pi.single_apply]; dsimp [eVr, g, h]; simp only [Fin.ext_iff, idxVr_val]
    fin_cases k <;> norm_num
  have hPeVr1 (k : Fin 5) : (Pi.single eVr (1 : ℝ) : Fin 5 → ℝ) k = if k.1 = 1 then 1 else 0 := by
    rw [Pi.single_apply]; dsimp [eVr]; simp only [Fin.ext_iff, idxVr_val]
  have hPeA (k : Fin 5) : (Pi.single eA (1 : ℝ) : Fin 5 → ℝ) k = if k.1 = 2 then 1 else 0 := by
    rw [Pi.single_apply]; dsimp [eA]; simp only [Fin.ext_iff, idxAlpha_val]
  have hPeG (k : Fin 5) : (Pi.single eG (1 : ℝ) : Fin 5 → ℝ) k = if k.1 = 4 then 1 else 0 := by
    rw [Pi.single_apply]; dsimp [eG]; simp only [Fin.ext_iff, idxGamma_val]
  have hV_val (r' θ' : ℝ) (k : Fin 5) :
      V r' θ' k = if k.1 = 0 then 1 else if k.1 = 1 then 1
        else if k.1 = 2 then r' - 1 else if k.1 = 4 then θ' else 0 := by
    dsimp [V, V0, h, vrm]; rw [consVar_apply, hPeA, hPeG]; fin_cases k <;> simp
  have hVr_deriv : HasDerivAt (fun r' ↦ V r' 0) (Pi.single eA (1 : ℝ) : Fin 5 → ℝ) r := by
    rw [show (fun r' ↦ V r' 0) = fun r' ↦ V0 + (r' - 1) • (Pi.single eA (1 : ℝ) : Fin 5 → ℝ)
      from by ext r' k; simp [V]]
    exact ((hasDerivAt_const r V0).fun_add (((hasDerivAt_id' r).fun_sub
      (hasDerivAt_const r (1 : ℝ))).smul_const
        (Pi.single eA (1 : ℝ) : Fin 5 → ℝ))).congr_deriv (by simp)
  have hdVr : dVr = (Pi.single eA (1 : ℝ) : Fin 5 → ℝ) := hVr_deriv.deriv
  have hdVθ : dVθ = (Pi.single eG (1 : ℝ) : Fin 5 → ℝ) := by
    rw [show dVθ = deriv (fun θ' ↦ V r θ') 0 from rfl,
      show (fun θ' ↦ V r θ') = fun θ' ↦ V0 + θ' • (Pi.single eG (1 : ℝ) : Fin 5 → ℝ) from by
        ext θ' k; simp [V, r]]
    exact ((hasDerivAt_const (0 : ℝ) V0).fun_add
      ((hasDerivAt_id' (0 : ℝ)).smul_const
        (Pi.single eG (1 : ℝ) : Fin 5 → ℝ))).deriv.trans (by simp)
  have hca (r' θ' : ℝ) : consAlpha 1 1 (V r' θ') 1 = r' - 1 := by
    simp [consAlpha_apply, hV_val]
  have hcg (r' θ' : ℝ) : consGamma 1 1 (V r' θ') 1 = θ' := by
    simp [consGamma_apply, hV_val]
  have hFr_eq (r' : ℝ) : fluxRadial 1 1 g (V r' 0) =
      V0 + (1 / 2 + (r' - 1) ^ 2 * (3 : ℝ)⁻¹) • (Pi.single eVr (1 : ℝ) : Fin 5 → ℝ) +
        (2 * (r' - 1)) • (Pi.single eA (1 : ℝ) : Fin 5 → ℝ) := by
    ext k
    have h0 : V r' 0 (idxH 1 1) = 1 := by rw [hV_val]; norm_num [idxH_val]
    have h1 : V r' 0 (idxVr 1 1) = 1 := by rw [hV_val]; norm_num [idxVr_val]
    have h3 : V r' 0 (idxVt 1 1) = 0 := by rw [hV_val]; norm_num [idxVt_val]
    dsimp [V0, h, vrm]; rw [fluxRadial_apply, consVar_apply, hPeVr1, hPeA]
    simp only [Pi.zero_apply]; fin_cases k <;> norm_num
    · exact h1
    · rw [h0, h1, hca]; norm_num; ring
    · rw [h0, h1, hca, coeffA_one_one_one]; ring
    · rw [h0, h1, h3, hca, hcg]; ring
    · rw [h0, h1, h3, hca, hcg, coeffA_one_one_one]; ring
  have hdr_rFr : dr_rFr = V0 + (1 / 2 : ℝ) • (Pi.single eVr (1 : ℝ) : Fin 5 → ℝ) +
      (2 : ℝ) • (Pi.single eA (1 : ℝ) : Fin 5 → ℝ) := by
    dsimp [dr_rFr]; rw [show (1 / r) = 1 from by norm_num [r], one_smul]
    have hc1 : HasDerivAt (fun r' ↦ (1 / 2 : ℝ) + (r' - 1) ^ 2 * (3 : ℝ)⁻¹) 0 r :=
      ((hasDerivAt_const r (1 / 2 : ℝ)).fun_add ((((hasDerivAt_id' r).fun_sub
        (hasDerivAt_const r (1 : ℝ))).fun_pow 2).mul_const ((3 : ℝ)⁻¹))).congr_deriv
        (by norm_num [r])
    have hc2 : HasDerivAt (fun r' : ℝ ↦ 2 * (r' - 1)) 2 r :=
      (((hasDerivAt_id' r).fun_sub (hasDerivAt_const r (1 : ℝ))).const_mul 2).congr_deriv
        (by norm_num)
    have hF : HasDerivAt (fun r' ↦ fluxRadial 1 1 g (V r' 0))
        ((2 : ℝ) • (Pi.single eA (1 : ℝ) : Fin 5 → ℝ)) r := by
      rw [funext hFr_eq]
      exact (((hasDerivAt_const r V0).fun_add
        (hc1.smul_const (Pi.single eVr (1 : ℝ) : Fin 5 → ℝ))).fun_add
        (hc2.smul_const (Pi.single eA (1 : ℝ) : Fin 5 → ℝ))).congr_deriv (by simp)
    refine ((hasDerivAt_id' r).fun_smul hF).deriv.trans ?_
    rw [hFr_eq r]; dsimp [r]; ext k; simp; ring
  have hdr_rV : dr_rV = V0 + (Pi.single eA (1 : ℝ) : Fin 5 → ℝ) := by
    dsimp [dr_rV]; rw [show (1 / r) = 1 from by norm_num [r], one_smul]
    refine ((hasDerivAt_id' r).fun_smul hVr_deriv).deriv.trans ?_
    rw [hV_at]; dsimp [r]; simp only [one_smul]; rw [add_comm]
  have hdθ_Ft : dθ_Ft_a1 = 1 := by
    dsimp [dθ_Ft_a1]
    have hFt : (fun θ' ↦ fluxTheta 1 1 g (V r θ') eA) = fun θ' ↦ θ' := by
      ext θ'
      have h0 : V r θ' (idxH 1 1) = 1 := by rw [hV_val]; norm_num [idxH_val]
      have h1 : V r θ' (idxVr 1 1) = 1 := by rw [hV_val]; norm_num [idxVr_val]
      have h3 : V r θ' (idxVt 1 1) = 0 := by rw [hV_val]; norm_num [idxVt_val]
      dsimp [eA]; rw [fluxTheta_apply, idxAlpha_val]; norm_num
      rw [h0, h1, h3, hca, hcg, coeffA_one_one_one]; ring
    rw [hFt, (hasDerivAt_id' (0 : ℝ)).deriv]; norm_num [r]
  have hGbar : ∀ k : Fin 5, Gbar k = 0 := fun k ↦ by
    fin_cases k <;> simp [Gbar, forcingVecGBar_apply]
  have hG : ∀ k : Fin 5, G k = if k.1 = 0 ∨ k.1 = 1 then -1 else 0 := fun k ↦ by
    fin_cases k <;> simp [G, forcingVecG_apply, h, vrm]
  have hQr_mul (v : Fin 5 → ℝ) (k : Fin 5) : (Qr *ᵥ v) k = if k.1 = 2 then v 2 else 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    fin_cases k <;> simp [Qr, nonconsMatQ_apply, vrm]
  have hAr_dVr (k : Fin 5) : (A_r *ᵥ dVr) k = if k.1 = 2 then 1 else 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    fin_cases k <;> simp [A_r, hdVr, hPeA, aswmeMatrix_one_one_apply, vrm]
  have hrel : (G + (fluxRadial 1 1 g V0 - Qr *ᵥ V0)) eVr = 1 / 2 := by
    have heq := forcingVecGBar_eq_forcingVecG_add_radial 1 1 h g vrm 0 0 0 eVr
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)] at heq
    change (G + (fluxRadial 1 1 g V0 - Qr *ᵥ V0)) eVr = Gbar eVr + g / 2 * h ^ 2 at heq
    rw [heq, hGbar eVr]; norm_num [g, h]
  have hvec : dr_rFr - Qr *ᵥ dr_rV -
      (1 / r) • (Gbar + (Pi.single eVr (g / 2 * h ^ 2) : Fin 5 → ℝ)) =
      A_r *ᵥ dVr - (1 / r) • G := by
    ext k; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [hdr_rFr, hdr_rV, hQr_mul, hAr_dVr, hG, hGbar, hPeVr]; dsimp [V0, h, vrm, r]
    simp only [consVar_apply, hPeVr1, hPeA, Pi.zero_apply]; fin_cases k <;> norm_num
  have hQr_a1 : (Qr *ᵥ dr_rV) eA = 1 := by
    rw [hQr_mul, hdr_rV]; dsimp [V0]; simp [eA, idxAlpha_val, consVar_apply, hPeA]
  have hQθ_a1 : (Qθ *ᵥ ((1 / r) • dVθ)) eA = 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    simp [Qθ, nonconsMatQTheta_apply, eA, idxAlpha_val, hdVθ, hPeG, r, vrm]
  have hPeVr_vr : (Pi.single eVr (g / 2 * h ^ 2) : Fin 5 → ℝ) eVr = 1 / 2 := by
    rw [hPeVr]; dsimp [eVr]; rw [idxVr_val]; norm_num
  have hPeVr_a1 : (Pi.single eVr (g / 2 * h ^ 2) : Fin 5 → ℝ) eA = 0 := by
    rw [hPeVr]; dsimp [eA]; rw [idxAlpha_val]; norm_num
  have hvec_vr := congr_fun hvec eVr; have hvec_a1 := congr_fun hvec eA
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hvec_vr hvec_a1
  rw [hPeVr_vr] at hvec_vr; rw [hPeVr_a1, add_zero] at hvec_a1
  have hr1 : (1 / r) = 1 := by norm_num [r]
  have hGa : G eA = 0 := by rw [hG eA]; simp [eA, idxAlpha_val]
  refine ⟨one_pos, one_pos, one_pos, hV_at, hrel, hGbar eVr, hvec, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hr1] at hvec_vr ⊢; linarith
  · rw [hGbar eA, hGa] at hvec_a1; simp only [Pi.sub_apply]; linarith
  · rw [hGbar eA, hGa] at hvec_a1; simp only [Pi.add_apply]; linarith [hQr_a1]
  · rw [hdθ_Ft, hQθ_a1]; norm_num
  · rw [hdθ_Ft, hQθ_a1]; norm_num

/-- Counterexample for the printed entry `d_2` of the `(2, 2)` ASWME system matrix
(`Appendix.tex:447`, Appendix B): at physical parameters `h = 1 > 0, g = 1 > 0, vrm = 1,
α = (1, 0), vθm = 0, γ = 0`, entry `(2, 0)` equals `-2` rather than
`-vrm - 4 / 5 * α 1 * α 2 = -1`. -/
theorem erratum_two_two_d2 :
    let α : ℕ → ℝ := fun j ↦ if j = 1 then 1 else 0; let vrm : ℝ := 1;
    (0 : ℝ) < 1 ∧ aswmeMatrix 2 2 1 1 vrm α 0 0 ⟨2, by omega⟩ ⟨0, by omega⟩ = -2 ∧
      aswmeMatrix 2 2 1 1 vrm α 0 0 ⟨2, by omega⟩ ⟨0, by omega⟩ ≠ -vrm - 4 / 5 * α 1 * α 2 := by
  intro α vrm
  have hval : aswmeMatrix 2 2 1 1 vrm α 0 0 ⟨2, by omega⟩ ⟨0, by omega⟩ = -2 := by
    rw [aswmeMatrix_two_two_apply]; norm_num [α, vrm]
  exact ⟨one_pos, hval, by rw [hval]; norm_num [α, vrm]⟩

/-- Counterexample for the superdiagonal entries of the lower-left block `B^{(N, N)}` of
`haswmeMatrix N N` (`HASWME.tex:361, 363`, Section 3.1, `NNOrderTheoremMatrixForm`): for any
`N ≥ 2` and `γ₁ ≠ 0`, the `(γ_i, α_{i+1})` entry is `1 / (2 * i + 3) * γ₁` rather than the
printed `(i + 1) / (2 * i + 3) * γ₁` (`1 / 5 * γ₁ ≠ 2 / 5 * γ₁` at `i = 1`, and
`1 / (2 * (N - 1) + 3) * γ₁ ≠ N / (2 * N + 1) * γ₁` at `i = N - 1`). -/
theorem erratum_haswme_NN_B_superdiag {N : ℕ} (hN : 2 ≤ N) (h g vrm α₁ vθm : ℝ)
    {γ₁ : ℝ} (hγ : γ₁ ≠ 0) :
    haswmeMatrix N N h g vrm α₁ vθm γ₁
        (idxGamma N N 1 (by omega) (by omega)) (idxAlpha N N 2 (by omega) (by omega)) =
        (1 / 5) * γ₁ ∧
      haswmeMatrix N N h g vrm α₁ vθm γ₁
        (idxGamma N N 1 (by omega) (by omega)) (idxAlpha N N 2 (by omega) (by omega)) ≠
        (2 / 5) * γ₁ ∧
      haswmeMatrix N N h g vrm α₁ vθm γ₁
        (idxGamma N N (N - 1) (by omega) (by omega)) (idxAlpha N N N (by omega) (by omega)) =
        1 / (2 * ((N - 1 : ℕ) : ℝ) + 3) * γ₁ ∧
      haswmeMatrix N N h g vrm α₁ vθm γ₁
        (idxGamma N N (N - 1) (by omega) (by omega)) (idxAlpha N N N (by omega) (by omega)) ≠
        (N : ℝ) / (2 * (N : ℝ) + 1) * γ₁ := by
  have hgen : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hiN : i + 1 ≤ N),
      haswmeMatrix N N h g vrm α₁ vθm γ₁ (idxGamma N N i hi1 (by omega))
        (idxAlpha N N (i + 1) (by omega) hiN) = (1 / (2 * (i : ℝ) + 3)) * γ₁ := by
    intro i hi1 hiN
    rw [haswmeMatrix_apply, aswmeMatrix_apply, fluxJacobian_apply, nonconsMatQ_apply]
    simp only [idxGamma_val, idxAlpha_val, show N + 2 + i ≠ 0 by omega,
      show N + 2 + i ≠ 1 by omega, show ¬(N + 2 + i ≤ N + 1) by omega,
      show N + 2 + i ≠ N + 2 by omega, show i + 1 + 1 ≠ 0 by omega, show i + 1 + 1 ≠ 1 by omega,
      show i + 1 + 1 ≤ N + 1 by omega, show 2 ≤ i + 1 + 1 by omega, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel, false_or, and_self, ↓reduceIte]
    have hsum1 (f : ℕ → ℝ) :
        ∑ k ∈ Finset.Icc 1 N, f k * (if k = 1 then γ₁ else 0) = f 1 * γ₁ := by
      rw [Finset.sum_eq_single 1 (fun k _ hk ↦ by simp [hk])
        (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hn)]; simp
    rw [hsum1 _, hsum1 _, ite_eq_right_iff.mpr (by omega)]
    have hadd := coeffA_add_coeffB_eq_one_right i (j := i + 1) (by omega)
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)] at hadd
    linear_combination γ₁ * hadd
  have h1 := hgen 1 (by omega) (by omega); norm_num at h1
  have hNm1 : haswmeMatrix N N h g vrm α₁ vθm γ₁
      (idxGamma N N (N - 1) (by omega) (by omega)) (idxAlpha N N N (by omega) (by omega)) =
      1 / (2 * ((N - 1 : ℕ) : ℝ) + 3) * γ₁ := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ N)] using hgen (N - 1) (by omega) (by omega)
  refine ⟨h1, ?_, hNm1, ?_⟩
  · intro heq; rw [h1] at heq
    have hdiff : ((1 / 5 : ℝ) - 2 / 5) * γ₁ = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hdiff with h0 | h0 <;> [norm_num at h0; exact hγ h0]
  · rw [hNm1]; intro heq
    have hden : (2 * ((N - 1 : ℕ) : ℝ) + 3) = 2 * (N : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
    rw [hden] at heq
    have hne0 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have hNgt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hdiff : ((1 - (N : ℝ)) / (2 * (N : ℝ) + 1)) * γ₁ = 0 := by
      rw [show ((1 - (N : ℝ)) / (2 * (N : ℝ) + 1)) * γ₁ =
        1 / (2 * (N : ℝ) + 1) * γ₁ - (N : ℝ) / (2 * (N : ℝ) + 1) * γ₁ by ring, sub_eq_zero]
      exact heq
    rcases mul_eq_zero.mp hdiff with hfrac | h0
    · rcases div_eq_zero_iff.mp hfrac with hnum | h0 <;> [linarith; exact hne0 h0]
    · exact hγ h0

/-- Counterexample for the vertical hydrostatic balance sign in `HASWME.tex:13`: at physical
parameters `ρ = 1 > 0, g = 1 > 0, ez = 1`, substituting `p = (h_s - z) ρ g e_z`
(`HASWME.tex:17`) into `-(1 / ρ) ∂_z p + g e_z` gives `2 ≠ 0`. -/
theorem erratum_hydrostaticPressure_z_sign (hs : ℝ → ℝ) (r z : ℝ) :
    let ρ : ℝ := 1; let g : ℝ := 1; let ez : ℝ := 1;
    0 < ρ ∧ 0 < g ∧
      -(1 / ρ) * deriv (fun z' ↦ hydrostaticPressure hs ρ g ez r z') z + g * ez = 2 ∧
      -(1 / ρ) * deriv (fun z' ↦ hydrostaticPressure hs ρ g ez r z') z + g * ez ≠ 0 := by
  intro ρ g ez; rw [(hasDerivAt_hydrostaticPressure_z hs ρ g ez r z).deriv]; norm_num [ρ, g, ez]

end Papers.arxiv_2302_07952
