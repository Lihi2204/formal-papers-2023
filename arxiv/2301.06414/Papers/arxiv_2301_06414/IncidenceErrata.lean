module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad Crowley, Marco Vitturi,
   "A conditional bound on sphere tangencies in all dimensions", arXiv:2301.06414,
   https://arxiv.org/abs/2301.06414v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06414.IncidenceBounds

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Formalization Notes and Sharpness Witnesses (Sections 2, 3.1, and 3.2)

Formalizes the source-errata counterexamples and sharpness witnesses for Sections 2, 3.1, and 3.2
of Conrad Crowley and Marco Vitturi, *A conditional bound on sphere tangencies in all dimensions*
(`arXiv:2301.06414`).

## Main declarations

* **Section 2 footnote 2 errata witnesses**:
  `Papers.arxiv_2301_06414.disjoint_center_fiber_beta`,
  `Papers.arxiv_2301_06414.footnote2Poly`, `Papers.arxiv_2301_06414.footnote2Poly_def`,
  `Papers.arxiv_2301_06414.correctedFootnotePoly`,
  `Papers.arxiv_2301_06414.correctedFootnotePoly_def`,
  `Papers.arxiv_2301_06414.mem_beta_iff_correctedFootnotePoly`,
  `Papers.arxiv_2301_06414.eval_footnote2Poly_beta`,
  `Papers.arxiv_2301_06414.counterexample_footnote2_unitSphere_fin_three`.
* **Section 3.1 and 3.2 sharpness and statement-discrepancy witnesses**:
  `Papers.arxiv_2301_06414.unitOrigin3`, `Papers.arxiv_2301_06414.unitOrigin3_def`,
  `Papers.arxiv_2301_06414.unitZ2Fin3`, `Papers.arxiv_2301_06414.unitZ2Fin3_def`,
  `Papers.arxiv_2301_06414.twoTangentSpheresFin3`,
  `Papers.arxiv_2301_06414.twoTangentSpheresFin3_def`,
  `Papers.arxiv_2301_06414.counterexample_totalDegree_clearedLiftPoly_gt`,
  `Papers.arxiv_2301_06414.counterexample_eq_I3_sum`,
  `Papers.arxiv_2301_06414.counterexample_line241_typo`.

## Formalization Notes

* Section 2, footnote 2 (`sphere_tangencies.tex`, line 121): the
  eliminated sphere equation omits the `+ 1` summand in
  `(X_n - x_n^σ)^2 (1 + ∑_{j=1}^{n-1} Y_j^2) = r_σ^2` (`footnote2Poly` vs.
  `correctedFootnotePoly`). On any sphere of positive radius, `footnote2Poly` evaluates on
  `beta hn σ` to `(X_n - x_n^σ)^2 > 0` (`eval_footnote2Poly_beta`), witnessed explicitly on the
  unit sphere in `ℝ³` (`counterexample_footnote2_unitSphere_fin_three`), and the vertical fiber
  `X = x^σ` is disjoint from `beta hn σ` (`disjoint_center_fiber_beta`).
* Section 3.1 (line 195): `clearedLiftPoly hn σ P` can attain total degree `2 * P.totalDegree`
  (`counterexample_totalDegree_clearedLiftPoly_gt`).
* Section 3.1 (line 205, `\eqref{eq:I_3_sum}`): `sphere_tangencies.tex` writes equality
  `|I_3| = 2 ∑_{σ ∈ 𝒞 \ 𝒞_Z} ...`, double-counting pairs where both spheres lie outside
  `𝒞_{Z(P)}` (`counterexample_eq_I3_sum`, `2 < 4`).
* Section 3.2 (line 241): `sphere_tangencies.tex` prints
  `|I(𝒞_k) \ I(𝒞_{k+1})| ≤ 2 B |𝒞_{k+1} \ 𝒞_{k+1}|` (whose right-hand side is identically `0`)
  instead of `2 B |𝒞_k \ 𝒞_{k+1}|` (`counterexample_line241_typo`, `0 < 2 ≤ 4`).
-/

public section

namespace Papers.arxiv_2301_06414

open EuclideanGeometry EuclideanGeometry.Sphere MvPolynomial
open scoped RealInnerProductSpace

private lemma sum_fin_split_last {n : ℕ} {M : Type*} [AddCommMonoid M] (hn : 1 ≤ n)
    (f : Fin n → M) :
    ∑ i : Fin n, f i = (∑ j : Fin (n - 1), f ⟨j.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact Fin.sum_univ_castSucc f

/-! ### Section 2 source discrepancy witnesses -/

section Section2Errata

variable {n : ℕ}

/-- For every sphere of positive radius, the vertical fiber `X = x^σ` is disjoint from `beta hn σ`
(so `beta hn σ` has no vertical component `X = x^σ`). -/
theorem disjoint_center_fiber_beta (hn : 1 ≤ n) {σ : Sphere (EuclideanSpace ℝ (Fin n))}
    (hpos : 0 < σ.radius) : {z | splitX hn z = σ.center} ∩ beta hn σ = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hz
  have hne := ((mem_betaLift_iff hn hpos z).mp (betaLift_eq_beta hn hpos ▸ hz)).2.1
  exact hne (by simpa [splitX_apply] using congrFun hx ⟨n - 1, by omega⟩)

/-- The quadratic-quartic polynomial omitting the `+ 1` summand in the eliminated sphere equation:
$r_\sigma^2 - (X_n - x_n^\sigma)^2 \sum_{j=1}^{n-1} Y_j^2$. -/
noncomputable def footnote2Poly (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    MvPolynomial (Fin (2 * n - 1)) ℝ :=
  C (σ.radius ^ 2) -
    (X (xIdx hn ⟨n - 1, by omega⟩) - C (σ.center ⟨n - 1, by omega⟩)) ^ 2 *
      ∑ j : Fin (n - 1), X (yIdx hn j) ^ 2

/-- Definitional formula for `Papers.arxiv_2301_06414.footnote2Poly`. -/
theorem footnote2Poly_def (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    footnote2Poly hn σ =
      C (σ.radius ^ 2) -
        (X (xIdx hn ⟨n - 1, by omega⟩) - C (σ.center ⟨n - 1, by omega⟩)) ^ 2 *
          ∑ j : Fin (n - 1), X (yIdx hn j) ^ 2 := by
  unfold footnote2Poly; rfl

/-- The eliminated sphere polynomial with the `+ 1` summand included:
$r_\sigma^2 - (X_n - x_n^\sigma)^2 (1 + \sum_{j=1}^{n-1} Y_j^2)$. -/
noncomputable def correctedFootnotePoly (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    MvPolynomial (Fin (2 * n - 1)) ℝ :=
  C (σ.radius ^ 2) -
    (X (xIdx hn ⟨n - 1, by omega⟩) - C (σ.center ⟨n - 1, by omega⟩)) ^ 2 *
      (1 + ∑ j : Fin (n - 1), X (yIdx hn j) ^ 2)

/-- Definitional formula for `Papers.arxiv_2301_06414.correctedFootnotePoly`. -/
theorem correctedFootnotePoly_def (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    correctedFootnotePoly hn σ =
      C (σ.radius ^ 2) -
        (X (xIdx hn ⟨n - 1, by omega⟩) - C (σ.center ⟨n - 1, by omega⟩)) ^ 2 *
          (1 + ∑ j : Fin (n - 1), X (yIdx hn j) ^ 2) := by
  unfold correctedFootnotePoly; rfl

private lemma eval_correctedFootnotePoly_eq (hn : 1 ≤ n)
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) (z : Fin (2 * n - 1) → ℝ) :
    eval z (correctedFootnotePoly hn σ) =
      σ.radius ^ 2 - (z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩) ^ 2 *
        (1 + ∑ j : Fin (n - 1), splitY hn z j ^ 2) := by
  simp [correctedFootnotePoly_def]

/-- Replacing `liftSpherePoly` by `correctedFootnotePoly` alongside `liftTangentPoly` cuts out
the exact same variety `beta hn σ`. -/
theorem mem_beta_iff_correctedFootnotePoly (hn : 1 ≤ n)
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) (z : Fin (2 * n - 1) → ℝ) :
    z ∈ beta hn σ ↔
      eval z (correctedFootnotePoly hn σ) = 0 ∧
        ∀ j : Fin (n - 1), eval z (liftTangentPoly hn σ j) = 0 := by
  rw [mem_beta_iff]
  refine and_congr_left fun htan ↦ ?_
  have hsq : ∑ i : Fin n, (splitX hn z i - σ.center i) ^ 2 =
      (z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩) ^ 2 *
        (1 + ∑ j : Fin (n - 1), splitY hn z j ^ 2) := by
    rw [sum_fin_split_last hn (fun i ↦ (splitX hn z i - σ.center i) ^ 2)]
    have hcongr : ∑ j : Fin (n - 1),
          (splitX hn z ⟨j.1, by omega⟩ - σ.center ⟨j.1, by omega⟩) ^ 2 =
        ∑ j : Fin (n - 1),
          (z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩) ^ 2 *
            splitY hn z j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := htan j
      rw [eval_liftTangentPoly_eq, sub_eq_zero] at hj
      rw [splitX_apply, ← hj]; ring
    rw [hcongr, ← Finset.mul_sum, splitX_apply]; ring
  have hev_sph : eval z (liftSpherePoly hn σ) =
      σ.radius ^ 2 - ∑ i : Fin n, (splitX hn z i - σ.center i) ^ 2 := by
    rw [eval_liftSpherePoly_eq, EuclideanSpace.dist_sq_eq]
    exact congrArg (σ.radius ^ 2 - ·) (Finset.sum_congr rfl fun i _ ↦ by
      simp [Real.dist_eq, sq_abs])
  rw [hev_sph, eval_correctedFootnotePoly_eq, hsq]

/-- On any sphere of positive radius, `footnote2Poly hn σ` evaluates on `beta hn σ` to
`(z_n - x_n^σ)^2`, which is strictly positive everywhere on `beta hn σ`. -/
theorem eval_footnote2Poly_beta (hn : 1 ≤ n) {σ : Sphere (EuclideanSpace ℝ (Fin n))}
    (hpos : 0 < σ.radius) {z : Fin (2 * n - 1) → ℝ} (hz : z ∈ beta hn σ) :
    eval z (footnote2Poly hn σ) =
        (z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩) ^ 2 ∧
      0 < eval z (footnote2Poly hn σ) := by
  have hcorr := ((mem_beta_iff_correctedFootnotePoly hn σ z).mp hz).1
  have hfn2_ev : eval z (footnote2Poly hn σ) =
      σ.radius ^ 2 - (z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩) ^ 2 *
        ∑ j : Fin (n - 1), splitY hn z j ^ 2 := by
    simp [footnote2Poly_def]
  have heq : eval z (footnote2Poly hn σ) =
      (z (xIdx hn ⟨n - 1, by omega⟩) - σ.center ⟨n - 1, by omega⟩) ^ 2 := by
    rw [eval_correctedFootnotePoly_eq] at hcorr; rw [hfn2_ev]; linarith
  refine ⟨heq, heq ▸ sq_pos_of_ne_zero ?_⟩
  exact sub_ne_zero.mpr ((mem_betaLift_iff hn hpos z).mp (betaLift_eq_beta hn hpos ▸ hz)).2.1

/-- Explicit counterexample on the unit sphere in `ℝ³` at the north pole `(0, 0, 1, 0, 0)`:
the point lies in `beta` (and `betaLift`), yet `footnote2Poly` evaluates there to `1 ≠ 0`. -/
theorem counterexample_footnote2_unitSphere_fin_three :
    let hn : 1 ≤ 3 := by omega
    let unitSphere : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨0, 1⟩
    let z : Fin (2 * 3 - 1) → ℝ := joinXY hn ![0, 0, 1] ![0, 0]
    z ∈ betaLift hn unitSphere ∧ eval z (footnote2Poly hn unitSphere) = 1 ∧
      eval z (footnote2Poly hn unitSphere) ≠ 0 := by
  intro hn unitSphere z
  have hz_mem : z ∈ betaLift hn unitSphere := by
    rw [mem_betaLift_iff hn one_pos]
    simp only [z, splitX_joinXY, splitY_joinXY, joinXY_xIdx, mem_sphere, dist_zero_right,
      EuclideanSpace.norm_eq, Fin.sum_univ_three, unitSphere]
    refine ⟨by norm_num, by norm_num, fun j ↦ ?_⟩
    fin_cases j <;> simp
  have hfn := (eval_footnote2Poly_beta hn one_pos (betaLift_subset_beta hn unitSphere hz_mem)).1
  have hev : eval z (footnote2Poly hn unitSphere) = 1 := by
    rw [hfn]; simp [z, unitSphere]
  exact ⟨hz_mem, hev, by rw [hev]; exact one_ne_zero⟩

end Section2Errata

/-! ### Sharpness and statement-discrepancy witnesses -/

section ErrataWitnesses

/-- Unit sphere in `ℝ³` centered at `(0, 0, 0)`. -/
def unitOrigin3 : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![0, 0, 0], 1⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.unitOrigin3`. -/
theorem unitOrigin3_def :
    unitOrigin3 = (⟨WithLp.toLp 2 ![0, 0, 0], 1⟩ : Sphere (EuclideanSpace ℝ (Fin 3))) := by
  unfold unitOrigin3; rfl

/-- Unit sphere in `ℝ³` centered at `(0, 0, 2)`. -/
def unitZ2Fin3 : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨WithLp.toLp 2 ![0, 0, 2], 1⟩

/-- Definitional formula for `Papers.arxiv_2301_06414.unitZ2Fin3`. -/
theorem unitZ2Fin3_def :
    unitZ2Fin3 = (⟨WithLp.toLp 2 ![0, 0, 2], 1⟩ : Sphere (EuclideanSpace ℝ (Fin 3))) := by
  unfold unitZ2Fin3; rfl

private lemma unitOrigin3_radius_pos : 0 < unitOrigin3.radius := by
  rw [unitOrigin3_def]; exact one_pos

private lemma unitZ2Fin3_radius_pos : 0 < unitZ2Fin3.radius := by
  rw [unitZ2Fin3_def]; exact one_pos

private lemma unitOrigin3_ne_unitZ2Fin3 : unitOrigin3 ≠ unitZ2Fin3 := fun h ↦ by
  have hc := congrArg (fun σ : Sphere (EuclideanSpace ℝ (Fin 3)) ↦ σ.center 2) h
  norm_num [unitOrigin3_def, unitZ2Fin3_def] at hc

private lemma betaLift_unitOrigin3_ne_unitZ2Fin3 :
    betaLift (by omega : 1 ≤ 3) unitOrigin3 ≠ betaLift (by omega : 1 ≤ 3) unitZ2Fin3 := fun h ↦
  unitOrigin3_ne_unitZ2Fin3
    (betaLift_injective (by omega) unitOrigin3_radius_pos unitZ2Fin3_radius_pos h)

private lemma mem_sphere_toLp3 {x c : Fin 3 → ℝ}
    (h : (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 = 1) :
    WithLp.toLp 2 x ∈ (⟨WithLp.toLp 2 c, 1⟩ : Sphere (EuclideanSpace ℝ (Fin 3))) := by
  rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg zero_le_one, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_three]
  simpa [Real.dist_eq, sq_abs, one_pow] using h

private lemma areTangentAt_unitOrigin3_unitZ2Fin3 :
    AreTangentAt unitOrigin3 unitZ2Fin3 (WithLp.toLp 2 ![0, 0, 1]) := by
  rw [areTangentAt_iff, unitOrigin3_def, unitZ2Fin3_def]
  refine ⟨mem_sphere_toLp3 (by norm_num), mem_sphere_toLp3 (by norm_num), -1, by norm_num, ?_⟩
  ext i; fin_cases i <;> simp; norm_num

private lemma mem_betaLift_fin3 {c x : Fin 3 → ℝ} {y : Fin 2 → ℝ}
    (hc : (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 = 1) (hx2 : x 2 ≠ c 2)
    (hy0 : y 0 = (x 0 - c 0) / (x 2 - c 2)) (hy1 : y 1 = (x 1 - c 1) / (x 2 - c 2)) :
    joinXY (by omega : 1 ≤ 3) x y ∈ betaLift (by omega : 1 ≤ 3) ⟨WithLp.toLp 2 c, 1⟩ := by
  rw [mem_betaLift_iff (by omega) one_pos]
  simp only [splitX_joinXY, splitY_joinXY, joinXY_xIdx]
  refine ⟨mem_sphere_toLp3 hc, hx2, fun j ↦ ?_⟩
  fin_cases j <;> simp [hy0, hy1]

private lemma mem_betaLift_unitOrigin3_at :
    joinXY (by omega : 1 ≤ 3) ![0, 0, 1] ![0, 0] ∈ betaLift (by omega : 1 ≤ 3) unitOrigin3 := by
  rw [unitOrigin3_def]
  exact mem_betaLift_fin3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma mem_betaLift_unitZ2Fin3_at :
    joinXY (by omega : 1 ≤ 3) ![0, 0, 1] ![0, 0] ∈ betaLift (by omega : 1 ≤ 3) unitZ2Fin3 := by
  rw [unitZ2Fin3_def]
  exact mem_betaLift_fin3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma mem_betaLift_unitOrigin3_rat :
    joinXY (by omega : 1 ≤ 3) ![3 / 5, 0, 4 / 5] ![3 / 4, 0] ∈
      betaLift (by omega : 1 ≤ 3) unitOrigin3 := by
  rw [unitOrigin3_def]
  exact mem_betaLift_fin3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma mem_betaLift_unitZ2Fin3_rat :
    joinXY (by omega : 1 ≤ 3) ![3 / 5, 0, 6 / 5] ![-3 / 4, 0] ∈
      betaLift (by omega : 1 ≤ 3) unitZ2Fin3 := by
  rw [unitZ2Fin3_def]
  exact mem_betaLift_fin3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Pair of externally tangent unit spheres in `ℝ³` centered at `(0, 0, 0)` and `(0, 0, 2)`. -/
noncomputable def twoTangentSpheresFin3 : Finset (Sphere (EuclideanSpace ℝ (Fin 3))) := by
  classical exact {unitOrigin3, unitZ2Fin3}

/-- Definitional formula for `Papers.arxiv_2301_06414.twoTangentSpheresFin3`. -/
theorem twoTangentSpheresFin3_def :
    twoTangentSpheresFin3 = by classical exact {unitOrigin3, unitZ2Fin3} := by
  unfold twoTangentSpheresFin3; rfl

private lemma mem_twoTangentSpheresFin3_iff {σ : Sphere (EuclideanSpace ℝ (Fin 3))} :
    σ ∈ twoTangentSpheresFin3 ↔ σ = unitOrigin3 ∨ σ = unitZ2Fin3 := by
  classical rw [twoTangentSpheresFin3_def]; simp

private lemma liftedIncidencePairs_empty {n : ℕ} (hn : 1 ≤ n) :
    liftedIncidencePairs hn (∅ : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) = ∅ := by
  ext p; simp [mem_liftedIncidencePairs_iff hn, mem_liftedFinset_iff hn]

private lemma liftedIncidencePairs_twoTangentSpheresFin3 :
    let hn : 1 ≤ 3 := by omega
    liftedIncidencePairs hn twoTangentSpheresFin3 =
      {(betaLift hn unitOrigin3, betaLift hn unitZ2Fin3),
        (betaLift hn unitZ2Fin3, betaLift hn unitOrigin3)} := by
  intro hn
  ext ⟨B₁, B₂⟩
  simp only [mem_liftedIncidencePairs_iff hn, mem_liftedFinset_iff hn,
    mem_twoTangentSpheresFin3_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨σ₁, rfl | rfl, rfl⟩, ⟨σ₂, rfl | rfl, rfl⟩, hne', -⟩
    · exact (hne' rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hne' rfl).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨unitOrigin3, Or.inl rfl, rfl⟩, ⟨unitZ2Fin3, Or.inr rfl, rfl⟩,
        betaLift_unitOrigin3_ne_unitZ2Fin3, _, mem_betaLift_unitOrigin3_at,
        mem_betaLift_unitZ2Fin3_at⟩
    · exact ⟨⟨unitZ2Fin3, Or.inr rfl, rfl⟩, ⟨unitOrigin3, Or.inl rfl, rfl⟩,
        betaLift_unitOrigin3_ne_unitZ2Fin3.symm, _, mem_betaLift_unitZ2Fin3_at,
        mem_betaLift_unitOrigin3_at⟩

private lemma twoTangentSpheresFin3_nonDegenerate (D : ℝ) :
    IsNonDegenerate twoTangentSpheresFin3 1 D := by
  rw [isNonDegenerate_iff, noThreeMutuallyTangent_iff]
  refine ⟨fun σ₁ h₁ σ₂ h₂ σ₃ h₃ _ h₁₂ h₁₃ h₂₃ ↦ ?_, fun σ hσ Γ _ ↦ ?_⟩
  · rw [mem_twoTangentSpheresFin3_iff] at h₁ h₂ h₃
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
      first | exact (h₁₂ rfl).elim | exact (h₁₃ rfl).elim | exact (h₂₃ rfl).elim
  · let p0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    have hsub : {x ∈ Γ | ∃ σ' ∈ twoTangentSpheresFin3, σ' ≠ σ ∧ AreTangentAt σ σ' x} ⊆
        ({p0} : Set (EuclideanSpace ℝ (Fin 3))) := by
      intro x ⟨_, σ', hσ', hne, htan⟩
      rw [areTangentAt_iff] at htan
      rw [mem_twoTangentSpheresFin3_iff] at hσ hσ'
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
      · exact (hne rfl).elim
      · exact Set.mem_singleton_iff.mpr (areTangentAt_unitOrigin3_unitZ2Fin3.eq_of_mem_inter
          unitOrigin3_ne_unitZ2Fin3 unitOrigin3_radius_pos unitZ2Fin3_radius_pos
          htan.1 htan.2.1)
      · exact Set.mem_singleton_iff.mpr (areTangentAt_unitOrigin3_unitZ2Fin3.symm.eq_of_mem_inter
          unitOrigin3_ne_unitZ2Fin3.symm unitZ2Fin3_radius_pos unitOrigin3_radius_pos
          htan.1 htan.2.1)
      · exact (hne rfl).elim
    have hcard := Set.ncard_le_ncard hsub (Set.finite_singleton p0)
    rw [Set.ncard_singleton] at hcard
    exact_mod_cast hcard

/-- Sharpness witness for `totalDegree_clearedLiftPoly_le` showing
`totalDegree (clearedLiftPoly hn σ P)` attains `2 * P.totalDegree`: in `ℝ²`, `P = X (xIdx hn 0)`
has `totalDegree = 1` while `clearedLiftPoly hn ⟨0, 1⟩ P = X 0 * X 1` has `totalDegree = 2`. -/
theorem counterexample_totalDegree_clearedLiftPoly_gt :
    let hn : 1 ≤ 2 := by omega
    let σ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨0, 1⟩
    let P : MvPolynomial (Fin (2 * 2 - 1)) ℝ := X (xIdx hn 0)
    P.totalDegree = 1 ∧ (clearedLiftPoly hn σ P).totalDegree = 2 ∧
      P.totalDegree < (clearedLiftPoly hn σ P).totalDegree := by
  intro hn σ P
  have hP_deg : P.totalDegree = 1 := by simp [P]
  have hcl : clearedLiftPoly hn σ P = X 0 * X 1 := by
    rw [clearedLiftPoly_def, show P.support = {Finsupp.single (xIdx hn 0) 1} from support_X,
      Finset.sum_singleton, hP_deg]
    have hc : P.coeff (Finsupp.single (xIdx hn 0) 1) = 1 := by simp [P]
    have hs1 : (Finsupp.single (xIdx hn 0) 1) (xIdx hn 1) = 0 := by
      rw [Finsupp.single_apply]; simp [Fin.ext_iff, xIdx_val]
    have hsy : (Finsupp.single (xIdx hn 0) 1) (yIdx hn 0) = 0 := by
      rw [Finsupp.single_apply]; simp [Fin.ext_iff, xIdx_val, yIdx_val]
    rw [hc, C_1, one_mul, Fin.prod_univ_two, Fin.prod_univ_one]
    simp [σ, hs1, hsy]
  have hcl_deg : (clearedLiftPoly hn σ P).totalDegree = 2 := by
    rw [hcl, totalDegree_mul_of_isDomain (X_ne_zero (0 : Fin 2)) (X_ne_zero (1 : Fin 2)),
      totalDegree_X, totalDegree_X]
  omega

private lemma liftedIncidentNeighbors_twoTangent_pair {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin 3))}
    (h₁ : σ₁ ∈ twoTangentSpheresFin3) (h₂ : σ₂ ∈ twoTangentSpheresFin3)
    (hne : betaLift (by omega : 1 ≤ 3) σ₁ ≠ betaLift (by omega : 1 ≤ 3) σ₂)
    (hz : joinXY (by omega : 1 ≤ 3) ![0, 0, 1] ![0, 0] ∈
      betaLift (by omega : 1 ≤ 3) σ₁ ∩ betaLift (by omega : 1 ≤ 3) σ₂) :
    let hn : 1 ≤ 3 := by omega
    liftedIncidentNeighborsOnZeroLocus hn twoTangentSpheresFin3 (X (xIdx hn 0)) σ₁ =
      {betaLift hn σ₂} := by
  intro hn
  ext B'
  simp only [mem_liftedIncidentNeighborsOnZeroLocus_iff hn, mem_liftedFinset_iff hn,
    mem_twoTangentSpheresFin3_iff, Finset.mem_singleton]
  refine ⟨fun ⟨⟨σ', hσ', hB'⟩, hne', _⟩ ↦ ?_,
    fun h ↦ h ▸ ⟨⟨σ₂, mem_twoTangentSpheresFin3_iff.mp h₂, rfl⟩, hne.symm, _, hz, by simp⟩⟩
  rcases mem_twoTangentSpheresFin3_iff.mp h₁ with rfl | rfl <;>
    rcases mem_twoTangentSpheresFin3_iff.mp h₂ with rfl | rfl <;>
    rcases hσ' with rfl | rfl
  all_goals first | exact (hne rfl).elim | exact (hne' hB'.symm).elim | exact hB'.symm

/-- Explicit witness in `ℝ³` showing strict inequality in `card_I3_le_two_mul_sum` when both
spheres of a tangent pair lie outside `𝒞_{Z(P)}`:
`|I_{Z(P)}(𝒞) \ I(𝒞_{Z(P)})| = 2` while `2 * ∑_{σ ∈ 𝒞 \ 𝒞_{Z(P)}} ... = 4`. -/
theorem counterexample_eq_I3_sum :
    let hn : 1 ≤ 3 := by omega
    let P : MvPolynomial (Fin (2 * 3 - 1)) ℝ := X (xIdx hn 0)
    (∀ σ ∈ twoTangentSpheresFin3, 0 < σ.radius) ∧
      IsNonDegenerate twoTangentSpheresFin3 1 (2 : ℝ) ∧
      2 * P.totalDegree ≤ 2 ∧
      (liftedIncidencePairsOnZeroLocus hn twoTangentSpheresFin3 P \
          liftedIncidencePairs hn (spheresOnZeroLocus hn twoTangentSpheresFin3 P)).card = 2 ∧
      2 * ∑ σ ∈ spheresNotOnZeroLocus hn twoTangentSpheresFin3 P,
          (liftedIncidentNeighborsOnZeroLocus hn twoTangentSpheresFin3 P σ).card = 4 := by
  classical
  intro hn P
  have hpos : ∀ σ ∈ twoTangentSpheresFin3, 0 < σ.radius := fun σ hσ ↦ by
    rcases mem_twoTangentSpheresFin3_iff.mp hσ with rfl | rfl
    · exact unitOrigin3_radius_pos
    · exact unitZ2Fin3_radius_pos
  have hem : spheresOnZeroLocus hn twoTangentSpheresFin3 P = ∅ := by
    ext σ; simp only [Finset.notMem_empty, iff_false]; intro h
    rcases mem_twoTangentSpheresFin3_iff.mp ((mem_spheresOnZeroLocus_iff hn).mp h).1 with
      rfl | rfl
    · simpa [P] using ((mem_spheresOnZeroLocus_iff hn).mp h).2 mem_betaLift_unitOrigin3_rat
    · simpa [P] using ((mem_spheresOnZeroLocus_iff hn).mp h).2 mem_betaLift_unitZ2Fin3_rat
  have hdiff : spheresNotOnZeroLocus hn twoTangentSpheresFin3 P = twoTangentSpheresFin3 := by
    ext σ; rw [mem_spheresNotOnZeroLocus_iff hn, hem]; simp
  have hinter_ev : eval (joinXY hn ![0, 0, 1] ![0, 0]) P = 0 := by simp [P]
  have hI₃_eq : liftedIncidencePairsOnZeroLocus hn twoTangentSpheresFin3 P \
      liftedIncidencePairs hn (spheresOnZeroLocus hn twoTangentSpheresFin3 P) =
      {(betaLift hn unitOrigin3, betaLift hn unitZ2Fin3),
        (betaLift hn unitZ2Fin3, betaLift hn unitOrigin3)} := by
    rw [hem, liftedIncidencePairs_empty hn, Finset.sdiff_empty]
    ext ⟨B₁, B₂⟩
    rw [mem_liftedIncidencePairsOnZeroLocus_iff hn, liftedIncidencePairs_twoTangentSpheresFin3]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun h ↦ h.1, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, rfl⟩, _,
        ⟨mem_betaLift_unitOrigin3_at, mem_betaLift_unitZ2Fin3_at⟩, hinter_ev⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, _,
        ⟨mem_betaLift_unitZ2Fin3_at, mem_betaLift_unitOrigin3_at⟩, hinter_ev⟩
  have hI₃_card : (liftedIncidencePairsOnZeroLocus hn twoTangentSpheresFin3 P \
      liftedIncidencePairs hn (spheresOnZeroLocus hn twoTangentSpheresFin3 P)).card = 2 := by
    rw [hI₃_eq, Finset.card_insert_of_notMem, Finset.card_singleton]
    intro h
    exact betaLift_unitOrigin3_ne_unitZ2Fin3 (Prod.ext_iff.mp (Finset.mem_singleton.mp h)).1
  have hF0 := liftedIncidentNeighbors_twoTangent_pair
    (mem_twoTangentSpheresFin3_iff.mpr (Or.inl rfl))
    (mem_twoTangentSpheresFin3_iff.mpr (Or.inr rfl))
    betaLift_unitOrigin3_ne_unitZ2Fin3 ⟨mem_betaLift_unitOrigin3_at, mem_betaLift_unitZ2Fin3_at⟩
  have hFZ2 := liftedIncidentNeighbors_twoTangent_pair
    (mem_twoTangentSpheresFin3_iff.mpr (Or.inr rfl))
    (mem_twoTangentSpheresFin3_iff.mpr (Or.inl rfl))
    betaLift_unitOrigin3_ne_unitZ2Fin3.symm ⟨mem_betaLift_unitZ2Fin3_at,
      mem_betaLift_unitOrigin3_at⟩
  have hsum : 2 * ∑ σ ∈ spheresNotOnZeroLocus hn twoTangentSpheresFin3 P,
      (liftedIncidentNeighborsOnZeroLocus hn twoTangentSpheresFin3 P σ).card = 4 := by
    rw [hdiff, twoTangentSpheresFin3_def, Finset.sum_pair unitOrigin3_ne_unitZ2Fin3,
      ← twoTangentSpheresFin3_def, hF0, hFZ2, Finset.card_singleton, Finset.card_singleton]
    norm_num
  exact ⟨hpos, twoTangentSpheresFin3_nonDegenerate 2, by simp [P], hI₃_card, hsum⟩

/-- Explicit witness in `ℝ³` showing that replacing `|𝒞_k \ 𝒞_{k+1}|` by the self-difference
`|𝒞_{k+1} \ 𝒞_{k+1}|` in the one-step incidence difference bound fails (`2 > 0`), whereas
`|I(𝒞_k) \ I(𝒞_{k+1})| ≤ 2 B |𝒞_k \ 𝒞_{k+1}|` holds (`2 ≤ 4`). -/
theorem counterexample_line241_typo :
    let hn : 1 ≤ 3 := by omega
    let P : MvPolynomial (Fin (2 * 3 - 1)) ℝ :=
      liftTangentPoly hn unitOrigin3 0 * liftTangentPoly hn unitZ2Fin3 0
    let 𝒞₁ := spheresOnZeroLocus hn twoTangentSpheresFin3 P
    let P₁ := pderiv (yIdx hn 0) P
    let 𝒞₂ := spheresOnZeroLocus hn 𝒞₁ P₁
    𝒞₁ = twoTangentSpheresFin3 ∧ 𝒞₂ = ∅ ∧
      ((liftedIncidencePairs hn 𝒞₁ \ liftedIncidencePairs hn 𝒞₂).card : ℝ) = 2 ∧
      2 * (1 : ℝ) * ((𝒞₂.card - 𝒞₂.card : ℕ) : ℝ) <
        ((liftedIncidencePairs hn 𝒞₁ \ liftedIncidencePairs hn 𝒞₂).card : ℝ) ∧
      ((liftedIncidencePairs hn 𝒞₁ \ liftedIncidencePairs hn 𝒞₂).card : ℝ) ≤
        2 * (1 : ℝ) * ((spheresNotOnZeroLocus hn 𝒞₁ P₁).card : ℝ) := by
  classical
  intro hn P 𝒞₁ P₁ 𝒞₂
  have h𝒞₁ : 𝒞₁ = twoTangentSpheresFin3 := by
    refine Finset.Subset.antisymm (spheresOnZeroLocus_subset hn twoTangentSpheresFin3 P)
      fun σ hσ ↦ (mem_spheresOnZeroLocus_iff hn).mpr ⟨hσ, fun z hz ↦ ?_⟩
    have hzb := (mem_beta_iff hn σ z).mp (betaLift_subset_beta hn σ hz)
    rcases mem_twoTangentSpheresFin3_iff.mp hσ with rfl | rfl <;>
      simp only [Set.mem_ofPred_eq, P, map_mul, hzb.2 0, zero_mul, mul_zero]
  have hpd_tan : ∀ σ : Sphere (EuclideanSpace ℝ (Fin 3)),
      pderiv (yIdx hn 0) (liftTangentPoly hn σ 0) =
        X (xIdx hn ⟨2, by omega⟩) - C (σ.center ⟨2, by omega⟩) := fun σ ↦ by
    simp only [liftTangentPoly_def, map_sub, pderiv_mul, pderiv_C, sub_zero,
      pderiv_X_of_ne (xIdx_ne_yIdx hn _ _), zero_mul, zero_add, pderiv_X_self, mul_one, sub_self]
  have hpderiv_eq : P₁ =
      (X (xIdx hn ⟨2, by omega⟩) - C (unitOrigin3.center ⟨2, by omega⟩)) *
          liftTangentPoly hn unitZ2Fin3 0 +
        liftTangentPoly hn unitOrigin3 0 *
          (X (xIdx hn ⟨2, by omega⟩) - C (unitZ2Fin3.center ⟨2, by omega⟩)) := by
    rw [show P₁ = pderiv (yIdx hn 0) P from rfl, show P = _ from rfl, pderiv_mul,
      hpd_tan unitOrigin3, hpd_tan unitZ2Fin3]
  have hnot0 : unitOrigin3 ∉ 𝒞₂ := fun h ↦ by
    have hev := ((mem_spheresOnZeroLocus_iff hn).mp h).2 mem_betaLift_unitOrigin3_rat
    have hz0 := (mem_beta_iff hn unitOrigin3 _).mp
      (betaLift_subset_beta hn unitOrigin3 mem_betaLift_unitOrigin3_rat) |>.2 0
    rw [Set.mem_ofPred_eq, hpderiv_eq, map_add, map_mul, map_mul, hz0, zero_mul, add_zero] at hev
    simp only [map_sub, eval_X, eval_C, eval_liftTangentPoly_eq, joinXY_xIdx, splitY_joinXY,
      unitOrigin3_def, unitZ2Fin3_def] at hev
    norm_num at hev
  have hnotZ2 : unitZ2Fin3 ∉ 𝒞₂ := fun h ↦ by
    have hev := ((mem_spheresOnZeroLocus_iff hn).mp h).2 mem_betaLift_unitZ2Fin3_rat
    have hzZ2 := (mem_beta_iff hn unitZ2Fin3 _).mp
      (betaLift_subset_beta hn unitZ2Fin3 mem_betaLift_unitZ2Fin3_rat) |>.2 0
    rw [Set.mem_ofPred_eq, hpderiv_eq, map_add, map_mul, map_mul, hzZ2, mul_zero, zero_add] at hev
    simp only [map_sub, eval_X, eval_C, eval_liftTangentPoly_eq, joinXY_xIdx, splitY_joinXY,
      unitOrigin3_def, unitZ2Fin3_def] at hev
    norm_num at hev
  have h𝒞₂ : 𝒞₂ = ∅ := by
    ext σ; simp only [Finset.notMem_empty, iff_false]; intro h
    rcases mem_twoTangentSpheresFin3_iff.mp
      (h𝒞₁ ▸ spheresOnZeroLocus_subset hn 𝒞₁ P₁ h) with rfl | rfl <;> contradiction
  have hdiff_card : (liftedIncidencePairs hn 𝒞₁ \ liftedIncidencePairs hn 𝒞₂).card = 2 := by
    rw [h𝒞₁, h𝒞₂, liftedIncidencePairs_empty hn, Finset.sdiff_empty,
      liftedIncidencePairs_twoTangentSpheresFin3, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    intro h
    exact betaLift_unitOrigin3_ne_unitZ2Fin3 (Prod.ext_iff.mp (Finset.mem_singleton.mp h)).1
  have hdiff_c : (spheresNotOnZeroLocus hn 𝒞₁ P₁).card = 2 := by
    have heq : spheresNotOnZeroLocus hn 𝒞₁ P₁ = twoTangentSpheresFin3 := by
      ext σ; rw [mem_spheresNotOnZeroLocus_iff hn, h𝒞₁,
        show spheresOnZeroLocus hn twoTangentSpheresFin3 P₁ = ∅ from h𝒞₁ ▸ h𝒞₂]
      simp
    rw [heq, twoTangentSpheresFin3_def, Finset.card_pair unitOrigin3_ne_unitZ2Fin3]
  refine ⟨h𝒞₁, h𝒞₂, by exact_mod_cast hdiff_card, by simp [hdiff_card], ?_⟩
  rw [show ((liftedIncidencePairs hn 𝒞₁ \ liftedIncidencePairs hn 𝒞₂).card : ℝ) = 2 by
      exact_mod_cast hdiff_card,
    show ((spheresNotOnZeroLocus hn 𝒞₁ P₁).card : ℝ) = 2 by exact_mod_cast hdiff_c]
  norm_num

end ErrataWitnesses

end Papers.arxiv_2301_06414
