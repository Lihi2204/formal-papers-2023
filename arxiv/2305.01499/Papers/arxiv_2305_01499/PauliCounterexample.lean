module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Group-Frames for Banach
   Spaces", arXiv:2305.01499 (v1), https://arxiv.org/abs/2305.01499. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2305_01499.Defs

import PaperLib.GroupTheory.SpecificGroups.Quaternion

/-!
# Pauli Quaternion Counterexample to Unrestricted Double-Commutant Invariance

This module constructs an explicit, finite-dimensional, genuine-carrier counterexample showing that
for non-abelian discrete groups and $p \neq 2$, the double-commutant isometric orbit
$f_0[\mathbb{I}^*(\pi(G)'')^{-1}, \mathbb{I}^*(\pi(G)'')]\tau_0$ need not remain inside the set of
group-$p$-USF generators $\mathscr{F}_G(\pi, \mathcal{X})$, proved under standard Lean axioms.

Specifically, let $G = Q_8$ (`QuaternionGroup 2`), $p = 4$, and $\mathcal{X} = \mathbb{C}^2$
(`EuclideanSpace ℂ (Fin 2)`), equipped with the standard irreducible two-dimensional unitary Pauli
representation `pauliQ8Rep`. For the Bloch-tetrahedron $2$-design vector
$w_0 = (1 + \sqrt{3}, 1 + i)$, the $Q_8$-orbit satisfies the isotropic $\ell^4$ identity
$\sum_{g \in Q_8} |\langle \pi_g w_0, z \rangle|^4 = \frac{8}{3} \|w_0\|_2^4 \|z\|_2^4$, so the
normalized pair `(pauliQ8GeneratorDual, pauliQ8SynthVec)` generates a group-$4$-USF. By Schur's
lemma, $\pi(Q_8)' = \mathbb{C} I$ and $\mathbb{I}^*(\pi(Q_8)'') = U(2)$, whereas aligning $w_0$
with the standard basis vector $e_0 = (1, 0)$ via a unitary $U \in U(2)$ breaks the $\ell^4(Q_8)$
analysis-isometry property.

## Main declarations

- `fact_one_le_four_ennreal`: `Fact (1 ≤ (4 : ℝ≥0∞))` witness for `p = 4`.
- `pauliQ8Rep`, `pauliQ8Rep_a_one_apply`, `pauliQ8Rep_xa_zero_apply`: standard two-dimensional
  unitary Pauli representation of `QuaternionGroup 2` on `EuclideanSpace ℂ (Fin 2)`.
- `pauliQ8GeneratorVec`, `pauliQ8GeneratorDual`, `pauliQ8SynthVec`: Bloch-tetrahedron generator
  vector, analysis functional, and synthesis vector.
- `pauliQ8Generator_mem_groupPUSFVectors`: proves `(f₀, τ₀) ∈ groupPUSFVectors ℂ 4 pauliQ8Rep`.
- `invertibleIsometriesIn_doubleCentralizer_pauliQ8Rep`: proves that every unitary operator on
  `EuclideanSpace ℂ (Fin 2)` lies in `invertibleIsometriesIn` of `(repRange pauliQ8Rep)''`.
- `pauliQ8_doubleCommutantOrbit_not_subset`,
  `exists_doubleCommutantOrbit_not_subset_groupPUSFVectors`: disproves unrestricted
  double-commutant orbit invariance on genuine carriers.

## Source correspondence

From `GROUP_BANACH.tex` (arXiv:2305.01499v1):

- Companion counterexample for `\label{DOUBLECOM}` (`GROUP_BANACH.tex`, lines 545--566); see
  `Papers/arxiv_2305_01499/FrameGenerators.lean` for the sharp positive double-commutant theorems
  and `README.md#formalization-notes` for details.

## Formalization Notes

Documents and formalizes the statement discrepancy in `\label{DOUBLECOM}` (`GROUP_BANACH.tex`,
lines 545--566) for non-abelian groups at $p = 4$.
-/

public noncomputable section

namespace Papers.arxiv_2305_01499

open InnerProductSpace Set Topology
open scoped ENNReal InnerProductSpace lp

/-- Auxiliary `Fact` witness `1 ≤ (4 : ℝ≥0∞)` used in `p = 4` signatures. -/
theorem fact_one_le_four_ennreal : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

attribute [local instance] fact_one_le_four_ennreal

private lemma rep_symm_apply_local {𝕜 G X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Group G]
    (π : G →* (X ≃ₗᵢ[𝕜] X)) (h : G) (x : X) :
    (π h).symm x = π h⁻¹ x := by
  apply (π h).injective
  rw [(π h).apply_symm_apply]
  change x = (π h * π h⁻¹) x
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

private lemma ext_fin2 {u v : EuclideanSpace ℂ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private def pauliC : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun z := WithLp.toLp 2 ![Complex.I * z 0, -Complex.I * z 1]
  invFun z := WithLp.toLp 2 ![-Complex.I * z 0, Complex.I * z 1]
  left_inv z := ext_fin2 (by simp [← mul_assoc]) (by simp [← mul_assoc])
  right_inv z := ext_fin2 (by simp [← mul_assoc]) (by simp [← mul_assoc])
  map_add' z w := ext_fin2 (by simp [mul_add]) (by simp; ring)
  map_smul' c z := ext_fin2 (by simp; ring) (by simp; ring)
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp

@[simp]
private lemma pauliC_apply_zero (z : EuclideanSpace ℂ (Fin 2)) :
    pauliC z 0 = Complex.I * z 0 := rfl

@[simp]
private lemma pauliC_apply_one (z : EuclideanSpace ℂ (Fin 2)) :
    pauliC z 1 = -Complex.I * z 1 := rfl

@[simp]
private lemma pauliC_symm_apply_zero (z : EuclideanSpace ℂ (Fin 2)) :
    pauliC.symm z 0 = -Complex.I * z 0 := rfl

@[simp]
private lemma pauliC_symm_apply_one (z : EuclideanSpace ℂ (Fin 2)) :
    pauliC.symm z 1 = Complex.I * z 1 := rfl

private def pauliX : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z 1, -z 0]
  invFun z := WithLp.toLp 2 ![-z 1, z 0]
  left_inv z := ext_fin2 (by simp) (by simp)
  right_inv z := ext_fin2 (by simp) (by simp)
  map_add' z w := ext_fin2 (by simp) (by simp; ring)
  map_smul' c z := ext_fin2 (by simp) (by simp)
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_comm]

@[simp]
private lemma pauliX_apply_zero (z : EuclideanSpace ℂ (Fin 2)) :
    pauliX z 0 = z 1 := rfl

@[simp]
private lemma pauliX_apply_one (z : EuclideanSpace ℂ (Fin 2)) :
    pauliX z 1 = -z 0 := rfl

@[simp]
private lemma pauliX_symm_apply_zero (z : EuclideanSpace ℂ (Fin 2)) :
    pauliX.symm z 0 = -z 1 := rfl

@[simp]
private lemma pauliX_symm_apply_one (z : EuclideanSpace ℂ (Fin 2)) :
    pauliX.symm z 1 = z 0 := rfl

private lemma pauliC_pow_four : pauliC ^ (2 * 2) = 1 := by
  ext1 z
  refine ext_fin2 ?_ ?_ <;>
    (change pauliC (pauliC (pauliC (pauliC z))) _ = z _; simp [← mul_assoc])

private lemma pauliX_sq_eq_pauliC_sq : pauliX ^ 2 = pauliC ^ 2 := by
  ext1 z
  refine ext_fin2 ?_ ?_ <;>
    (change pauliX (pauliX z) _ = pauliC (pauliC z) _; simp [← mul_assoc])

private lemma pauliX_conj_pauliC : pauliX * pauliC * pauliX⁻¹ = pauliC⁻¹ := by
  ext1 z
  refine ext_fin2 ?_ ?_ <;>
    (change pauliX (pauliC (pauliX.symm z)) _ = pauliC.symm z _; simp)

/-- The standard irreducible two-dimensional unitary Pauli representation of the quaternion group
`QuaternionGroup 2` on `EuclideanSpace ℂ (Fin 2)`, sending `a 1` to `(z₀, z₁) ↦ (i z₀, -i z₁)`
and `xa 0` to `(z₀, z₁) ↦ (z₁, -z₀)`. -/
def pauliQ8Rep :
    QuaternionGroup 2 →* (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  QuaternionGroup.liftHom pauliC_pow_four pauliX_sq_eq_pauliC_sq pauliX_conj_pauliC

/-- Action of `pauliQ8Rep (QuaternionGroup.a 1)` on `EuclideanSpace ℂ (Fin 2)`. -/
@[simp]
theorem pauliQ8Rep_a_one_apply (z : EuclideanSpace ℂ (Fin 2)) :
    pauliQ8Rep (QuaternionGroup.a 1) z = WithLp.toLp 2 ![Complex.I * z 0, -Complex.I * z 1] := by
  rw [pauliQ8Rep, QuaternionGroup.liftHom_a_one]
  rfl

/-- Action of `pauliQ8Rep (QuaternionGroup.xa 0)` on `EuclideanSpace ℂ (Fin 2)`. -/
@[simp]
theorem pauliQ8Rep_xa_zero_apply (z : EuclideanSpace ℂ (Fin 2)) :
    pauliQ8Rep (QuaternionGroup.xa 0) z = WithLp.toLp 2 ![z 1, -z 0] := by
  rw [pauliQ8Rep, QuaternionGroup.liftHom_xa_zero]
  rfl

private abbrev q8ScaleS : ℝ := 6 + 2 * Real.sqrt 3
private abbrev q8ScaleC4 : ℝ := (8 / 3 : ℝ) * q8ScaleS ^ 2

private lemma q8ScaleS_pos : 0 < q8ScaleS := by
  have h3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  linarith

private lemma q8ScaleC4_pos : 0 < q8ScaleC4 := by
  have hs : 0 < q8ScaleS := q8ScaleS_pos
  positivity

/-- The Bloch-tetrahedron generator vector `w₀ = (1 + √3, 1 + i)` in `EuclideanSpace ℂ (Fin 2)`
whose `QuaternionGroup 2` orbit forms a tight $2$-design and an isotropic $\ell^4$-frame. -/
def pauliQ8GeneratorVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(1 + Real.sqrt 3 : ℂ), 1 + Complex.I]

/-- Definitional equation for `pauliQ8GeneratorVec`. -/
theorem pauliQ8GeneratorVec_def :
    pauliQ8GeneratorVec = WithLp.toLp 2 ![(1 + Real.sqrt 3 : ℂ), 1 + Complex.I] := by rfl

@[simp]
private lemma pauliQ8GeneratorVec_zero :
    pauliQ8GeneratorVec 0 = (1 + Real.sqrt 3 : ℂ) := rfl

@[simp]
private lemma pauliQ8GeneratorVec_one :
    pauliQ8GeneratorVec 1 = 1 + Complex.I := rfl

/-- The normalized analysis functional `f₀ = c₄^{-1/4} ⟪w₀, ·⟫` generating a group-$4$-USF for
`pauliQ8Rep` on `EuclideanSpace ℂ (Fin 2)`. -/
def pauliQ8GeneratorDual : StrongDual ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ((q8ScaleC4 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • innerSL ℂ pauliQ8GeneratorVec

/-- Definitional equation for `pauliQ8GeneratorDual`. -/
theorem pauliQ8GeneratorDual_def :
    pauliQ8GeneratorDual =
      (((8 / 3 : ℝ) * (6 + 2 * Real.sqrt 3) ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) •
        innerSL ℂ pauliQ8GeneratorVec := by
  ext z
  simp [pauliQ8GeneratorDual, q8ScaleC4, q8ScaleS, Complex.real_smul]

/-- The dual synthesis generator vector `τ₀ = (4 s)⁻¹ c₄^{1/4} w₀` paired with
`pauliQ8GeneratorDual` for `pauliQ8Rep`. -/
def pauliQ8SynthVec : EuclideanSpace ℂ (Fin 2) :=
  (((4 * q8ScaleS)⁻¹ * q8ScaleC4 ^ (1 / 4 : ℝ) : ℝ) : ℂ) • pauliQ8GeneratorVec

/-- Definitional equation for `pauliQ8SynthVec`. -/
theorem pauliQ8SynthVec_def :
    pauliQ8SynthVec =
      ((((4 * (6 + 2 * Real.sqrt 3))⁻¹ *
          (((8 / 3 : ℝ) * (6 + 2 * Real.sqrt 3) ^ 2) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) •
        pauliQ8GeneratorVec) := by rfl

private lemma pauliQ8Rep_eval_cases :
    pauliQ8Rep (QuaternionGroup.a 0) = 1 ∧
    pauliQ8Rep (QuaternionGroup.a 1) = pauliC ∧
    pauliQ8Rep (QuaternionGroup.a 2) = pauliC ^ 2 ∧
    pauliQ8Rep (QuaternionGroup.a 3) = pauliC⁻¹ ∧
    pauliQ8Rep (QuaternionGroup.xa 0) = pauliX ∧
    pauliQ8Rep (QuaternionGroup.xa 1) = pauliX * pauliC ∧
    pauliQ8Rep (QuaternionGroup.xa 2) = pauliX * pauliC ^ 2 ∧
    pauliQ8Rep (QuaternionGroup.xa 3) = pauliX * pauliC⁻¹ := by
  have ha0 : (QuaternionGroup.a 0 : QuaternionGroup 2) = 1 := QuaternionGroup.a_zero
  have ha2 : (QuaternionGroup.a 2 : QuaternionGroup 2) = QuaternionGroup.a 1 ^ 2 := by
    rw [sq, QuaternionGroup.a_mul_a]; norm_num
  have ha3 : (QuaternionGroup.a 3 : QuaternionGroup 2) = (QuaternionGroup.a 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [QuaternionGroup.a_mul_a]
    change (QuaternionGroup.a 0 : QuaternionGroup 2) = 1
    exact QuaternionGroup.a_zero
  have hxa1 : (QuaternionGroup.xa 1 : QuaternionGroup 2) =
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by
    rw [QuaternionGroup.xa_mul_a, zero_add]
  have hxa2 : (QuaternionGroup.xa 2 : QuaternionGroup 2) =
      QuaternionGroup.xa 0 * QuaternionGroup.a 2 := by
    rw [QuaternionGroup.xa_mul_a, zero_add]
  have hxa3 : (QuaternionGroup.xa 3 : QuaternionGroup 2) =
      QuaternionGroup.xa 0 * QuaternionGroup.a 3 := by
    rw [QuaternionGroup.xa_mul_a, zero_add]
  have hc1 : pauliQ8Rep (QuaternionGroup.a 1) = pauliC :=
    QuaternionGroup.liftHom_a_one _ _ _
  have hx0 : pauliQ8Rep (QuaternionGroup.xa 0) = pauliX :=
    QuaternionGroup.liftHom_xa_zero _ _ _
  refine ⟨by rw [ha0, map_one], hc1, by rw [ha2, map_pow, hc1], by rw [ha3, map_inv, hc1],
    hx0, by rw [hxa1, map_mul, hx0, hc1], by rw [hxa2, map_mul, ha2, map_pow, hx0, hc1],
    by rw [hxa3, map_mul, ha3, map_inv, hx0, hc1]⟩

private lemma sum_quaternionGroup_two {M : Type*} [AddCommMonoid M]
    (F : QuaternionGroup 2 → M) :
    (∑ g : QuaternionGroup 2, F g) =
      F (QuaternionGroup.a 0) + F (QuaternionGroup.a 1) +
      F (QuaternionGroup.a 2) + F (QuaternionGroup.a 3) +
      F (QuaternionGroup.xa 0) + F (QuaternionGroup.xa 1) +
      F (QuaternionGroup.xa 2) + F (QuaternionGroup.xa 3) := by
  have huniv : (Finset.univ : Finset (QuaternionGroup 2)) =
      {QuaternionGroup.a 0, QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.a 3,
       QuaternionGroup.xa 0, QuaternionGroup.xa 1, QuaternionGroup.xa 2,
       QuaternionGroup.xa 3} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases g with i | i <;> fin_cases i <;> decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

private lemma inner_fin2_apply (u z : EuclideanSpace ℂ (Fin 2)) :
    ⟪u, z⟫_ℂ = star (u 0) * z 0 + star (u 1) * z 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_fin2 (z : EuclideanSpace ℂ (Fin 2)) :
    ‖z‖ ^ 2 = (z 0).re ^ 2 + (z 0).im ^ 2 + ((z 1).re ^ 2 + (z 1).im ^ 2) := by
  have h0 : 0 ≤ ∑ i : Fin 2, ‖z i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt h0, Fin.sum_univ_two]
  have hc (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hc (z 0), hc (z 1)]

private lemma pauliC_sq_gen : (pauliC ^ 2) pauliQ8GeneratorVec = -pauliQ8GeneratorVec :=
  ext_fin2 (by change pauliC (pauliC pauliQ8GeneratorVec) 0 = _; simp [← mul_assoc])
    (by change pauliC (pauliC pauliQ8GeneratorVec) 1 = _; simp [← mul_assoc])

private lemma pauliC_inv_gen : pauliC⁻¹ pauliQ8GeneratorVec = -(pauliC pauliQ8GeneratorVec) :=
  ext_fin2 (by change pauliC.symm pauliQ8GeneratorVec 0 = _; simp)
    (by change pauliC.symm pauliQ8GeneratorVec 1 = _; simp)

private lemma pauliQ8_sum_fourth_power (z : EuclideanSpace ℂ (Fin 2)) :
    (∑ g : QuaternionGroup 2, ‖⟪pauliQ8Rep g pauliQ8GeneratorVec, z⟫_ℂ‖ ^ 4) =
      q8ScaleC4 * ‖z‖ ^ 4 := by
  rcases pauliQ8Rep_eval_cases with ⟨ha0, ha1, ha2, ha3, hxa0, hxa1, hxa2, hxa3⟩
  rw [sum_quaternionGroup_two, ha0, ha1, ha2, ha3, hxa0, hxa1, hxa2, hxa3]
  have hneg_xc2 : (pauliX * pauliC ^ 2) pauliQ8GeneratorVec = -(pauliX pauliQ8GeneratorVec) := by
    change pauliX ((pauliC ^ 2) pauliQ8GeneratorVec) = -(pauliX pauliQ8GeneratorVec)
    rw [pauliC_sq_gen, map_neg]
  have hneg_xci : (pauliX * pauliC⁻¹) pauliQ8GeneratorVec =
      -((pauliX * pauliC) pauliQ8GeneratorVec) := by
    change pauliX (pauliC⁻¹ pauliQ8GeneratorVec) = -(pauliX (pauliC pauliQ8GeneratorVec))
    rw [pauliC_inv_gen, map_neg]
  have h1 : (1 : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
      pauliQ8GeneratorVec = pauliQ8GeneratorVec := rfl
  rw [h1, pauliC_sq_gen, pauliC_inv_gen, hneg_xc2, hneg_xci]
  simp only [inner_neg_left, norm_neg]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a : ℝ := (z 0).re
  let b : ℝ := (z 0).im
  let c : ℝ := (z 1).re
  let d : ℝ := (z 1).im
  let N : ℝ := a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2)
  let Zx : ℝ := 2 * (a * c + b * d)
  let Zy : ℝ := 2 * (a * d - b * c)
  let Zz : ℝ := (a ^ 2 + b ^ 2) - (c ^ 2 + d ^ 2)
  let t : ℝ := 2 + 2 * Real.sqrt 3
  have hnorm4 : ‖z‖ ^ 4 = N ^ 2 := by
    calc ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
      _ = N ^ 2 := by rw [norm_sq_fin2]
  have hZ : Zx ^ 2 + Zy ^ 2 + Zz ^ 2 = N ^ 2 := by ring
  have hc_norm (w : ℂ) : ‖w‖ ^ 4 = (w.re ^ 2 + w.im ^ 2) ^ 2 := by
    calc ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
      _ = (w.re ^ 2 + w.im ^ 2) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hv0 : ‖⟪pauliQ8GeneratorVec, z⟫_ℂ‖ ^ 4 =
      ((1 / 2 : ℝ) * (q8ScaleS * N + t * (Zx + Zy + Zz))) ^ 2 := by
    rw [hc_norm, inner_fin2_apply]
    simp only [pauliQ8GeneratorVec_zero, pauliQ8GeneratorVec_one, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    congr 1
    linear_combination (a ^ 2 + b ^ 2) * hsq3
  have hv1 : ‖⟪pauliC pauliQ8GeneratorVec, z⟫_ℂ‖ ^ 4 =
      ((1 / 2 : ℝ) * (q8ScaleS * N + t * (-Zx - Zy + Zz))) ^ 2 := by
    rw [hc_norm, inner_fin2_apply]
    simp only [pauliC_apply_zero, pauliC_apply_one, pauliQ8GeneratorVec_zero,
      pauliQ8GeneratorVec_one, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    congr 1
    linear_combination (a ^ 2 + b ^ 2) * hsq3
  have hv2 : ‖⟪pauliX pauliQ8GeneratorVec, z⟫_ℂ‖ ^ 4 =
      ((1 / 2 : ℝ) * (q8ScaleS * N + t * (-Zx + Zy - Zz))) ^ 2 := by
    rw [hc_norm, inner_fin2_apply]
    simp only [pauliX_apply_zero, pauliX_apply_one, pauliQ8GeneratorVec_zero,
      pauliQ8GeneratorVec_one, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    congr 1
    linear_combination (c ^ 2 + d ^ 2) * hsq3
  have hv3 : ‖⟪(pauliX * pauliC) pauliQ8GeneratorVec, z⟫_ℂ‖ ^ 4 =
      ((1 / 2 : ℝ) * (q8ScaleS * N + t * (Zx - Zy - Zz))) ^ 2 := by
    change ‖⟪pauliX (pauliC pauliQ8GeneratorVec), z⟫_ℂ‖ ^ 4 = _
    rw [hc_norm, inner_fin2_apply]
    simp only [pauliX_apply_zero, pauliX_apply_one, pauliC_apply_zero, pauliC_apply_one,
      pauliQ8GeneratorVec_zero, pauliQ8GeneratorVec_one, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    congr 1
    linear_combination (c ^ 2 + d ^ 2) * hsq3
  rw [hv0, hv1, hv2, hv3, hnorm4]
  have hst : q8ScaleS ^ 2 = 3 * t ^ 2 := by
    dsimp [q8ScaleS, t]
    linear_combination -8 * hsq3
  dsimp [q8ScaleC4]
  linear_combination 2 * t ^ 2 * hZ - (2 / 3 : ℝ) * N ^ 2 * hst

private lemma pauliQ8_sum_reconstruction (z : EuclideanSpace ℂ (Fin 2)) :
    (∑ g : QuaternionGroup 2,
        ⟪pauliQ8Rep g pauliQ8GeneratorVec, z⟫_ℂ • pauliQ8Rep g pauliQ8GeneratorVec) =
      ((4 * q8ScaleS : ℝ) : ℂ) • z := by
  rcases pauliQ8Rep_eval_cases with ⟨ha0, ha1, ha2, ha3, hxa0, hxa1, hxa2, hxa3⟩
  have hneg_xc2 : (pauliX * pauliC ^ 2) pauliQ8GeneratorVec = -(pauliX pauliQ8GeneratorVec) := by
    change pauliX ((pauliC ^ 2) pauliQ8GeneratorVec) = -(pauliX pauliQ8GeneratorVec)
    rw [pauliC_sq_gen, map_neg]
  have hneg_xci : (pauliX * pauliC⁻¹) pauliQ8GeneratorVec =
      -((pauliX * pauliC) pauliQ8GeneratorVec) := by
    change pauliX (pauliC⁻¹ pauliQ8GeneratorVec) = -(pauliX (pauliC pauliQ8GeneratorVec))
    rw [pauliC_inv_gen, map_neg]
  have h1 : (1 : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
      pauliQ8GeneratorVec = pauliQ8GeneratorVec := rfl
  have hxc_def : (pauliX * pauliC) pauliQ8GeneratorVec =
      pauliX (pauliC pauliQ8GeneratorVec) := rfl
  have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [sum_quaternionGroup_two, ha0, ha1, ha2, ha3, hxa0, hxa1, hxa2, hxa3,
    h1, pauliC_sq_gen, pauliC_inv_gen, hneg_xc2, hneg_xci, hxc_def]
  simp only [inner_neg_left, smul_neg, neg_smul, neg_neg, inner_fin2_apply]
  refine ext_fin2 ?_ ?_
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      pauliC_apply_zero, pauliC_apply_one, pauliX_apply_zero, pauliX_apply_one,
      pauliQ8GeneratorVec_zero, pauliQ8GeneratorVec_one, q8ScaleS, map_add, map_mul, map_neg,
      map_one, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf
    simp [hsq3]
    ring
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      pauliC_apply_zero, pauliC_apply_one, pauliX_apply_zero, pauliX_apply_one,
      pauliQ8GeneratorVec_zero, pauliQ8GeneratorVec_one, q8ScaleS, map_add, map_mul, map_neg,
      map_one, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf
    simp [hsq3]
    ring

private lemma inner_pauliQ8GeneratorVec_inv (g : QuaternionGroup 2)
    (z : EuclideanSpace ℂ (Fin 2)) :
    ⟪pauliQ8GeneratorVec, pauliQ8Rep g⁻¹ z⟫_ℂ = ⟪pauliQ8Rep g pauliQ8GeneratorVec, z⟫_ℂ := by
  have h1 := (pauliQ8Rep g).inner_map_map pauliQ8GeneratorVec (pauliQ8Rep g⁻¹ z)
  have hinv : pauliQ8Rep g (pauliQ8Rep g⁻¹ z) = z := by
    change (pauliQ8Rep g * pauliQ8Rep g⁻¹) z = z
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rw [hinv] at h1
  exact h1.symm

/-- The Bloch-tetrahedron pair `(pauliQ8GeneratorDual, pauliQ8SynthVec)` belongs to
`groupPUSFVectors ℂ 4 pauliQ8Rep` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem pauliQ8Generator_mem_groupPUSFVectors :
    (pauliQ8GeneratorDual, pauliQ8SynthVec) ∈ groupPUSFVectors ℂ 4 pauliQ8Rep := by
  have hs_pos : 0 < q8ScaleS := q8ScaleS_pos
  have hc4_pos : 0 < q8ScaleC4 := q8ScaleC4_pos
  rw [mem_groupPUSFVectors_iff, isGroupPUSFWith_iff, isPUSF_iff]
  refine ⟨isUnconditionalSchauderFrameOn_iff.mpr ?_,
    hasAnalysisIsometry_iff_memℓp_and_norm.mpr ?_, hasBoundedSynthesis_iff.mpr ?_⟩
  · intro z
    have hterm : ∀ g : QuaternionGroup 2,
        ((pauliQ8GeneratorDual.comp
            (pauliQ8Rep g⁻¹).toLinearIsometry.toContinuousLinearMap) z) •
          pauliQ8Rep g pauliQ8SynthVec =
        (((4 * q8ScaleS)⁻¹ : ℝ) : ℂ) •
          (⟪pauliQ8Rep g pauliQ8GeneratorVec, z⟫_ℂ • pauliQ8Rep g pauliQ8GeneratorVec) := by
      intro g
      simp only [pauliQ8GeneratorDual, pauliQ8SynthVec, ContinuousLinearMap.comp_apply,
        smul_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, innerSL_apply_apply, map_smul, smul_smul,
        inner_pauliQ8GeneratorVec_inv]
      congr 1
      have hrpow : q8ScaleC4 ^ (-(1 / 4 : ℝ)) * q8ScaleC4 ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add hc4_pos, neg_add_cancel, Real.rpow_zero]
      have hscalar : ((q8ScaleC4 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          (((4 * q8ScaleS)⁻¹ * q8ScaleC4 ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
          (((4 * q8ScaleS)⁻¹ : ℝ) : ℂ) := by
        norm_cast
        calc q8ScaleC4 ^ (-(1 / 4 : ℝ)) * ((4 * q8ScaleS)⁻¹ * q8ScaleC4 ^ (1 / 4 : ℝ))
            = (4 * q8ScaleS)⁻¹ * (q8ScaleC4 ^ (-(1 / 4 : ℝ)) * q8ScaleC4 ^ (1 / 4 : ℝ)) := by ring
          _ = (4 * q8ScaleS)⁻¹ := by rw [hrpow, mul_one]
      calc (((q8ScaleC4 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ⟪pauliQ8Rep g pauliQ8GeneratorVec, z⟫_ℂ) *
              (((4 * q8ScaleS)⁻¹ * q8ScaleC4 ^ (1 / 4 : ℝ) : ℝ) : ℂ)
          = (((q8ScaleC4 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
              (((4 * q8ScaleS)⁻¹ * q8ScaleC4 ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
              ⟪pauliQ8Rep g pauliQ8GeneratorVec, z⟫_ℂ := by ring
        _ = (((4 * q8ScaleS)⁻¹ : ℝ) : ℂ) * ⟪pauliQ8Rep g pauliQ8GeneratorVec, z⟫_ℂ := by
            rw [hscalar]
    have hsum_eq :
        (∑ g : QuaternionGroup 2,
          ((pauliQ8GeneratorDual.comp
              (pauliQ8Rep g⁻¹).toLinearIsometry.toContinuousLinearMap) z) •
            pauliQ8Rep g pauliQ8SynthVec) = z := by
      simp_rw [hterm, ← Finset.smul_sum, pauliQ8_sum_reconstruction, smul_smul]
      have h4s_ne : (4 * q8ScaleS : ℝ) ≠ 0 := by positivity
      have hmul : (((4 * q8ScaleS)⁻¹ : ℝ) : ℂ) * ((4 * q8ScaleS : ℝ) : ℂ) = 1 := by
        norm_cast
        exact inv_mul_cancel₀ h4s_ne
      rw [hmul, one_smul]
    have hhs := hasSum_fintype
      (fun g : QuaternionGroup 2 ↦
        ((pauliQ8GeneratorDual.comp
            (pauliQ8Rep g⁻¹).toLinearIsometry.toContinuousLinearMap) z) •
          pauliQ8Rep g pauliQ8SynthVec)
    rwa [hsum_eq] at hhs
  · intro z
    have hmem : Memℓp (fun g : QuaternionGroup 2 ↦
        (pauliQ8GeneratorDual.comp
          (pauliQ8Rep g⁻¹).toLinearIsometry.toContinuousLinearMap) z) 4 :=
      memℓp_gen (hasSum_fintype _).summable
    refine ⟨hmem, ?_⟩
    have hp4 : (0 : ℝ) < (4 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp4, tsum_fintype]
    have hp4_val : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    rw [hp4_val]
    have hterm4 : ∀ g : QuaternionGroup 2,
        ‖(⟨fun g ↦ (pauliQ8GeneratorDual.comp
            (pauliQ8Rep g⁻¹).toLinearIsometry.toContinuousLinearMap) z, hmem⟩ :
            lp (fun _ : QuaternionGroup 2 ↦ ℂ) 4) g‖ ^ (4 : ℝ) =
          q8ScaleC4⁻¹ * ‖⟪pauliQ8Rep g pauliQ8GeneratorVec, z⟫_ℂ‖ ^ 4 := by
      intro g
      change ‖pauliQ8GeneratorDual (pauliQ8Rep g⁻¹ z)‖ ^ (4 : ℝ) = _
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp only [pauliQ8GeneratorDual, smul_apply, innerSL_apply_apply,
        inner_pauliQ8GeneratorVec_inv, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      congr 1
      have hpos_rpow : 0 ≤ q8ScaleC4 ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hc4_pos.le _
      have hexp : -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 := by norm_num
      rw [abs_of_nonneg hpos_rpow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hc4_pos.le,
        hexp, Real.rpow_neg_one]
    simp_rw [hterm4, ← Finset.mul_sum, pauliQ8_sum_fourth_power]
    rw [← mul_assoc, inv_mul_cancel₀ hc4_pos.ne', one_mul,
      ← Real.rpow_natCast ‖z‖ 4, ← Real.rpow_mul (norm_nonneg z)]
    norm_num
  · refine ⟨∑ g : QuaternionGroup 2,
      (lp.evalCLM ℂ (fun _ : QuaternionGroup 2 ↦ ℂ) 4 g).smulRight
        (pauliQ8Rep g pauliQ8SynthVec), fun a ↦ ?_⟩
    have heval :
        (∑ g : QuaternionGroup 2,
          (lp.evalCLM ℂ (fun _ : QuaternionGroup 2 ↦ ℂ) 4 g).smulRight
            (pauliQ8Rep g pauliQ8SynthVec)) a =
        ∑ g : QuaternionGroup 2, a g • pauliQ8Rep g pauliQ8SynthVec := by
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
      rfl
    rw [heval]
    exact hasSum_fintype _

/-- Schur-lemma characterization of the double commutant of `pauliQ8Rep`: every linear isometry
equivalence on `EuclideanSpace ℂ (Fin 2)` belongs to the double-commutant isometry set
`invertibleIsometriesIn (Set.centralizer (Set.centralizer (repRange pauliQ8Rep)))`. -/
theorem invertibleIsometriesIn_doubleCentralizer_pauliQ8Rep :
    invertibleIsometriesIn
      (Set.centralizer (Set.centralizer (repRange pauliQ8Rep))) = Set.univ := by
  ext U
  simp only [Set.mem_univ, iff_true, mem_invertibleIsometriesIn_iff]
  intro S hS
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have hSc : pauliC.toLinearIsometry.toContinuousLinearMap * S =
      S * pauliC.toLinearIsometry.toContinuousLinearMap :=
    hS _ (mem_repRange_iff.mpr ⟨QuaternionGroup.a 1, by rw [pauliQ8Rep_eval_cases.2.1]⟩)
  have hSx : pauliX.toLinearIsometry.toContinuousLinearMap * S =
      S * pauliX.toLinearIsometry.toContinuousLinearMap :=
    hS _ (mem_repRange_iff.mpr ⟨QuaternionGroup.xa 0, by rw [pauliQ8Rep_eval_cases.2.2.2.2.1]⟩)
  have hce₀ : pauliC e₀ = Complex.I • e₀ :=
    ext_fin2 (by simp [he₀_0]) (by simp [he₀_1])
  have hxe₀ : pauliX e₀ = -e₁ :=
    ext_fin2 (by simp [he₀_1, he₁_0]) (by simp [he₀_0, he₁_1])
  have hSe₀_1 : S e₀ 1 = 0 := by
    have h1 := DFunLike.congr_fun hSc e₀
    change pauliC (S e₀) = S (pauliC e₀) at h1
    rw [hce₀, map_smul] at h1
    have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h1
    simp only [pauliC_apply_one, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hcoord
    have hzero : (-2 * Complex.I) * S e₀ 1 = 0 := by linear_combination hcoord
    exact (mul_eq_zero.mp hzero).resolve_left (by simp [Complex.I_ne_zero])
  have hSe₁ : S e₁ = S e₀ 0 • e₁ := by
    have h1 := DFunLike.congr_fun hSx e₀
    change pauliX (S e₀) = S (pauliX e₀) at h1
    rw [hxe₀, map_neg] at h1
    refine ext_fin2 ?_ ?_
    · have hc0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h1
      simp only [pauliX_apply_zero, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, hSe₀_1, he₁_0, mul_zero] at hc0 ⊢
      linear_combination hc0
    · have hc1 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h1
      simp only [pauliX_apply_one, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, he₁_1, mul_one] at hc1 ⊢
      linear_combination hc1
  have hS_scalar : S = (S e₀ 0) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    ext1 z
    have hz : z = z 0 • e₀ + z 1 • e₁ :=
      ext_fin2 (by simp [he₀_0, he₁_0]) (by simp [he₀_1, he₁_1])
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, hSe₁]
    exact ext_fin2 (by simp [he₁_0, mul_comm])
      (by simp [hSe₀_1, he₁_1, mul_comm])
  rw [hS_scalar]
  ext1 z
  simp

private def pauliQ8OrthoVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-1 + Complex.I, (1 + Real.sqrt 3 : ℂ)]

@[simp]
private lemma pauliQ8OrthoVec_zero :
    pauliQ8OrthoVec 0 = -1 + Complex.I := rfl

@[simp]
private lemma pauliQ8OrthoVec_one :
    pauliQ8OrthoVec 1 = (1 + Real.sqrt 3 : ℂ) := rfl

private lemma inner_generatorVec_self :
    ⟪pauliQ8GeneratorVec, pauliQ8GeneratorVec⟫_ℂ = (q8ScaleS : ℂ) := by
  have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [inner_fin2_apply]
  simp only [pauliQ8GeneratorVec_zero, pauliQ8GeneratorVec_one, q8ScaleS, map_add, map_one,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination hsq3 - hI2

private lemma inner_orthoVec_self :
    ⟪pauliQ8OrthoVec, pauliQ8OrthoVec⟫_ℂ = (q8ScaleS : ℂ) := by
  have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [inner_fin2_apply]
  simp only [pauliQ8OrthoVec_zero, pauliQ8OrthoVec_one, q8ScaleS, map_add, map_neg, map_one,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination hsq3 - hI2

private lemma inner_generatorVec_orthoVec :
    ⟪pauliQ8GeneratorVec, pauliQ8OrthoVec⟫_ℂ = 0 := by
  rw [inner_fin2_apply]
  simp only [pauliQ8GeneratorVec_zero, pauliQ8GeneratorVec_one, pauliQ8OrthoVec_zero,
    pauliQ8OrthoVec_one, map_add, map_one, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal]
  ring

private lemma inner_orthoVec_generatorVec :
    ⟪pauliQ8OrthoVec, pauliQ8GeneratorVec⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_generatorVec_orthoVec, map_zero]

private def pauliQ8AlignUnitary :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) := by
  let c : ℂ := (((Real.sqrt q8ScaleS)⁻¹ : ℝ) : ℂ)
  let u₀ : EuclideanSpace ℂ (Fin 2) := c • pauliQ8GeneratorVec
  let u₁ : EuclideanSpace ℂ (Fin 2) := c • pauliQ8OrthoVec
  have hs_pos : 0 < q8ScaleS := q8ScaleS_pos
  have hc_conj : starRingEnd ℂ c = c := Complex.conj_ofReal _
  have hsqrt_sq : c * c * (q8ScaleS : ℂ) = 1 := by
    dsimp [c]
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
  have hu₀₀ : ⟪u₀, u₀⟫_ℂ = 1 := by
    simp only [u₀, inner_smul_left, inner_smul_right, inner_generatorVec_self, hc_conj]
    linear_combination hsqrt_sq
  have hu₁₁ : ⟪u₁, u₁⟫_ℂ = 1 := by
    simp only [u₁, inner_smul_left, inner_smul_right, inner_orthoVec_self, hc_conj]
    linear_combination hsqrt_sq
  have hu₀₁ : ⟪u₀, u₁⟫_ℂ = 0 := by
    simp [u₀, u₁, inner_smul_left, inner_smul_right, inner_generatorVec_orthoVec]
  have hu₁₀ : ⟪u₁, u₀⟫_ℂ = 0 := by
    simp [u₀, u₁, inner_smul_left, inner_smul_right, inner_orthoVec_generatorVec]
  have hexpand : ∀ z : EuclideanSpace ℂ (Fin 2), ⟪u₀, z⟫_ℂ • u₀ + ⟪u₁, z⟫_ℂ • u₁ = z := by
    intro z
    have hsq3 : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hs_eq : (1 + (Real.sqrt 3 : ℂ)) ^ 2 + (1 - Complex.I ^ 2) = (q8ScaleS : ℂ) := by
      simp only [q8ScaleS, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination hsq3 - hI2
    refine ext_fin2 ?_ ?_
    · simp only [u₀, u₁, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, inner_smul_left, hc_conj, inner_fin2_apply, pauliQ8GeneratorVec_zero,
        pauliQ8GeneratorVec_one, pauliQ8OrthoVec_zero, pauliQ8OrthoVec_one, map_add, map_neg,
        map_one, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      calc c * ((1 + (Real.sqrt 3 : ℂ)) * z 0 + (1 + -Complex.I) * z 1) *
              (c * (1 + (Real.sqrt 3 : ℂ))) +
            c * ((-1 + -Complex.I) * z 0 + (1 + (Real.sqrt 3 : ℂ)) * z 1) *
              (c * (-1 + Complex.I))
          = (c * c * ((1 + (Real.sqrt 3 : ℂ)) ^ 2 + (1 - Complex.I ^ 2))) * z 0 := by ring
        _ = (c * c * (q8ScaleS : ℂ)) * z 0 := by rw [hs_eq]
        _ = z 0 := by rw [hsqrt_sq, one_mul]
    · simp only [u₀, u₁, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, inner_smul_left, hc_conj, inner_fin2_apply, pauliQ8GeneratorVec_zero,
        pauliQ8GeneratorVec_one, pauliQ8OrthoVec_zero, pauliQ8OrthoVec_one, map_add, map_neg,
        map_one, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      calc c * ((1 + (Real.sqrt 3 : ℂ)) * z 0 + (1 + -Complex.I) * z 1) *
              (c * (1 + Complex.I)) +
            c * ((-1 + -Complex.I) * z 0 + (1 + (Real.sqrt 3 : ℂ)) * z 1) *
              (c * (1 + (Real.sqrt 3 : ℂ)))
          = (c * c * ((1 + (Real.sqrt 3 : ℂ)) ^ 2 + (1 - Complex.I ^ 2))) * z 1 := by ring
        _ = (c * c * (q8ScaleS : ℂ)) * z 1 := by rw [hs_eq]
        _ = z 1 := by rw [hsqrt_sq, one_mul]
  exact
    { toFun := fun z ↦ WithLp.toLp 2 ![⟪u₀, z⟫_ℂ, ⟪u₁, z⟫_ℂ]
      invFun := fun y ↦ y 0 • u₀ + y 1 • u₁
      left_inv := hexpand
      right_inv := fun y ↦ ext_fin2
        (by
          simp only [Matrix.cons_val_zero, inner_add_right, inner_smul_right,
            hu₀₀, hu₀₁, mul_one, mul_zero, add_zero])
        (by
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, inner_add_right,
            inner_smul_right, hu₁₀, hu₁₁, mul_zero, mul_one, zero_add])
      map_add' := fun z w ↦ ext_fin2 (by simp [inner_add_right]) (by simp [inner_add_right])
      map_smul' := fun r z ↦ ext_fin2 (by simp [inner_smul_right]) (by simp [inner_smul_right])
      norm_map' := fun z ↦ by
        have hz := (hexpand z).symm
        have hnorm_lhs : ‖WithLp.toLp 2 ![⟪u₀, z⟫_ℂ, ⟪u₁, z⟫_ℂ]‖ ^ 2 =
            ‖⟪u₀, z⟫_ℂ‖ ^ 2 + ‖⟪u₁, z⟫_ℂ‖ ^ 2 := by
          have h0 : 0 ≤ ∑ i : Fin 2, ‖(![⟪u₀, z⟫_ℂ, ⟪u₁, z⟫_ℂ] : Fin 2 → ℂ) i‖ ^ 2 :=
            Finset.sum_nonneg fun i _ ↦ sq_nonneg _
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt h0, Fin.sum_univ_two]
          rfl
        have hnorm_rhs : ‖z‖ ^ 2 = ‖⟪u₀, z⟫_ℂ‖ ^ 2 + ‖⟪u₁, z⟫_ℂ‖ ^ 2 := by
          have hip : ⟪z, z⟫_ℂ =
              ((‖⟪u₀, z⟫_ℂ‖ ^ 2 + ‖⟪u₁, z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
            conv_lhs => rw [hz]
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              hu₀₀, hu₁₁, hu₀₁, hu₁₀, mul_one, mul_zero, add_zero, zero_add]
            rw [RCLike.mul_conj, RCLike.mul_conj]
            push_cast
            rfl
          have hself : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
            (inner_self_eq_norm_sq_to_K z).trans (Complex.ofReal_pow ‖z‖ 2).symm
          exact Complex.ofReal_injective (hself.symm.trans hip)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm_lhs.trans hnorm_rhs.symm) }

private lemma pauliQ8GeneratorDual_comp_alignUnitary_symm
    (v : EuclideanSpace ℂ (Fin 2)) :
    pauliQ8GeneratorDual (pauliQ8AlignUnitary.symm v) =
      ((q8ScaleC4 ^ (-(1 / 4 : ℝ)) * Real.sqrt q8ScaleS : ℝ) : ℂ) * v 0 := by
  have hs_pos : 0 < q8ScaleS := q8ScaleS_pos
  change (((q8ScaleC4 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • innerSL ℂ pauliQ8GeneratorVec)
    (v 0 • ((((Real.sqrt q8ScaleS)⁻¹ : ℝ) : ℂ) • pauliQ8GeneratorVec) +
      v 1 • ((((Real.sqrt q8ScaleS)⁻¹ : ℝ) : ℂ) • pauliQ8OrthoVec)) = _
  simp only [smul_apply, innerSL_apply_apply, inner_add_right, inner_smul_right,
    inner_generatorVec_self, inner_generatorVec_orthoVec, mul_zero, add_zero, smul_eq_mul,
    Complex.ofReal_mul]
  have hsqrt : (((Real.sqrt q8ScaleS)⁻¹ : ℝ) : ℂ) * (q8ScaleS : ℂ) =
      (Real.sqrt q8ScaleS : ℂ) := by
    norm_cast
    have hne : Real.sqrt q8ScaleS ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    calc (Real.sqrt q8ScaleS)⁻¹ * q8ScaleS
        = (Real.sqrt q8ScaleS)⁻¹ * (Real.sqrt q8ScaleS * Real.sqrt q8ScaleS) := by
          rw [Real.mul_self_sqrt hs_pos.le]
      _ = Real.sqrt q8ScaleS := inv_mul_cancel_left₀ hne _
  calc ((q8ScaleC4 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        (v 0 * ((((Real.sqrt q8ScaleS)⁻¹ : ℝ) : ℂ) * (q8ScaleS : ℂ)))
      = ((q8ScaleC4 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (v 0 * (Real.sqrt q8ScaleS : ℂ)) := by
        rw [hsqrt]
    _ = (((q8ScaleC4 ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (Real.sqrt q8ScaleS : ℂ)) * v 0 := by ring

/-- Concrete counterexample on `QuaternionGroup 2` and `EuclideanSpace ℂ (Fin 2)` at `p = 4`:
`(pauliQ8GeneratorDual, pauliQ8SynthVec)` belongs to `groupPUSFVectors ℂ 4 pauliQ8Rep`, yet its
double-commutant isometric orbit is not contained in `groupPUSFVectors ℂ 4 pauliQ8Rep`. -/
theorem pauliQ8_doubleCommutantOrbit_not_subset :
    (pauliQ8GeneratorDual, pauliQ8SynthVec) ∈ groupPUSFVectors ℂ 4 pauliQ8Rep ∧
      ¬ (commutantVectorOrbit
          (Set.centralizer (Set.centralizer (repRange pauliQ8Rep)))
          pauliQ8GeneratorDual pauliQ8SynthVec ⊆
        groupPUSFVectors ℂ 4 pauliQ8Rep) := by
  refine ⟨pauliQ8Generator_mem_groupPUSFVectors, ?_⟩
  intro hsub
  let U := pauliQ8AlignUnitary
  have hU : U ∈ invertibleIsometriesIn
      (Set.centralizer (Set.centralizer (repRange pauliQ8Rep))) := by
    rw [invertibleIsometriesIn_doubleCentralizer_pauliQ8Rep]
    exact Set.mem_univ U
  have hmem_orb :
      (pauliQ8GeneratorDual.comp U.symm.toLinearIsometry.toContinuousLinearMap,
        U pauliQ8SynthVec) ∈
        commutantVectorOrbit (Set.centralizer (Set.centralizer (repRange pauliQ8Rep)))
          pauliQ8GeneratorDual pauliQ8SynthVec :=
    mem_commutantVectorOrbit_iff.mpr ⟨U, hU, rfl⟩
  have hpusf :=
    isPUSF_iff.mp (isGroupPUSFWith_iff.mp (mem_groupPUSFVectors_iff.mp (hsub hmem_orb)))
  rcases hasAnalysisIsometry_iff_memℓp_and_norm.mp hpusf.2.1
    (EuclideanSpace.single 0 (1 : ℂ)) with ⟨hmem, hnorm⟩
  have he1_norm : ‖(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
    simp [PiLp.norm_single]
  rw [he1_norm] at hnorm
  have hp4 : (0 : ℝ) < (4 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp4, tsum_fintype] at hnorm
  have hp4_val : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [hp4_val] at hnorm
  have hpow4 := congr_arg (fun r : ℝ ↦ r ^ (4 : ℕ)) hnorm
  have hsum_nonneg : 0 ≤ ∑ x : QuaternionGroup 2,
      ‖(⟨fun g ↦ ((pauliQ8GeneratorDual.comp
            U.symm.toLinearIsometry.toContinuousLinearMap).comp
          (pauliQ8Rep g⁻¹).toLinearIsometry.toContinuousLinearMap)
            (EuclideanSpace.single 0 (1 : ℂ)), hmem⟩ :
          lp (fun _ : QuaternionGroup 2 ↦ ℂ) 4) x‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hsum_nonneg] at hpow4
  norm_num at hpow4
  have hs_pos : 0 < q8ScaleS := q8ScaleS_pos
  have hc4_pos : 0 < q8ScaleC4 := q8ScaleC4_pos
  have hpow4_nat :
      (∑ g : QuaternionGroup 2,
        ‖pauliQ8GeneratorDual (U.symm (pauliQ8Rep g⁻¹ (EuclideanSpace.single 0 (1 : ℂ))))‖ ^ 4) =
      1 := by
    rw [← hpow4]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [rep_symm_apply_local]
  have hreindex :
      (∑ g : QuaternionGroup 2,
        ‖pauliQ8GeneratorDual (U.symm (pauliQ8Rep g⁻¹ (EuclideanSpace.single 0 (1 : ℂ))))‖ ^ 4) =
      ∑ g : QuaternionGroup 2,
        ‖pauliQ8GeneratorDual (U.symm (pauliQ8Rep g (EuclideanSpace.single 0 (1 : ℂ))))‖ ^ 4 :=
    Equiv.sum_comp (Equiv.inv (QuaternionGroup 2)) fun g ↦
      ‖pauliQ8GeneratorDual (U.symm (pauliQ8Rep g (EuclideanSpace.single 0 (1 : ℂ))))‖ ^ 4
  have hpow4' :
      (∑ g : QuaternionGroup 2,
        ‖pauliQ8GeneratorDual (U.symm (pauliQ8Rep g (EuclideanSpace.single 0 (1 : ℂ))))‖ ^ 4) =
      1 := by
    rw [← hreindex]
    exact hpow4_nat
  have hterm : ∀ g : QuaternionGroup 2,
      ‖pauliQ8GeneratorDual (U.symm (pauliQ8Rep g (EuclideanSpace.single 0 (1 : ℂ))))‖ ^ 4 =
        (3 / 8 : ℝ) * ‖(pauliQ8Rep g (EuclideanSpace.single 0 (1 : ℂ))) 0‖ ^ 4 := by
    intro g
    rw [pauliQ8GeneratorDual_comp_alignUnitary_symm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow]
    congr 1
    have hnonneg : 0 ≤ q8ScaleC4 ^ (-(1 / 4 : ℝ)) * Real.sqrt q8ScaleS :=
      mul_nonneg (Real.rpow_nonneg hc4_pos.le _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg hnonneg, mul_pow]
    have hrpow4 : (q8ScaleC4 ^ (-(1 / 4 : ℝ))) ^ 4 = q8ScaleC4⁻¹ := by
      have hexp : -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 := by norm_num
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hc4_pos.le, hexp, Real.rpow_neg_one]
    have hsqrt4 : Real.sqrt q8ScaleS ^ 4 = q8ScaleS ^ 2 := by
      calc Real.sqrt q8ScaleS ^ 4 = (Real.sqrt q8ScaleS ^ 2) ^ 2 := by ring
        _ = q8ScaleS ^ 2 := by rw [Real.sq_sqrt hs_pos.le]
    rw [hrpow4, hsqrt4]
    dsimp [q8ScaleC4]
    have hs2_ne : q8ScaleS ^ 2 ≠ 0 := pow_ne_zero 2 hs_pos.ne'
    field_simp [hs2_ne]
  simp_rw [hterm, ← Finset.mul_sum] at hpow4'
  rcases pauliQ8Rep_eval_cases with ⟨ha0, ha1, ha2, ha3, hxa0, hxa1, hxa2, hxa3⟩
  rw [sum_quaternionGroup_two, ha0, ha1, ha2, ha3, hxa0, hxa1, hxa2, hxa3] at hpow4'
  have hc0 : ∀ z : EuclideanSpace ℂ (Fin 2), ‖(pauliC z) 0‖ = ‖z 0‖ := fun z ↦ by simp
  have hci0 : ∀ z : EuclideanSpace ℂ (Fin 2), ‖(pauliC⁻¹ z) 0‖ = ‖z 0‖ := fun z ↦ by
    change ‖(pauliC.symm z) 0‖ = ‖z 0‖
    simp
  have hc20 : ∀ z : EuclideanSpace ℂ (Fin 2), ‖((pauliC ^ 2) z) 0‖ = ‖z 0‖ := fun z ↦ by
    change ‖(pauliC (pauliC z)) 0‖ = ‖z 0‖
    rw [hc0, hc0]
  have hx0 : ∀ z : EuclideanSpace ℂ (Fin 2), ‖(pauliX z) 0‖ = ‖z 1‖ := fun z ↦ by simp
  have he_0 : ‖(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) 0‖ = 1 := by simp
  have he_1 : ‖(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) 1‖ = 0 := by simp
  have h1_0 : ‖((1 : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace.single 0 (1 : ℂ))) 0‖ = 1 := he_0
  have hxc_0 : ‖((pauliX * pauliC) (EuclideanSpace.single 0 (1 : ℂ))) 0‖ = 0 := by
    change ‖(pauliX (pauliC (EuclideanSpace.single 0 (1 : ℂ)))) 0‖ = 0
    rw [hx0]; simp
  have hxc2_0 : ‖((pauliX * pauliC ^ 2) (EuclideanSpace.single 0 (1 : ℂ))) 0‖ = 0 := by
    change ‖(pauliX (pauliC (pauliC (EuclideanSpace.single 0 (1 : ℂ))))) 0‖ = 0
    rw [hx0]; simp
  have hxci_0 : ‖((pauliX * pauliC⁻¹) (EuclideanSpace.single 0 (1 : ℂ))) 0‖ = 0 := by
    change ‖(pauliX (pauliC.symm (EuclideanSpace.single 0 (1 : ℂ)))) 0‖ = 0
    rw [hx0]; simp
  rw [h1_0, hc0, hc20, hci0, hx0, hxc_0, hxc2_0, hxci_0, he_0, he_1] at hpow4'
  norm_num at hpow4'

/-- Existential disproof of unrestricted double-commutant generator invariance over `ℂ`: there
exist a finite discrete group `G`, a finite-dimensional complex Banach space `X`, `1 ≤ p < ∞`, an
invertible isometric representation `π : G →* (X ≃ₗᵢ[ℂ] X)`, and a generator pair
`(f₀, τ₀) ∈ groupPUSFVectors ℂ p π` whose double-commutant isometric orbit is not contained in
`groupPUSFVectors ℂ p π`. -/
theorem exists_doubleCommutantOrbit_not_subset_groupPUSFVectors :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : DiscreteTopology G) (_ : Fintype G)
      (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (_ : p ≠ ⊤)
      (π : G →* (X ≃ₗᵢ[ℂ] X)) (f₀ : StrongDual ℂ X) (τ₀ : X),
      IsInvertibleIsometricRep ℂ G X π ∧
        (f₀, τ₀) ∈ groupPUSFVectors ℂ p π ∧
        ¬ (commutantVectorOrbit (Set.centralizer (Set.centralizer (repRange π))) f₀ τ₀ ⊆
          groupPUSFVectors ℂ p π) := by
  let topQ8 : TopologicalSpace (QuaternionGroup 2) := ⊥
  have discQ8 : @DiscreteTopology (QuaternionGroup 2) topQ8 := @DiscreteTopology.mk _ topQ8 rfl
  exact ⟨QuaternionGroup 2, inferInstance, topQ8, discQ8, inferInstance,
    EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance,
    4, fact_one_le_four_ennreal, by norm_num,
    pauliQ8Rep, pauliQ8GeneratorDual, pauliQ8SynthVec,
    @isInvertibleIsometricRep_of_discreteTopology ℂ (QuaternionGroup 2)
      (EuclideanSpace ℂ (Fin 2)) _ _ _ topQ8 discQ8 _ pauliQ8Rep,
    pauliQ8_doubleCommutantOrbit_not_subset.1,
    pauliQ8_doubleCommutantOrbit_not_subset.2⟩

end Papers.arxiv_2305_01499

end
