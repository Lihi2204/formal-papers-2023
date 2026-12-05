module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06220.AlgorithmInvariance

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Case-Table Reduction, Weight-Shift Transitions, and Coordinate Helpers

Infrastructure for the Section 5 case analysis of Algorithm 2.4 (`\label{sec:proof}`):
the `CaseTableHyp` valuation lower-bound predicate, residue-coefficient and `kerQuad` helpers,
preservation of `CaseTableHyp` under weight-compatible `GL_4(𝒪)` coordinate changes (including
upper-triangular matrices), `liftIntegralAct` transitions across `WeightDominates` and
`WeightEquiv` (including duality), and `Step4`/`Step5` right-coset glue for `MainAlgIter`, proved
under standard Lean axioms from Tom Fisher and Mengzhen Liu, *Minimisation of 2-coverings of
genus 2 Jacobians* (`arXiv:2309.06220`, Sections 3 and 5).

## Source correspondence

`main.tex` (`arXiv:2309.06220`), Section 5 (`\label{sec:proof}`,
lines 677–796). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

private theorem withTop_zero_lt_iff_one_le (z : WithTop ℤ) :
    (0 : WithTop ℤ) < z ↔ (1 : WithTop ℤ) ≤ z := by
  cases z <;> [simp; norm_cast]

private theorem withTop_zsmul_coe (n a : ℤ) :
    n • (a : WithTop ℤ) = ((n * a : ℤ) : WithTop ℤ) := by
  cases n
  · simp [← WithTop.coe_nsmul]
  · rw [negSucc_zsmul, ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
      Int.negSucc_eq, WithTop.coe_inj]
    simp; ring

private theorem polar_comp_mulVec {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (M : Matrix (Fin 6) (Fin 6) R) (x y : Fin 6 → R) :
    QuadraticMap.polar (H.comp M.mulVecLin) x y = QuadraticMap.polar H (M *ᵥ x) (M *ᵥ y) := by
  simp [QuadraticMap.polar, QuadraticMap.comp_apply, Matrix.mulVec_add]

/-! ### 1. `CaseTableHyp`, Residue Coefficients, and Kernel Bounds -/

section CaseTableHypSection

/-- Valuation lower-bound hypothesis for Case `c + 1` (`0 ≤ c ≤ 7`) of Section 5:
`caseTable c i j ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j))` for all `i, j : Fin 6`. -/
def CaseTableHyp (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (c : Fin 8) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Prop :=
  ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
    valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j))

/-- Definitional unfolding of `CaseTableHyp`. -/
theorem caseTableHyp_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (c : Fin 8) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    CaseTableHyp 𝒪 (K := K) c H ↔
      ∀ i j : Fin 6, (caseTable c i j : WithTop ℤ) ≤
        valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) := by rfl

/-- `CaseTableHyp c H` is equivalent to `0 < valQuad` after `diagPi (caseWeights8 c)`. -/
theorem caseTableHyp_iff_valQuad_diagPi_pos (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (c : Fin 8) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    CaseTableHyp 𝒪 (K := K) c H ↔
      0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
        (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero (caseWeights8 c)))) := by
  rw [caseTableHyp_def, quadPGLAct_mk, valQuad_diagPi_pos_iff_weightBound 𝒪 K hπ]
  simp only [weightBound_caseWeights8]

/-- Entrywise characterization of `1 ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j))` in the
residue field `k`. -/
theorem one_le_valK_coeffUpper_iff_redQuad {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (i j : Fin 6) :
    (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) ↔
      coeffUpper (redQuad 𝒪 H) i j = 0 := by
  rw [coeffUpper_redQuad, ← valK_pos_iff_residue_eq_zero 𝒪 (K := K)]

/-- Whenever `1 ≤ caseTable c i j`, `CaseTableHyp c H` gives `coeffUpper (redQuad 𝒪 H) i j = 0`. -/
theorem coeffUpper_redQuad_eq_zero_of_caseTableHyp {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {c : Fin 8} {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) c H)
    {i j : Fin 6} (hij : 1 ≤ caseTable c i j) :
    coeffUpper (redQuad 𝒪 H) i j = 0 := by
  rw [← one_le_valK_coeffUpper_iff_redQuad (K := K)]
  exact le_trans (by exact_mod_cast hij) (hH i j)

/-- Whenever `1 ≤ weightBound w i j` and `∀ i j, weightBound w i j ≤ valK ...`, the reduced
coefficient `coeffUpper (redQuad 𝒪 H) i j` vanishes. -/
theorem coeffUpper_redQuad_eq_zero_of_weightBound {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {w : Fin 4 → ℤ} {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : ∀ i j : Fin 6, (weightBound w i j : WithTop ℤ) ≤
      valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)))
    {i j : Fin 6} (hij : 1 ≤ weightBound w i j) :
    coeffUpper (redQuad 𝒪 H) i j = 0 := by
  rw [← one_le_valK_coeffUpper_iff_redQuad (K := K)]
  exact le_trans (by exact_mod_cast hij) (hH i j)

/-- Expansion of `Q z` for `Q : QuadraticForm k (Fin 6 → k)` via `coeffUpper Q`. -/
theorem quad_apply_eq_sum_coeffUpper {k : Type*} [Field k] (Q : QuadraticForm k (Fin 6 → k))
    (z : Fin 6 → k) :
    Q z = ∑ i : Fin 6, ∑ j ∈ Finset.Ici i, coeffUpper Q i j * z i * z j := by
  conv_lhs => rw [← quadOfUpper_coeffUpper Q, quadOfUpper_apply]

/-- Explicit coordinate formula for `QuadraticMap.polar Q z (Pi.single j 1)`. -/
theorem polar_single_eq_sum_coeffUpper {k : Type*} [Field k] (Q : QuadraticForm k (Fin 6 → k))
    (z : Fin 6 → k) (j : Fin 6) :
    QuadraticMap.polar Q z (Pi.single j 1) =
      ∑ i : Fin 6, (if i = j then 2 * coeffUpper Q i i else coeffUpper Q i j) * z i := by
  have hz : z = ∑ i : Fin 6, z i • Pi.single i (1 : k) := by
    ext m; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [hz, ← QuadraticMap.polarBilin_apply_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, QuadraticMap.polarBilin_apply_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, coeffUpper_diag, QuadraticMap.polar_self, two_smul]
    ring
  · simp only [hij, ↓reduceIte, coeffUpper_of_ne Q hij]
    ring

/-- If `coeffUpper Q i j = 0` for all `i ∈ s` and all `j : Fin 6`, then `spanFin6 s ≤ kerQuad Q`. -/
theorem spanFin6_le_kerQuad_of_coeffUpper {k : Type*} [Field k]
    (Q : QuadraticForm k (Fin 6 → k)) (s : Finset (Fin 6))
    (hs : ∀ i ∈ s, ∀ j : Fin 6, coeffUpper Q i j = 0) :
    spanFin6 s ≤ kerQuad Q := by
  intro z hz
  have hz0 : ∀ i : Fin 6, i ∉ s → z i = 0 := (mem_spanFin6_iff s z).mp hz
  have hQ0 : Q z = 0 := by
    rw [quad_apply_eq_sum_coeffUpper]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hi : i ∈ s
    · simp [hs i hi j]
    · simp [hz0 i hi]
  rw [mem_kerQuad_iff]
  refine ⟨hQ0, LinearMap.ext fun y ↦ ?_⟩
  have hy : y = ∑ j : Fin 6, y j • Pi.single j (1 : k) := by
    ext m; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  rw [hy, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply,
    polar_single_eq_sum_coeffUpper]
  have h0 : ∑ i : Fin 6,
      (if i = j then 2 * coeffUpper Q i i else coeffUpper Q i j) * z i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · have hc := hs i hi j
      split_ifs with hij
      · rw [← hij] at hc; rw [hc, mul_zero, zero_mul]
      · rw [hc, zero_mul]
    · simp [hz0 i hi]
  rw [h0, mul_zero]

/-- Upper bound `rankQuad Q ≤ 6 - s.card` whenever `spanFin6 s ≤ kerQuad Q`. -/
theorem rankQuad_le_of_spanFin6_le_kerQuad {k : Type*} [Field k]
    (Q : QuadraticForm k (Fin 6 → k)) (s : Finset (Fin 6)) (hle : spanFin6 s ≤ kerQuad Q) :
    rankQuad Q ≤ 6 - s.card := by
  have h1 := finrank_kerQuad_add_rankQuad_eq_six Q
  have h2 := Submodule.finrank_mono hle
  rw [finrank_spanFin6] at h2
  omega

/-- Auxiliary upgrade lemma for `CaseTableHyp`: if `CaseTableHyp c₁ H` and `CaseTableHyp c₂ H`
agrees everywhere `caseTable c₁ < caseTable c₂`, then `CaseTableHyp c₂ H`. -/
theorem caseTableHyp_of_le_diff {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {c₁ c₂ : Fin 8} {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) c₁ H)
    (hdiff : ∀ i j : Fin 6, caseTable c₁ i j < caseTable c₂ i j →
      (caseTable c₂ i j : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j))) :
    CaseTableHyp 𝒪 (K := K) c₂ H := by
  intro i j
  by_cases hlt : caseTable c₁ i j < caseTable c₂ i j
  · exact hdiff i j hlt
  · exact le_trans (WithTop.coe_le_coe.mpr (le_of_not_gt hlt)) (hH i j)

end CaseTableHypSection

/-! ### 2. Preservation of `CaseTableHyp` Under Weight-Compatible `GL_4(𝒪)` Changes -/

section WeightPreservingGL4O

/-- Any `U : GL (Fin 4) 𝒪` whose `(i, j)` entry satisfies `π ^ (w i - w j).toNat ∣ U.1 i j`
whenever `w j < w i` conjugates `diagPi 𝒪 π hπ w` into `(diagPi w) * Q_K` for some
`Q : GL (Fin 4) 𝒪`. -/
theorem exists_gl_mul_diagPi_eq_diagPi_mul (𝒪 : Type*) [CommRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (w : Fin 4 → ℤ) (U : GL (Fin 4) 𝒪)
    (hdiv : ∀ i j : Fin 4, w j < w i → π ^ (w i - w j).toNat ∣ U.1 i j) :
    ∃ Q : GL (Fin 4) 𝒪,
      Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U * diagPi 𝒪 π hπ.ne_zero w =
        diagPi 𝒪 π hπ.ne_zero w * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q := by
  classical
  let πK := algebraMap 𝒪 K π
  have hpi_ne : πK ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ.ne_zero
  have hdiv_all (i j : Fin 4) : ∃ q : 𝒪, πK ^ (w i - w j) * algebraMap 𝒪 K q =
      algebraMap 𝒪 K (U.1 i j) := by
    by_cases hij : w j < w i
    · obtain ⟨q, hq⟩ := hdiv i j hij
      refine ⟨q, ?_⟩
      have hsub : ((w i - w j).toNat : ℤ) = w i - w j := Int.toNat_of_nonneg (by omega)
      rw [hq, map_mul, map_pow, ← zpow_natCast, hsub]
    · have hnn : 0 ≤ w j - w i := by omega
      refine ⟨π ^ (w j - w i).toNat * U.1 i j, ?_⟩
      have hsub : ((w j - w i).toNat : ℤ) = w j - w i := Int.toNat_of_nonneg hnn
      rw [map_mul, map_pow, ← zpow_natCast, hsub, ← mul_assoc, ← zpow_add₀ hpi_ne]
      have hzero : (w i - w j) + (w j - w i) = 0 := by omega
      rw [hzero, zpow_zero, one_mul]
  let Q₀ : Matrix (Fin 4) (Fin 4) 𝒪 := Matrix.of fun i j ↦ Classical.choose (hdiv_all i j)
  have hconj : Q₀.map (algebraMap 𝒪 K) =
      (diagPi 𝒪 (K := K) π hπ.ne_zero (-w)).1 * (U.1.map (algebraMap 𝒪 K)) *
        (diagPi 𝒪 (K := K) π hπ.ne_zero w).1 := by
    ext i j
    simp only [Q₀, Matrix.map_apply, Matrix.of_apply, coe_diagPi, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Pi.neg_apply]
    have hspec := Classical.choose_spec (hdiv_all i j)
    have hid : algebraMap 𝒪 K π ^ (-w i) * algebraMap 𝒪 K (U.1 i j) * algebraMap 𝒪 K π ^ (w j) =
        πK ^ (w j - w i) * algebraMap 𝒪 K (U.1 i j) := by
      rw [mul_assoc, mul_comm (algebraMap 𝒪 K (U.1 i j)), ← mul_assoc, ← zpow_add₀ hpi_ne]
      congr 2; omega
    rw [hid]
    have hinv := congrArg (πK ^ (w j - w i) * ·) hspec
    rw [← mul_assoc, ← zpow_add₀ hpi_ne, show (w j - w i) + (w i - w j) = 0 by omega,
      zpow_zero, one_mul] at hinv
    exact hinv
  have hDmul : (diagPi 𝒪 (K := K) π hπ.ne_zero (-w)).1 * (diagPi 𝒪 (K := K) π hπ.ne_zero w).1 =
      1 := by
    rw [coe_diagPi, coe_diagPi, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply, ↓reduceIte, Pi.neg_apply, zpow_neg, Matrix.one_apply]
      exact inv_mul_cancel₀ (zpow_ne_zero _ hpi_ne)
    · simp [hij]
  have hdet_eq : Q₀.det = U.1.det := IsFractionRing.injective 𝒪 K <| by
    have hdetD : (diagPi 𝒪 (K := K) π hπ.ne_zero (-w)).1.det *
        (diagPi 𝒪 (K := K) π hπ.ne_zero w).1.det = 1 := by
      rw [← Matrix.det_mul, hDmul, Matrix.det_one]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hconj, Matrix.det_mul, Matrix.det_mul,
      mul_assoc, mul_comm (U.1.map (algebraMap 𝒪 K)).det, ← mul_assoc, hdetD, one_mul,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  let Q := Matrix.GeneralLinearGroup.mk'' Q₀ (hdet_eq ▸ U.det.isUnit)
  refine ⟨Q, Units.ext ?_⟩
  have hDm : (diagPi 𝒪 (K := K) π hπ.ne_zero w).1 * (diagPi 𝒪 (K := K) π hπ.ne_zero (-w)).1 =
      1 := by
    rw [coe_diagPi, coe_diagPi, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply, ↓reduceIte, Pi.neg_apply, zpow_neg, Matrix.one_apply]
      exact mul_inv_cancel₀ (zpow_ne_zero _ hpi_ne)
    · simp [hij]
  have hmapU : (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U).1 = U.1.map (algebraMap 𝒪 K) :=
    rfl
  have hmapQ : (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q).1 = Q₀.map (algebraMap 𝒪 K) :=
    rfl
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hmapU, hmapQ, hconj,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDm, Matrix.one_mul]

/-- If `U : GL (Fin 4) 𝒪` satisfies `π ^ (caseWeights8 c i - caseWeights8 c j).toNat ∣ U.1 i j`
whenever `caseWeights8 c j < caseWeights8 c i`, then `CaseTableHyp c H → CaseTableHyp c
(quadGLOAct H U)`. In particular, this applies to any upper-triangular `U` and any block-diagonal
`U` respecting equal-weight blocks. -/
theorem caseTableHyp_quadGLOAct_of_weight_div (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {c : Fin 8} (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (U : GL (Fin 4) 𝒪)
    (hdiv : ∀ i j : Fin 4, caseWeights8 c j < caseWeights8 c i →
      π ^ (caseWeights8 c i - caseWeights8 c j).toNat ∣ U.1 i j)
    (hH : CaseTableHyp 𝒪 (K := K) c H) :
    CaseTableHyp 𝒪 (K := K) c (quadGLOAct H U) := by
  obtain ⟨Q, hQ⟩ := exists_gl_mul_diagPi_eq_diagPi_mul 𝒪 (K := K) hπ (caseWeights8 c) U hdiv
  rw [caseTableHyp_iff_valQuad_diagPi_pos 𝒪 hπ] at hH ⊢
  rw [mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul, ← map_mul Matrix.ProjGenLinGroup.mk, hQ,
    map_mul Matrix.ProjGenLinGroup.mk, valQuad_quadPGLAct_mul_glO]
  exact hH

/-- Monotonicity of `caseWeights8 c`: `i ≤ j → caseWeights8 c i ≤ caseWeights8 c j`. -/
theorem caseWeights8_mono (c : Fin 8) : Monotone (caseWeights8 c) := by
  intro i j hij
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp_all [caseWeights8_def]

/-- Any upper-triangular matrix `U : GL (Fin 4) 𝒪` (`j < i → U.1 i j = 0`) preserves
`CaseTableHyp c` for every `c : Fin 8`. -/
theorem caseTableHyp_quadGLOAct_of_upperTri (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {c : Fin 8} (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (U : GL (Fin 4) 𝒪) (hut : ∀ i j : Fin 4, j < i → U.1 i j = 0)
    (hH : CaseTableHyp 𝒪 (K := K) c H) :
    CaseTableHyp 𝒪 (K := K) c (quadGLOAct H U) := by
  refine caseTableHyp_quadGLOAct_of_weight_div 𝒪 hπ H U (fun i j hij ↦ ?_) hH
  have hlt : j < i := by
    by_contra hle
    exact not_le_of_gt hij (caseWeights8_mono c (le_of_not_gt hle))
  rw [hut i j hlt]
  exact dvd_zero _

end WeightPreservingGL4O

/-! ### 3. Weight-Shift Transitions for `liftIntegralAct` -/

section WeightShifts

private theorem coeffUpper_quadPGLAct_diagPi_valK (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (w₀ : Fin 4 → ℤ)
    (i j : Fin 6) :
    valK 𝒪 (coeffUpper (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
        (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀))) i j) =
      (((pairWeight w₀ i + pairWeight w₀ j - ∑ a : Fin 4, w₀ a : ℤ) : ℤ) : WithTop ℤ) +
        valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) := by
  let D : GL (Fin 4) K := diagPi 𝒪 π hπ.ne_zero w₀
  let H_K := mapQuad (algebraMap 𝒪 K) H
  have hpi : algebraMap 𝒪 K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ.ne_zero
  have hW (l : Fin 6) : wedge2 D.1 *ᵥ Pi.single l (1 : K) =
      algebraMap 𝒪 K π ^ pairWeight w₀ l • Pi.single l (1 : K) := by
    ext k; rw [wedge2_diagPi, Matrix.mulVec_diagonal]
    by_cases hkl : k = l <;> simp [hkl, mul_comm]
  have hcoeff : coeffUpper (quadPGLAct H_K (Matrix.ProjGenLinGroup.mk D)) i j =
      algebraMap 𝒪 K π ^ (pairWeight w₀ i + pairWeight w₀ j - ∑ a : Fin 4, w₀ a) *
        algebraMap 𝒪 K (coeffUpper H i j) := by
    rw [quadPGLAct_mk, coeffUpper_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      det_diagPi, ← zpow_neg]
    by_cases hij : i = j
    · subst hij
      rw [coeffUpper_diag, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, hW i,
        H_K.map_smul, smul_eq_mul, ← coeffUpper_diag H_K i, coeffUpper_mapQuad,
        ← mul_assoc, ← mul_assoc, ← zpow_add₀ hpi, ← zpow_add₀ hpi]
      congr 2; omega
    · rw [coeffUpper_of_ne _ hij, polar_comp_mulVec, hW i, hW j, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul, ← coeffUpper_of_ne H_K hij,
        coeffUpper_mapQuad, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hpi, ← zpow_add₀ hpi]
      congr 2; omega
  rw [hcoeff, valK_mul, valK_zpow, valK_algebraMap_pi 𝒪 hπ, ← WithTop.coe_one,
    withTop_zsmul_coe, mul_one]

/-- Exact characterization of `0 ≤ valQuad` after `diagPi 𝒪 π hπ.ne_zero w₀`. -/
theorem valQuad_diagPi_nonneg_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (w₀ : Fin 4 → ℤ) :
    0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
        (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀))) ↔
      ∀ i j : Fin 6,
        ((weightExp w₀ i j - 1 : ℤ) : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) := by
  rw [valQuad_nonneg_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [coeffUpper_quadPGLAct_diagPi_valK 𝒪 hπ H w₀ i j]
  have hshift : pairWeight w₀ i + pairWeight w₀ j - ∑ a : Fin 4, w₀ a =
      -(weightExp w₀ i j - 1) := by
    rw [weightExp_def]; omega
  rw [hshift]
  cases hv : valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j))
  · simp
  · rw [← WithTop.coe_zero, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    omega

/-- After applying `diagPi 𝒪 π hπ.ne_zero w₀` with `0 ≤ valQuad`, `liftIntegralAct` inherits
`weightBound (w - w₀)` from `weightBound w` on `H`. -/
theorem weightBound_sub_le_valK_liftIntegralAct (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (w w₀ : Fin 4 → ℤ)
    (hH : ∀ i j : Fin 6, (weightBound w i j : WithTop ℤ) ≤
      valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)))
    (hD : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀)))) :
    ∀ i j : Fin 6, (weightBound (w - w₀) i j : WithTop ℤ) ≤
      valK 𝒪 (algebraMap 𝒪 K (coeffUpper
        (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀)) hD) i j)) := by
  intro i j
  let L := liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀)) hD
  have hnonneg : 0 ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper L i j)) := valK_algebraMap_nonneg 𝒪 _
  have hval : valK 𝒪 (algebraMap 𝒪 K (coeffUpper L i j)) =
      (((pairWeight w₀ i + pairWeight w₀ j - ∑ a : Fin 4, w₀ a : ℤ) : ℤ) : WithTop ℤ) +
        valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) := by
    rw [← coeffUpper_mapQuad (algebraMap 𝒪 K) L, mapQuad_algebraMap_liftIntegralAct]
    exact coeffUpper_quadPGLAct_diagPi_valK 𝒪 hπ H w₀ i j
  rw [weightBound_def]
  rcases le_total (weightExp (w - w₀) i j) 0 with hle0 | hge0
  · rw [max_eq_right hle0, WithTop.coe_zero]
    exact hnonneg
  · rw [max_eq_left hge0, hval]
    have hwe : (weightExp w i j : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) :=
      le_trans (WithTop.coe_le_coe.mpr (le_max_left _ _)) (hH i j)
    have hadd := add_le_add_right hwe
      (((pairWeight w₀ i + pairWeight w₀ j - ∑ a : Fin 4, w₀ a : ℤ) : ℤ) : WithTop ℤ)
    rw [add_comm] at hadd
    refine le_trans ?_ hadd
    rw [← WithTop.coe_add, WithTop.coe_le_coe, weightExp_sub, weightExp_def w₀ i j]
    omega

/-- Weight-dominance shift: if `CaseTableHyp c H` and `WeightDominates (caseWeights8 c - w₀)
(caseWeights8 c')`, then `liftIntegralAct 𝒪 H (mk (diagPi w₀)) hD` satisfies `CaseTableHyp c'`. -/
theorem caseTableHyp_liftIntegralAct_of_weightDominates (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {c c' : Fin 8} (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (w₀ : Fin 4 → ℤ) (hH : CaseTableHyp 𝒪 (K := K) c H)
    (hD : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀))))
    (hdom : WeightDominates (caseWeights8 c - w₀) (caseWeights8 c')) :
    CaseTableHyp 𝒪 (K := K) c'
      (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀)) hD) := by
  intro i j
  rw [← weightBound_caseWeights8]
  exact le_trans (WithTop.coe_le_coe.mpr (hdom i j))
    (weightBound_sub_le_valK_liftIntegralAct 𝒪 hπ H (caseWeights8 c) w₀
      (fun a b ↦ by simpa [weightBound_caseWeights8] using hH a b) hD i j)

private theorem diagPi_mul_permGL_pgl_eq (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K]
    [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) (w₁ w₂ : Fin 4 → ℤ)
    (σ : Equiv.Perm (Fin 4)) (k : ℤ) (hσ : ∀ i, w₁ (σ i) + k = w₂ i) :
    Matrix.ProjGenLinGroup.mk (diagPi 𝒪 (K := K) π hπ w₁ * permGL K σ) =
      Matrix.ProjGenLinGroup.mk (permGL K σ * diagPi 𝒪 (K := K) π hπ w₂) := by
  have hpi : algebraMap 𝒪 K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ
  let sc : Kˣ := Units.mk0 ((algebraMap 𝒪 K π) ^ k) (zpow_ne_zero k hpi)
  have hmat : diagPi 𝒪 (K := K) π hπ w₁ * permGL K σ * Matrix.GeneralLinearGroup.scalar (Fin 4) sc =
      permGL K σ * diagPi 𝒪 (K := K) π hπ w₂ := by
    apply Units.ext; ext i j
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, coe_diagPi,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply, sc,
      Units.val_mk0, coe_permGL_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = σ j
    · subst hij
      simp only [↓reduceIte, ← hσ j, zpow_add₀ hpi]
      ring
    · simp [hij]
  have hmk := congrArg Matrix.ProjGenLinGroup.mk hmat
  simpa only [map_mul Matrix.ProjGenLinGroup.mk, Matrix.ProjGenLinGroup.mk_scalar, mul_one]
    using hmk

/-- Weight-equivalence shift (`WeightEquiv (caseWeights8 c - w₀) (caseWeights8 c')`): after
conjugating `liftIntegralAct` by `permGL 𝒪 σ`, the form satisfies `CaseTableHyp c'`. -/
theorem caseTableHyp_permGL_liftIntegralAct_of_weightEquiv (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {c c' : Fin 8} (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (w₀ : Fin 4 → ℤ) (hH : CaseTableHyp 𝒪 (K := K) c H)
    (hD : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀))))
    (σ : Equiv.Perm (Fin 4)) (k : ℤ)
    (hσ : ∀ i, (caseWeights8 c - w₀) (σ i) + k = caseWeights8 c' i) :
    CaseTableHyp 𝒪 (K := K) c' (quadGLOAct
      (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀)) hD)
      (permGL 𝒪 σ)) := by
  let L := liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀)) hD
  have hLpos : 0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) L)
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero (caseWeights8 c - w₀)))) := by
    rw [quadPGLAct_mk, valQuad_diagPi_pos_iff_weightBound 𝒪 K hπ]
    exact weightBound_sub_le_valK_liftIntegralAct 𝒪 hπ H (caseWeights8 c) w₀
      (fun a b ↦ by simpa [weightBound_caseWeights8] using hH a b) hD
  rw [caseTableHyp_iff_valQuad_diagPi_pos 𝒪 hπ, mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul,
    map_permGL, ← map_mul Matrix.ProjGenLinGroup.mk,
    ← diagPi_mul_permGL_pgl_eq 𝒪 π hπ.ne_zero (caseWeights8 c - w₀) (caseWeights8 c') σ k hσ,
    map_mul Matrix.ProjGenLinGroup.mk, ← map_permGL (algebraMap 𝒪 K) σ,
    valQuad_quadPGLAct_mul_glO]
  exact hLpos

/-- Dual weight-equivalence shift (`WeightEquiv (caseWeights8 c - w₀) (-caseWeights8 c')`):
after conjugating `liftIntegralAct` by `permGL 𝒪 σ` and taking `dualQuad`, the form satisfies
`CaseTableHyp c'`. -/
theorem caseTableHyp_dual_permGL_liftIntegralAct_of_weightEquiv (𝒪 : Type*) [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] {π : 𝒪} (hπ : Irreducible π) {c c' : Fin 8}
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (w₀ : Fin 4 → ℤ) (hH : CaseTableHyp 𝒪 (K := K) c H)
    (hD : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀))))
    (σ : Equiv.Perm (Fin 4)) (k : ℤ)
    (hσ : ∀ i, (caseWeights8 c - w₀) (σ i) + k = -(caseWeights8 c' i)) :
    CaseTableHyp 𝒪 (K := K) c' (dualQuad (quadGLOAct
      (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀)) hD)
      (permGL 𝒪 σ))) := by
  let L := liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀)) hD
  have hLpos : 0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) L)
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero (caseWeights8 c - w₀)))) := by
    rw [quadPGLAct_mk, valQuad_diagPi_pos_iff_weightBound 𝒪 K hπ]
    exact weightBound_sub_le_valK_liftIntegralAct 𝒪 hπ H (caseWeights8 c) w₀
      (fun a b ↦ by simpa [weightBound_caseWeights8] using hH a b) hD
  have hDinv : glInvTranspose (diagPi 𝒪 (K := K) π hπ.ne_zero (caseWeights8 c')) =
      diagPi 𝒪 (K := K) π hπ.ne_zero (-(caseWeights8 c')) := by
    apply Units.ext
    rw [coe_glInvTranspose, coe_diagPi]
    have hpi := (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ.ne_zero
    have hinv : ((diagPi 𝒪 (K := K) π hπ.ne_zero (caseWeights8 c'))⁻¹ : GL (Fin 4) K) =
        diagPi 𝒪 (K := K) π hπ.ne_zero (-(caseWeights8 c')) := by
      apply inv_eq_of_mul_eq_one_right; apply Units.ext
      rw [Matrix.GeneralLinearGroup.coe_mul, coe_diagPi, coe_diagPi, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply, ↓reduceIte, Pi.neg_apply, zpow_neg,
          Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
        exact mul_inv_cancel₀ (zpow_ne_zero _ hpi)
      · simp [hij]
    rw [hinv, coe_diagPi, Matrix.diagonal_transpose]
  rw [caseTableHyp_iff_valQuad_diagPi_pos 𝒪 hπ, mapQuad_dualQuad, mapQuad_algebraMap_quadGLOAct]
  rw [← pglInvTranspose_pglInvTranspose
    (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 (K := K) π hπ.ne_zero (caseWeights8 c'))),
    ← dualQuad_quadPGLAct, valQuad_dualQuad, pglInvTranspose_mk, hDinv, quadPGLAct_mul,
    map_permGL, ← map_mul Matrix.ProjGenLinGroup.mk,
    ← diagPi_mul_permGL_pgl_eq 𝒪 π hπ.ne_zero (caseWeights8 c - w₀) (-(caseWeights8 c')) σ k hσ,
    map_mul Matrix.ProjGenLinGroup.mk, ← map_permGL (algebraMap 𝒪 K) σ,
    valQuad_quadPGLAct_mul_glO]
  exact hLpos

end WeightShifts

/-! ### 4. Right-Coset Glue for `MainAlgIter`, `GL_2`/`GL_3` Lifting, and Matrix Helpers -/

section AlgorithmGlueAndMatrices

/-- Any `P ∈ toTrySet W` witnessing branch `b` agrees with a fixed `IsToTryTrans` representative
`(U₀, P₀)` up to right multiplication by `GL_4(𝒪)`, so `liftIntegralAct` at `P` and `mk P₀`
have equivalent `MainAlgIter` outcomes. -/
theorem mainAlgIter_liftIntegralAct_of_isToTryTrans (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (n : ℕ) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    {W : Submodule (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪)}
    {b : ToTryBranch} {U₀ U : GL (Fin 4) 𝒪} {P₀ Pgl : GL (Fin 4) K}
    (h0 : IsToTryTrans 𝒪 π hπ.ne_zero W b U₀ P₀)
    (h1 : IsToTryTrans 𝒪 π hπ.ne_zero W b U Pgl)
    (hP0 : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) (Matrix.ProjGenLinGroup.mk P₀)))
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) (Matrix.ProjGenLinGroup.mk Pgl))) :
    MainAlgIter 𝒪 (K := K) π hπ n (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk Pgl) hP) ↔
      MainAlgIter 𝒪 (K := K) π hπ n (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk P₀) hP0) := by
  obtain ⟨Q, hQ⟩ := isToTryTrans_right_coset_unique 𝒪 hπ h0 h1
  have hmk : Matrix.ProjGenLinGroup.mk Pgl =
      Matrix.ProjGenLinGroup.mk P₀ *
        Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
    rw [hQ, map_mul Matrix.ProjGenLinGroup.mk]
  have hP0Q : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk P₀ *
        Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q))) := by
    rwa [← hmk]
  have hlft : liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk Pgl) hP =
      quadGLOAct (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk P₀) hP0) Q := by
    rw [← liftIntegralAct_mul_glO 𝒪 H (Matrix.ProjGenLinGroup.mk P₀) Q hP0 hP0Q,
      liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, hmk]
  rw [hlft, mainAlgIter_quadGLOAct_iff]

/-- If `P ∈ toTrySet (orthoG (LinearMap.ker ℓ))`, then `P` is a right `GL_4(𝒪)`-multiple of a
fixed `U₀ * op2Mat` representative sending `ker ℓ` to `spanFin6 {0, 1, 2, 3, 4}`. -/
theorem mainAlgIter_liftIntegralAct_of_step4 (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) (n : ℕ) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    {ℓ : (Fin 6 → IsLocalRing.ResidueField 𝒪) →ₗ[IsLocalRing.ResidueField 𝒪]
      IsLocalRing.ResidueField 𝒪}
    (U₀ : GL (Fin 4) 𝒪)
    (hU₀ : (LinearMap.ker ℓ).comap
        (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U₀).1).mulVecLin =
      spanFin6 {0, 1, 2, 3, 4})
    {P : Matrix.ProjGenLinGroup (Fin 4) K}
    (hPmem : P ∈ toTrySet 𝒪 (K := K) π hπ.ne_zero (orthoG (LinearMap.ker ℓ)))
    (hP0 : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U₀ *
        op2Mat 𝒪 π hπ.ne_zero))))
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) :
    MainAlgIter 𝒪 (K := K) π hπ n (liftIntegralAct 𝒪 H P hP) ↔
      MainAlgIter 𝒪 (K := K) π hπ n (liftIntegralAct 𝒪 H
        (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U₀ *
          op2Mat 𝒪 π hπ.ne_zero)) hP0) := by
  let U₀_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U₀
  have hortho : (orthoG (LinearMap.ker ℓ)).comap (wedge2 U₀_bar.1).mulVecLin =
      Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1} := by
    rw [comap_wedge2_eq_map_inv, ← orthoG_map_wedge2, ← comap_wedge2_eq_map_inv, hU₀,
      orthoG_span04]
  have hdim1 : Module.finrank (IsLocalRing.ResidueField 𝒪) (orthoG (LinearMap.ker ℓ)) = 1 := by
    rw [← finrank_map_wedge2 (orthoG (LinearMap.ker ℓ)) U₀_bar⁻¹,
      ← comap_wedge2_eq_map_inv, hortho, finrank_span_singleton (by simp)]
  have htr0 : IsToTryTrans 𝒪 π hπ.ne_zero (orthoG (LinearMap.ker ℓ)) .op2 U₀
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U₀ * op2Mat 𝒪 π hπ.ne_zero) := by
    rw [isToTryTrans_def, toTryOpMat_op2]
    exact ⟨rfl, Or.inl ⟨hdim1, rfl, hortho⟩⟩
  rw [mem_toTrySet_iff] at hPmem
  obtain ⟨b, U, Pgl, rfl, htr⟩ := hPmem
  have hb : b = .op2 := by
    rw [isToTryTrans_def] at htr
    rcases htr.2 with ⟨_, rfl, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩
    · rfl
    · omega
    · omega
  subst hb
  exact mainAlgIter_liftIntegralAct_of_isToTryTrans 𝒪 hπ n H htr0 htr hP0 hP

end AlgorithmGlueAndMatrices

end Papers.arxiv_2309_06220
