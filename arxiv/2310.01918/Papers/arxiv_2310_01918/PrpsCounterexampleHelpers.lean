module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import Papers.arxiv_2310_01918.Counterexamples

import all Papers.arxiv_2310_01918.Model
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Shared PRPS Averaging, Row-Gram Concentration, and Noise Conditioning Helpers

Provides reusable building blocks for the PRPS stochastic counterexamples in
`PrpsWCond1Counterexample.lean` and `PrpsHm0Counterexample.lean`:

1. `disjointPairAa`: averaging disjoint pairs of non-replicated assays (`b₁ = 2, b₂ = 1`),
   preserving `(eq:Aa_equ)` and bounding `‖firstRows (prpsStack A_a ε_0)‖ = O_P(√(m_r + n))`.
2. `rowGram_sub_diag_wp`: second-moment Frobenius concentration `‖Z Zᵀ - c • diag d‖ = o_P(c)`
   for independent zero-mean finite-fourth-moment entries when `r^2 / c → 0`.
3. `posDef_xi_rc_and_conj_bound_rademacher` and `hadd_cond_rademacher`: almost-asymptotic
   positive definiteness of `ξ_rc ξ_rcᵀ`, inverse square-root bounds, and verification of
   Condition `(17)` (`eq:add_cond`) for Rademacher PRPS models.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

private lemma onesCol_eq (m : ℕ) : onesCol m = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl
private lemma negCtrl_eq {m n nc : ℕ} (hnc : nc ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    negControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩ := rfl
private lemma nonCtrl_eq {m n nc : ℕ} (hnc : nc ≤ n) (Y : Matrix (Fin m) (Fin n) ℝ) :
    nonControlSubmatrix hnc Y = Matrix.of fun i j ↦ Y i ⟨nc + j.1, by omega⟩ := rfl
private lemma abs_le_one_of_sq_le_one {x : ℝ} (h : x ^ 2 ≤ 1) : |x| ≤ 1 :=
  abs_le.mpr ⟨by nlinarith, by nlinarith⟩

section DeterministicMatrixHelpers

/-- For any positive semidefinite real matrix `A`, `‖A‖ ≤ A.trace`. -/
theorem posSemidef_l2_opNorm_le_trace {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) : ‖A‖ ≤ A.trace := by
  by_cases hm : 0 < m
  · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let i₀ : Fin (Fintype.card (Fin m)) := ⟨0, Fintype.card_pos⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    rw [hA.l2_opNorm_eq_maxEigenvalue, Matrix.IsHermitian.maxEigenvalue_def,
      hA.isHermitian.trace_eq_sum_eigenvalues, ← hA.isHermitian.eigenvalues_apply_equivOfCardEq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Finset.single_le_sum (fun j _ ↦
      (hA.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA).trans
        (hA.isHermitian.minEigenvalue_le_eigenvalues j)) (Finset.mem_univ (e i₀))
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    have hA0 : A = 0 := Subsingleton.elim _ _
    simp [hA0]

/-- Pointwise bounds on the orthogonal projection matrix `P = Aᵀ (A Aᵀ)⁻¹ A` (which vanishes
whenever `A Aᵀ` is singular): `P.PosSemidef`, `(1 - P).PosSemidef`, `0 ≤ P j j ≤ 1`,
`|P j₁ j₂| ≤ 1`, and `P.trace ≤ k`. -/
theorem projMat_pointwise_bounds {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    let P := Aᵀ * (A * Aᵀ)⁻¹ * A
    P.PosSemidef ∧ (1 - P).PosSemidef ∧ (∀ j, 0 ≤ P j j ∧ P j j ≤ 1) ∧
      (∀ j₁ j₂, |P j₁ j₂| ≤ 1) ∧ P.trace ≤ (k : ℝ) := by
  intro P
  by_cases hunit : IsUnit (A * Aᵀ).det
  · have hG_symm : (A * Aᵀ)ᵀ = A * Aᵀ := by simp
    have hGi_symm : ((A * Aᵀ)⁻¹)ᵀ = (A * Aᵀ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hG_symm]
    have hP_symm : Pᵀ = P := by
      simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, hGi_symm, Matrix.mul_assoc]
    have hP_idem : P * P = P := by
      calc P * P
          = Aᵀ * ((A * Aᵀ)⁻¹ * ((A * Aᵀ) * (A * Aᵀ)⁻¹)) * A := by
            simp only [P, Matrix.mul_assoc]
        _ = P := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
    obtain ⟨hP_psd, hQ_psd, _, _⟩ := isSymm_idempotent_posSemidef_and_norm_le_one hP_symm hP_idem
    have hdiag : ∀ j : Fin n, 0 ≤ P j j ∧ P j j ≤ 1 := fun j ↦ by
      have h1 : 0 ≤ (Pi.single j (1 : ℝ)) ⬝ᵥ P *ᵥ Pi.single j (1 : ℝ) := by
        simpa [star_trivial] using hP_psd.dotProduct_mulVec_nonneg (Pi.single j (1 : ℝ))
      have h2 : 0 ≤ (Pi.single j (1 : ℝ)) ⬝ᵥ (1 - P) *ᵥ Pi.single j (1 : ℝ) := by
        simpa [star_trivial] using hQ_psd.dotProduct_mulVec_nonneg (Pi.single j (1 : ℝ))
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, mul_ite, mul_one, mul_zero] at h1 h2
      exact ⟨h1, by linarith⟩
    have hentry : ∀ j₁ j₂ : Fin n, |P j₁ j₂| ≤ 1 := fun j₁ j₂ ↦ by
      have hPPt : P = P * Pᵀ := by rw [hP_symm, hP_idem]
      have hsq : (P j₁ j₂) ^ 2 ≤ P j₁ j₁ := by
        have hsum : P j₁ j₂ * Pᵀ j₂ j₁ ≤ ∑ r : Fin n, P j₁ r * Pᵀ r j₁ :=
          Finset.single_le_sum (f := fun r : Fin n ↦ P j₁ r * Pᵀ r j₁)
            (fun r _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg (P j₁ r))
            (Finset.mem_univ j₂)
        rw [Matrix.transpose_apply, ← sq, ← Matrix.mul_apply, ← hPPt] at hsum
        exact hsum
      exact abs_le_one_of_sq_le_one (hsq.trans (hdiag j₁).2)
    have htr : P.trace ≤ (k : ℝ) := by
      have heq : P.trace = ((A * Aᵀ)⁻¹ * (A * Aᵀ)).trace := by
        calc P.trace = (Aᵀ * ((A * Aᵀ)⁻¹ * A)).trace := by simp only [P, Matrix.mul_assoc]
          _ = (((A * Aᵀ)⁻¹ * A) * Aᵀ).trace := Matrix.trace_mul_comm _ _
          _ = ((A * Aᵀ)⁻¹ * (A * Aᵀ)).trace := by simp only [Matrix.mul_assoc]
      rw [heq, Matrix.nonsing_inv_mul _ hunit, Matrix.trace_one, Fintype.card_fin]
    exact ⟨hP_psd, hQ_psd, hdiag, hentry, htr⟩
  · have hinv0 : (A * Aᵀ)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hunit
    have hP0 : P = 0 := by simp [P, hinv0]
    rw [hP0, sub_zero]
    exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.one, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun _ _ ↦ by simp, by simp⟩

/-- Any valid mapping matrix `M : Fin m × Fin s` satisfies `M * onesCol s = onesCol m`. -/
theorem isMappingMatrix_mul_onesCol {m s : ℕ} {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) : M * onesCol s = onesCol m := by
  rcases hM with ⟨a, _, hM_eq⟩
  ext i j
  simp [Matrix.mul_apply, onesCol_eq, hM_eq]

end DeterministicMatrixHelpers

section DisjointPairAaHelpers

/-- PRPS averaging matrix `A_a : Fin m_pa × Fin (m_rr + s_nr)` taking disjoint pairs of
non-replicated rows `m_rr + 2*g` and `m_rr + 2*g + 1`. -/
noncomputable def disjointPairAa (m_pa m_rr s_nr : ℕ) :
    Matrix (Fin m_pa) (Fin (m_rr + s_nr)) ℝ :=
  Matrix.of fun g i ↦
    if i.1 = m_rr + 2 * g.1 ∨ i.1 = m_rr + (2 * g.1 + 1) then (1 / 2 : ℝ) else 0

@[simp] theorem disjointPairAa_apply (m_pa m_rr s_nr : ℕ) (g : Fin m_pa)
    (i : Fin (m_rr + s_nr)) :
    disjointPairAa m_pa m_rr s_nr g i =
      if i.1 = m_rr + 2 * g.1 ∨ i.1 = m_rr + (2 * g.1 + 1) then (1 / 2 : ℝ) else 0 := by
  unfold disjointPairAa; rfl

/-- When `2 * m_pa ≤ s_nr`, `disjointPairAa m_pa m_rr s_nr` is an `IsAveragingMatrix 2 1`. -/
theorem isAveragingMatrix_disjointPairAa {m_pa m_rr s_nr : ℕ} (hle : 2 * m_pa ≤ s_nr) :
    IsAveragingMatrix 2 1 (disjointPairAa m_pa m_rr s_nr) := by
  rw [isAveragingMatrix_def]
  let S : Fin m_pa → Finset (Fin (m_rr + s_nr)) := fun g ↦
    {⟨m_rr + 2 * g.1, by omega⟩, ⟨m_rr + (2 * g.1 + 1), by omega⟩}
  have hcard : ∀ g, (S g).card = 2 := fun g ↦ by
    refine Finset.card_pair ?_
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv; omega
  refine ⟨S, fun g ↦ ⟨(hcard g).ge, (hcard g).le⟩, fun i ↦ ?_, fun g i ↦ ?_⟩
  · by_cases hi : m_rr ≤ i.1 ∧ (i.1 - m_rr) / 2 < m_pa
    · let g₀ : Fin m_pa := ⟨(i.1 - m_rr) / 2, hi.2⟩
      have hsub : (Finset.univ.filter fun g : Fin m_pa ↦ i ∈ S g) ⊆ {g₀} := fun g hg ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
          Finset.mem_singleton] at hg
        simp only [Finset.mem_singleton]
        rcases hg with heq | heq <;>
          (have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by dsimp [g₀]; omega))
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hempty : (Finset.univ.filter fun g : Fin m_pa ↦ i ∈ S g) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro g _ hg
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with heq | heq <;>
          (have hv := congrArg Fin.val heq; dsimp at hv; apply hi; constructor <;> omega)
      simp [hempty]
  · rw [disjointPairAa_apply, hcard g]
    have hmem : i ∈ S g ↔ i.1 = m_rr + 2 * g.1 ∨ i.1 = m_rr + (2 * g.1 + 1) := by
      simp [S, Fin.ext_iff]
    simp only [hmem]; split_ifs <;> norm_num

/-- `disjointPairAa` satisfies `(eq:Aa_equ)` for `X_0 = onesCol (s_rr + s_nr)` and
`X_pr = onesCol s_pr` under any mapping matrices `M_pr` and `M_rr`. -/
theorem disjointPairAa_mul_prpsM0_onesCol {m_pa m_rr s_pr s_rr s_nr : ℕ}
    (hle : 2 * m_pa ≤ s_nr) {M_pr : Matrix (Fin m_pa) (Fin s_pr) ℝ}
    {M_rr : Matrix (Fin m_rr) (Fin s_rr) ℝ} (hM_pr : IsMappingMatrix M_pr)
    (hM_rr : IsMappingMatrix M_rr) :
    disjointPairAa m_pa m_rr s_nr *
        (prpsM0 M_rr s_nr * onesCol (s_rr + s_nr)) = M_pr * onesCol s_pr := by
  rw [isMappingMatrix_mul_onesCol (isMappingMatrix_prpsM0 hM_rr),
    (isAveragingMatrix_disjointPairAa hle).mul_onesCol, isMappingMatrix_mul_onesCol hM_pr]

/-- Entrywise formula for `firstRows (prpsStack (disjointPairAa m_pa m_rr s_nr) Z)`. -/
theorem firstRows_prpsStack_disjointPairAa_apply {m_pa m_rr s_nr n : ℕ} (hle : 2 * m_pa ≤ s_nr)
    (Z : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) (i : Fin (m_pa + m_rr)) (j : Fin n) :
    firstRows (prpsStack (disjointPairAa m_pa m_rr s_nr) Z) i j =
      if h : i.1 < m_pa then
        (1 / 2 : ℝ) * (Z ⟨m_rr + 2 * i.1, by omega⟩ j +
          Z ⟨m_rr + (2 * i.1 + 1), by omega⟩ j)
      else Z ⟨i.1 - m_pa, by omega⟩ j := by
  rw [firstRows_def, prpsStack_def, Matrix.submatrix_apply, id_eq, prpsAssocRow_apply,
    stackRows_def, Matrix.submatrix_apply, id_eq]
  rcases finSumFinEquiv.surjective (Fin.cast (Nat.add_assoc m_pa m_rr s_nr)
      (Fin.castAdd s_nr i)) with ⟨r | r, hr⟩
  · have hcast : (Fin.cast (Nat.add_assoc m_pa m_rr s_nr) (Fin.castAdd s_nr i)).1 = i.1 := rfl
    have hr1 : r.1 = i.1 := by
      have := congrArg Fin.val hr
      simpa [finSumFinEquiv_apply_left, hcast] using this
    have hi : i.1 < m_pa := hr1 ▸ r.2
    simp only [hi, ↓reduceDIte]
    rw [finSumFinEquiv.symm_apply_eq.mpr hr.symm, Matrix.fromRows_apply_inl, Matrix.mul_apply]
    let k0 : Fin (m_rr + s_nr) := ⟨m_rr + 2 * r.1, by omega⟩
    let k1 : Fin (m_rr + s_nr) := ⟨m_rr + (2 * r.1 + 1), by omega⟩
    have hne : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
    have hterm : ∀ k : Fin (m_rr + s_nr),
        disjointPairAa m_pa m_rr s_nr r k * Z k j =
          if k = k0 ∨ k = k1 then (1 / 2 : ℝ) * Z k j else 0 := fun k ↦ by
      rw [disjointPairAa_apply]
      have heq : (k.1 = m_rr + 2 * r.1 ∨ k.1 = m_rr + (2 * r.1 + 1)) ↔ k = k0 ∨ k = k1 := by
        simp [k0, k1, Fin.ext_iff]
      simp only [heq]; split_ifs <;> ring
    simp_rw [hterm, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun k : Fin (m_rr + s_nr) ↦ k = k0 ∨ k = k1) = {k0, k1} := by
      ext k; simp
    rw [hfilt, Finset.sum_pair hne]
    have h0' : k0 = ⟨m_rr + 2 * i.1, by omega⟩ := Fin.ext (by dsimp [k0]; omega)
    have h1' : k1 = ⟨m_rr + (2 * i.1 + 1), by omega⟩ := Fin.ext (by dsimp [k1]; omega)
    rw [h0', h1', ← mul_add]
  · have hcast : (Fin.cast (Nat.add_assoc m_pa m_rr s_nr) (Fin.castAdd s_nr i)).1 = i.1 := rfl
    have hr1 : m_pa + r.1 = i.1 := by
      have := congrArg Fin.val hr
      simpa [finSumFinEquiv_apply_right, hcast] using this
    have hnot : ¬ i.1 < m_pa := by omega
    simp only [hnot, ↓reduceDIte]
    rw [finSumFinEquiv.symm_apply_eq.mpr hr.symm, Matrix.fromRows_apply_inr]
    have hsub : r = ⟨i.1 - m_pa, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hsub]

/-- Stack-row decomposition of `firstRows (prpsStack (disjointPairAa m_pa m_rr s_nr) Z)`
as `stackRows ((1/2) • (Z_even + Z_odd)) Z_rr`. -/
theorem firstRows_prpsStack_disjointPairAa_eq_stackRows {m_pa m_rr s_nr n : ℕ}
    (hle : 2 * m_pa ≤ s_nr) (Z : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) :
    let r_even : Fin m_pa → Fin (m_rr + s_nr) := fun g ↦ ⟨m_rr + 2 * g.1, by omega⟩
    let r_odd : Fin m_pa → Fin (m_rr + s_nr) := fun g ↦ ⟨m_rr + (2 * g.1 + 1), by omega⟩
    let r_rr : Fin m_rr → Fin (m_rr + s_nr) := fun i ↦ ⟨i.1, by omega⟩
    firstRows (prpsStack (disjointPairAa m_pa m_rr s_nr) Z) =
      stackRows ((1 / 2 : ℝ) • (Z.submatrix r_even id + Z.submatrix r_odd id))
        (Z.submatrix r_rr id) := by
  intro r_even r_odd r_rr
  ext i j
  rw [firstRows_prpsStack_disjointPairAa_apply hle]
  obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective i
  · have hr : (finSumFinEquiv (Sum.inl r) : Fin (m_pa + m_rr)).1 < m_pa := by
      simp [finSumFinEquiv_apply_left]
    simp only [hr, ↓reduceDIte]
    rw [stackRows_def, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromRows_apply_inl,
      id_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      id_eq, smul_eq_mul]
    have hev : (⟨m_rr + 2 * (finSumFinEquiv (Sum.inl r) : Fin (m_pa + m_rr)).1,
        by omega⟩ : Fin (m_rr + s_nr)) = r_even r := by
      ext; simp [r_even, finSumFinEquiv_apply_left]
    have hod : (⟨m_rr + (2 * (finSumFinEquiv (Sum.inl r) : Fin (m_pa + m_rr)).1 + 1),
        by omega⟩ : Fin (m_rr + s_nr)) = r_odd r := by
      ext; simp [r_odd, finSumFinEquiv_apply_left]
    rw [hev, hod]
  · have hr : ¬ (finSumFinEquiv (Sum.inr r) : Fin (m_pa + m_rr)).1 < m_pa := by
      simp [finSumFinEquiv_apply_right]
    simp only [hr, ↓reduceDIte]
    rw [stackRows_def, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromRows_apply_inr,
      id_eq, Matrix.submatrix_apply, id_eq]
    have hrr : (⟨(finSumFinEquiv (Sum.inr r) : Fin (m_pa + m_rr)).1 - m_pa,
        by omega⟩ : Fin (m_rr + s_nr)) = r_rr r := by
      ext; simp [r_rr, finSumFinEquiv_apply_right]
    rw [hrr]

/-- For Rademacher `ε_0` on slice `ε_idx`, the replicated PRPS noise block
`firstRows (prpsStack (disjointPairAa ...) ε_0)` satisfies `‖ε_r‖ = O_P(√(m_pa + m_rr + n))`
uniformly in `s_nr ≥ 2 * m_pa`. -/
theorem opNorm_disjointPairAa_rademacher_isBigO (ε_idx : ℕ) (m_pa m_rr s_nr n : ℕ → ℕ)
    (hle : ∀ q, 2 * m_pa q ≤ s_nr q) :
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖firstRows (prpsStack (disjointPairAa (m_pa q) (m_rr q) (s_nr q))
        (rademacherMatrixSlice ε_idx (m_rr q + s_nr q) (n q) ω))‖)
      (fun q ↦ Real.sqrt (m_pa q + m_rr q + n q : ℝ)) := by
  let ε₀ := fun q ω ↦ rademacherMatrixSlice ε_idx (m_rr q + s_nr q) (n q) ω
  let r_even : ∀ q, Fin (m_pa q) → Fin (m_rr q + s_nr q) :=
    fun q g ↦ ⟨m_rr q + 2 * g.1, by have := hle q; omega⟩
  let r_odd : ∀ q, Fin (m_pa q) → Fin (m_rr q + s_nr q) :=
    fun q g ↦ ⟨m_rr q + (2 * g.1 + 1), by have := hle q; omega⟩
  let r_rr : ∀ q, Fin (m_rr q) → Fin (m_rr q + s_nr q) :=
    fun q i ↦ ⟨i.1, by omega⟩
  let E_even := fun q ω ↦ (ε₀ q ω).submatrix (r_even q) id
  let E_odd := fun q ω ↦ (ε₀ q ω).submatrix (r_odd q) id
  let E_rr := fun q ω ↦ (ε₀ q ω).submatrix (r_rr q) id
  have hEven_iid : ∀ q, IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (E_even q) :=
    fun q ↦ (rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries ε_idx _ _).submatrix_rows
      fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [r_even] at hv; omega)
  have hOdd_iid : ∀ q, IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (E_odd q) :=
    fun q ↦ (rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries ε_idx _ _).submatrix_rows
      fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [r_odd] at hv; omega)
  have hRr_iid : ∀ q, IsIIDZeroMeanFourthMomentEntries rademacherArrayMeasure (E_rr q) :=
    fun q ↦ (rademacherMatrixSlice_isIIDZeroMeanFourthMomentEntries ε_idx _ _).submatrix_rows
      fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [r_rr] at hv; omega)
  have hEven_id : ∀ q (i : Fin (m_pa q)) (j : Fin (n q)),
      IdentDistrib (fun ω ↦ E_even q ω i j) id
        rademacherArrayMeasure TauCeti.Probability.rademacherMeasure := fun q i j ↦
    identDistrib_rademacherMatrixSlice_entry ε_idx (m_rr q + s_nr q) (n q) (r_even q i) j
  have hOdd_id : ∀ q (i : Fin (m_pa q)) (j : Fin (n q)),
      IdentDistrib (fun ω ↦ E_odd q ω i j) id
        rademacherArrayMeasure TauCeti.Probability.rademacherMeasure := fun q i j ↦
    identDistrib_rademacherMatrixSlice_entry ε_idx (m_rr q + s_nr q) (n q) (r_odd q i) j
  have hRr_id : ∀ q (i : Fin (m_rr q)) (j : Fin (n q)),
      IdentDistrib (fun ω ↦ E_rr q ω i j) id
        rademacherArrayMeasure TauCeti.Probability.rademacherMeasure := fun q i j ↦
    identDistrib_rademacherMatrixSlice_entry ε_idx (m_rr q + s_nr q) (n q) (r_rr q i) j
  have hEven_O := (l2_opNorm_iid_isBigOInProb_sqrt_add (μ := fun _ ↦ rademacherArrayMeasure)
    (l := atTop) (X₀ := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable
    TauCeti.Probability.integral_id_rademacherMeasure
    (TauCeti.Probability.integrable_pow_rademacherMeasure 4)
    (Eventually.of_forall hEven_iid) (Eventually.of_forall hEven_id)).mono (C := 1)
    (s := fun q ↦ Real.sqrt (m_pa q + m_rr q + n q : ℝ)) (Eventually.of_forall fun q ↦ by
      rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m_pa q + n q ≤ m_pa q + m_rr q + n q)))
  have hOdd_O := (l2_opNorm_iid_isBigOInProb_sqrt_add (μ := fun _ ↦ rademacherArrayMeasure)
    (l := atTop) (X₀ := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable
    TauCeti.Probability.integral_id_rademacherMeasure
    (TauCeti.Probability.integrable_pow_rademacherMeasure 4)
    (Eventually.of_forall hOdd_iid) (Eventually.of_forall hOdd_id)).mono (C := 1)
    (s := fun q ↦ Real.sqrt (m_pa q + m_rr q + n q : ℝ)) (Eventually.of_forall fun q ↦ by
      rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m_pa q + n q ≤ m_pa q + m_rr q + n q)))
  have hRr_O := (l2_opNorm_iid_isBigOInProb_sqrt_add (μ := fun _ ↦ rademacherArrayMeasure)
    (l := atTop) (X₀ := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable
    TauCeti.Probability.integral_id_rademacherMeasure
    (TauCeti.Probability.integrable_pow_rademacherMeasure 4)
    (Eventually.of_forall hRr_iid) (Eventually.of_forall hRr_id)).mono (C := 1)
    (s := fun q ↦ Real.sqrt (m_pa q + m_rr q + n q : ℝ)) (Eventually.of_forall fun q ↦ by
      rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m_rr q + n q ≤ m_pa q + m_rr q + n q)))
  refine ((hEven_O.add hOdd_O).smul (1 / 2 : ℝ) |>.add hRr_O).mono_le (C := 1)
    (Y := fun q ω ↦ ‖firstRows (prpsStack (disjointPairAa (m_pa q) (m_rr q) (s_nr q))
      (ε₀ q ω))‖)
    (Eventually.of_forall fun q ω ↦ ?_)
  rw [one_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)),
    firstRows_prpsStack_disjointPairAa_eq_stackRows (hle q)]
  refine (l2_opNorm_stackRows_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)

end DisjointPairAaHelpers

section RowGramConcentration

/-- Second-moment Frobenius concentration for `Z Zᵀ - c • diag d` under independent zero-mean
finite-fourth-moment entries when `r^2 / c → 0`: yields `‖Z Zᵀ - c • diag d‖ = o_P(c)` and
`(Z Zᵀ - ((d_min - δ) * c) • 1).PosSemidef` with probability tending to `1`. -/
theorem rowGram_sub_diag_wp {Ω : ℕ → Type*} [∀ q, MeasurableSpace (Ω q)]
    {μ : ∀ q, Measure (Ω q)} [∀ q, IsProbabilityMeasure (μ q)] {r c : ℕ → ℕ}
    {Z : ∀ q, Ω q → Matrix (Fin (r q)) (Fin (c q)) ℝ}
    {d : ∀ q, Fin (r q) → ℝ} {d_min M₄ : ℝ}
    (hZ_indep : ∀ q, iIndepFun (fun ij : Fin (r q) × Fin (c q) ↦ fun ω ↦ Z q ω ij.1 ij.2) (μ q))
    (hZ_meas : ∀ q i j, Measurable (fun ω ↦ Z q ω i j))
    (hZ_int4 : ∀ q i j, Integrable (fun ω ↦ (Z q ω i j) ^ 4) (μ q))
    (hZ_mean : ∀ q i j, ∫ ω, Z q ω i j ∂(μ q) = 0)
    (hZ_sq : ∀ q i j, ∫ ω, (Z q ω i j) ^ 2 ∂(μ q) = d q i)
    (hZ_4le : ∀ q i j, ∫ ω, (Z q ω i j) ^ 4 ∂(μ q) ≤ M₄)
    (hd_lb : ∀ q i, d_min ≤ d q i)
    (hrc : Tendsto (fun q ↦ (r q : ℝ) ^ 2 / (c q : ℝ)) atTop (𝓝 0))
    (hc_pos : ∀ᶠ q in atTop, 0 < c q) :
    IsLittleOInProb μ atTop
        (fun q ω ↦ ‖Z q ω * (Z q ω)ᵀ - (c q : ℝ) • Matrix.diagonal (d q)‖)
        (fun q ↦ (c q : ℝ)) ∧
      ∀ δ : ℝ, 0 < δ → WithProbTendstoOne μ atTop fun q ω ↦
        (Z q ω * (Z q ω)ᵀ -
          ((d_min - δ) * (c q : ℝ)) • (1 : Matrix (Fin (r q)) (Fin (r q)) ℝ)).PosSemidef := by
  let D : ∀ q, Ω q → Matrix (Fin (r q)) (Fin (r q)) ℝ :=
    fun q ω ↦ Z q ω * (Z q ω)ᵀ - (c q : ℝ) • Matrix.diagonal (d q)
  let g : ∀ q, Ω q → ℝ := fun q ω ↦ frobNormSq (D q ω)
  have hX_meas : ∀ q a b j, Measurable
      (fun ω ↦ Z q ω a j * Z q ω b j - if a = b then d q a else 0) := fun q a b j ↦
    ((hZ_meas q a j).mul (hZ_meas q b j)).sub measurable_const
  have hX_sq_int : ∀ q a b j, Integrable
      (fun ω ↦ (Z q ω a j * Z q ω b j - if a = b then d q a else 0) ^ 2) (μ q) :=
    fun q a b j ↦ by
      let c₀ : ℝ := if a = b then d q a else 0
      refine Integrable.mono' (((hZ_int4 q a j).add (hZ_int4 q b j)).add
          (integrable_const (2 * c₀ ^ 2)))
        ((hX_meas q a b j).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      have h1 : (Z q ω a j * Z q ω b j - c₀) ^ 2 ≤ 2 * ((Z q ω a j * Z q ω b j) ^ 2 + c₀ ^ 2) :=
        by nlinarith [sq_nonneg (Z q ω a j * Z q ω b j + c₀)]
      have h2 : 2 * (Z q ω a j * Z q ω b j) ^ 2 ≤ (Z q ω a j) ^ 4 + (Z q ω b j) ^ 4 := by
        have : (Z q ω a j * Z q ω b j) ^ 2 = (Z q ω a j) ^ 2 * (Z q ω b j) ^ 2 := by ring
        nlinarith [sq_nonneg ((Z q ω a j) ^ 2 - (Z q ω b j) ^ 2)]
      linarith
  have hX_prod_int : ∀ q a b j₁ j₂, Integrable
      (fun ω ↦ (Z q ω a j₁ * Z q ω b j₁ - if a = b then d q a else 0) *
        (Z q ω a j₂ * Z q ω b j₂ - if a = b then d q a else 0)) (μ q) :=
    fun q a b j₁ j₂ ↦ by
      refine Integrable.mono' (((hX_sq_int q a b j₁).add (hX_sq_int q a b j₂)).div_const 2)
        ((hX_meas q a b j₁).mul (hX_meas q a b j₂)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply, Pi.div_apply]
      nlinarith [sq_nonneg (|Z q ω a j₁ * Z q ω b j₁ - if a = b then d q a else 0| -
          |Z q ω a j₂ * Z q ω b j₂ - if a = b then d q a else 0|),
        sq_abs (Z q ω a j₁ * Z q ω b j₁ - if a = b then d q a else 0),
        sq_abs (Z q ω a j₂ * Z q ω b j₂ - if a = b then d q a else 0)]
  have hZ_int1 : ∀ q i j, Integrable (fun ω ↦ Z q ω i j) (μ q) := fun q i j ↦ by
    refine Integrable.mono' ((hZ_int4 q i j).add (integrable_const (1 : ℝ)))
      (hZ_meas q i j).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|Z q ω i j| - 1), sq_abs (Z q ω i j), sq_nonneg ((Z q ω i j) ^ 2 - 1)]
  have hZ_int2 : ∀ q i j, Integrable (fun ω ↦ (Z q ω i j) ^ 2) (μ q) := fun q i j ↦ by
    refine Integrable.mono' ((hZ_int4 q i j).add (integrable_const (1 : ℝ)))
      ((hZ_meas q i j).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((Z q ω i j) ^ 2 - 1)]
  have hD_sq_eq : ∀ q ω (a b : Fin (r q)), (D q ω a b) ^ 2 =
      ∑ j₁ : Fin (c q), ∑ j₂ : Fin (c q),
        (Z q ω a j₁ * Z q ω b j₁ - if a = b then d q a else 0) *
          (Z q ω a j₂ * Z q ω b j₂ - if a = b then d q a else 0) := fun q ω a b ↦ by
    have hcoord : D q ω a b = ∑ j : Fin (c q),
        (Z q ω a j * Z q ω b j - if a = b then d q a else 0) := by
      simp only [D, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hcoord, sq, Finset.sum_mul_sum]
  have hbigO : IsBigOInProb μ atTop (fun q ω ↦ ‖D q ω‖)
      (fun q ↦ (r q : ℝ) * Real.sqrt (c q : ℝ)) := by
    refine isBigOInProb_of_sq_le_integrable (g := g) (C := max M₄ 0)
      (Eventually.of_forall fun _ _ ↦ frobNormSq_nonneg _)
      (Eventually.of_forall fun q ω ↦ by
        exact (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_le_sqrt_frobNormSq _) 2).trans_eq
          (Real.sq_sqrt (frobNormSq_nonneg _)))
      (Eventually.of_forall fun q ↦ by
        simp_rw [g, frobNormSq_eq_sum_sq, hD_sq_eq]
        exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦
            hX_prod_int q a b j₁ j₂)
      (Eventually.of_forall fun q ↦ ?_)
    have hX_mean : ∀ a b j,
        ∫ ω, (Z q ω a j * Z q ω b j - if a = b then d q a else 0) ∂(μ q) = 0 := fun a b j ↦ by
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, ← sq]
        rw [integral_sub (hZ_int2 q a j) (integrable_const _), hZ_sq q a j, integral_const,
          probReal_univ, one_smul, sub_self]
      · simp only [hab, ↓reduceIte, sub_zero]
        have hne : (a, j) ≠ (b, j) := fun h ↦ hab (Prod.mk.inj h).1
        rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
            ((hZ_indep q).indepFun hne) (hZ_int1 q a j).aestronglyMeasurable
            (hZ_int1 q b j).aestronglyMeasurable, hZ_mean q a j, zero_mul]
    have hX_cross : ∀ a b j₁ j₂, j₁ ≠ j₂ →
        ∫ ω, (Z q ω a j₁ * Z q ω b j₁ - if a = b then d q a else 0) *
          (Z q ω a j₂ * Z q ω b j₂ - if a = b then d q a else 0) ∂(μ q) = 0 :=
      fun a b j₁ j₂ hne ↦ by
        let S₁ : Finset (Fin (r q) × Fin (c q)) := {(a, j₁), (b, j₁)}
        let S₂ : Finset (Fin (r q) × Fin (c q)) := {(a, j₂), (b, j₂)}
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
          simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
          rcases hp1 with rfl | rfl <;> rcases hp2 with heq | heq <;>
            exact hne (congrArg Prod.snd heq)
        have hind := (hZ_indep q).indepFun_finset S₁ S₂ hdisj fun p ↦ hZ_meas q p.1 p.2
        let φ₁ : (S₁ → ℝ) → ℝ := fun v ↦
          v ⟨(a, j₁), by simp [S₁]⟩ * v ⟨(b, j₁), by simp [S₁]⟩ - if a = b then d q a else 0
        let φ₂ : (S₂ → ℝ) → ℝ := fun v ↦
          v ⟨(a, j₂), by simp [S₂]⟩ * v ⟨(b, j₂), by simp [S₂]⟩ - if a = b then d q a else 0
        have hindX : IndepFun
            (fun ω ↦ Z q ω a j₁ * Z q ω b j₁ - if a = b then d q a else 0)
            (fun ω ↦ Z q ω a j₂ * Z q ω b j₂ - if a = b then d q a else 0) (μ q) :=
          hind.comp (φ := φ₁) (ψ := φ₂)
            (((measurable_pi_apply (⟨(a, j₁), by simp [S₁]⟩ : S₁)).mul
              (measurable_pi_apply (⟨(b, j₁), by simp [S₁]⟩ : S₁))).sub_const _)
            (((measurable_pi_apply (⟨(a, j₂), by simp [S₂]⟩ : S₂)).mul
              (measurable_pi_apply (⟨(b, j₂), by simp [S₂]⟩ : S₂))).sub_const _)
        rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hindX
            (hX_meas q a b j₁).aestronglyMeasurable (hX_meas q a b j₂).aestronglyMeasurable,
          hX_mean a b j₁, zero_mul]
    have hX_diag : ∀ a b j,
        ∫ ω, (Z q ω a j * Z q ω b j - if a = b then d q a else 0) ^ 2 ∂(μ q) ≤
          max M₄ 0 := fun a b j ↦ by
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, ← sq]
        have h12 : Integrable (fun ω ↦ (Z q ω a j) ^ 4 - 2 * d q a * (Z q ω a j) ^ 2) (μ q) :=
          (hZ_int4 q a j).sub ((hZ_int2 q a j).const_mul _)
        have hfun : (fun ω ↦ ((Z q ω a j) ^ 2 - d q a) ^ 2) =
            fun ω ↦ ((Z q ω a j) ^ 4 - 2 * d q a * (Z q ω a j) ^ 2) + (d q a) ^ 2 := by
          ext ω; ring
        rw [hfun, integral_add h12 (integrable_const _),
          integral_sub (hZ_int4 q a j) ((hZ_int2 q a j).const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul, hZ_sq q a j]
        have hle := (hZ_4le q a j).trans (le_max_left M₄ 0)
        nlinarith [sq_nonneg (d q a)]
      · simp only [hab, ↓reduceIte, sub_zero]
        have hsq_int : Integrable (fun ω ↦ (Z q ω a j * Z q ω b j) ^ 2) (μ q) := by
          have : (fun ω ↦ (Z q ω a j * Z q ω b j) ^ 2) =
              fun ω ↦ (Z q ω a j * Z q ω b j - 0) ^ 2 := by ext ω; ring
          simpa [hab] using hX_sq_int q a b j
        have hbd : ∫ ω, (Z q ω a j * Z q ω b j) ^ 2 ∂(μ q) ≤
            ∫ ω, ((Z q ω a j) ^ 4 + (Z q ω b j) ^ 4) / 2 ∂(μ q) := by
          refine integral_mono hsq_int (((hZ_int4 q a j).add (hZ_int4 q b j)).div_const 2)
            fun ω ↦ ?_
          have h2 : (Z q ω a j * Z q ω b j) ^ 2 = (Z q ω a j) ^ 2 * (Z q ω b j) ^ 2 := by ring
          nlinarith [sq_nonneg ((Z q ω a j) ^ 2 - (Z q ω b j) ^ 2)]
        rw [integral_div, integral_add (hZ_int4 q a j) (hZ_int4 q b j)] at hbd
        linarith [(hZ_4le q a j).trans (le_max_left M₄ 0), (hZ_4le q b j).trans (le_max_left M₄ 0)]
    have hD_int : ∀ a b, ∫ ω, (D q ω a b) ^ 2 ∂(μ q) ≤ (c q : ℝ) * max M₄ 0 := fun a b ↦ by
      simp_rw [hD_sq_eq]
      rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦
          hX_prod_int q a b j₁ j₂]
      simp_rw [integral_finsetSum _ fun j₂ _ ↦ hX_prod_int q a b _ j₂]
      have hterm : ∀ j₁ : Fin (c q), ∑ j₂ : Fin (c q),
          ∫ ω, (Z q ω a j₁ * Z q ω b j₁ - if a = b then d q a else 0) *
            (Z q ω a j₂ * Z q ω b j₂ - if a = b then d q a else 0) ∂(μ q) =
          ∫ ω, (Z q ω a j₁ * Z q ω b j₁ - if a = b then d q a else 0) ^ 2 ∂(μ q) :=
        fun j₁ ↦ by
          rw [Finset.sum_eq_single j₁ (fun j₂ _ hj ↦ hX_cross a b j₁ j₂ hj.symm)
            (fun h ↦ absurd (Finset.mem_univ j₁) h)]
          simp_rw [sq]
      simp_rw [hterm]
      exact (Finset.sum_le_sum fun j _ ↦ hX_diag a b j).trans_eq (by simp)
    have hD_int_sq : ∀ a b, Integrable (fun ω ↦ (D q ω a b) ^ 2) (μ q) := fun a b ↦ by
      simp_rw [hD_sq_eq]
      exact integrable_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦
        hX_prod_int q a b j₁ j₂
    simp_rw [g, frobNormSq_eq_sum_sq]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hD_int_sq a b]
    simp_rw [integral_finsetSum _ fun b _ ↦ hD_int_sq _ b]
    have hsum_le : ∑ a : Fin (r q), ∑ b : Fin (r q), ∫ ω, (D q ω a b) ^ 2 ∂(μ q) ≤
        ∑ _a : Fin (r q), ∑ _b : Fin (r q), (c q : ℝ) * max M₄ 0 :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hD_int a b
    refine hsum_le.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hlittle : IsLittleOInProb μ atTop (fun q ω ↦ ‖D q ω‖) (fun q ↦ (c q : ℝ)) := by
    refine IsBigOInProb.mul_tendsto_zero (a := fun q ↦ Real.sqrt ((r q : ℝ) ^ 2 / (c q : ℝ))) ?_
      (by simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hrc)
    refine hbigO.mono (C := 1) (hc_pos.mono fun q hcq ↦ ?_)
    have hcq_pos : (0 : ℝ) < c q := Nat.cast_pos.mpr hcq
    rw [one_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)),
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), div_mul_eq_mul_div,
      le_div_iff₀ (Real.sqrt_pos.mpr hcq_pos)]
    exact (calc (r q : ℝ) * Real.sqrt (c q : ℝ) * Real.sqrt (c q : ℝ)
        = (r q : ℝ) * (Real.sqrt (c q : ℝ) * Real.sqrt (c q : ℝ)) := by ring
      _ = (r q : ℝ) * (c q : ℝ) := by rw [Real.mul_self_sqrt hcq_pos.le]).le
  refine ⟨hlittle, fun δ hδ ↦ ?_⟩
  refine ((hlittle.withProbTendstoOne_le hδ).mono ?_)
  filter_upwards with q ω hnorm
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at hnorm
  have hE_herm : ((c q : ℝ) • Matrix.diagonal (d q) - Z q ω * (Z q ω)ᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.diagonal_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hnorm_eq : ‖(c q : ℝ) • Matrix.diagonal (d q) - Z q ω * (Z q ω)ᵀ‖ = ‖D q ω‖ := by
    rw [← norm_neg]; simp [D, neg_sub]
  have hpsd1 : ((δ * (c q : ℝ)) • (1 : Matrix (Fin (r q)) (Fin (r q)) ℝ) -
      ((c q : ℝ) • Matrix.diagonal (d q) - Z q ω * (Z q ω)ᵀ)).PosSemidef := by
    have h1 := posSemidef_norm_smul_one_sub hE_herm
    have h2 : ((δ * (c q : ℝ) - ‖(c q : ℝ) • Matrix.diagonal (d q) -
        Z q ω * (Z q ω)ᵀ‖) • (1 : Matrix (Fin (r q)) (Fin (r q)) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sub_nonneg.mpr (hnorm_eq ▸ hnorm))
    simpa [sub_smul, sub_add_sub_cancel, add_sub_assoc] using h1.add h2
  have hpsd2 : ((c q : ℝ) • Matrix.diagonal (d q) -
      (d_min * (c q : ℝ)) • (1 : Matrix (Fin (r q)) (Fin (r q)) ℝ)).PosSemidef := by
    have hdiag : (c q : ℝ) • Matrix.diagonal (d q) -
        (d_min * (c q : ℝ)) • (1 : Matrix (Fin (r q)) (Fin (r q)) ℝ) =
        Matrix.diagonal fun i ↦ (c q : ℝ) * (d q i - d_min) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> ring
    rw [hdiag]
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hd_lb q i))
  convert hpsd1.add hpsd2 using 1
  rw [sub_mul, sub_smul]; abel

end RowGramConcentration

section RademacherPrpsXiRc

private noncomputable def projOfAlpha {k₀ n nc : ℕ} (hnc : nc ≤ n)
    (A : Matrix (Fin k₀) (Fin n) ℝ) : Matrix (Fin nc) (Fin nc) ℝ :=
  let Ac : Matrix (Fin k₀) (Fin nc) ℝ := Matrix.of fun i j ↦ A i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩
  Acᵀ * (Ac * Acᵀ)⁻¹ * Ac

private lemma measurable_projOfAlpha {k₀ n nc : ℕ} (hnc : nc ≤ n) :
    Measurable (projOfAlpha (k₀ := k₀) hnc) := by
  let acFn : Matrix (Fin k₀) (Fin n) ℝ → Matrix (Fin nc) (Fin k₀) ℝ :=
    fun A ↦ (Matrix.of fun i (j : Fin nc) ↦ A i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩)ᵀ
  have hac_meas : Measurable (fun A : Matrix (Fin k₀) (Fin n) ℝ ↦
      Matrix.of fun i (j : Fin nc) ↦ A i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (⟨j.1, lt_of_lt_of_le j.2 hnc⟩ : Fin n)).comp
        (measurable_pi_apply i)
  have hact_meas : Measurable acFn :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (⟨j.1, lt_of_lt_of_le j.2 hnc⟩ : Fin n)).comp
        (measurable_pi_apply i)
  have hgram_meas : Measurable (fun A : Matrix (Fin k₀) (Fin n) ℝ ↦
      (Matrix.of fun i (j : Fin nc) ↦ A i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩) * acFn A) :=
    TauCeti.measurable_matrix_mul.comp (hac_meas.prodMk hact_meas)
  have hinv_meas : Measurable (fun A : Matrix (Fin k₀) (Fin n) ℝ ↦
      ((Matrix.of fun i (j : Fin nc) ↦ A i ⟨j.1, lt_of_lt_of_le j.2 hnc⟩) * acFn A)⁻¹) :=
    TauCeti.measurable_matrix_inv.comp hgram_meas
  have hleft_meas := TauCeti.measurable_matrix_mul.comp (hact_meas.prodMk hinv_meas)
  exact TauCeti.measurable_matrix_mul.comp (hleft_meas.prodMk hac_meas)

private noncomputable def epsRcOfSlice (m_pa m_rr s_nr n nc : ℕ) (hnc : nc ≤ n)
    (E₀ : Matrix (Fin (m_rr + s_nr)) (Fin n) ℝ) : Matrix (Fin (m_pa + m_rr)) (Fin nc) ℝ :=
  negControlSubmatrix hnc (firstRows (prpsStack (disjointPairAa m_pa m_rr s_nr) E₀))

private lemma measurable_epsRcOfSlice (m_pa m_rr s_nr n nc : ℕ) (hnc : nc ≤ n) :
    Measurable (epsRcOfSlice m_pa m_rr s_nr n nc hnc) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    simp only [epsRcOfSlice, negCtrl_eq, Matrix.of_apply, firstRows_def, prpsStack_def,
      Matrix.submatrix_apply, id_eq, prpsAssocRow_apply, stackRows_def]
    rcases finSumFinEquiv.surjective (Fin.cast (Nat.add_assoc m_pa m_rr s_nr)
        (Fin.castAdd s_nr i)) with ⟨r | r, hr⟩
    · simp only [finSumFinEquiv.symm_apply_eq.mpr hr.symm, Matrix.fromRows_apply_inl,
        Matrix.mul_apply]
      exact Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul ((measurable_pi_apply (⟨j.1, lt_of_lt_of_le j.2 hnc⟩ : Fin n)).comp
          (measurable_pi_apply k))
    · simp only [finSumFinEquiv.symm_apply_eq.mpr hr.symm, Matrix.fromRows_apply_inr]
      exact (measurable_pi_apply (⟨j.1, lt_of_lt_of_le j.2 hnc⟩ : Fin n)).comp
        (measurable_pi_apply r)

/-- Under `0 < k₀`, `α_idx ≠ ε_idx`, `2 * m_pa ≤ s_nr`, `0 < m_pa + m_rr`, `0 < n_c`,
`n_c → ∞`, and `(m_pa + m_rr)^2 / n_c → 0`, the negative-control replicated residual
`ξ_rc = W_r α_c + ε_rc` satisfies `(ξ_rc ξ_rcᵀ).PosDef`,
`‖(CFC.sqrt (ξ_rc ξ_rcᵀ))⁻¹‖ ^ 2 ≤ 4 / n_c`, and
`‖(CFC.sqrt (ξ_rc ξ_rcᵀ))⁻¹ * W_r‖ ^ 2 ≤ 9 / n_c` with probability tending to `1`. -/
theorem posDef_xi_rc_and_conj_bound_rademacher (α_idx ε_idx k₀ : ℕ) (hk₀ : 0 < k₀)
    (hne : α_idx ≠ ε_idx) (m_pa m_rr s_nr n n_c : ℕ → ℕ)
    (hnc_le : ∀ q, n_c q ≤ n q) (h2m : ∀ q, 2 * m_pa q ≤ s_nr q)
    (hm_r_pos : ∀ᶠ q in atTop, 0 < m_pa q + m_rr q) (hnc_pos : ∀ᶠ q in atTop, 0 < n_c q)
    (hnc_top : Tendsto n_c atTop atTop)
    (hmr_rate : Tendsto (fun q ↦ (m_pa q + m_rr q : ℝ) ^ 2 / (n_c q : ℝ)) atTop (𝓝 0))
    (W_r : ∀ q, Matrix (Fin (m_pa q + m_rr q)) (Fin k₀) ℝ) :
    let α := fun q ω ↦ rademacherMatrixSlice α_idx k₀ (n q) ω
    let ε₀ := fun q ω ↦ rademacherMatrixSlice ε_idx (m_rr q + s_nr q) (n q) ω
    let ε_rc := fun q ω ↦ negControlSubmatrix (hnc_le q)
      (firstRows (prpsStack (disjointPairAa (m_pa q) (m_rr q) (s_nr q)) (ε₀ q ω)))
    let ξ_rc := fun q ω ↦ W_r q * negControlSubmatrix (hnc_le q) (α q ω) + ε_rc q ω
    WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ (ξ_rc q ω * (ξ_rc q ω)ᵀ).PosDef) ∧
      WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖(CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹‖ ^ 2 ≤ 4 / (n_c q : ℝ)) ∧
      WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop
        (fun q ω ↦ ‖(CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹ * W_r q‖ ^ 2 ≤ 9 / (n_c q : ℝ)) := by
  intro α ε₀ ε_rc ξ_rc
  let m_r : ℕ → ℕ := fun q ↦ m_pa q + m_rr q
  let d_r : ∀ q, Fin (m_r q) → ℝ := fun q i ↦ if i.1 < m_pa q then 1 / 2 else 1
  have hε_rc_entry : ∀ q ω (i : Fin (m_r q)) (j : Fin (n_c q)), ε_rc q ω i j =
      if h : i.1 < m_pa q then
        (1 / 2 : ℝ) * (ω (ε_idx, m_rr q + 2 * i.1, j.1) +
          ω (ε_idx, m_rr q + (2 * i.1 + 1), j.1))
      else ω (ε_idx, i.1 - m_pa q, j.1) := fun q ω i j ↦ by
    dsimp only [ε_rc]; rw [negCtrl_eq, Matrix.of_apply,
      firstRows_prpsStack_disjointPairAa_apply (h2m q)]
    split_ifs <;> simp [ε₀, rademacherMatrixSlice_apply]
  let S_blk : ∀ q, Fin (m_r q) × Fin (n_c q) → Finset (ℕ × ℕ × ℕ) := fun q ij ↦
    if ij.1.1 < m_pa q then
      {(ε_idx, m_rr q + 2 * ij.1.1, ij.2.1), (ε_idx, m_rr q + (2 * ij.1.1 + 1), ij.2.1)}
    else {(ε_idx, ij.1.1 - m_pa q, ij.2.1)}
  have hS_disj : ∀ q, Pairwise fun p₁ p₂ : Fin (m_r q) × Fin (n_c q) ↦
      Disjoint (S_blk q p₁) (S_blk q p₂) := fun q p₁ p₂ hne_p ↦ by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    dsimp only [S_blk] at hx1 hx2
    have hp1 := p₁.1.2; have hp2 := p₂.1.2
    dsimp only [m_r] at hp1 hp2
    by_cases h1 : p₁.1.1 < m_pa q <;> by_cases h2 : p₂.1.1 < m_pa q
    · simp only [h1, h2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with hx2 | hx2 <;>
        (have hpr := Prod.mk.inj hx2; have hpr2 := Prod.mk.inj hpr.2; have hrow := hpr2.1;
         exact hne_p (Prod.ext (Fin.ext (by omega)) (Fin.ext hpr2.2)))
    · simp only [h1, h2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;>
        (have hpr := Prod.mk.inj hx2; have hpr2 := Prod.mk.inj hpr.2; have hrow := hpr2.1; omega)
    · simp only [h1, h2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx2 with heq | heq <;>
        (subst hx1; have hpr := Prod.mk.inj heq; have hpr2 := Prod.mk.inj hpr.2;
         have hrow := hpr2.1; omega)
    · simp only [h1, h2, ↓reduceIte, Finset.mem_singleton] at hx1 hx2
      subst hx1; have hpr := Prod.mk.inj hx2; have hpr2 := Prod.mk.inj hpr.2
      have hrow := hpr2.1
      exact hne_p (Prod.ext (Fin.ext (by omega)) (Fin.ext hpr2.2))
  have hε_indep : ∀ q,
      iIndepFun (fun ij : Fin (m_r q) × Fin (n_c q) ↦ fun ω ↦ ε_rc q ω ij.1 ij.2)
        rademacherArrayMeasure := fun q ↦ by
    let φ : ∀ p : Fin (m_r q) × Fin (n_c q), (S_blk q p → ℝ) → ℝ := fun p v ↦
      if h : p.1.1 < m_pa q then
        (1 / 2 : ℝ) * (v ⟨(ε_idx, m_rr q + 2 * p.1.1, p.2.1), by simp [S_blk, h]⟩ +
          v ⟨(ε_idx, m_rr q + (2 * p.1.1 + 1), p.2.1), by simp [S_blk, h]⟩)
      else v ⟨(ε_idx, p.1.1 - m_pa q, p.2.1), by simp [S_blk, h]⟩
    have hφ : ∀ p, Measurable (φ p) := fun p ↦ by
      by_cases h : p.1.1 < m_pa q <;> simp only [φ, h, ↓reduceDIte]
      · exact measurable_const.mul ((measurable_pi_apply _).add (measurable_pi_apply _))
      · exact measurable_pi_apply _
    have hind := iIndepFun_finset_blocks (hS_disj q) hφ
    have heq : (fun p ω ↦ φ p fun x : S_blk q p ↦ ω x.1) =
        fun ij ω ↦ ε_rc q ω ij.1 ij.2 := by
      ext ij ω; simp only [φ, hε_rc_entry q ω ij.1 ij.2]
    exact heq ▸ hind
  have hε_meas : ∀ q i j, Measurable (fun ω ↦ ε_rc q ω i j) := fun q i j ↦ by
    simp only [hε_rc_entry q _ i j]
    by_cases h : i.1 < m_pa q <;> simp only [h, ↓reduceDIte]
    · exact measurable_const.mul ((measurable_pi_apply _).add (measurable_pi_apply _))
    · exact measurable_pi_apply _
  have hae_coord_sq : ∀ idx, ∀ᵐ ω ∂rademacherArrayMeasure, (ω idx) ^ 2 = 1 := fun idx ↦ by
    have h1 := ae_sq_rademacherMatrixSlice_eq_one idx.1 (idx.2.1 + 1) (idx.2.2 + 1)
      ⟨idx.2.1, Nat.lt_succ_self _⟩ ⟨idx.2.2, Nat.lt_succ_self _⟩
    simpa [rademacherMatrixSlice_apply] using h1
  have hε_ae_bd : ∀ q i j, ∀ᵐ ω ∂rademacherArrayMeasure, |ε_rc q ω i j| ≤ 1 := fun q i j ↦ by
    by_cases h : i.1 < m_pa q
    · filter_upwards [hae_coord_sq (ε_idx, m_rr q + 2 * i.1, j.1),
        hae_coord_sq (ε_idx, m_rr q + (2 * i.1 + 1), j.1)] with ω h1 h2
      rw [hε_rc_entry q ω i j]
      simp only [h, ↓reduceDIte, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have ha1 : |ω (ε_idx, m_rr q + 2 * i.1, j.1)| ≤ 1 := abs_le_one_of_sq_le_one h1.le
      have ha2 : |ω (ε_idx, m_rr q + (2 * i.1 + 1), j.1)| ≤ 1 := abs_le_one_of_sq_le_one h2.le
      linarith [abs_add_le (ω (ε_idx, m_rr q + 2 * i.1, j.1))
        (ω (ε_idx, m_rr q + (2 * i.1 + 1), j.1))]
    · filter_upwards [hae_coord_sq (ε_idx, i.1 - m_pa q, j.1)] with ω h1
      rw [hε_rc_entry q ω i j]; simp only [h, ↓reduceDIte]
      exact abs_le_one_of_sq_le_one h1.le
  have hε_int4 : ∀ q i j, Integrable (fun ω ↦ (ε_rc q ω i j) ^ 4) rademacherArrayMeasure :=
    fun q i j ↦ Integrable.of_bound ((hε_meas q i j).pow_const 4).aestronglyMeasurable 1 <| by
      filter_upwards [hε_ae_bd q i j] with ω hω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hω
  have hε_int1 : ∀ q i j, Integrable (fun ω ↦ ε_rc q ω i j) rademacherArrayMeasure :=
    fun q i j ↦ Integrable.of_bound (hε_meas q i j).aestronglyMeasurable 1 <| by
      filter_upwards [hε_ae_bd q i j] with ω hω; simpa [Real.norm_eq_abs] using hω
  have hε_int2 : ∀ q i j, Integrable (fun ω ↦ (ε_rc q ω i j) ^ 2) rademacherArrayMeasure :=
    fun q i j ↦ Integrable.of_bound ((hε_meas q i j).pow_const 2).aestronglyMeasurable 1 <| by
      filter_upwards [hε_ae_bd q i j] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg (ε_rc q ω i j)]
  have hc_int : ∀ idx, ∫ ω, ω idx ∂rademacherArrayMeasure = 0 := fun idx ↦ by
    have h := (identDistrib_rademacher_eval idx).integral_eq
    simp only [id_eq] at h
    exact h.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hc_int1 : ∀ idx, Integrable (fun ω : RademacherArraySpace ↦ ω idx)
      rademacherArrayMeasure := fun idx ↦ Integrable.of_bound
    (measurable_pi_apply idx).aestronglyMeasurable 1 <| by
      filter_upwards [hae_coord_sq idx] with ω hω
      rw [Real.norm_eq_abs]; exact abs_le_one_of_sq_le_one hω.le
  have hε_mean : ∀ q i j, ∫ ω, ε_rc q ω i j ∂rademacherArrayMeasure = 0 := fun q i j ↦ by
    simp only [hε_rc_entry q _ i j]
    by_cases h : i.1 < m_pa q <;> simp only [h, ↓reduceDIte]
    · rw [integral_const_mul, integral_add (hc_int1 _) (hc_int1 _), hc_int, hc_int, add_zero,
        mul_zero]
    · exact hc_int _
  have hε_sq : ∀ q i j, ∫ ω, (ε_rc q ω i j) ^ 2 ∂rademacherArrayMeasure = d_r q i :=
    fun q i j ↦ by
      simp only [hε_rc_entry q _ i j, d_r]
      by_cases h : i.1 < m_pa q <;> simp only [h, ↓reduceDIte, ↓reduceIte]
      · let idx₁ := (ε_idx, m_rr q + 2 * i.1, j.1)
        let idx₂ := (ε_idx, m_rr q + (2 * i.1 + 1), j.1)
        have hind12 : IndepFun (fun ω : RademacherArraySpace ↦ ω idx₁)
            (fun ω : RademacherArraySpace ↦ ω idx₂) rademacherArrayMeasure :=
          (rademacherArrayMeasure_def ▸ iIndepFun_infinitePi
            (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).indepFun
            (fun heq ↦ by have hpr := Prod.mk.inj (Prod.mk.inj heq).2; omega)
        have hint_sq1 : Integrable (fun ω : RademacherArraySpace ↦ (ω idx₁) ^ 2)
            rademacherArrayMeasure := Integrable.of_bound
          ((measurable_pi_apply idx₁).pow_const 2).aestronglyMeasurable 1 <| by
            filter_upwards [hae_coord_sq idx₁] with ω hω
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hω]
        have hint_sq2 : Integrable (fun ω : RademacherArraySpace ↦ (ω idx₂) ^ 2)
            rademacherArrayMeasure := Integrable.of_bound
          ((measurable_pi_apply idx₂).pow_const 2).aestronglyMeasurable 1 <| by
            filter_upwards [hae_coord_sq idx₂] with ω hω
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hω]
        have hint_mul : Integrable (fun ω : RademacherArraySpace ↦ ω idx₁ * ω idx₂)
            rademacherArrayMeasure := Integrable.of_bound
          ((measurable_pi_apply idx₁).mul (measurable_pi_apply idx₂)).aestronglyMeasurable 1 <| by
            filter_upwards [hae_coord_sq idx₁, hae_coord_sq idx₂] with ω h1 h2
            rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, mul_pow, h1, h2]; norm_num
        have hfun : (fun ω : RademacherArraySpace ↦ ((1 / 2 : ℝ) * (ω idx₁ + ω idx₂)) ^ 2) =
            fun ω ↦ (1 / 4 : ℝ) * ((ω idx₁) ^ 2 + (ω idx₂) ^ 2 + 2 * (ω idx₁ * ω idx₂)) := by
          ext ω; ring
        have hint_12 : Integrable (fun ω : RademacherArraySpace ↦ (ω idx₁) ^ 2 + (ω idx₂) ^ 2)
            rademacherArrayMeasure := hint_sq1.add hint_sq2
        have hint_2m : Integrable (fun ω : RademacherArraySpace ↦ 2 * (ω idx₁ * ω idx₂))
            rademacherArrayMeasure := hint_mul.const_mul 2
        rw [hfun, integral_const_mul, integral_add hint_12 hint_2m,
          integral_add hint_sq1 hint_sq2, integral_const_mul,
          ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind12
            (hc_int1 idx₁).aestronglyMeasurable (hc_int1 idx₂).aestronglyMeasurable,
          hc_int idx₁, zero_mul, mul_zero, add_zero,
          integral_congr_ae (hae_coord_sq idx₁), integral_congr_ae (hae_coord_sq idx₂),
          integral_const, probReal_univ, one_smul]
        norm_num
      · rw [integral_congr_ae (hae_coord_sq _), integral_const, probReal_univ, one_smul]
  have hε_4le : ∀ q i j, ∫ ω, (ε_rc q ω i j) ^ 4 ∂rademacherArrayMeasure ≤ 1 := fun q i j ↦ by
    calc ∫ ω, (ε_rc q ω i j) ^ 4 ∂rademacherArrayMeasure
        ≤ ∫ _ω : RademacherArraySpace, (1 : ℝ) ∂rademacherArrayMeasure := by
          refine integral_mono_ae (hε_int4 q i j) (integrable_const 1) ?_
          filter_upwards [hε_ae_bd q i j] with ω hω
          have h4 := pow_le_pow_left₀ (abs_nonneg _) hω 4
          have hnn : 0 ≤ (ε_rc q ω i j) ^ 4 := by positivity
          rwa [← abs_pow, one_pow, abs_of_nonneg hnn] at h4
      _ = 1 := by simp
  have hd_lb : ∀ q i, (1 / 2 : ℝ) ≤ d_r q i := fun q i ↦ by
    dsimp only [d_r]; split_ifs <;> norm_num
  have hgram_wp := (rowGram_sub_diag_wp hε_indep hε_meas hε_int4 hε_mean hε_sq hε_4le hd_lb
    (by simpa only [m_r, Nat.cast_add] using hmr_rate) hnc_pos).2 (1 / 8) (by norm_num)
  let P_α := fun q ω ↦ projOfAlpha (hnc_le q) (α q ω)
  have hP_bd : ∀ q ω, (P_α q ω).PosSemidef ∧ (1 - P_α q ω).PosSemidef ∧
      (∀ j, 0 ≤ P_α q ω j j ∧ P_α q ω j j ≤ 1) ∧
      (∀ j₁ j₂, |P_α q ω j₁ j₂| ≤ 1) ∧ (P_α q ω).trace ≤ (k₀ : ℝ) := fun q ω ↦
    projMat_pointwise_bounds (negControlSubmatrix (hnc_le q) (α q ω))
  have hEPE_psd : ∀ q ω, (ε_rc q ω * P_α q ω * (ε_rc q ω)ᵀ).PosSemidef := fun q ω ↦
    posSemidef_mul_mul_transpose (hP_bd q ω).1 (ε_rc q ω)
  have hP_meas : ∀ q j₁ j₂, Measurable (fun ω ↦ P_α q ω j₁ j₂) := fun q j₁ j₂ ↦
    (measurable_pi_apply j₂).comp ((measurable_pi_apply j₁).comp
      ((measurable_projOfAlpha (hnc_le q)).comp
        (measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ by
          simp only [α, rademacherMatrixSlice_apply]; exact measurable_pi_apply _)))
  have hEPE_tr_le : ∀ q,
      ∫ ω, (ε_rc q ω * P_α q ω * (ε_rc q ω)ᵀ).trace ∂rademacherArrayMeasure ≤
        (m_r q : ℝ) * (k₀ : ℝ) := fun q ↦ by
    have hexpand : ∀ ω, (ε_rc q ω * P_α q ω * (ε_rc q ω)ᵀ).trace =
        ∑ i : Fin (m_r q), ∑ j₁ : Fin (n_c q), ∑ j₂ : Fin (n_c q),
          (ε_rc q ω i j₁ * ε_rc q ω i j₂) * P_α q ω j₁ j₂ := fun ω ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
    have hP_int : ∀ j₁ j₂, Integrable (fun ω ↦ P_α q ω j₁ j₂) rademacherArrayMeasure :=
      fun j₁ j₂ ↦ Integrable.of_bound (hP_meas q j₁ j₂).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using (hP_bd q ω).2.2.2.1 j₁ j₂)
    have hterm_int : ∀ i j₁ j₂, Integrable
        (fun ω ↦ (ε_rc q ω i j₁ * ε_rc q ω i j₂) * P_α q ω j₁ j₂) rademacherArrayMeasure :=
      fun i j₁ j₂ ↦ by
        refine Integrable.of_bound
          ((((hε_meas q i j₁).mul (hε_meas q i j₂)).mul
            (hP_meas q j₁ j₂)).aestronglyMeasurable) 1 ?_
        filter_upwards [hε_ae_bd q i j₁, hε_ae_bd q i j₂] with ω h1 h2
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h12 : |ε_rc q ω i j₁| * |ε_rc q ω i j₂| ≤ 1 :=
          (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_mul h12 ((hP_bd q ω).2.2.2.1 j₁ j₂) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
    have hind_slice : ∀ i j₁ j₂,
        IndepFun (fun ω ↦ ε_rc q ω i j₁ * ε_rc q ω i j₂) (fun ω ↦ P_α q ω j₁ j₂)
          rademacherArrayMeasure := fun i j₁ j₂ ↦ by
      have hind := (indepFun_rademacherSlices (p₁ := m_rr q + s_nr q) (n₁ := n q)
        (p₂ := k₀) (n₂ := n q) hne.symm)
      let φ₁ : Matrix (Fin (m_rr q + s_nr q)) (Fin (n q)) ℝ → ℝ := fun E₀ ↦
        epsRcOfSlice (m_pa q) (m_rr q) (s_nr q) (n q) (n_c q) (hnc_le q) E₀ i j₁ *
          epsRcOfSlice (m_pa q) (m_rr q) (s_nr q) (n q) (n_c q) (hnc_le q) E₀ i j₂
      let φ₂ : Matrix (Fin k₀) (Fin (n q)) ℝ → ℝ :=
        fun A ↦ projOfAlpha (hnc_le q) A j₁ j₂
      have hφ₁ : Measurable φ₁ :=
        ((measurable_pi_apply j₁).comp ((measurable_pi_apply i).comp
          (measurable_epsRcOfSlice _ _ _ _ _ (hnc_le q)))).mul
        ((measurable_pi_apply j₂).comp ((measurable_pi_apply i).comp
          (measurable_epsRcOfSlice _ _ _ _ _ (hnc_le q))))
      have hφ₂ : Measurable φ₂ :=
        (measurable_pi_apply j₂).comp ((measurable_pi_apply j₁).comp
          (measurable_projOfAlpha (hnc_le q)))
      have hcomp := hind.comp hφ₁ hφ₂
      change (fun ω ↦ φ₁ (ε₀ q ω)) ⟂ᵢ[rademacherArrayMeasure] (fun ω ↦ φ₂ (α q ω))
      exact hcomp
    have hE_ij_int : ∀ i j₁ j₂, Integrable
        (fun ω ↦ ε_rc q ω i j₁ * ε_rc q ω i j₂) rademacherArrayMeasure := fun i j₁ j₂ ↦ by
      refine Integrable.of_bound ((hε_meas q i j₁).mul (hε_meas q i j₂)).aestronglyMeasurable 1 ?_
      filter_upwards [hε_ae_bd q i j₁, hε_ae_bd q i j₂] with ω h1 h2
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hterm_val : ∀ i j₁ j₂,
        ∫ ω, (ε_rc q ω i j₁ * ε_rc q ω i j₂) * P_α q ω j₁ j₂ ∂rademacherArrayMeasure =
          if j₁ = j₂ then d_r q i * ∫ ω, P_α q ω j₁ j₁ ∂rademacherArrayMeasure else 0 :=
      fun i j₁ j₂ ↦ by
        rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (hind_slice i j₁ j₂)
          ((hε_meas q i j₁).mul (hε_meas q i j₂)).aestronglyMeasurable
          (hP_meas q j₁ j₂).aestronglyMeasurable]
        by_cases hj : j₁ = j₂
        · subst hj
          simp only [↓reduceIte, ← sq, hε_sq q i j₁]
        · simp only [hj, ↓reduceIte]
          have hne_ij : (i, j₁) ≠ (i, j₂) := fun h ↦ hj (Prod.mk.inj h).2
          rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
              ((hε_indep q).indepFun hne_ij) (hε_int1 q i j₁).aestronglyMeasurable
              (hε_int1 q i j₂).aestronglyMeasurable, hε_mean q i j₁, zero_mul, zero_mul]
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j₁ _ ↦
        integrable_finsetSum _ fun j₂ _ ↦ hterm_int i j₁ j₂]
    have hsum_eq : ∑ i : Fin (m_r q), ∫ ω, ∑ j₁ : Fin (n_c q), ∑ j₂ : Fin (n_c q),
          (ε_rc q ω i j₁ * ε_rc q ω i j₂) * P_α q ω j₁ j₂ ∂rademacherArrayMeasure =
        ∑ i : Fin (m_r q), d_r q i * ∫ ω, (P_α q ω).trace ∂rademacherArrayMeasure := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hterm_int i j₁ j₂]
      simp_rw [integral_finsetSum _ fun j₂ _ ↦ hterm_int i _ j₂, hterm_val]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      congr 1
      rw [← integral_finsetSum _ fun j _ ↦ hP_int j j]
      rfl
    rw [hsum_eq]
    have hP_tr_le : ∫ ω, (P_α q ω).trace ∂rademacherArrayMeasure ≤ (k₀ : ℝ) := by
      calc ∫ ω, (P_α q ω).trace ∂rademacherArrayMeasure
          ≤ ∫ _ω : RademacherArraySpace, (k₀ : ℝ) ∂rademacherArrayMeasure :=
            integral_mono (integrable_finsetSum _ fun j _ ↦ hP_int j j) (integrable_const _)
              fun ω ↦ (hP_bd q ω).2.2.2.2
        _ = (k₀ : ℝ) := by simp
    have hP_tr_nn : 0 ≤ ∫ ω, (P_α q ω).trace ∂rademacherArrayMeasure :=
      integral_nonneg fun ω ↦ Finset.sum_nonneg fun j _ ↦ (hP_bd q ω).2.2.1 j |>.1
    have hd_le1 : ∀ i, d_r q i ≤ 1 := fun i ↦ by dsimp only [d_r]; split_ifs <;> norm_num
    calc ∑ i : Fin (m_r q), d_r q i * ∫ ω, (P_α q ω).trace ∂rademacherArrayMeasure
        ≤ ∑ _i : Fin (m_r q), 1 * (k₀ : ℝ) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul (hd_le1 i) hP_tr_le hP_tr_nn zero_le_one
      _ = (m_r q : ℝ) * (k₀ : ℝ) := by simp
  have hEPE_wp : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖ε_rc q ω * P_α q ω * (ε_rc q ω)ᵀ‖ ≤ (n_c q : ℝ) / 16) := by
    let g_tr : ∀ q, RademacherArraySpace → ℝ :=
      fun q ω ↦ (ε_rc q ω * P_α q ω * (ε_rc q ω)ᵀ).trace
    have hg_meas : ∀ q, Measurable (g_tr q) := fun q ↦ by
      simp only [g_tr, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j₂ _ ↦
        (Finset.measurable_sum _ fun j₁ _ ↦ (hε_meas q i j₁).mul (hP_meas q j₁ j₂)).mul
          (hε_meas q i j₂)
    have hg_int : ∀ q, Integrable (g_tr q) rademacherArrayMeasure := fun q ↦
      Integrable.of_bound (hg_meas q).aestronglyMeasurable ((m_r q : ℝ) * (n_c q : ℝ) ^ 2) <| by
        have hbd : ∀ i, ∀ᵐ ω ∂rademacherArrayMeasure, ∀ j, |ε_rc q ω i j| ≤ 1 := fun i ↦
          ae_all_iff.mpr fun j ↦ hε_ae_bd q i j
        filter_upwards [ae_all_iff.mpr hbd] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ by
          simpa only [Matrix.diag_apply] using (hEPE_psd q ω).diag_nonneg)]
        calc g_tr q ω
            = ∑ i : Fin (m_r q), ∑ j₂ : Fin (n_c q),
                ∑ j₁ : Fin (n_c q), ε_rc q ω i j₁ * P_α q ω j₁ j₂ * ε_rc q ω i j₂ := by
              simp only [g_tr, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                Matrix.transpose_apply, Finset.sum_mul, m_r]
          _ ≤ ∑ _i : Fin (m_r q), ∑ _j₂ : Fin (n_c q), ∑ _j₁ : Fin (n_c q), (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j₂ _ ↦
                Finset.sum_le_sum fun j₁ _ ↦ ?_
              have h1a := hω i j₁
              have h2a := hω i j₂
              have hPa := (hP_bd q ω).2.2.2.1 j₁ j₂
              have h12 : |ε_rc q ω i j₁| * |P_α q ω j₁ j₂| ≤ 1 :=
                (mul_le_mul h1a hPa (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
              calc ε_rc q ω i j₁ * P_α q ω j₁ j₂ * ε_rc q ω i j₂
                  ≤ |ε_rc q ω i j₁ * P_α q ω j₁ j₂ * ε_rc q ω i j₂| := le_abs_self _
                _ = |ε_rc q ω i j₁| * |P_α q ω j₁ j₂| * |ε_rc q ω i j₂| := by
                    simp only [abs_mul]
                _ ≤ 1 := (mul_le_mul h12 h2a (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          _ = (m_r q : ℝ) * (n_c q : ℝ) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hmr_div_nc : Tendsto (fun q ↦ (m_r q : ℝ) / (n_c q : ℝ)) atTop (𝓝 0) := by
      have hmr_rate' : Tendsto (fun q ↦ (m_r q : ℝ) ^ 2 / (n_c q : ℝ)) atTop (𝓝 0) := by
        simpa only [m_r, Nat.cast_add] using hmr_rate
      have hsq : Tendsto (fun q ↦ ((m_r q : ℝ) / (n_c q : ℝ)) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hmr_rate'
        filter_upwards [hnc_pos] with q hncq
        have hnc_r : (1 : ℝ) ≤ n_c q := by exact_mod_cast hncq
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
      exact hsqrt.congr (fun q ↦ Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    rw [withProbTendstoOne_def]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [mul_zero] using hmr_div_nc.const_mul (16 * (k₀ : ℝ)))
    filter_upwards [hnc_pos] with q hncq
    have hnc_pos_r : (0 : ℝ) < n_c q := Nat.cast_pos.mpr hncq
    have hc_pos : (0 : ℝ) < (n_c q : ℝ) / 16 := div_pos hnc_pos_r (by norm_num)
    have hsub : {ω | ¬ ‖ε_rc q ω * P_α q ω * (ε_rc q ω)ᵀ‖ ≤ (n_c q : ℝ) / 16} ⊆
        {ω | (n_c q : ℝ) / 16 ≤ g_tr q ω} := fun ω hω ↦ by
      simp only [mem_ofPred_eq, not_le] at hω ⊢
      exact hω.le.trans (posSemidef_l2_opNorm_le_trace (hEPE_psd q ω))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := rademacherArrayMeasure)
      (Eventually.of_forall fun ω ↦ by
        simp only [g_tr, Matrix.trace, Matrix.diag_apply]
        exact Finset.sum_nonneg fun i _ ↦ (hEPE_psd q ω).diag_nonneg)
      (hg_int q) ((n_c q : ℝ) / 16)
    have h1 := ((mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
      hc_pos.le).trans hmarkov).trans (hEPE_tr_le q)
    rw [← le_div_iff₀' hc_pos] at h1
    exact h1.trans_eq (by field_simp [hnc_pos_r.ne'])
  have hα_iid : ∀ q,
      IsZeroMeanCovFourthMomentCols (fun ω ↦ negControlSubmatrix (hnc_le q) (α q ω))
        rademacherArrayMeasure (1 : Matrix (Fin k₀) (Fin k₀) ℝ) 1 := fun q ↦ by
    have heq : (fun ω ↦ (rademacherMatrixSlice α_idx k₀ (n q) ω).submatrix id
        (fun j : Fin (n_c q) ↦ ⟨j.1, lt_of_lt_of_le j.2 (hnc_le q)⟩)) =
        fun ω ↦ negControlSubmatrix (hnc_le q) (α q ω) := by ext ω i j; rfl
    exact heq ▸ (isZeroMeanCovFourthMomentCols_rademacher α_idx k₀ (n q)).submatrix_cols
      (e := fun j : Fin (n_c q) ↦ ⟨j.1, lt_of_lt_of_le j.2 (hnc_le q)⟩)
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hα_cov_o : IsLittleOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(n_c q : ℝ)⁻¹ • (negControlSubmatrix (hnc_le q) (α q ω) *
        (negControlSubmatrix (hnc_le q) (α q ω))ᵀ) - 1‖) (fun _ ↦ (1 : ℝ)) :=
    ((sampleCov_sub_isBigOInProb (μ := fun _ ↦ rademacherArrayMeasure) (l := atTop)
      (n := n_c) hnc_pos (Eventually.of_forall hα_iid)).mono (C := 1)
      (s := fun q ↦ (Real.sqrt (n_c q : ℝ))⁻¹ * (1 : ℝ))
      (Eventually.of_forall fun _ ↦ by simp)).mul_tendsto_zero
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp hnc_top)))
  have hα_cov_wp := hα_cov_o.withProbTendstoOne_le (δ := 1 / 2) (by norm_num)
  let Good : ℕ → RademacherArraySpace → Prop := fun q ω ↦
    let Ac := negControlSubmatrix (hnc_le q) (α q ω)
    0 < m_r q ∧ 0 < n_c q ∧ (Ac * Acᵀ).PosDef ∧ ‖(Ac * Acᵀ)⁻¹‖ ≤ 2 / (n_c q : ℝ) ∧
      (ε_rc q ω * (ε_rc q ω)ᵀ - ((3 / 8 : ℝ) * (n_c q : ℝ)) • 1).PosSemidef ∧
      ‖ε_rc q ω * P_α q ω * (ε_rc q ω)ᵀ‖ ≤ (n_c q : ℝ) / 16
  have hGood_wp : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop Good := by
    refine ((hα_cov_wp.and (hgram_wp.and hEPE_wp)).mono ?_)
    filter_upwards [hm_r_pos, hnc_pos] with q hmrq hncq ω ⟨hcov, hgr, hepe⟩
    have hnc_r : (0 : ℝ) < n_c q := Nat.cast_pos.mpr hncq
    set Ac := negControlSubmatrix (hnc_le q) (α q ω)
    have hcov' : ‖(n_c q : ℝ)⁻¹ • (Ac * Acᵀ) - 1‖ ≤ 1 / 2 := by
      simpa [abs_of_nonneg (norm_nonneg _)] using hcov
    let _ : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
    have hAc_pd_unit : ((n_c q : ℝ)⁻¹ • (Ac * Acᵀ)).PosDef := by
      refine Matrix.PosDef.posDef_of_l2_opNorm_sub_le Matrix.PosDef.one
        ((posSemidef_mul_transpose Ac).smul (inv_nonneg.mpr hnc_r.le)).isHermitian
        (b := 1 / 2) (by norm_num) ?_
      rw [Matrix.IsHermitian.minEigenvalue_one, mul_one, ← norm_neg, neg_sub]
      exact hcov'
    have hAc_pd : (Ac * Acᵀ).PosDef := by
      have hEq : Ac * Acᵀ = (n_c q : ℝ) • ((n_c q : ℝ)⁻¹ • (Ac * Acᵀ)) := by
        rw [smul_smul, mul_inv_cancel₀ hnc_r.ne', one_smul]
      exact hEq ▸ hAc_pd_unit.smul hnc_r
    have hAc_inv_le : ‖(Ac * Acᵀ)⁻¹‖ ≤ 2 / (n_c q : ℝ) := by
      have hinv_u := Matrix.PosDef.l2_opNorm_inv_le_of_l2_opNorm_sub_le Matrix.PosDef.one
        ((posSemidef_mul_transpose Ac).smul (inv_nonneg.mpr hnc_r.le)).isHermitian
        (b := 1 / 2) (by norm_num) (by
          rw [Matrix.IsHermitian.minEigenvalue_one, mul_one, ← norm_neg, neg_sub]; exact hcov')
      rw [Matrix.IsHermitian.minEigenvalue_one, mul_one] at hinv_u
      have hinv_eq : (Ac * Acᵀ)⁻¹ = (n_c q : ℝ)⁻¹ • ((n_c q : ℝ)⁻¹ • (Ac * Acᵀ))⁻¹ :=
        Matrix.inv_eq_left_inv (by
          rw [Matrix.smul_mul, show ((n_c q : ℝ)⁻¹ • (Ac * Acᵀ))⁻¹ * (Ac * Acᵀ) =
              (n_c q : ℝ) • (((n_c q : ℝ)⁻¹ • (Ac * Acᵀ))⁻¹ * ((n_c q : ℝ)⁻¹ • (Ac * Acᵀ))) by
            rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hnc_r.ne', one_smul],
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAc_pd_unit.det_pos.ne'), smul_smul,
            inv_mul_cancel₀ hnc_r.ne', one_smul])
      rw [hinv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnc_r)]
      calc (n_c q : ℝ)⁻¹ * ‖((n_c q : ℝ)⁻¹ • (Ac * Acᵀ))⁻¹‖
          ≤ (n_c q : ℝ)⁻¹ * (1 - 1 / 2)⁻¹ := mul_le_mul_of_nonneg_left hinv_u (inv_pos.mpr hnc_r).le
        _ = 2 / (n_c q : ℝ) := by ring
    refine ⟨hmrq, hncq, hAc_pd, hAc_inv_le, ?_, hepe⟩
    convert hgr using 2; norm_num
  have hMain_wp : WithProbTendstoOne (fun _ ↦ rademacherArrayMeasure) atTop fun q ω ↦
      (ξ_rc q ω * (ξ_rc q ω)ᵀ).PosDef ∧
      ‖(CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹‖ ^ 2 ≤ 4 / (n_c q : ℝ) ∧
      ‖(CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹ * W_r q‖ ^ 2 ≤ 9 / (n_c q : ℝ) := by
    refine hGood_wp.mono (Eventually.of_forall fun q ω ⟨hmrq, hncq, hAc_pd, hAc_inv, hgr, hepe⟩ ↦
      ?_)
    have hnc_r : (0 : ℝ) < n_c q := Nat.cast_pos.mpr hncq
    set Ac := negControlSubmatrix (hnc_le q) (α q ω)
    set Qp := 1 - P_α q ω
    have hAc_det : IsUnit (Ac * Acᵀ).det := isUnit_iff_ne_zero.mpr hAc_pd.det_pos.ne'
    have hQp_symm : Qpᵀ = Qp := by
      have hPs := (hP_bd q ω).1.isHermitian.eq
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hPs
      simp [Qp, hPs]
    have hQp_idem : Qp * Qp = Qp := by
      have hP1 : P_α q ω = Acᵀ * (Ac * Acᵀ)⁻¹ * Ac := rfl
      have hPP : P_α q ω * P_α q ω = P_α q ω := by
        calc P_α q ω * P_α q ω
            = Acᵀ * ((Ac * Acᵀ)⁻¹ * (Ac * Acᵀ) * (Ac * Acᵀ)⁻¹) * Ac := by
              simp only [hP1, Matrix.mul_assoc]
          _ = P_α q ω := by
              rw [Matrix.nonsing_inv_mul _ hAc_det, Matrix.one_mul]
              simp only [hP1, Matrix.mul_assoc]
      simp only [Qp, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]; abel
    have hAc_Qp : Ac * Qp = 0 := by
      have hP1 : P_α q ω = Acᵀ * (Ac * Acᵀ)⁻¹ * Ac := rfl
      calc Ac * Qp = Ac - (Ac * Acᵀ) * (Ac * Acᵀ)⁻¹ * Ac := by
            simp only [Qp, Matrix.mul_sub, Matrix.mul_one, hP1, Matrix.mul_assoc]
        _ = 0 := by rw [Matrix.mul_nonsing_inv _ hAc_det, Matrix.one_mul, sub_self]
    have hξ_Qp : ξ_rc q ω * Qp * (ξ_rc q ω)ᵀ =
        ε_rc q ω * (ε_rc q ω)ᵀ - ε_rc q ω * P_α q ω * (ε_rc q ω)ᵀ := by
      have hξQ : ξ_rc q ω * Qp = ε_rc q ω * Qp := by
        calc ξ_rc q ω * Qp = (W_r q * Ac + ε_rc q ω) * Qp := rfl
          _ = W_r q * (Ac * Qp) + ε_rc q ω * Qp := by rw [Matrix.add_mul, Matrix.mul_assoc]
          _ = ε_rc q ω * Qp := by rw [hAc_Qp, Matrix.mul_zero, zero_add]
      have hQξt : Qp * (ξ_rc q ω)ᵀ = Qp * (ε_rc q ω)ᵀ := by
        have h := congrArg Matrix.transpose hξQ
        simpa only [Matrix.transpose_mul, hQp_symm] using h
      calc ξ_rc q ω * Qp * (ξ_rc q ω)ᵀ
          = ξ_rc q ω * (Qp * (ξ_rc q ω)ᵀ) := Matrix.mul_assoc _ _ _
        _ = ξ_rc q ω * (Qp * (ε_rc q ω)ᵀ) := by rw [hQξt]
        _ = (ξ_rc q ω * Qp) * (ε_rc q ω)ᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = ε_rc q ω * Qp * (ε_rc q ω)ᵀ := by rw [hξQ]
        _ = ε_rc q ω * (1 - P_α q ω) * (ε_rc q ω)ᵀ := rfl
        _ = ε_rc q ω * (ε_rc q ω)ᵀ - ε_rc q ω * P_α q ω * (ε_rc q ω)ᵀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    have hξ_ge_Qp : (ξ_rc q ω * (ξ_rc q ω)ᵀ - ξ_rc q ω * Qp * (ξ_rc q ω)ᵀ).PosSemidef := by
      have heq : ξ_rc q ω * (ξ_rc q ω)ᵀ - ξ_rc q ω * Qp * (ξ_rc q ω)ᵀ =
          ξ_rc q ω * P_α q ω * (ξ_rc q ω)ᵀ := by
        simp only [Qp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sub_sub_cancel]
      rw [heq]; exact posSemidef_mul_mul_transpose (hP_bd q ω).1 (ξ_rc q ω)
    have hEPE_ub : (((n_c q : ℝ) / 16) • 1 - ε_rc q ω * P_α q ω * (ε_rc q ω)ᵀ).PosSemidef := by
      have h1 := posSemidef_norm_smul_one_sub (hEPE_psd q ω).isHermitian
      have h2 : (((n_c q : ℝ) / 16 - ‖ε_rc q ω * P_α q ω * (ε_rc q ω)ᵀ‖) •
          (1 : Matrix (Fin (m_r q)) (Fin (m_r q)) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sub_nonneg.mpr hepe)
      simpa [sub_smul, sub_add_sub_cancel, add_sub_assoc] using h1.add h2
    have hlb : (ξ_rc q ω * (ξ_rc q ω)ᵀ - ((1 / 4 : ℝ) * (n_c q : ℝ)) • 1).PosSemidef := by
      have hsum := (hξ_ge_Qp.add (hgr.add hEPE_ub)).add
        (Matrix.PosSemidef.one.smul (show (0 : ℝ) ≤ (1 / 16 : ℝ) * (n_c q : ℝ) by positivity))
      convert hsum using 1
      rw [hξ_Qp]; ext i j; simp; ring
    let _ : Nonempty (Fin (m_r q)) := ⟨⟨0, hmrq⟩⟩
    have hmin_ge : (1 / 4 : ℝ) * (n_c q : ℝ) ≤
        (posSemidef_mul_transpose (ξ_rc q ω)).isHermitian.minEigenvalue :=
      le_minEigenvalue_of_posSemidef_sub_smul (posSemidef_mul_transpose (ξ_rc q ω)).isHermitian hlb
    have hpd : (ξ_rc q ω * (ξ_rc q ω)ᵀ).PosDef :=
      ((posSemidef_mul_transpose (ξ_rc q ω)).isHermitian.posDef_iff_minEigenvalue_pos).mpr
        (lt_of_lt_of_le (by positivity) hmin_ge)
    set S := CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ)
    have hS_inv_sq : ‖S⁻¹‖ ^ 2 ≤ 4 / (n_c q : ℝ) := by
      rw [← l2_opNorm_mul_transpose_self S⁻¹, hpd.inv_cfc_sqrt_mul_transpose,
        hpd.l2_opNorm_inv_eq_inv_minEigenvalue]
      calc (hpd.isHermitian.minEigenvalue)⁻¹ ≤ ((1 / 4 : ℝ) * (n_c q : ℝ))⁻¹ :=
            inv_anti₀ (by positivity) hmin_ge
        _ = 4 / (n_c q : ℝ) := by ring
    let R : Matrix (Fin (n_c q)) (Fin k₀) ℝ := Acᵀ * (Ac * Acᵀ)⁻¹
    have hAc_R : Ac * R = 1 := by
      dsimp only [R]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAc_det]
    have hW_eq : W_r q = ξ_rc q ω * R - ε_rc q ω * R := by
      calc W_r q = W_r q * (Ac * R) + ε_rc q ω * R - ε_rc q ω * R := by
            rw [hAc_R, Matrix.mul_one, add_sub_cancel_right]
        _ = (W_r q * Ac + ε_rc q ω) * R - ε_rc q ω * R := by
            rw [Matrix.add_mul, Matrix.mul_assoc]
        _ = ξ_rc q ω * R - ε_rc q ω * R := rfl
    have hR_norm : ‖R‖ ≤ Real.sqrt (2 / (n_c q : ℝ)) := by
      have hRtR : Rᵀ * R = (Ac * Acᵀ)⁻¹ := by
        have hG_symm : (Ac * Acᵀ)ᵀ = Ac * Acᵀ := by simp
        have hGi_symm : ((Ac * Acᵀ)⁻¹)ᵀ = (Ac * Acᵀ)⁻¹ := by
          rw [Matrix.transpose_nonsing_inv, hG_symm]
        calc Rᵀ * R = ((Ac * Acᵀ)⁻¹ * Ac) * (Acᵀ * (Ac * Acᵀ)⁻¹) := by
              simp [R, Matrix.transpose_mul, hGi_symm, Matrix.mul_assoc]
          _ = (Ac * Acᵀ)⁻¹ * ((Ac * Acᵀ) * (Ac * Acᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
          _ = (Ac * Acᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hAc_det, Matrix.mul_one]
      have hsq : ‖R‖ ^ 2 ≤ 2 / (n_c q : ℝ) := by
        rw [← l2_opNorm_transpose_mul_self R, hRtR]; exact hAc_inv
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hSξ_le : ‖S⁻¹ * ξ_rc q ω‖ ≤ 1 := by
      have hsq : ‖S⁻¹ * ξ_rc q ω‖ ^ 2 ≤ 1 := by
        have hSt : (S⁻¹)ᵀ = S⁻¹ := hpd.inv_cfc_sqrt_transpose
        have hmul : (S⁻¹ * ξ_rc q ω) * (S⁻¹ * ξ_rc q ω)ᵀ =
            S⁻¹ * (ξ_rc q ω * (ξ_rc q ω)ᵀ) * S⁻¹ := by
          rw [Matrix.transpose_mul, hSt]; simp only [Matrix.mul_assoc]
        rw [← l2_opNorm_mul_transpose_self, hmul, hpd.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt]
        exact Matrix.l2_opNorm_one_le
      nlinarith [norm_nonneg (S⁻¹ * ξ_rc q ω)]
    have hPR : P_α q ω * R = R := by
      have hP1 : P_α q ω = Acᵀ * (Ac * Acᵀ)⁻¹ * Ac := rfl
      calc P_α q ω * R = (Acᵀ * (Ac * Acᵀ)⁻¹) * (Ac * R) := by simp only [hP1, Matrix.mul_assoc]
        _ = R := by rw [hAc_R, Matrix.mul_one]
    have hER_norm : ‖ε_rc q ω * R‖ ≤ Real.sqrt (1 / 8 : ℝ) := by
      have hEP_sq : ‖ε_rc q ω * P_α q ω‖ ^ 2 ≤ (n_c q : ℝ) / 16 := by
        have hPs := (hP_bd q ω).1.isHermitian.eq
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hPs
        rw [← l2_opNorm_mul_transpose_self, show (ε_rc q ω * P_α q ω) * (ε_rc q ω * P_α q ω)ᵀ =
            ε_rc q ω * (P_α q ω * P_α q ω) * (ε_rc q ω)ᵀ by
          rw [Matrix.transpose_mul, hPs]; simp only [Matrix.mul_assoc]]
        have hPP : P_α q ω * P_α q ω = P_α q ω := by
          have hP1 : P_α q ω = Acᵀ * (Ac * Acᵀ)⁻¹ * Ac := rfl
          calc P_α q ω * P_α q ω
              = Acᵀ * ((Ac * Acᵀ)⁻¹ * ((Ac * Acᵀ) * (Ac * Acᵀ)⁻¹)) * Ac := by
                simp only [hP1, Matrix.mul_assoc]
            _ = P_α q ω := by
                rw [Matrix.mul_nonsing_inv _ hAc_det, Matrix.mul_one]
                simp only [hP1, Matrix.mul_assoc]
        rw [hPP]; exact hepe
      have hEP_le : ‖ε_rc q ω * P_α q ω‖ ≤ Real.sqrt ((n_c q : ℝ) / 16) :=
        (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hEP_sq)
      calc ‖ε_rc q ω * R‖ = ‖(ε_rc q ω * P_α q ω) * R‖ := by rw [Matrix.mul_assoc, hPR]
        _ ≤ ‖ε_rc q ω * P_α q ω‖ * ‖R‖ := l2_opNorm_mul_le _ _
        _ ≤ Real.sqrt ((n_c q : ℝ) / 16) * Real.sqrt (2 / (n_c q : ℝ)) :=
            mul_le_mul hEP_le hR_norm (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (1 / 8 : ℝ) := by
            rw [← Real.sqrt_mul (by positivity),
              show (n_c q : ℝ) / 16 * (2 / (n_c q : ℝ)) = 1 / 8 by field_simp [hnc_r.ne']; norm_num]
    have hSinv_le : ‖S⁻¹‖ ≤ Real.sqrt (4 / (n_c q : ℝ)) :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hS_inv_sq)
    have hSW_le : ‖S⁻¹ * W_r q‖ ≤ 3 / Real.sqrt (n_c q : ℝ) := by
      rw [hW_eq, Matrix.mul_sub]
      calc ‖S⁻¹ * (ξ_rc q ω * R) - S⁻¹ * (ε_rc q ω * R)‖
          ≤ ‖(S⁻¹ * ξ_rc q ω) * R‖ + ‖S⁻¹ * (ε_rc q ω * R)‖ := by
            rw [Matrix.mul_assoc S⁻¹]; exact norm_sub_le _ _
        _ ≤ ‖S⁻¹ * ξ_rc q ω‖ * ‖R‖ + ‖S⁻¹‖ * ‖ε_rc q ω * R‖ :=
            add_le_add (l2_opNorm_mul_le _ _) (l2_opNorm_mul_le _ _)
        _ ≤ 1 * Real.sqrt (2 / (n_c q : ℝ)) +
              Real.sqrt (4 / (n_c q : ℝ)) * Real.sqrt (1 / 8 : ℝ) :=
            add_le_add (mul_le_mul hSξ_le hR_norm (norm_nonneg _) zero_le_one)
              (mul_le_mul hSinv_le hER_norm (norm_nonneg _) (Real.sqrt_nonneg _))
        _ = (Real.sqrt 2 + Real.sqrt (1 / 2 : ℝ)) / Real.sqrt (n_c q : ℝ) := by
            have h4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            have h2_8 : 2 * Real.sqrt (1 / 8 : ℝ) = Real.sqrt (1 / 2 : ℝ) := by
              calc 2 * Real.sqrt (1 / 8 : ℝ)
                  = Real.sqrt 4 * Real.sqrt (1 / 8 : ℝ) := by rw [h4]
                _ = Real.sqrt (4 * (1 / 8 : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
                _ = Real.sqrt (1 / 2 : ℝ) := by norm_num
            rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), h4,
              div_mul_eq_mul_div, h2_8]; ring
        _ ≤ 3 / Real.sqrt (n_c q : ℝ) := by
            have hs2 : Real.sqrt 2 < 2 :=
              (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
            have hs12 : Real.sqrt (1 / 2 : ℝ) < 1 :=
              (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
            gcongr; linarith
    have hSW_sq : ‖S⁻¹ * W_r q‖ ^ 2 ≤ 9 / (n_c q : ℝ) := by
      calc ‖S⁻¹ * W_r q‖ ^ 2 ≤ (3 / Real.sqrt (n_c q : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hSW_le 2
        _ = 9 / (n_c q : ℝ) := by rw [div_pow, Real.sq_sqrt hnc_r.le]; norm_num
    exact ⟨hpd, hS_inv_sq, hSW_sq⟩
  exact ⟨hMain_wp.mono (Eventually.of_forall fun _ _ h ↦ h.1),
    hMain_wp.mono (Eventually.of_forall fun _ _ h ↦ h.2.1),
    hMain_wp.mono (Eventually.of_forall fun _ _ h ↦ h.2.2)⟩

/-- Verifies PRPS Condition `(17)` (`eq:add_cond`) for Rademacher PRPS models when
`n ≤ C_n * n_c` and `m_r^2 / n_c → 0`. -/
theorem hadd_cond_rademacher (α_idx ε_idx k₀ : ℕ) (hk₀ : 0 < k₀) (hne : α_idx ≠ ε_idx)
    (m_pa m_rr s_nr n n_c : ℕ → ℕ) (hnc_le : ∀ q, n_c q ≤ n q)
    (h2m : ∀ q, 2 * m_pa q ≤ s_nr q) (hm_r_pos : ∀ᶠ q in atTop, 0 < m_pa q + m_rr q)
    (hnc_pos : ∀ᶠ q in atTop, 0 < n_c q) (hnc_top : Tendsto n_c atTop atTop)
    (hmr_rate : Tendsto (fun q ↦ (m_pa q + m_rr q : ℝ) ^ 2 / (n_c q : ℝ)) atTop (𝓝 0))
    (C_n : ℝ) (hCn : 0 < C_n) (hn_nc : ∀ᶠ q in atTop, (n q : ℝ) ≤ C_n * (n_c q : ℝ))
    (W_r : ∀ q, Matrix (Fin (m_pa q + m_rr q)) (Fin k₀) ℝ) :
    let α := fun q ω ↦ rademacherMatrixSlice α_idx k₀ (n q) ω
    let ε₀ := fun q ω ↦ rademacherMatrixSlice ε_idx (m_rr q + s_nr q) (n q) ω
    let ε_r := fun q ω ↦
      firstRows (prpsStack (disjointPairAa (m_pa q) (m_rr q) (s_nr q)) (ε₀ q ω))
    let ξ_rc := fun q ω ↦ W_r q * negControlSubmatrix (hnc_le q) (α q ω) +
      negControlSubmatrix (hnc_le q) (ε_r q ω)
    let ξ_rd := fun q ω ↦ W_r q * nonControlSubmatrix (hnc_le q) (α q ω) +
      nonControlSubmatrix (hnc_le q) (ε_r q ω)
    IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop (fun q ω ↦
      ‖(CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹ * (ξ_rd q ω * (ξ_rd q ω)ᵀ) *
        (CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹‖) (fun _ ↦ 1) := by
  intro α ε₀ ε_r ξ_rc ξ_rd
  obtain ⟨hpd_wp, hSinv_wp, hSW_wp⟩ := posDef_xi_rc_and_conj_bound_rademacher α_idx ε_idx k₀ hk₀
    hne m_pa m_rr s_nr n n_c hnc_le h2m hm_r_pos hnc_pos hnc_top hmr_rate W_r
  have hSinv_O : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹‖)
      (fun q ↦ (Real.sqrt (n_c q : ℝ))⁻¹) := by
    refine isBigO_of_le_wp (X := fun q _ ↦ 2 * (Real.sqrt (n_c q : ℝ))⁻¹)
      (hSinv_wp.mono (hnc_pos.mono fun q hncq ω hsq ↦ ?_))
      (isBigOInProb_of_le_const (C := 2) (Eventually.of_forall fun q _ ↦ by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _))),
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]))
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
    have h1 := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [Real.sqrt_div (by norm_num), h4, div_eq_mul_inv] at h1
  have hSW_O : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹ * W_r q‖)
      (fun q ↦ (Real.sqrt (n_c q : ℝ))⁻¹) := by
    refine isBigO_of_le_wp (X := fun q _ ↦ 3 * (Real.sqrt (n_c q : ℝ))⁻¹)
      (hSW_wp.mono (hnc_pos.mono fun q hncq ω hsq ↦ ?_))
      (isBigOInProb_of_le_const (C := 3) (Eventually.of_forall fun q _ ↦ by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _))),
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]))
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
    have h1 := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [Real.sqrt_div (by norm_num), h9, div_eq_mul_inv] at h1
  have hαd_O : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖nonControlSubmatrix (hnc_le q) (α q ω)‖)
      (fun q ↦ Real.sqrt (n_c q : ℝ)) := by
    have hα_O := norm_cols_isBigOInProb (μ := fun _ ↦ rademacherArrayMeasure) (l := atTop)
      (Eventually.of_forall fun q ↦ isZeroMeanCovFourthMomentCols_rademacher α_idx k₀ (n q))
    have hαd' := hα_O.mono_le (C := 1)
      (Y := fun q ω ↦ ‖nonControlSubmatrix (hnc_le q) (α q ω)‖)
      (Eventually.of_forall fun q ω ↦ by
        rw [one_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
        exact l2_opNorm_nonControlSubmatrix_le (hnc_le q) _)
    exact hαd'.mono (C := Real.sqrt C_n) (s := fun q ↦ Real.sqrt (n_c q : ℝ))
      (hn_nc.mono fun q hq ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
          ← Real.sqrt_mul hCn.le]
        exact Real.sqrt_le_sqrt hq)
  have hmr_le_nc : ∀ᶠ q in atTop, (m_pa q + m_rr q : ℝ) ≤ (n_c q : ℝ) := by
    filter_upwards [hnc_pos, hmr_rate.eventually (Metric.ball_mem_nhds 0 one_pos)] with q hncq hlt
    have hnc_r : (0 : ℝ) < n_c q := Nat.cast_pos.mpr hncq
    have hnc_ge1 : (1 : ℝ) ≤ n_c q := by exact_mod_cast hncq
    have hdiv : (m_pa q + m_rr q : ℝ) ^ 2 / (n_c q : ℝ) < 1 := by
      simpa [Real.dist_eq, abs_of_nonneg (div_nonneg (sq_nonneg _) hnc_r.le)] using hlt
    have hsq : (m_pa q + m_rr q : ℝ) ^ 2 < (n_c q : ℝ) := (div_lt_one hnc_r).mp hdiv
    by_cases h1 : (m_pa q + m_rr q : ℝ) ≤ 1
    · linarith
    · nlinarith
  have hεd_O : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖nonControlSubmatrix (hnc_le q) (ε_r q ω)‖)
      (fun q ↦ Real.sqrt (n_c q : ℝ)) := by
    have hεr_O := opNorm_disjointPairAa_rademacher_isBigO ε_idx m_pa m_rr s_nr n h2m
    have hεd' := hεr_O.mono_le (C := 1)
      (Y := fun q ω ↦ ‖nonControlSubmatrix (hnc_le q) (ε_r q ω)‖)
      (Eventually.of_forall fun q ω ↦ by
        rw [one_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
        exact l2_opNorm_nonControlSubmatrix_le (hnc_le q) _)
    exact hεd'.mono (C := Real.sqrt (1 + C_n)) (s := fun q ↦ Real.sqrt (n_c q : ℝ))
      ((hmr_le_nc.and hn_nc).mono fun q ⟨hmr, hnq⟩ ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
          ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith))
  have hSξd_O : IsBigOInProb (fun _ ↦ rademacherArrayMeasure) atTop
      (fun q ω ↦ ‖(CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹ * ξ_rd q ω‖) (fun _ ↦ 1) := by
    have h1 := (hSW_O.mul hαd_O).mono (C := 1) (s := fun _ ↦ (1 : ℝ))
      (hnc_pos.mono fun q hncq ↦ by
        have hnc_r : (0 : ℝ) < n_c q := Nat.cast_pos.mpr hncq
        rw [one_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)), inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hnc_r)]
        simp)
    have h2 := (hSinv_O.mul hεd_O).mono (C := 1) (s := fun _ ↦ (1 : ℝ))
      (hnc_pos.mono fun q hncq ↦ by
        have hnc_r : (0 : ℝ) < n_c q := Nat.cast_pos.mpr hncq
        rw [one_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)), inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hnc_r)]
        simp)
    refine (h1.add h2).mono_le (C := 1)
      (Y := fun q ω ↦ ‖(CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹ * ξ_rd q ω‖)
      (Eventually.of_forall fun q ω ↦ ?_)
    rw [one_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (add_nonneg
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
    dsimp only [ξ_rd]
    rw [Matrix.mul_add, ← Matrix.mul_assoc]
    exact (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul_le _ _) (l2_opNorm_mul_le _ _))
  refine ((hSξd_O.pow 2).congr_withProb (hpd_wp.mono (Eventually.of_forall fun q ω hpd ↦ ?_))).mono
    (C := 1) (Eventually.of_forall fun _ ↦ by simp)
  rw [← l2_opNorm_mul_transpose_self]
  congr 1
  have htr : ((CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹)ᵀ =
      (CFC.sqrt (ξ_rc q ω * (ξ_rc q ω)ᵀ))⁻¹ := hpd.inv_cfc_sqrt_transpose
  rw [Matrix.transpose_mul, htr]; simp only [Matrix.mul_assoc]

end RademacherPrpsXiRc

end Papers.arxiv_2310_01918
