module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long He, Ho-Yin Mak, "Prescriptive PCA:
   Dimensionality Reduction for Two-stage Stochastic Optimization", arXiv:2306.02223 (v1),
   https://arxiv.org/abs/2306.02223, DOI: https://doi.org/10.1145/3580305.3599474. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02223.PersistencyMoment
public import Papers.arxiv_2306_02223.Transshipment
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Prescriptive PCA Semidefinite Dual Reformulation, Strong Duality, and Kernel Obstructions

Semidefinite dual reformulations of the Prescriptive PCA min-max problem (both the unconditional
repaired formulation incorporating the entrywise `X ≥ 0` dual slack and the literal equality
formulation under strict positive definiteness), specialization to two-stage transshipment, and
counterexamples characterizing the transpose-kernel obstruction (`arXiv:2306.02223v1`).

## Main declarations
- `persistency_bound_le_persistencyDualObj_repaired`, `exists_persistencyDualFeasibleRepaired`,
  `exists_persistencyMomentFeasible_zero_of_posSemidef`, `persistencyBound_zero_eq_sInf_repaired`,
  `ppcaPrimalObj_eq_sInf_repaired`, `sInf_ppcaPrimalObj_eq_sInf_repaired`,
  `sampleTransshipmentProblem_sInf_ppcaPrimalObj_eq_repaired`.
- `PersistencyMomentFeasibleNoNonnegX`, `PersistencyMomentFeasible.toNoNonnegX`,
  `persistencyBoundNoNonnegX`, `ker_transpose_eq_bot_of_persistencyDualFeasibleLiteral`,
  `ker_transpose_eq_bot_of_persistencyDualFeasibleLiteral_posDef`,
  `surjective_mulVec_of_ker_transpose_eq_bot`,
  `persistencyMomentFeasibleNoNonnegX_iff_of_surjective`.
- `persistencyBound_zero_eq_sInf_literal`, `sInf_ppcaPrimalObj_eq_sInf_literal`,
  `literal_prop4_fin_two_witness`, `literal_prop4_infeasible_of_ker_transpose_ne_bot`,
  `literal_prop4_counterexample_two_by_one`, `literal_prop4_counterexample_transshipment`.

## Source correspondence
Formalizes Proposition `\label{prop:PPCA_SDP}` (`\eqref{eq:min-min}`–`\eqref{eq:dual-constraints}`,
`main.tex:288-309`) and Appendix A.1 of `main.tex`
(`arXiv:2306.02223v1`).

## Formalization notes
1. Appendix A.1 omits `X \ge 0` from `\eqref{eq:persistency}`, yielding the equality
   `G_{33} = \sum_{i=1}^m \beta_i a_i a_i^T` in `\eqref{eq:dual-constraints}` instead of
   `G_{33} \le \sum_{i=1}^m \beta_i a_i a_i^T`. Even positive semidefiniteness of `\eqref{eq:G}`
   forces `\ker(A^T) = \{0\}` (`ker_transpose_eq_bot_of_persistencyDualFeasibleLiteral`), making
   the literal dual infeasible whenever `\ker(A^T) \ne \{0\}`
   (`literal_prop4_infeasible_of_ker_transpose_ne_bot`, `literal_prop4_counterexample_two_by_one`,
   `literal_prop4_counterexample_transshipment`), whereas the repaired dual satisfies strong
   duality unconditionally under complete recourse (`sInf_ppcaPrimalObj_eq_sInf_repaired`).
-/

public section
open scoped Matrix NNReal ENNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace Papers.arxiv_2306_02223

section RepairedProp4
private lemma posSemidef_quad_add_sub_abs_le {m : Type*} [Finite m] {Q : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (i j : m) : |Q i j| ≤ (Q i i + Q j j) / 2 := by
  classical
  cases nonempty_fintype m
  have h1 := hQ.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have h2 := hQ.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hsym : Q j i = Q i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hQ.1 i) j
  simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
    add_mul, sub_mul, mul_add, mul_sub, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, hsym] at h1 h2
  rw [abs_le]; constructor <;> linarith
private lemma eq_zero_of_posSemidef_of_diag_eq_zero {m : Type*} [Finite m] {Q : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hdiag : ∀ i, Q i i = 0) : Q = 0 := by
  ext i j; have habs := posSemidef_quad_add_sub_abs_le hQ i j
  rw [hdiag i, hdiag j] at habs; norm_num at habs; exact habs
private lemma dotProduct_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (α : m → ℝ) (p : n → ℝ) : (A *ᵥ α) ⬝ᵥ p = α ⬝ᵥ (Aᵀ *ᵥ p) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma diag_le_quad_of_nonneg_of_le_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {X : Matrix n n ℝ} (hX_nn : ∀ r s, 0 ≤ X r s) {u : m → ℝ} {k : n}
    (hk1 : 1 ≤ (A *ᵥ u) k) (hu0 : ∀ r, 0 ≤ (A *ᵥ u) r) : X k k ≤ u ⬝ᵥ (Aᵀ * X * A) *ᵥ u := by
  have hXkk : 0 ≤ X k k := hX_nn k k
  have hterm : X k k ≤ (A *ᵥ u) k * (X k k * (A *ᵥ u) k) :=
    (le_mul_of_one_le_right hXkk hk1).trans (le_mul_of_one_le_left (mul_nonneg hXkk (hu0 k)) hk1)
  have hrow : X k k * (A *ᵥ u) k ≤ ∑ s : n, X k s * (A *ᵥ u) s :=
    Finset.single_le_sum (fun s _ ↦ mul_nonneg (hX_nn k s) (hu0 s)) (Finset.mem_univ k)
  have hcol : (A *ᵥ u) k * (∑ s : n, X k s * (A *ᵥ u) s) ≤ (A *ᵥ u) ⬝ᵥ X *ᵥ (A *ᵥ u) :=
    Finset.single_le_sum (fun r _ ↦ mul_nonneg (hu0 r)
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hX_nn r s) (hu0 s))) (Finset.mem_univ k)
  have hquad : (A *ᵥ u) ⬝ᵥ X *ᵥ (A *ᵥ u) = u ⬝ᵥ (Aᵀ * X * A) *ᵥ u := by
    rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  exact hquad ▸ hterm.trans ((mul_le_mul_of_nonneg_left hrow (hu0 k)).trans hcol)
private lemma trace_transpose_mul_symm {n : Type*} [Fintype n] (Λ : Matrix.SymmFrobenius n)
    (S : Matrix n n ℝ) : (∑ i : n, ∑ j : n, Λ.toMatrix i j * S i j) = (Λ.toMatrix * S).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Λ.toMatrix_apply_comm]
private lemma trace_neg_half_one_mul {n : Type*} [Fintype n] [DecidableEq n] (Y : Matrix n n ℝ) :
    2 * (∑ i : n, ∑ j : n, (-(1 / 2 : ℝ) • (1 : Matrix n n ℝ)) i j * Y i j) = -Y.trace := by
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_mul_diag_mul_quad {m n : Type*} [Fintype m] [Fintype n] (A : Matrix n m ℝ)
    (X : Matrix n n ℝ) (β : m → ℝ) : (∑ r : n, ∑ s : n, (∑ i : m, β i • rankOneRow A i) r s *
      X r s) = ∑ i : m, β i * (Aᵀ * X * A) i i := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, rankOneRow_apply, smul_eq_mul, Finset.sum_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma toMatrix_sum_symmRankOne {m n : Type*} [Fintype m] (A : Matrix n m ℝ) (β : m → ℝ) :
    (∑ i : m, β i • symmRankOne A i).toMatrix = ∑ i : m, β i • rankOneRow A i := by
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, toMatrix_symmRankOne]

/-- Weak duality for the repaired inner persistency semidefinite program: any primal-feasible
`(p, Y, X)` at `(0, Sₑ)` and repaired dual-feasible `(α, β, ν, γ, g₃, Λ, G₃₃)` satisfy
`Y.trace ≤ persistencyDualObj b Sₑ α β ν Λ`. -/
theorem persistency_bound_le_persistencyDualObj_repaired {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} {Sₑ : Matrix n n ℝ} {p : n → ℝ}
    {Y X : Matrix n n ℝ} (hfeas : PersistencyMomentFeasible A b 0 Sₑ p Y X) {α β : m → ℝ} {ν : ℝ}
    {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n}
    (hdual : PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃) :
    Y.trace ≤ persistencyDualObj b Sₑ α β ν Λ := by
  rw [persistencyMomentFeasible_iff] at hfeas; rw [persistencyDualFeasibleRepaired_iff] at hdual
  let M := Matrix.SymmFrobenius.ofIsSymm (persistencyMomentMatrix 0 Sₑ p Y X)
    (Matrix.isHermitian_iff_isSymm.mp hfeas.2.2.2.2.isHermitian)
  have hGM : 0 ≤ inner ℝ (symmDualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ
      (-(1 / 2 : ℝ) • 1) G₃₃) M := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_symmDualSDPBlockMatrix,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact hdual.2.2.trace_mul_nonneg hfeas.2.2.2.2
  rw [inner_symmDualSDPBlockMatrix] at hGM
  have hp_bd : 2 * (∑ j : n, g₃ j * p j) ≤ α ⬝ᵥ b := by
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_right (hdual.1 j) (hfeas.2.2.1 j)
    have heq : 2 * (∑ j : n, (1 / 2 : ℝ) * (A *ᵥ α) j * p j) = α ⬝ᵥ b := by
      rw [← hfeas.1, ← dotProduct_mulVec_transpose A α p]; simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hX_bd : (∑ r : n, ∑ s : n, G₃₃.toMatrix r s * X r s) ≤ β ⬝ᵥ (fun i ↦ b i ^ 2) :=
    (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_right (hdual.2.1 r s) (hfeas.2.2.2.1 r s)).trans_eq
      (by rw [sum_mul_diag_mul_quad]; simp only [dotProduct, hfeas.2.1])
  simp only [M, Matrix.SymmFrobenius.toMatrix_ofIsSymm, persistencyMomentMatrix_inl_inl, mul_one,
    persistencyMomentMatrix_inr_inl_inl, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    persistencyMomentMatrix_inr_inr_inl, persistencyMomentMatrix_inr_inl_inr_inl,
    persistencyMomentMatrix_inr_inr_inr_inl, persistencyMomentMatrix_inr_inr_inr_inr,
    trace_transpose_mul_symm Λ Sₑ, trace_neg_half_one_mul Y] at hGM
  rw [persistencyDualObj_apply]; linarith

private lemma exists_posDef_add_pos_eq_sum_symmRankOne {m n : Type*} [Fintype m] [Finite n]
    {A : Matrix n m ℝ} (hcr : IsCompleteRecourse A) :
    ∃ (β : m → ℝ) (G₃₃ Ξ : Matrix.SymmFrobenius n), G₃₃.toMatrix.PosDef ∧
      (∀ r s : n, 0 < Ξ.toMatrix r s) ∧ G₃₃ + Ξ = ∑ i : m, β i • symmRankOne A i := by
  classical
  cases nonempty_fintype n
  let E₀ := WithLp 2 (Matrix.SymmFrobenius n × Matrix.SymmFrobenius n)
  let K₀ : ProperCone ℝ E₀ := (ProperCone.psdCone n).prodLp (nonnegSymmCone n)
  have hK₀_sd : K₀.IsSelfDual := ProperCone.isSelfDual_prodLp_iff.mpr
    ⟨ProperCone.isSelfDual_psdCone n, isSelfDual_nonnegSymmCone n⟩
  let W : Submodule ℝ (Matrix.SymmFrobenius n) := Submodule.span ℝ (Set.range (symmRankOne A))
  let L : E₀ →L[ℝ] Wᗮ := Wᗮ.orthogonalProjectionOnto.comp
    (WithLp.fstL 2 ℝ (Matrix.SymmFrobenius n) (Matrix.SymmFrobenius n) +
      WithLp.sndL 2 ℝ (Matrix.SymmFrobenius n) (Matrix.SymmFrobenius n))
  have hadj (y : Wᗮ) : L.adjoint y =
      WithLp.toLp 2 ((y : Matrix.SymmFrobenius n), (y : Matrix.SymmFrobenius n)) := by
    apply ext_inner_left ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply, WithLp.ofLp_toLp]
    change inner ℝ (Wᗮ.orthogonalProjectionOnto (z.fst + z.snd)) y = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, inner_add_left]
    simp only [real_inner_comm]; rfl
  have hno : ¬ ∃ y : Wᗮ, L.adjoint y ∈ ProperCone.innerDual (K₀ : Set E₀) ∧ L.adjoint y ≠ 0 := by
    rintro ⟨y, hyK, hy0⟩
    rw [hadj, hK₀_sd.innerDual_eq, ProperCone.mem_prodLp_iff, WithLp.toLp_fst, WithLp.toLp_snd,
      ProperCone.mem_psdCone_iff, mem_nonnegSymmCone_iff] at hyK
    let Y : Matrix.SymmFrobenius n := y; let Q : Matrix m m ℝ := Aᵀ * Y.toMatrix * A
    have hQ_psd : Q.PosSemidef := by
      simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hyK.1.conjTranspose_mul_mul_same A
    have hQ_zero : Q = 0 := eq_zero_of_posSemidef_of_diag_eq_zero hQ_psd fun i ↦ by
      have horth := (Submodule.mem_orthogonal W Y).mp y.2 _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [symmRankOne_def, Matrix.SymmFrobenius.inner_outerSelf_left, WithLp.ofLp_toLp] at horth
      refine (?_ : Q i i = (fun r ↦ A r i) ⬝ᵥ Y.toMatrix *ᵥ (fun r ↦ A r i)).trans horth
      simp only [Q, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hY_diag (k : n) : Y.toMatrix k k = 0 := by
      obtain ⟨u, hu⟩ := hcr (WithLp.toLp 2 (Pi.single k (1 : ℝ)))
      have hu_nn : ∀ r : n, 0 ≤ (A *ᵥ u) r := fun r ↦
        le_trans (by simp [Pi.single_apply]; split_ifs <;> norm_num) (hu.le_mulVec r)
      have hle1 := diag_le_quad_of_nonneg_of_le_mulVec hyK.2 (by simpa using hu.le_mulVec k) hu_nn
      change Y.toMatrix k k ≤ u ⬝ᵥ Q *ᵥ u at hle1
      rw [hQ_zero, Matrix.zero_mulVec, dotProduct_zero] at hle1; exact le_antisymm hle1 (hyK.2 k k)
    have hY0 : (y : Matrix.SymmFrobenius n) = 0 :=
      Matrix.SymmFrobenius.toMatrix_injective (eq_zero_of_posSemidef_of_diag_eq_zero hyK.1 hY_diag)
    exact hy0 (by rw [hadj, hY0]; rfl)
  obtain ⟨z, hz_int, hLz⟩ := (hK₀_sd.isSolid.exists_mem_interior_apply_eq_zero_iff L).mpr hno
  rw [ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_psdCone_iff,
    mem_interior_nonnegSymmCone_iff] at hz_int
  have hmemW : z.fst + z.snd ∈ W := by
    have h0 : Wᗮ.orthogonalProjectionOnto (z.fst + z.snd) = 0 := hLz
    rwa [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmemW
  refine ⟨fun i ↦ c i, z.fst, z.snd, hz_int.1, hz_int.2, ?_⟩
  rw [← hc, Finsupp.sum_fintype c (fun i a ↦ a • symmRankOne A i) (fun _ ↦ zero_smul ℝ _)]

private lemma posDef_dualSDPBlockMatrix_of_lower_bound {n : Type*} [Finite n] [DecidableEq n]
    {G₃₃ : Matrix.SymmFrobenius n} (hG₃₃ : G₃₃.toMatrix.PosDef) :
    ∃ ν t : ℝ, 0 < t ∧ (dualSDPBlockMatrix ν 0 (fun _ ↦ -1) (t • (1 : Matrix n n ℝ))
      (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosDef := by
  cases nonempty_fintype n
  have hpos : ∀ Y ∈ ProperCone.innerDual (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)),
      Y ≠ 0 → 0 < inner ℝ G₃₃ Y := fun _ hY hY0 ↦
    ProperCone.inner_pos_of_mem_interior_of_mem_innerDual
      (ProperCone.mem_interior_psdCone_iff.mpr hG₃₃) hY hY0
  obtain ⟨δ, hδ, hbound⟩ := ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hpos
  rw [ProperCone.innerDual_psdCone] at hbound
  have hquad (u : n → ℝ) : δ * (u ⬝ᵥ u) ≤ u ⬝ᵥ G₃₃.toMatrix *ᵥ u := by
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 u
    have hv := hbound (Matrix.SymmFrobenius.outerSelf v) (ProperCone.outerSelf_mem_psdCone v)
    rw [Matrix.SymmFrobenius.norm_outerSelf, Matrix.SymmFrobenius.inner_outerSelf_right,
      EuclideanSpace.norm_sq_eq] at hv
    simpa only [v, WithLp.ofLp_toLp, dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self] using hv
  let ν : ℝ := (Fintype.card n : ℝ) * (2 / δ) + 1; let t : ℝ := 1 / δ + 1
  refine ⟨ν, t, by positivity, Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_dualSDPBlockMatrix ν 0 (fun _ ↦ -1)
      (-(1 / 2 : ℝ) • 1) (Matrix.isSymm_one.smul t) G₃₃.isSymm_toMatrix)) fun v hv ↦ ?_⟩
  simp only [star_trivial]; let x₁ : ℝ := v (.inl PUnit.unit)
  let x₂ : n → ℝ := fun j ↦ v (.inr (.inl j)); let x₃ : n → ℝ := fun j ↦ v (.inr (.inr j))
  have hsplit : v ⬝ᵥ (dualSDPBlockMatrix ν 0 (fun _ ↦ -1) (t • (1 : Matrix n n ℝ))
      (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix) *ᵥ v = ν * x₁ ^ 2 - 2 * (∑ j : n, x₁ * x₃ j) +
      t * (∑ j : n, x₂ j ^ 2) - (∑ j : n, x₂ j * x₃ j) + x₃ ⬝ᵥ G₃₃.toMatrix *ᵥ x₃ := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, dualSDPBlockMatrix_inl_inl,
      dualSDPBlockMatrix_inl_inr_inl, dualSDPBlockMatrix_inl_inr_inr,
      dualSDPBlockMatrix_inr_inl_inl, dualSDPBlockMatrix_inr_inl_inr_inl,
      dualSDPBlockMatrix_inr_inl_inr_inr, dualSDPBlockMatrix_inr_inr_inl,
      dualSDPBlockMatrix_inr_inr_inr_inl, dualSDPBlockMatrix_inr_inr_inr_inr, Pi.zero_apply,
      zero_mul, mul_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, ite_mul,
      mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_add,
      Finset.sum_add_distrib, Finset.sum_const_zero, zero_add]
    have hsum : x₁ * (∑ j : n, -1 * x₃ j) + (∑ j : n, x₃ j * (-1 * x₁)) +
        (∑ j : n, x₂ j * (t * x₂ j)) + ((∑ j : n, x₂ j * (-(1 / 2 : ℝ) * x₃ j)) +
          ∑ j : n, x₃ j * (-(1 / 2 : ℝ) * x₂ j)) =
        -2 * (∑ j : n, x₁ * x₃ j) + t * (∑ j : n, x₂ j ^ 2) - ∑ j : n, x₂ j * x₃ j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [x₁, x₂, x₃] at hsum ⊢; linarith [show x₁ * (ν * x₁) = ν * x₁ ^ 2 by ring, hsum]
  let sos : ℝ := x₁ ^ 2 + (1 / (2 * δ) + 1) * (∑ j : n, x₂ j ^ 2) +
    ∑ j : n, ((2 / δ) * (x₁ - (δ / 2) * x₃ j) ^ 2 + (1 / (2 * δ)) * (x₂ j - δ * x₃ j) ^ 2)
  have hsos_eq : sos = ν * x₁ ^ 2 - 2 * (∑ j : n, x₁ * x₃ j) + t * (∑ j : n, x₂ j ^ 2) -
      (∑ j : n, x₂ j * x₃ j) + δ * (x₃ ⬝ᵥ x₃) := by
    have hcard : (∑ _j : n, (2 / δ) * x₁ ^ 2) = (Fintype.card n : ℝ) * (2 / δ) * x₁ ^ 2 := by
      simp [mul_assoc]
    have hterm (j : n) : (2 / δ) * (x₁ - (δ / 2) * x₃ j) ^ 2 +
        (1 / (2 * δ)) * (x₂ j - δ * x₃ j) ^ 2 = (2 / δ) * x₁ ^ 2 - 2 * (x₁ * x₃ j) +
        (1 / (2 * δ)) * x₂ j ^ 2 - x₂ j * x₃ j + δ * (x₃ j * x₃ j) := by
      have := hδ.ne'; field_simp; ring
    simp only [sos, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcard, dotProduct,
      ← Finset.mul_sum, ν, t]; ring
  have hsos_le : sos ≤ v ⬝ᵥ (dualSDPBlockMatrix ν 0 (fun _ ↦ -1) (t • (1 : Matrix n n ℝ))
      (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix) *ᵥ v := by rw [hsplit, hsos_eq]; linarith [hquad x₃]
  have hsos_nn : 0 ≤ sos := by positivity
  refine lt_of_le_of_ne (hsos_nn.trans hsos_le) fun h0 ↦ hv ?_
  have h0' : sos = 0 := le_antisymm (h0 ▸ hsos_le) hsos_nn
  have hs1 : 0 ≤ x₁ ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (1 / (2 * δ) + 1) * ∑ j, x₂ j ^ 2 := by positivity
  have hs3 : 0 ≤ ∑ j, ((2 / δ) * (x₁ - (δ / 2) * x₃ j) ^ 2 +
      (1 / (2 * δ)) * (x₂ j - δ * x₃ j) ^ 2) := by positivity
  have hx₁ : x₁ = 0 := sq_eq_zero_iff.mp (by linarith)
  have h2 : ∑ j, x₂ j ^ 2 = 0 := (mul_eq_zero.mp
    (by linarith : (1 / (2 * δ) + 1) * ∑ j, x₂ j ^ 2 = 0)).resolve_left (by positivity)
  have hx₂ (j : n) : x₂ j = 0 := sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h2 j (Finset.mem_univ j))
  have hx₃ (j : n) : x₃ j = 0 := by
    have hj := Finset.single_le_sum (f := fun k ↦ (2 / δ) * (x₁ - (δ / 2) * x₃ k) ^ 2 +
      (1 / (2 * δ)) * (x₂ k - δ * x₃ k) ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j)
    have hsum0 : ∑ k, ((2 / δ) * (x₁ - (δ / 2) * x₃ k) ^ 2 +
        (1 / (2 * δ)) * (x₂ k - δ * x₃ k) ^ 2) = 0 := by linarith
    have ht1 : 0 ≤ (2 / δ) * (x₁ - (δ / 2) * x₃ j) ^ 2 := by positivity
    have ht2 : 0 ≤ (1 / (2 * δ)) * (x₂ j - δ * x₃ j) ^ 2 := by positivity
    have hsq : (x₂ j - δ * x₃ j) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith : (1 / (2 * δ)) * (x₂ j - δ * x₃ j) ^ 2 = 0)).resolve_left
        (by positivity)
    rw [hx₂ j, zero_sub, neg_sq, mul_pow, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff] at hsq
    exact hsq.resolve_left hδ.ne'
  ext a; rcases a with ⟨⟨⟩⟩ | (j | j) <;> [exact hx₁; exact hx₂ j; exact hx₃ j]

/-- Under complete recourse, dual feasibility, and positive semidefiniteness of `Sₑ`, the zero-mean
persistency moment relaxation is feasible and satisfies `0 ≤ persistencyBound A b 0 Sₑ`. -/
theorem exists_persistencyMomentFeasible_zero_of_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {Sₑ : Matrix n n ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (hSₑ : Sₑ.PosSemidef) :
    (∃ p Y X, PersistencyMomentFeasible A b 0 Sₑ p Y X) ∧ 0 ≤ persistencyBound A b 0 Sₑ := by
  classical
  have hmem : MemLp (id : EuclideanSpace ℝ n → EuclideanSpace ℝ n) 2
      (ProbabilityTheory.multivariateGaussian 0 Sₑ) := IsGaussian.memLp_two_id
  have hmean : (∫ z, id z ∂ProbabilityTheory.multivariateGaussian 0 Sₑ).ofLp = 0 := by
    rw [show (fun z : EuclideanSpace ℝ n ↦ id z) = fun z ↦ z from rfl,
      ProbabilityTheory.integral_id_multivariateGaussian, WithLp.ofLp_zero]
  have hsm : ProbabilityTheory.secondMomentMatrix
      (ProbabilityTheory.multivariateGaussian 0 Sₑ) id = Sₑ := by
    rw [ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hmem, Measure.map_id, hmean,
      Matrix.vecMulVec_zero, add_zero]
    ext i j; rw [TauCeti.covMatrix_apply, covariance_eval_multivariateGaussian hSₑ]
  obtain ⟨p, Y, X, hfeas, _⟩ := exists_persistencyMomentFeasible_of_memLp hcr hd hmem
  rw [hmean, hsm] at hfeas
  have hle : ∫ z, recourseValue A b z ∂ProbabilityTheory.multivariateGaussian 0 Sₑ ≤
      persistencyBound A b 0 Sₑ := by
    have hbd := persistency_bound_le hcr hd hmem; rwa [hmean, hsm] at hbd
  have ⟨w₀, hw₀⟩ := hd; let L : StrongDual ℝ (EuclideanSpace ℝ n) := innerSL ℝ (WithLp.toLp 2 w₀)
  have hint_lin : ∫ z, L z ∂ProbabilityTheory.multivariateGaussian 0 Sₑ = 0 := by
    rw [show (∫ z, L z ∂ProbabilityTheory.multivariateGaussian 0 Sₑ) =
      L (∫ z, z ∂ProbabilityTheory.multivariateGaussian 0 Sₑ) from
      L.integral_comp_comm IsGaussian.integrable_fun_id,
      ProbabilityTheory.integral_id_multivariateGaussian, map_zero]
  have h0_le : 0 ≤ ∫ z, recourseValue A b z ∂ProbabilityTheory.multivariateGaussian 0 Sₑ := by
    rw [← hint_lin]; refine integral_mono (L.integrable_comp IsGaussian.integrable_fun_id)
      (integrable_recourseValue_of_memLp hcr hd (hmem.mono_exponent one_le_two)) fun z ↦ ?_
    have hLz : L z = recourseDualObj z w₀ := by
      simp [L, recourseDualObj_apply, PiLp.inner_apply, dotProduct, mul_comm]
    exact hLz ▸ recourseDualObj_le_recourseValue hcr hw₀
  exact ⟨⟨p, Y, X, hfeas⟩, h0_le.trans hle⟩

/-- Under complete recourse, the repaired inner persistency dual semidefinite program admits a
feasible solution. -/
theorem exists_persistencyDualFeasibleRepaired {m n : Type*} [Fintype m] [Finite n]
    [DecidableEq n] {A : Matrix n m ℝ} (hcr : IsCompleteRecourse A) :
    ∃ α β ν γ g₃ Λ G₃₃, PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ := by
  obtain ⟨β, G₃₃, Ξ, hG₃₃_pd, hΞ_pos, hsum⟩ := exists_posDef_add_pos_eq_sum_symmRankOne hcr
  obtain ⟨ν, t, _, hG_pd⟩ := posDef_dualSDPBlockMatrix_of_lower_bound hG₃₃_pd
  let Λ := Matrix.SymmFrobenius.ofIsSymm (t • (1 : Matrix n n ℝ)) (Matrix.isSymm_one.smul t)
  refine ⟨0, β, ν, 0, fun _ ↦ -1, Λ, G₃₃, persistencyDualFeasibleRepaired_iff.mpr ⟨fun _ ↦ by simp,
    fun r s ↦ ?_,
    by simpa only [Λ, Matrix.SymmFrobenius.toMatrix_ofIsSymm, smul_zero] using hG_pd.posSemidef⟩⟩
  have hmat := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hsum) r) s
  rw [map_add, toMatrix_sum_symmRankOne, Matrix.add_apply] at hmat; linarith [hΞ_pos r s]

private lemma eq_zero_of_forall_add_mul_nonneg {c d : ℝ} (h : ∀ r : ℝ, 0 ≤ c + r * d) : d = 0 := by
  by_contra hd; linarith [h (-(c + 1) / d), div_mul_cancel₀ (-(c + 1)) hd]
private lemma nonneg_of_forall_nonneg_add_mul_nonneg {c d : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → 0 ≤ c + r * d) : 0 ≤ d := by
  by_contra! hd; have hr : 0 ≤ (|c| + 1) / (-d) := div_nonneg (by positivity) (by linarith)
  have hmul : (|c| + 1) / (-d) * d = -(|c| + 1) := by have : d ≠ 0 := hd.ne; field_simp
  linarith [h _ hr, le_abs_self c, hmul]
private def blkSub {k n : Type*} (f : n → k) (M : Matrix.SymmFrobenius k) :
    Matrix.SymmFrobenius n := Matrix.SymmFrobenius.ofIsSymm (M.toMatrix.submatrix f f)
  (by ext i j; exact M.toMatrix_apply_comm (f j) (f i))
@[simp] private lemma toMatrix_blkSub {k n : Type*} (f : n → k) (M : Matrix.SymmFrobenius k)
    (i j : n) : (blkSub f M).toMatrix i j = M.toMatrix (f i) (f j) :=
  congrFun (congrFun (Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _) i) j
private noncomputable def sdpDualBlk {m n : Type*} [Fintype m] [DecidableEq n] (useX : ℝ)
    (A : Matrix n m ℝ) (α β : m → ℝ) (ν : ℝ) (γ ρ : n → ℝ) (Λ Ξ : Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius (Unit ⊕ n ⊕ n) :=
  symmDualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) ((1 / 2 : ℝ) • (A *ᵥ α - ρ)) Λ (-(1 / 2 : ℝ) • 1)
    ((∑ i : m, β i • symmRankOne A i) - useX • Ξ)

private lemma sdpDualBlk_combo {m n : Type*} [Fintype m] [DecidableEq n] (useX : ℝ)
    (A : Matrix n m ℝ) {a b' : ℝ} (hab : a + b' = 1) (α₁ α₂ β₁ β₂ : m → ℝ) (ν₁ ν₂ : ℝ)
    (γ₁ γ₂ ρ₁ ρ₂ : n → ℝ) (Λ₁ Λ₂ Ξ₁ Ξ₂ : Matrix.SymmFrobenius n) :
    a • sdpDualBlk useX A α₁ β₁ ν₁ γ₁ ρ₁ Λ₁ Ξ₁ + b' • sdpDualBlk useX A α₂ β₂ ν₂ γ₂ ρ₂ Λ₂ Ξ₂ =
      sdpDualBlk useX A (a • α₁ + b' • α₂) (a • β₁ + b' • β₂) (a * ν₁ + b' * ν₂)
        (a • γ₁ + b' • γ₂) (a • ρ₁ + b' • ρ₂) (a • Λ₁ + b' • Λ₂) (a • Ξ₁ + b' • Ξ₂) := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  have hA : A *ᵥ (a • α₁ + b' • α₂) = a • (A *ᵥ α₁) + b' • (A *ᵥ α₂) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  ext r s; rcases r with ⟨⟨⟩⟩ | (i | i) <;> rcases s with ⟨⟨⟩⟩ | (j | j)
  all_goals simp only [sdpDualBlk, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
    toMatrix_symmDualSDPBlockMatrix, dualSDPBlockMatrix_inl_inl, dualSDPBlockMatrix_inl_inr_inl,
    dualSDPBlockMatrix_inl_inr_inr, dualSDPBlockMatrix_inr_inl_inl,
    dualSDPBlockMatrix_inr_inl_inr_inl, dualSDPBlockMatrix_inr_inl_inr_inr,
    dualSDPBlockMatrix_inr_inr_inl, dualSDPBlockMatrix_inr_inr_inr_inl,
    dualSDPBlockMatrix_inr_inr_inr_inr, hA, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · ring
  · ring
  · ring
  · linear_combination -(1 / 2 : ℝ) * (1 : Matrix n n ℝ) j i * hab
  · ring
  · linear_combination -(1 / 2 : ℝ) * (1 : Matrix n n ℝ) i j * hab
  · simp only [map_sub, toMatrix_sum_symmRankOne, map_smul, map_add, Matrix.sub_apply,
      Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum : (∑ k : m, (a * β₁ k + b' * β₂ k) * rankOneRow A k i j) =
        a * (∑ k : m, β₁ k * rankOneRow A k i j) + b' * ∑ k : m, β₂ k * rankOneRow A k i j := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]; ring

private lemma inner_sdpDualBlk {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (useX : ℝ)
    (A : Matrix n m ℝ) (α β : m → ℝ) (ν : ℝ) (γ ρ : n → ℝ) (Λ Ξ : Matrix.SymmFrobenius n)
    (M : Matrix.SymmFrobenius (Unit ⊕ n ⊕ n)) :
    let p_M : n → ℝ := fun j ↦ M.toMatrix (.inr (.inr j)) (.inl ())
    let S_M : Matrix.SymmFrobenius n := blkSub (Sum.inr ∘ Sum.inl) M
    let Y_M : Matrix n n ℝ := Matrix.of fun i j ↦ M.toMatrix (.inr (.inr i)) (.inr (.inl j))
    let X_M : Matrix.SymmFrobenius n := blkSub (Sum.inr ∘ Sum.inr) M
    inner ℝ M (sdpDualBlk useX A α β ν γ ρ Λ Ξ) = ν * M.toMatrix (.inl ()) (.inl ()) +
      (∑ j : n, γ j * M.toMatrix (.inr (.inl j)) (.inl ())) + (α ⬝ᵥ (Aᵀ *ᵥ p_M) - ρ ⬝ᵥ p_M) +
      (Λ.toMatrix * S_M.toMatrix).trace - Y_M.trace + (∑ i : m, β i * (Aᵀ * X_M.toMatrix * A) i i) -
      useX * inner ℝ Ξ X_M := by
  intro p_M S_M Y_M X_M; rw [real_inner_comm, sdpDualBlk, inner_symmDualSDPBlockMatrix]
  have hγ : 2 * (∑ j : n, ((1 / 2 : ℝ) • γ) j * M.toMatrix (.inr (.inl j)) (.inl ())) =
      ∑ j : n, γ j * M.toMatrix (.inr (.inl j)) (.inl ()) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  have hp : 2 * (∑ j : n, ((1 / 2 : ℝ) • (A *ᵥ α - ρ)) j * p_M j) =
      α ⬝ᵥ (Aᵀ *ᵥ p_M) - ρ ⬝ᵥ p_M := by
    rw [← dotProduct_mulVec_transpose]
    simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hΛ := trace_transpose_mul_symm Λ S_M.toMatrix
  have hY : 2 * (∑ i : n, ∑ j : n, (-(1 / 2 : ℝ) • (1 : Matrix n n ℝ)) i j *
      M.toMatrix (.inr (.inr i)) (.inr (.inl j))) = -Y_M.trace := trace_neg_half_one_mul Y_M
  have hX : (∑ r : n, ∑ s : n, ((∑ i : m, β i • symmRankOne A i) - useX • Ξ).toMatrix r s *
      M.toMatrix (.inr (.inr r)) (.inr (.inr s))) =
      (∑ i : m, β i * (Aᵀ * X_M.toMatrix * A) i i) - useX * inner ℝ Ξ X_M := by
    rw [← sum_mul_diag_mul_quad A X_M.toMatrix β, Matrix.SymmFrobenius.inner_eq_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [map_sub, toMatrix_sum_symmRankOne, map_smul, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, X_M, toMatrix_blkSub, Function.comp_apply]; ring
  dsimp only [p_M, S_M] at hp hΛ; simp only [toMatrix_blkSub, Function.comp_apply] at hΛ
  linarith [hγ, hp, hΛ, hY, hX]

private abbrev DualPred (m n : Type*) := (m → ℝ) → (m → ℝ) → ℝ → (n → ℝ) → (n → ℝ) →
  Matrix.SymmFrobenius n → Matrix.SymmFrobenius n → Prop

private lemma persistencyBound_zero_eq_sInf_of_slater {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {useX : ℝ} {A : Matrix n m ℝ} {b : m → ℝ} {Sₑ : Matrix n n ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty) (hSₑ : Sₑ.PosSemidef)
    (D_ok : DualPred m n) (hD_toRep : ∀ {α β ν γ g₃ Λ G₃₃}, D_ok α β ν γ g₃ Λ G₃₃ →
      PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃)
    (hSlater : ∃ α₀ β₀ ν₀ γ₀ ρ₀ Λ₀ Ξ₀, (∀ j : n, 0 ≤ ρ₀ j) ∧ (∀ r s : n, 0 ≤ Ξ₀.toMatrix r s) ∧
      (sdpDualBlk useX A α₀ β₀ ν₀ γ₀ ρ₀ Λ₀ Ξ₀).toMatrix.PosDef)
    (hPrimalX : ∀ {p : n → ℝ} {Y X : Matrix n n ℝ}, Aᵀ *ᵥ p = b →
      (∀ i : m, (Aᵀ * X * A) i i = b i ^ 2) → (∀ j : n, 0 ≤ p j) →
      (persistencyMomentMatrix 0 Sₑ p Y X).PosSemidef →
      (∀ r s : n, 0 ≤ useX * X r s) → ∀ r s : n, 0 ≤ X r s)
    (hDual_mk : ∀ (α β : m → ℝ) (ν : ℝ) (γ ρ : n → ℝ) (Λ Ξ : Matrix.SymmFrobenius n),
      (∀ j : n, 0 ≤ ρ j) → (∀ r s : n, 0 ≤ Ξ.toMatrix r s) →
      (sdpDualBlk useX A α β ν γ ρ Λ Ξ).toMatrix.PosSemidef →
      D_ok α β ν γ ((1 / 2 : ℝ) • (A *ᵥ α - ρ)) Λ ((∑ i : m, β i • symmRankOne A i) - useX • Ξ)) :
    persistencyBound A b 0 Sₑ = sInf {v : ℝ | ∃ α β ν γ g₃ Λ G₃₃,
      D_ok α β ν γ g₃ Λ G₃₃ ∧ persistencyDualObj b Sₑ α β ν Λ = v} := by
  classical
  obtain ⟨p₀, Y₀, X₀, hfeas₀⟩ := (exists_persistencyMomentFeasible_zero_of_posSemidef hcr hd hSₑ).1
  obtain ⟨α₀, β₀, ν₀, γ₀, ρ₀, Λ₀, Ξ₀, hρ₀, hΞ₀, hpd₀⟩ := hSlater
  have hdual₀ := hDual_mk α₀ β₀ ν₀ γ₀ ρ₀ Λ₀ Ξ₀ hρ₀ hΞ₀ hpd₀.posSemidef
  let D_set : Set ℝ := {v | ∃ α β ν γ g₃ Λ G₃₃,
    D_ok α β ν γ g₃ Λ G₃₃ ∧ persistencyDualObj b Sₑ α β ν Λ = v}
  have hD_bdd : BddBelow D_set := ⟨Y₀.trace, fun _ ⟨_, _, _, _, _, _, _, hd', hv⟩ ↦
    hv ▸ persistency_bound_le_persistencyDualObj_repaired hfeas₀ (hD_toRep hd')⟩
  have hweak : persistencyBound A b 0 Sₑ ≤ sInf D_set := by
    rw [persistencyBound_apply]; refine csSup_le ⟨Y₀.trace, p₀, Y₀, X₀, hfeas₀, rfl⟩ ?_
    rintro _ ⟨p, Y, X, hfeas, rfl⟩
    exact le_csInf ⟨_, _, _, _, _, _, _, _, hdual₀, rfl⟩ fun _ ⟨_, _, _, _, _, _, _, hd', hv⟩ ↦
      hv ▸ persistency_bound_le_persistencyDualObj_repaired hfeas (hD_toRep hd')
  refine le_antisymm hweak ?_; by_contra! hlt; obtain ⟨μ₀, hpb_lt, hμ₀_lt⟩ := exists_between hlt
  let H := WithLp 2 (ℝ × Matrix.SymmFrobenius (Unit ⊕ n ⊕ n))
  let W : Set H := {w | ∃ (α β : m → ℝ) (ν : ℝ) (γ ρ : n → ℝ)
    (Λ Ξ : Matrix.SymmFrobenius n) (P : Matrix.SymmFrobenius (Unit ⊕ n ⊕ n)),
    (∀ j : n, 0 ≤ ρ j) ∧ (∀ r s : n, 0 ≤ Ξ.toMatrix r s) ∧ P.toMatrix.PosSemidef ∧
    persistencyDualObj b Sₑ α β ν Λ - μ₀ ≤ w.fst ∧ w.snd = P - sdpDualBlk useX A α β ν γ ρ Λ Ξ}
  have hW_conv : Convex ℝ W := by
    rintro w₁ ⟨α₁, β₁, ν₁, γ₁, ρ₁, Λ₁, Ξ₁, P₁, hρ₁, hΞ₁, hP₁, ht₁, hG₁⟩
      w₂ ⟨α₂, β₂, ν₂, γ₂, ρ₂, Λ₂, Ξ₂, P₂, hρ₂, hΞ₂, hP₂, ht₂, hG₂⟩ a b' ha hb' hab
    refine ⟨a • α₁ + b' • α₂, a • β₁ + b' • β₂, a * ν₁ + b' * ν₂, a • γ₁ + b' • γ₂,
      a • ρ₁ + b' • ρ₂, a • Λ₁ + b' • Λ₂, a • Ξ₁ + b' • Ξ₂, a • P₁ + b' • P₂,
      fun j ↦ add_nonneg (mul_nonneg ha (hρ₁ j)) (mul_nonneg hb' (hρ₂ j)), fun r s ↦ by
        simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hΞ₁ r s)) (mul_nonneg hb' (hΞ₂ r s)),
      by rw [map_add, map_smul, map_smul]; exact (hP₁.smul ha).add (hP₂.smul hb'), ?_,
      by change a • w₁.snd + b' • w₂.snd = _; rw [hG₁, hG₂, ← sdpDualBlk_combo useX A hab]; module⟩
    have hobj : persistencyDualObj b Sₑ (a • α₁ + b' • α₂) (a • β₁ + b' • β₂)
        (a * ν₁ + b' * ν₂) (a • Λ₁ + b' • Λ₂) =
        a * persistencyDualObj b Sₑ α₁ β₁ ν₁ Λ₁ + b' * persistencyDualObj b Sₑ α₂ β₂ ν₂ Λ₂ := by
      simp only [persistencyDualObj_apply, add_dotProduct, smul_dotProduct, map_add, map_smul,
        Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
    change _ ≤ a * w₁.fst + b' * w₂.fst; rw [hobj]
    linarith [mul_le_mul_of_nonneg_left ht₁ ha, mul_le_mul_of_nonneg_left ht₂ hb',
      show a * μ₀ + b' * μ₀ = μ₀ by linear_combination μ₀ * hab]
  have hW_ne : W.Nonempty := ⟨WithLp.toLp 2 (-μ₀, -sdpDualBlk useX A 0 0 0 0 0 0 0),
    0, 0, 0, 0, 0, 0, 0, 0, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, .zero,
    by simp [persistencyDualObj_apply], by simp⟩
  have h0_not : (0 : H) ∉ W := by
    rintro ⟨α, β, ν, γ, ρ, Λ, Ξ, P, hρ, hΞ, hP, ht, hG⟩
    have hB : (sdpDualBlk useX A α β ν γ ρ Λ Ξ).toMatrix.PosSemidef := (sub_eq_zero.mp hG.symm) ▸ hP
    have ht' : persistencyDualObj b Sₑ α β ν Λ - μ₀ ≤ 0 := ht
    linarith [csInf_le hD_bdd ⟨_, _, _, _, _, _, _, hDual_mk α β ν γ ρ Λ Ξ hρ hΞ hB, rfl⟩]
  obtain ⟨v, hv0, hv⟩ := Convex.exists_ne_zero_forall_inner_nonneg hW_conv hW_ne h0_not
  let t₀ : ℝ := v.fst; let M : Matrix.SymmFrobenius (Unit ⊕ n ⊕ n) := v.snd
  let p_M : n → ℝ := fun j ↦ M.toMatrix (.inr (.inr j)) (.inl ())
  let S_M : Matrix.SymmFrobenius n := blkSub (Sum.inr ∘ Sum.inl) M
  let Y_M : Matrix n n ℝ := Matrix.of fun i j ↦ M.toMatrix (.inr (.inr i)) (.inr (.inl j))
  let X_M : Matrix.SymmFrobenius n := blkSub (Sum.inr ∘ Sum.inr) M
  let c₀ : ℝ := -t₀ * μ₀ + Y_M.trace
  have hineq (s : ℝ) (hs : 0 ≤ s) (α β : m → ℝ) (ν : ℝ) (γ ρ : n → ℝ) (hρ : ∀ j, 0 ≤ ρ j)
      (Λ Ξ : Matrix.SymmFrobenius n) (hΞ : ∀ r s, 0 ≤ Ξ.toMatrix r s)
      (P : Matrix.SymmFrobenius (Unit ⊕ n ⊕ n)) (hP : P.toMatrix.PosSemidef) :
      0 ≤ c₀ + s * t₀ + inner ℝ M P + ρ ⬝ᵥ p_M + useX * inner ℝ Ξ X_M +
        (∑ i : m, α i * (t₀ * b i - (Aᵀ *ᵥ p_M) i)) +
        (∑ i : m, β i * (t₀ * b i ^ 2 - (Aᵀ * X_M.toMatrix * A) i i)) +
        ν * (t₀ - M.toMatrix (.inl ()) (.inl ())) -
        (∑ j : n, γ j * M.toMatrix (.inr (.inl j)) (.inl ())) +
        ((Λ.toMatrix) * (t₀ • Sₑ - S_M.toMatrix)).trace := by
    have h0 := hv (WithLp.toLp 2 (persistencyDualObj b Sₑ α β ν Λ - μ₀ + s,
      P - sdpDualBlk useX A α β ν γ ρ Λ Ξ))
      ⟨α, β, ν, γ, ρ, Λ, Ξ, P, hρ, hΞ, hP, le_add_of_nonneg_right hs, rfl⟩
    rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial,
      inner_sub_right, inner_sdpDualBlk, persistencyDualObj_apply] at h0
    have hα : t₀ * (α ⬝ᵥ b) - α ⬝ᵥ (Aᵀ *ᵥ p_M) = ∑ i : m, α i * (t₀ * b i - (Aᵀ *ᵥ p_M) i) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hβ : t₀ * (β ⬝ᵥ fun i ↦ b i ^ 2) - (∑ i : m, β i * (Aᵀ * X_M.toMatrix * A) i i) =
        ∑ i : m, β i * (t₀ * b i ^ 2 - (Aᵀ * X_M.toMatrix * A) i i) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hΛ : t₀ * (Λ.toMatrix * Sₑ).trace - (Λ.toMatrix * S_M.toMatrix).trace =
        (Λ.toMatrix * (t₀ • Sₑ - S_M.toMatrix)).trace := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [show v.ofLp.1 = t₀ from rfl, show v.ofLp.2 = M from rfl] at h0
    dsimp only [p_M, S_M, Y_M, X_M, c₀] at h0 hα hβ hΛ ⊢; linarith [h0, hα, hβ, hΛ]
  have hz : (0 : n → ℝ) ⬝ᵥ p_M = 0 := zero_dotProduct p_M
  have hlin (α β : m → ℝ) (ν : ℝ) (γ : n → ℝ) (Λ : Matrix.SymmFrobenius n) :=
    hineq 0 le_rfl α β ν γ 0 (fun _ ↦ le_rfl) Λ 0 (fun _ _ ↦ le_rfl) 0 .zero
  have ht₀_nn : 0 ≤ t₀ := nonneg_of_forall_nonneg_add_mul_nonneg fun r hr ↦ by
    simpa [hz] using hineq r hr 0 0 0 0 0 (fun _ ↦ le_rfl) 0 0 (fun _ _ ↦ le_rfl) 0 .zero
  have hM_psd : M.toMatrix.PosSemidef := by
    rw [← ProperCone.mem_psdCone_iff, ← ProperCone.innerDual_psdCone, ProperCone.mem_innerDual]
    intro P hP; rw [real_inner_comm]
    exact nonneg_of_forall_nonneg_add_mul_nonneg fun r hr ↦ by
      simpa [inner_smul_right, hz] using hineq 0 le_rfl 0 0 0 0 0 (fun _ ↦ le_rfl) 0 0
        (fun _ _ ↦ le_rfl) (r • P) (hP.smul hr)
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_nn fun ht0 ↦ hv0 ?_
    have hM_ne : M ≠ 0 := fun hM0 ↦ hv0 (WithLp.ofLp_injective 2 (Prod.ext ht0.symm hM0))
    have hpos : 0 < inner ℝ (sdpDualBlk useX A α₀ β₀ ν₀ γ₀ ρ₀ Λ₀ Ξ₀) M :=
      ProperCone.inner_pos_of_mem_interior_of_mem_innerDual (ProperCone.mem_interior_psdCone_iff.mpr
        hpd₀) ((ProperCone.innerDual_psdCone (Unit ⊕ n ⊕ n)).symm ▸ hM_psd) hM_ne
    have hle := hv (WithLp.toLp 2 (persistencyDualObj b Sₑ α₀ β₀ ν₀ Λ₀ - μ₀,
      -sdpDualBlk useX A α₀ β₀ ν₀ γ₀ ρ₀ Λ₀ Ξ₀))
      ⟨α₀, β₀, ν₀, γ₀, ρ₀, Λ₀, Ξ₀, 0, hρ₀, hΞ₀, .zero, le_rfl, by simp⟩
    rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial,
      show v.ofLp.1 = t₀ from rfl, show v.ofLp.2 = M from rfl, ← ht0, mul_zero, zero_add,
      inner_neg_right, real_inner_comm] at hle; linarith
  have hp_nn (j : n) : 0 ≤ p_M j := nonneg_of_forall_nonneg_add_mul_nonneg fun r hr ↦ by
    have := hineq 0 le_rfl 0 0 0 0 (r • Pi.single j 1)
      (fun k ↦ by simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]; split_ifs <;> positivity)
      0 0 (fun _ _ ↦ le_rfl) 0 .zero
    simpa [smul_dotProduct, Pi.single_apply] using this
  have hX_nn : ∀ r₀ s₀ : n, 0 ≤ useX * X_M.toMatrix r₀ s₀ := by
    have hmem : useX • X_M ∈ nonnegSymmCone n := by
      rw [← innerDual_nonnegSymmCone, ProperCone.mem_innerDual]; intro Ξ hΞ
      have hΞ' := mem_nonnegSymmCone_iff.mp hΞ
      exact nonneg_of_forall_nonneg_add_mul_nonneg fun r hr ↦ by
        simpa [inner_smul_left, inner_smul_right, hz, mul_left_comm] using hineq 0 le_rfl 0 0 0 0 0
          (fun _ ↦ le_rfl) 0 (r • Ξ) (fun i j ↦ by
            simp only [map_smul, Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hr (hΞ' i j))
            0 .zero
    intro r₀ s₀; simpa [map_smul] using mem_nonnegSymmCone_iff.mp hmem r₀ s₀
  have hp_eq : Aᵀ *ᵥ p_M = t₀ • b := by
    ext i; symm; rw [← sub_eq_zero]; exact eq_zero_of_forall_add_mul_nonneg fun r ↦ by
      have := hlin (r • Pi.single i 1) 0 0 0 0; simpa [Pi.single_apply, hz] using this
  have hAXA_eq (i : m) : (Aᵀ * X_M.toMatrix * A) i i = t₀ * b i ^ 2 := by
    symm; rw [← sub_eq_zero]; exact eq_zero_of_forall_add_mul_nonneg fun r ↦ by
      have := hlin 0 (r • Pi.single i 1) 0 0 0; simpa [Pi.single_apply, hz] using this
  have hm₀₀ : M.toMatrix (.inl ()) (.inl ()) = t₀ := by
    symm; rw [← sub_eq_zero]; exact eq_zero_of_forall_add_mul_nonneg fun r ↦ by
      simpa [hz] using hlin 0 0 r 0 0
  have hv_eq (j : n) : M.toMatrix (.inr (.inl j)) (.inl ()) = 0 :=
    eq_zero_of_forall_add_mul_nonneg fun r ↦ by
      have := hlin 0 0 0 ((-r) • Pi.single j 1) 0; simpa [Pi.single_apply, hz] using this
  have hS_eq : S_M.toMatrix = t₀ • Sₑ := by
    let D_S := Matrix.SymmFrobenius.ofIsSymm (t₀ • Sₑ - S_M.toMatrix)
      (((Matrix.isHermitian_iff_isSymm.mp hSₑ.isHermitian).smul t₀).sub S_M.isSymm_toMatrix)
    have hnorm0 : ‖D_S‖ ^ 2 = 0 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq]
      exact eq_zero_of_forall_add_mul_nonneg fun r ↦ by
        simpa [D_S, map_smul, Matrix.smul_mul, Matrix.trace_smul,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, hz] using hlin 0 0 0 0 (r • D_S)
    exact (sub_eq_zero.mp (congrArg Matrix.SymmFrobenius.toMatrix
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)))).symm
  have hc₀_nn : t₀ * μ₀ ≤ Y_M.trace := by
    have := hlin 0 0 0 0 0; dsimp only [c₀] at this; simpa [hz] using this
  let c : ℝ := t₀⁻¹; have hc_pos : 0 < c := inv_pos.mpr ht₀_pos
  have hct : c * t₀ = 1 := inv_mul_cancel₀ ht₀_pos.ne'
  let p : n → ℝ := c • p_M; let Y : Matrix n n ℝ := c • Y_M
  let X : Matrix n n ℝ := c • X_M.toMatrix
  have hM_blk : persistencyMomentMatrix 0 Sₑ p Y X = c • M.toMatrix := by
    ext a b'; rcases a with ⟨⟨⟩⟩ | (i | i) <;> rcases b' with ⟨⟨⟩⟩ | (j | j)
    · simp [hm₀₀, hct]
    · simp only [persistencyMomentMatrix_inl_inr_inl, Pi.zero_apply, Matrix.smul_apply, smul_eq_mul]
      rw [M.toMatrix_apply_comm (.inl ()) (.inr (.inl j)), hv_eq j, mul_zero]
    · simpa [p, p_M] using congrArg (c * ·) (M.toMatrix_apply_comm (.inr (.inr j)) (.inl ()))
    · simp [hv_eq i]
    · have hij := congrFun (congrFun hS_eq i) j
      simp only [S_M, toMatrix_blkSub, Function.comp_apply, Matrix.smul_apply, smul_eq_mul] at hij
      simp [hij, ← mul_assoc, hct]
    · simp only [persistencyMomentMatrix_inr_inl_inr_inr, Y, Y_M, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]; rw [M.toMatrix_apply_comm (.inr (.inl i)) (.inr (.inr j))]
    · simp [p, p_M]
    · simp [Y, Y_M, Matrix.of_apply]
    · simp [X, X_M, toMatrix_blkSub]
  have hp_sc : Aᵀ *ᵥ p = b := by rw [Matrix.mulVec_smul, hp_eq, smul_smul, hct, one_smul]
  have hAXA_sc (i : m) : (Aᵀ * X * A) i i = b i ^ 2 := by
    simp only [X, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hAXA_eq i,
      ← mul_assoc, hct, one_mul]
  have hp_sc_nn (j : n) : 0 ≤ p j := mul_nonneg hc_pos.le (hp_nn j)
  have hM_sc_psd : (persistencyMomentMatrix 0 Sₑ p Y X).PosSemidef := hM_blk ▸ hM_psd.smul hc_pos.le
  have hfeas : PersistencyMomentFeasible A b 0 Sₑ p Y X := persistencyMomentFeasible_iff.mpr
    ⟨hp_sc, hAXA_sc, hp_sc_nn, hPrimalX hp_sc hAXA_sc hp_sc_nn hM_sc_psd fun r s ↦ by
      simp only [X, Matrix.smul_apply, smul_eq_mul, mul_left_comm useX c]
      exact mul_nonneg hc_pos.le (hX_nn r s), hM_sc_psd⟩
  have htr : μ₀ ≤ Y.trace := by
    calc μ₀ = c * (t₀ * μ₀) := by rw [← mul_assoc, hct, one_mul]
      _ ≤ c * Y_M.trace := mul_le_mul_of_nonneg_left hc₀_nn hc_pos.le
      _ = Y.trace := by simp [Y]
  have hsup := le_csSup (bddAbove_persistencyBound hcr b 0 Sₑ) ⟨p, Y, X, hfeas, rfl⟩
  rw [persistencyBound_apply] at hpb_lt; linarith

/-- Unconditional strong duality for the repaired inner persistency semidefinite program: under
complete recourse, dual feasibility, and `Sₑ.PosSemidef`, `persistencyBound A b 0 Sₑ` equals the
infimum of `persistencyDualObj` over `PersistencyDualFeasibleRepaired`. -/
theorem persistencyBound_zero_eq_sInf_repaired {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} {Sₑ : Matrix n n ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (hSₑ : Sₑ.PosSemidef) :
    persistencyBound A b 0 Sₑ = sInf {v : ℝ | ∃ α β ν γ g₃ Λ G₃₃,
      PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ ∧
      persistencyDualObj b Sₑ α β ν Λ = v} := by
  refine persistencyBound_zero_eq_sInf_of_slater (useX := 1) hcr hd hSₑ
    (PersistencyDualFeasibleRepaired A) id ?_ (fun _ _ _ _ hX r s ↦ by simpa using hX r s) ?_
  · obtain ⟨β, G₃₃, Ξ, hG₃₃_pd, hΞ_pos, hsum⟩ := exists_posDef_add_pos_eq_sum_symmRankOne hcr
    obtain ⟨ν, t, _, hG_pd⟩ := posDef_dualSDPBlockMatrix_of_lower_bound hG₃₃_pd
    let Λ := Matrix.SymmFrobenius.ofIsSymm (t • (1 : Matrix n n ℝ)) (Matrix.isSymm_one.smul t)
    refine ⟨0, β, ν, 0, fun _ ↦ 2, Λ, Ξ, fun _ ↦ by norm_num, fun r s ↦ (hΞ_pos r s).le, ?_⟩
    have hG₃₃_eq : (∑ i : m, β i • symmRankOne A i) - (1 : ℝ) • Ξ = G₃₃ := by
      rw [one_smul]; exact (eq_sub_of_add_eq hsum).symm
    have hg₃ : ((1 / 2 : ℝ) • (A *ᵥ (0 : m → ℝ) - fun _ : n ↦ (2 : ℝ))) = fun _ ↦ -1 := by
      ext j; simp
    change (sdpDualBlk 1 A _ _ _ _ _ _ _).toMatrix.PosDef
    rw [sdpDualBlk, hG₃₃_eq, hg₃, toMatrix_symmDualSDPBlockMatrix]
    simpa only [Λ, Matrix.SymmFrobenius.toMatrix_ofIsSymm, smul_zero] using hG_pd
  · intro α β ν γ ρ Λ Ξ hρ hΞ hpsd
    refine persistencyDualFeasibleRepaired_iff.mpr ⟨fun j ↦ ?_, fun r s ↦ ?_,
      by simpa only [sdpDualBlk, toMatrix_symmDualSDPBlockMatrix] using hpsd⟩
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linarith [hρ j]
    · rw [one_smul, map_sub, toMatrix_sum_symmRankOne, Matrix.sub_apply]; linarith [hΞ r s]

private lemma sInf_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) (r : ℝ) :
    sInf ((fun v ↦ v + r) '' S) = sInf S + r := by
  have himg_bdd : BddBelow ((fun v ↦ v + r) '' S) := by
    obtain ⟨m, hm⟩ := hbdd; exact ⟨m + r, by rintro _ ⟨v, hv, rfl⟩; linarith [hm hv]⟩
  refine le_antisymm ?_
    (le_csInf (hne.image _) (by rintro _ ⟨v, hv, rfl⟩; linarith [csInf_le hbdd hv]))
  linarith [le_csInf hne fun v hv ↦ (by linarith [csInf_le himg_bdd ⟨v, hv, rfl⟩] :
    sInf ((fun v ↦ v + r) '' S) - r ≤ v)]

private lemma ppcaPrimalObj_eq_sInf_of_inner {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {Sₑ : Matrix n n ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (hSₑ : Sₑ.PosSemidef) (D_ok : DualPred m n)
    (hD_ne : ∃ α β ν γ g₃ Λ G₃₃, D_ok α β ν γ g₃ Λ G₃₃)
    (hD_weak : ∀ {p : n → ℝ} {Y X : Matrix n n ℝ} {α β : m → ℝ} {ν : ℝ} {γ g₃ : n → ℝ}
      {Λ G₃₃ : Matrix.SymmFrobenius n}, PersistencyMomentFeasible A b 0 Sₑ p Y X →
      D_ok α β ν γ g₃ Λ G₃₃ → Y.trace ≤ persistencyDualObj b Sₑ α β ν Λ)
    (hD_eq : persistencyBound A b 0 Sₑ = sInf {v : ℝ | ∃ α β ν γ g₃ Λ G₃₃,
      D_ok α β ν γ g₃ Λ G₃₃ ∧ persistencyDualObj b Sₑ α β ν Λ = v}) (θ : ℝ) (S₁ : Matrix n n ℝ) :
    ppcaPrimalObj A b θ S₁ Sₑ = sInf {v : ℝ | ∃ α β ν γ g₃ Λ G₃₃,
      D_ok α β ν γ g₃ Λ G₃₃ ∧ persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace = v} := by
  let D_set : Set ℝ := {v | ∃ α β ν γ g₃ Λ G₃₃,
    D_ok α β ν γ g₃ Λ G₃₃ ∧ persistencyDualObj b Sₑ α β ν Λ = v}
  obtain ⟨α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀, hdual₀⟩ := hD_ne
  obtain ⟨p₀, Y₀, X₀, hfeas₀⟩ := (exists_persistencyMomentFeasible_zero_of_posSemidef hcr hd hSₑ).1
  have hD_bdd : BddBelow D_set := ⟨Y₀.trace, fun _ ⟨_, _, _, _, _, _, _, h, hv⟩ ↦
    hv ▸ hD_weak hfeas₀ h⟩
  have hD_set_ne : D_set.Nonempty := ⟨_, α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀, hdual₀, rfl⟩
  have himg : {v : ℝ | ∃ α β ν γ g₃ Λ G₃₃, D_ok α β ν γ g₃ Λ G₃₃ ∧
      persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace = v} =
      (fun v ↦ v + θ * (S₁ᵀ * Sₑ).trace) '' D_set := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_image, D_set]
    exact ⟨fun ⟨α, β, ν, γ, g₃, Λ, G₃₃, h, hv⟩ ↦ ⟨_, ⟨α, β, ν, γ, g₃, Λ, G₃₃, h, rfl⟩, hv⟩,
      fun ⟨u, ⟨α, β, ν, γ, g₃, Λ, G₃₃, h, hu⟩, hv⟩ ↦ ⟨α, β, ν, γ, g₃, Λ, G₃₃, h, hu ▸ hv⟩⟩
  rw [ppcaPrimalObj_apply, hD_eq, himg, sInf_image_add_const hD_set_ne hD_bdd]

private lemma sInf_ppcaPrimalObj_eq_sInf_of_inner {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {S₀ : Matrix n n ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (hS₀ : S₀.PosSemidef) (k : ℕ) (θ : ℝ)
    (D_ok : DualPred m n) (hD_ne : ∃ α β ν γ g₃ Λ G₃₃, D_ok α β ν γ g₃ Λ G₃₃)
    (hD_weak : ∀ {Sₑ : Matrix n n ℝ} {p : n → ℝ} {Y X : Matrix n n ℝ} {α β : m → ℝ} {ν : ℝ}
      {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n}, PersistencyMomentFeasible A b 0 Sₑ p Y X →
      D_ok α β ν γ g₃ Λ G₃₃ → Y.trace ≤ persistencyDualObj b Sₑ α β ν Λ)
    (hD_eq : ∀ {Sₑ : Matrix n n ℝ}, Sₑ.PosSemidef → persistencyBound A b 0 Sₑ =
      sInf {v : ℝ | ∃ α β ν γ g₃ Λ G₃₃, D_ok α β ν γ g₃ Λ G₃₃ ∧
        persistencyDualObj b Sₑ α β ν Λ = v}) :
    sInf {v : ℝ | ∃ S₁ Sₑ, PPCAFeasible S₀ k S₁ Sₑ ∧ ppcaPrimalObj A b θ S₁ Sₑ = v} =
      sInf {v : ℝ | ∃ S₁ Sₑ α β ν γ g₃ Λ G₃₃, PPCAFeasible S₀ k S₁ Sₑ ∧ D_ok α β ν γ g₃ Λ G₃₃ ∧
        persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace = v} := by
  let Outer := {v : ℝ | ∃ S₁ Sₑ, PPCAFeasible S₀ k S₁ Sₑ ∧ ppcaPrimalObj A b θ S₁ Sₑ = v}
  let Joint := {v : ℝ | ∃ S₁ Sₑ α β ν γ g₃ Λ G₃₃, PPCAFeasible S₀ k S₁ Sₑ ∧ D_ok α β ν γ g₃ Λ G₃₃ ∧
    persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace = v}
  have hlb {S₁ Sₑ : Matrix n n ℝ} (hF : PPCAFeasible S₀ k S₁ Sₑ) :
      -|θ| * (S₀ * S₀).trace ≤ ppcaPrimalObj A b θ S₁ Sₑ := by
    rw [ppcaFeasible_iff] at hF
    have hS₁_sym : S₁ᵀ = S₁ := Matrix.isHermitian_iff_isSymm.mp hF.2.1.isHermitian
    have h0 : 0 ≤ (S₁ᵀ * Sₑ).trace := hS₁_sym ▸ hF.2.1.trace_mul_nonneg hF.2.2.1
    have hle : (S₁ᵀ * Sₑ).trace ≤ (S₀ * S₀).trace := by
      rw [hS₁_sym, show Sₑ = S₀ - S₁ from eq_sub_of_add_eq' hF.1, Matrix.mul_sub, Matrix.trace_sub]
      have htr : (S₀ * S₀).trace = (S₁ * S₀).trace + (Sₑ * S₀).trace := by
        rw [← Matrix.trace_add, ← Matrix.add_mul, hF.1]
      linarith [hF.2.1.trace_mul_nonneg hF.2.1, hF.2.2.1.trace_mul_nonneg hS₀]
    rw [ppcaPrimalObj_apply]; linarith [mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr
      (abs_nonneg θ)), mul_le_mul_of_nonneg_right (neg_abs_le θ) h0,
      (exists_persistencyMomentFeasible_zero_of_posSemidef hcr hd hF.2.2.1).2]
  have hbound {S₁ Sₑ : Matrix n n ℝ} (hF : PPCAFeasible S₀ k S₁ Sₑ) {α β : m → ℝ} {ν : ℝ}
      {γ g₃ : n → ℝ} {Λ G₃₃ : Matrix.SymmFrobenius n} (hdual : D_ok α β ν γ g₃ Λ G₃₃) :
      -|θ| * (S₀ * S₀).trace ≤ persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace := by
    have hSₑ := (ppcaFeasible_iff.mp hF).2.2.1
    obtain ⟨p₀, Y₀, X₀, hf₀⟩ := (exists_persistencyMomentFeasible_zero_of_posSemidef hcr hd hSₑ).1
    have hle_obj : persistencyBound A b 0 Sₑ ≤ persistencyDualObj b Sₑ α β ν Λ := by
      rw [persistencyBound_apply]; exact csSup_le ⟨Y₀.trace, p₀, Y₀, X₀, hf₀, rfl⟩
        fun _ ⟨_, _, _, hf, hv⟩ ↦ hv ▸ hD_weak hf hdual
    have hlb' := hlb hF; rw [ppcaPrimalObj_apply] at hlb'; linarith
  have hOuter_bdd : BddBelow Outer := ⟨-|θ| * (S₀ * S₀).trace, fun _ ⟨_, _, hF, hv⟩ ↦ hv ▸ hlb hF⟩
  have ⟨α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀, hdual₀⟩ := hD_ne
  have hJoint_bdd : BddBelow Joint := ⟨-|θ| * (S₀ * S₀).trace,
    fun _ ⟨_, _, _, _, _, _, _, _, _, hF, hdual, hv⟩ ↦ hv ▸ hbound hF hdual⟩
  refine le_antisymm (le_csInf ⟨_, 0, S₀, α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀,
      ppcaFeasible_zero_self hS₀ k, hdual₀, rfl⟩ ?_)
    (le_csInf ⟨_, 0, S₀, ppcaFeasible_zero_self hS₀ k, rfl⟩ ?_)
  · rintro _ ⟨S₁, Sₑ, α, β, ν, γ, g₃, Λ, G₃₃, hF, hdual, rfl⟩
    have hSₑ := (ppcaFeasible_iff.mp hF).2.2.1
    refine (csInf_le hOuter_bdd ⟨S₁, Sₑ, hF, rfl⟩).trans ?_
    rw [ppcaPrimalObj_eq_sInf_of_inner hcr hd hSₑ D_ok hD_ne hD_weak (hD_eq hSₑ) θ S₁]
    exact csInf_le ⟨-|θ| * (S₀ * S₀).trace, fun _ ⟨_, _, _, _, _, _, _, hd', hv⟩ ↦
      hv ▸ hbound hF hd'⟩ ⟨α, β, ν, γ, g₃, Λ, G₃₃, hdual, rfl⟩
  · rintro _ ⟨S₁, Sₑ, hF, rfl⟩; have hSₑ := (ppcaFeasible_iff.mp hF).2.2.1
    rw [ppcaPrimalObj_eq_sInf_of_inner hcr hd hSₑ D_ok hD_ne hD_weak (hD_eq hSₑ) θ S₁]
    exact le_csInf ⟨_, α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀, hdual₀, rfl⟩
      fun _ ⟨α, β, ν, γ, g₃, Λ, G₃₃, hdual, hv⟩ ↦
        hv ▸ csInf_le hJoint_bdd ⟨S₁, Sₑ, α, β, ν, γ, g₃, Λ, G₃₃, hF, hdual, rfl⟩

/-- Reformulation of the outer Prescriptive PCA objective `ppcaPrimalObj A b θ S₁ Sₑ` at fixed
`(S₁, Sₑ)` as the infimum of `persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace` over
`PersistencyDualFeasibleRepaired`. -/
theorem ppcaPrimalObj_eq_sInf_repaired {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix n m ℝ} {b : m → ℝ} {Sₑ : Matrix n n ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (hSₑ : Sₑ.PosSemidef) (θ : ℝ) (S₁ : Matrix n n ℝ) :
    ppcaPrimalObj A b θ S₁ Sₑ = sInf {v : ℝ | ∃ α β ν γ g₃ Λ G₃₃,
      PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ ∧
      persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace = v} :=
  ppcaPrimalObj_eq_sInf_of_inner hcr hd hSₑ (PersistencyDualFeasibleRepaired A)
    (exists_persistencyDualFeasibleRepaired hcr)
    (fun hf hdual ↦ persistency_bound_le_persistencyDualObj_repaired hf hdual)
    (persistencyBound_zero_eq_sInf_repaired hcr hd hSₑ) θ S₁

/-- Unconditional outer Prescriptive PCA dual reformulation: under complete recourse, dual
feasibility, and `S₀.PosSemidef`, the outer min-max PPCA infimum equals the joint infimum over
`PPCAFeasible` and `PersistencyDualFeasibleRepaired` for every target rank `k` and penalty `θ`. -/
theorem sInf_ppcaPrimalObj_eq_sInf_repaired {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix n m ℝ} {b : m → ℝ} {S₀ : Matrix n n ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (hS₀ : S₀.PosSemidef) (k : ℕ) (θ : ℝ) :
    sInf {v : ℝ | ∃ S₁ Sₑ, PPCAFeasible S₀ k S₁ Sₑ ∧ ppcaPrimalObj A b θ S₁ Sₑ = v} =
      sInf {v : ℝ | ∃ S₁ Sₑ α β ν γ g₃ Λ G₃₃, PPCAFeasible S₀ k S₁ Sₑ ∧
        PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ ∧
        persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace = v} :=
  sInf_ppcaPrimalObj_eq_sInf_of_inner hcr hd hS₀ k θ (PersistencyDualFeasibleRepaired A)
    (exists_persistencyDualFeasibleRepaired hcr)
    (fun hf hdual ↦ persistency_bound_le_persistencyDualObj_repaired hf hdual)
    (fun hSₑ ↦ persistencyBound_zero_eq_sInf_repaired hcr hd hSₑ)

/-- Intended-domain specialization of the repaired outer Prescriptive PCA dual reformulation to
`sampleTransshipmentProblem` on two demand nodes `Fin 2`. -/
theorem sampleTransshipmentProblem_sInf_ppcaPrimalObj_eq_repaired
    {S₀ : Matrix (Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ Fin 2)) (Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ Fin 2)) ℝ}
    (hS₀ : S₀.PosSemidef) (k : ℕ) (θ : ℝ) :
    let A := transshipmentMatrix (Fin 2)
    let b := transshipmentCost sampleTransshipmentProblem.cbar sampleTransshipmentProblem.p
    sInf {v : ℝ | ∃ S₁ Sₑ, PPCAFeasible S₀ k S₁ Sₑ ∧ ppcaPrimalObj A b θ S₁ Sₑ = v} =
      sInf {v : ℝ | ∃ S₁ Sₑ α β ν γ g₃ Λ G₃₃, PPCAFeasible S₀ k S₁ Sₑ ∧
        PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃ ∧
        persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace = v} :=
  sInf_ppcaPrimalObj_eq_sInf_repaired isCompleteRecourse_sampleTransshipmentProblem
    nonempty_dualPolyhedron_sampleTransshipmentProblem hS₀ k θ
end RepairedProp4

section LiteralProp4
/-- Feasibility predicate for the `X`-sign-relaxed persistency moment semidefinite program
(omitting the entrywise constraint `X ≥ 0`). -/
def PersistencyMomentFeasibleNoNonnegX {m n : Type*} [Fintype n] (A : Matrix n m ℝ)
    (b : m → ℝ) (μ : n → ℝ) (S : Matrix n n ℝ) (p : n → ℝ) (Y X : Matrix n n ℝ) : Prop :=
  Aᵀ *ᵥ p = b ∧ (∀ i : m, (Aᵀ * X * A) i i = b i ^ 2) ∧
    (∀ j : n, 0 ≤ p j) ∧ (persistencyMomentMatrix μ S p Y X).PosSemidef
lemma persistencyMomentFeasibleNoNonnegX_def {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (μ : n → ℝ) (S : Matrix n n ℝ) (p : n → ℝ)
    (Y X : Matrix n n ℝ) : PersistencyMomentFeasibleNoNonnegX A b μ S p Y X =
      (Aᵀ *ᵥ p = b ∧ (∀ i : m, (Aᵀ * X * A) i i = b i ^ 2) ∧
        (∀ j : n, 0 ≤ p j) ∧ (persistencyMomentMatrix μ S p Y X).PosSemidef) := by rfl
@[simp, grind =] lemma persistencyMomentFeasibleNoNonnegX_iff {m n : Type*} [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {μ : n → ℝ} {S : Matrix n n ℝ} {p : n → ℝ}
    {Y X : Matrix n n ℝ} : PersistencyMomentFeasibleNoNonnegX A b μ S p Y X ↔
      Aᵀ *ᵥ p = b ∧ (∀ i : m, (Aᵀ * X * A) i i = b i ^ 2) ∧
        (∀ j : n, 0 ≤ p j) ∧ (persistencyMomentMatrix μ S p Y X).PosSemidef := .rfl

/-- Every feasible solution of `PersistencyMomentFeasible` is feasible for the `X`-sign-relaxed
relaxation `PersistencyMomentFeasibleNoNonnegX`. -/
theorem PersistencyMomentFeasible.toNoNonnegX {m n : Type*} [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {μ : n → ℝ} {S : Matrix n n ℝ} {p : n → ℝ}
    {Y X : Matrix n n ℝ} (h : PersistencyMomentFeasible A b μ S p Y X) :
    PersistencyMomentFeasibleNoNonnegX A b μ S p Y X := by
  rw [persistencyMomentFeasible_iff] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- Optimal value of the `X`-sign-relaxed persistency moment semidefinite program. -/
noncomputable def persistencyBoundNoNonnegX {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (μ : n → ℝ) (S : Matrix n n ℝ) : ℝ :=
  sSup {v : ℝ | ∃ p Y X, PersistencyMomentFeasibleNoNonnegX A b μ S p Y X ∧ Y.trace = v}
lemma persistencyBoundNoNonnegX_def {m n : Type*} [Fintype n] (A : Matrix n m ℝ)
    (b : m → ℝ) (μ : n → ℝ) (S : Matrix n n ℝ) : persistencyBoundNoNonnegX A b μ S =
      sSup {v : ℝ | ∃ p Y X, PersistencyMomentFeasibleNoNonnegX A b μ S p Y X ∧ Y.trace = v} := by
  rfl
@[simp, grind =] lemma persistencyBoundNoNonnegX_apply {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (μ : n → ℝ) (S : Matrix n n ℝ) :
    persistencyBoundNoNonnegX A b μ S =
      sSup {v : ℝ | ∃ p Y X, PersistencyMomentFeasibleNoNonnegX A b μ S p Y X ∧ Y.trace = v} := by
  rfl

private lemma quad_sum_symmRankOne {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (β : m → ℝ) (u : n → ℝ) :
    u ⬝ᵥ (∑ i : m, β i • rankOneRow A i) *ᵥ u = ∑ i : m, β i * ((Aᵀ *ᵥ u) i) ^ 2 := by
  have hrow (i : m) : β i * ((Aᵀ *ᵥ u) i) ^ 2 =
      ∑ r : n, u r * ∑ s : n, (β i * (A r i * A s i)) * u s := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, sq, Finset.sum_mul,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrow]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, rankOneRow_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)).symm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma ker_transpose_eq_bot_of_dualSDPBlockMatrix_posSemidef {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A : Matrix n m ℝ} {β : m → ℝ} {ν : ℝ} {γ g₃ : n → ℝ}
    {Λ G₃₃ : Matrix.SymmFrobenius n} (hG₃₃ : G₃₃.toMatrix = ∑ i : m, β i • rankOneRow A i)
    (hG_psd : (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
      (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosSemidef) : LinearMap.ker Aᵀ.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu; by_contra hu0; obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu0
  have huu_pos : 0 < u ⬝ᵥ u := lt_of_lt_of_le (mul_self_pos.mpr (show u k₀ ≠ 0 from hk₀))
    (Finset.single_le_sum (f := fun j ↦ u j * u j) (fun _ _ ↦ mul_self_nonneg _)
      (Finset.mem_univ k₀))
  let t : ℝ := (u ⬝ᵥ Λ.toMatrix *ᵥ u + 1) / (u ⬝ᵥ u)
  let v : Unit ⊕ n ⊕ n → ℝ := Sum.elim (fun _ ↦ 0) (Sum.elim u (t • u))
  have hv := hG_psd.dotProduct_mulVec_nonneg v
  have hzero : (t • u) ⬝ᵥ G₃₃.toMatrix *ᵥ (t • u) = 0 := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hG₃₃, quad_sum_symmRankOne]
    have hsum0 : (∑ i : m, β i * ((Aᵀ *ᵥ u) i) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [show (Aᵀ *ᵥ u) i = 0 from congrFun hu i]; ring
    rw [hsum0]; ring
  have hquad : v ⬝ᵥ (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
      (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix) *ᵥ v = u ⬝ᵥ Λ.toMatrix *ᵥ u - t * (u ⬝ᵥ u) := by
    have hzero' : (∑ i : n, (t * u i) * ∑ j : n, G₃₃.toMatrix i j * (t * u j)) = 0 := hzero
    simp only [v, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      smul_eq_mul, zero_mul, mul_zero, zero_add, dualSDPBlockMatrix_inr_inl_inr_inl,
      dualSDPBlockMatrix_inr_inl_inr_inr, dualSDPBlockMatrix_inr_inr_inr_inl,
      dualSDPBlockMatrix_inr_inr_inr_inr, Matrix.smul_apply, mul_add, Finset.sum_add_distrib,
      Matrix.one_apply, mul_ite, mul_one, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hzero', add_zero]
    rw [add_assoc, ← Finset.sum_add_distrib, sub_eq_add_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp only [star_trivial, hquad] at hv
  linarith [div_mul_cancel₀ (u ⬝ᵥ Λ.toMatrix *ᵥ u + 1) huu_pos.ne']

/-- Even positive semidefiniteness of a literal dual solution `PersistencyDualFeasibleLiteral`
already forces `LinearMap.ker Aᵀ.mulVecLin = ⊥`. -/
theorem ker_transpose_eq_bot_of_persistencyDualFeasibleLiteral {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A : Matrix n m ℝ} {α β : m → ℝ} {ν : ℝ} {γ g₃ : n → ℝ}
    {Λ G₃₃ : Matrix.SymmFrobenius n} (hdual : PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃) :
    LinearMap.ker Aᵀ.mulVecLin = ⊥ :=
  let ⟨_, hG₃₃, hG_psd⟩ := persistencyDualFeasibleLiteral_iff.mp hdual
  ker_transpose_eq_bot_of_dualSDPBlockMatrix_posSemidef hG₃₃ hG_psd

/-- Strict positive definiteness of a dual block matrix with `G₃₃ = ∑ i, β i • rankOneRow A i`
forces `LinearMap.ker Aᵀ.mulVecLin = ⊥`. -/
theorem ker_transpose_eq_bot_of_persistencyDualFeasibleLiteral_posDef {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A : Matrix n m ℝ} {β : m → ℝ} {ν : ℝ} {γ g₃ : n → ℝ}
    {Λ G₃₃ : Matrix.SymmFrobenius n} (hG₃₃ : G₃₃.toMatrix = ∑ i : m, β i • rankOneRow A i)
    (hpd : (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
      (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosDef) : LinearMap.ker Aᵀ.mulVecLin = ⊥ :=
  ker_transpose_eq_bot_of_dualSDPBlockMatrix_posSemidef hG₃₃ hpd.posSemidef

/-- Trivial transpose kernel `LinearMap.ker Aᵀ.mulVecLin = ⊥` implies surjectivity of `A.mulVec`. -/
theorem surjective_mulVec_of_ker_transpose_eq_bot {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} (hker : LinearMap.ker Aᵀ.mulVecLin = ⊥) :
    Function.Surjective A.mulVec := by
  let L : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ n :=
    (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap ∘ₗ A.mulVecLin ∘ₗ
      (WithLp.linearEquiv 2 ℝ (m → ℝ)).toLinearMap
  let K : Submodule ℝ (EuclideanSpace ℝ n) := LinearMap.range L
  have hK_bot : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have horth (x : EuclideanSpace ℝ m) : x.ofLp ⬝ᵥ (Aᵀ *ᵥ u.ofLp) = 0 := by
      have h0 := (Submodule.mem_orthogonal K u).mp hu (L x) ⟨x, rfl⟩; rw [PiLp.inner_apply] at h0
      have h1 : (∑ i : n, inner ℝ ((L x).ofLp i) (u.ofLp i)) = (A *ᵥ x.ofLp) ⬝ᵥ u.ofLp :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm (u.ofLp i) ((A *ᵥ x.ofLp) i)
      rwa [h1, dotProduct_mulVec_transpose] at h0
    have hAu : u.ofLp ∈ LinearMap.ker Aᵀ.mulVecLin := by
      rw [LinearMap.mem_ker]; ext i; have hsq := horth (WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp))
      rw [WithLp.ofLp_toLp, dotProduct] at hsq
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ mul_self_nonneg _).mp hsq i (Finset.mem_univ i))
    exact (WithLp.equiv 2 (n → ℝ)).injective ((Submodule.mem_bot ℝ).mp (hker ▸ hAu))
  have hK_top : K = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal K, hK_bot, Submodule.bot_orthogonal_eq_top]
  intro w; obtain ⟨x, hx⟩ := show WithLp.toLp 2 w ∈ K from hK_top ▸ trivial
  exact ⟨x.ofLp, congrArg WithLp.ofLp hx⟩

/-- When `A.mulVec` is surjective, the `X`-sign-relaxed persistency moment constraints force
`X = Matrix.vecMulVec p p`, so `X ≥ 0` holds automatically. -/
theorem persistencyMomentFeasibleNoNonnegX_iff_of_surjective {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} {μ : n → ℝ} {S : Matrix n n ℝ} {p : n → ℝ} {Y X : Matrix n n ℝ}
    (hsurj : Function.Surjective A.mulVec) :
    PersistencyMomentFeasibleNoNonnegX A b μ S p Y X ↔
      PersistencyMomentFeasible A b μ S p Y X := by
  classical
  refine ⟨fun hf ↦ persistencyMomentFeasible_iff.mpr ⟨hf.1, hf.2.1, hf.2.2.1, fun r s ↦ ?_,
    hf.2.2.2⟩, fun h ↦ h.toNoNonnegX⟩
  let D : Matrix n n ℝ := X - Matrix.vecMulVec p p
  have hX_psd : X.PosSemidef := by
    simpa only [show (persistencyMomentMatrix μ S p Y X).submatrix
      (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) = X from by ext i j; simp] using
      hf.2.2.2.submatrix (Sum.inr ∘ Sum.inr)
  have hD_psd : D.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hX_psd.isHermitian.sub (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm])) fun u ↦ ?_
    let v : Unit ⊕ n ⊕ n → ℝ := Sum.elim (fun _ ↦ -(p ⬝ᵥ u)) (Sum.elim 0 u)
    have hv := hf.2.2.2.dotProduct_mulVec_nonneg v
    have hquad : v ⬝ᵥ (persistencyMomentMatrix μ S p Y X) *ᵥ v = u ⬝ᵥ D *ᵥ u := by
      simp only [v, D, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr,
        persistencyMomentMatrix_inl_inl, persistencyMomentMatrix_inl_inr_inr,
        persistencyMomentMatrix_inr_inl_inl, persistencyMomentMatrix_inr_inl_inr_inr,
        persistencyMomentMatrix_inr_inr_inl, persistencyMomentMatrix_inr_inr_inr_inr,
        Pi.zero_apply, zero_mul, mul_zero, zero_add, Matrix.sub_apply, Matrix.vecMulVec_apply,
        Finset.sum_const_zero]
      have h1 : (-(∑ x : n, p x * u x)) * (-(∑ x : n, p x * u x) + ∑ x : n, p x * u x) = 0 := by
        ring
      have h2 : (∑ x : n, u x * (p x * -(∑ y : n, p y * u y) + ∑ y : n, X x y * u y)) =
          ∑ x : n, u x * ∑ y : n, (X x y - p x * p y) * u y := Finset.sum_congr rfl fun x _ ↦ by
        have : p x * -(∑ y : n, p y * u y) = -(∑ y : n, p x * p y * u y) := by
          rw [mul_neg, Finset.mul_sum]; exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by
            ring)
        rw [this]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
      linarith [h1, h2]
    simpa only [star_trivial, hquad] using hv
  let Q : Matrix m m ℝ := Aᵀ * D * A
  have hQ_psd : Q.PosSemidef := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD_psd.conjTranspose_mul_mul_same A
  have hQ_zero : Q = 0 := eq_zero_of_posSemidef_of_diag_eq_zero hQ_psd fun i ↦ by
    have hpp : (Aᵀ * Matrix.vecMulVec p p * A) i i = b i ^ 2 := by
      rw [← congrFun hf.1 i]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
        dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Q, D, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hf.2.1 i, hpp, sub_self]
  have hD_zero : D = 0 := eq_zero_of_posSemidef_of_diag_eq_zero hD_psd fun k ↦ by
    obtain ⟨y, hy⟩ := hsurj (Pi.single k (1 : ℝ))
    have hquad : D k k = y ⬝ᵥ Q *ᵥ y := by
      calc D k k = (Pi.single k (1 : ℝ)) ⬝ᵥ D *ᵥ (Pi.single k (1 : ℝ)) := by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        _ = (A *ᵥ y) ⬝ᵥ D *ᵥ (A *ᵥ y) := by rw [hy]
        _ = y ⬝ᵥ (Aᵀ * D * A) *ᵥ y := by
            rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
    rw [hquad, hQ_zero, Matrix.zero_mulVec, dotProduct_zero]
  exact (sub_eq_zero.mp (congrFun (congrFun hD_zero r) s) : X r s = p r * p s) ▸
    mul_nonneg (hf.2.2.1 r) (hf.2.2.1 s)

/-- Inner strong duality for the literal dual formulation under strict positive definiteness of a
literal dual block matrix. -/
theorem persistencyBound_zero_eq_sInf_literal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} {b : m → ℝ} {Sₑ : Matrix n n ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (hSₑ : Sₑ.PosSemidef)
    (hsl : ∃ α β ν γ g₃ Λ G₃₃, PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃ ∧
      (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
        (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosDef) :
    persistencyBound A b 0 Sₑ = sInf {v : ℝ | ∃ α β ν γ g₃ Λ G₃₃,
      PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃ ∧
      persistencyDualObj b Sₑ α β ν Λ = v} := by
  obtain ⟨α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀, hdual₀, hpd₀⟩ := hsl
  have hd₀ := persistencyDualFeasibleLiteral_iff.mp hdual₀
  have hsurj := surjective_mulVec_of_ker_transpose_eq_bot
    (ker_transpose_eq_bot_of_persistencyDualFeasibleLiteral hdual₀)
  refine persistencyBound_zero_eq_sInf_of_slater (useX := 0) hcr hd hSₑ
    (PersistencyDualFeasibleLiteral A) (fun h ↦ h.toRepaired) ?_
    (fun hp hAXA hp_ge hM _ ↦ (persistencyMomentFeasible_iff.mp
      ((persistencyMomentFeasibleNoNonnegX_iff_of_surjective hsurj).mp
        ⟨hp, hAXA, hp_ge, hM⟩)).2.2.2.1) ?_
  · refine ⟨α₀, β₀, ν₀, γ₀, A *ᵥ α₀ - (2 : ℝ) • g₃₀, Λ₀, 0,
      fun j ↦ by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hd₀.1 j],
      fun _ _ ↦ le_rfl, ?_⟩
    have hG₃₃ : (∑ i : m, β₀ i • symmRankOne A i) - (0 : ℝ) • (0 : Matrix.SymmFrobenius n) =
        G₃₃₀ := Matrix.SymmFrobenius.toMatrix_injective
      (by rw [zero_smul, sub_zero, hd₀.2.1, toMatrix_sum_symmRankOne])
    have hg₃ : (1 / 2 : ℝ) • (A *ᵥ α₀ - (A *ᵥ α₀ - (2 : ℝ) • g₃₀)) = g₃₀ := by ext j; simp
    change (sdpDualBlk 0 A _ _ _ _ _ _ _).toMatrix.PosDef
    rw [sdpDualBlk, hG₃₃, hg₃, toMatrix_symmDualSDPBlockMatrix]; exact hpd₀
  · intro α β ν γ ρ Λ Ξ hρ _ hpsd
    refine persistencyDualFeasibleLiteral_iff.mpr ⟨fun j ↦ ?_, by
      rw [zero_smul, sub_zero, toMatrix_sum_symmRankOne],
      by simpa only [sdpDualBlk, toMatrix_symmDualSDPBlockMatrix] using hpsd⟩
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linarith [hρ j]

/-- Outer Prescriptive PCA dual reformulation for the literal dual under strict positive
definiteness of a literal dual block matrix. -/
theorem sInf_ppcaPrimalObj_eq_sInf_literal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix n m ℝ} {b : m → ℝ} {S₀ : Matrix n n ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (hS₀ : S₀.PosSemidef)
    (hsl : ∃ α β ν γ g₃ Λ G₃₃, PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃ ∧
      (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
        (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosDef) (k : ℕ) (θ : ℝ) :
    sInf {v : ℝ | ∃ S₁ Sₑ, PPCAFeasible S₀ k S₁ Sₑ ∧ ppcaPrimalObj A b θ S₁ Sₑ = v} =
      sInf {v : ℝ | ∃ S₁ Sₑ α β ν γ g₃ Λ G₃₃, PPCAFeasible S₀ k S₁ Sₑ ∧
        PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃ ∧
        persistencyDualObj b Sₑ α β ν Λ + θ * (S₁ᵀ * Sₑ).trace = v} := by
  have ⟨α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀, hdual₀, _⟩ := hsl
  exact sInf_ppcaPrimalObj_eq_sInf_of_inner hcr hd hS₀ k θ (PersistencyDualFeasibleLiteral A)
    ⟨α₀, β₀, ν₀, γ₀, g₃₀, Λ₀, G₃₃₀, hdual₀⟩
    (fun hf hdual ↦ persistency_bound_le_persistencyDualObj_repaired hf hdual.toRepaired)
    (fun hSₑ ↦ persistencyBound_zero_eq_sInf_literal hcr hd hSₑ hsl)

/-- Non-vacuous `Fin 2 × Fin 2` witness where complete recourse, dual feasibility, nonzero
positive semidefinite `S₀`, and strict positive definiteness of a literal dual block matrix all
hold simultaneously, yielding exact outer strong duality for the literal formulation. -/
theorem literal_prop4_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let b : Fin 2 → ℝ := ![1, 2]
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsCompleteRecourse A ∧ (dualPolyhedron A b).Nonempty ∧ S₀.PosSemidef ∧ S₀ ≠ 0 ∧
      (∃ α β ν γ g₃ Λ G₃₃, PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃ ∧
        (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
          (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosDef) ∧
      sInf {v : ℝ | ∃ S₁ Sₑ, PPCAFeasible S₀ 1 S₁ Sₑ ∧ ppcaPrimalObj A b 1 S₁ Sₑ = v} =
        sInf {v : ℝ | ∃ S₁ Sₑ α β ν γ g₃ Λ G₃₃, PPCAFeasible S₀ 1 S₁ Sₑ ∧
          PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃ ∧
          persistencyDualObj b Sₑ α β ν Λ + 1 * (S₁ᵀ * Sₑ).trace = v} := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let b : Fin 2 → ℝ := ![1, 2]
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hcr : IsCompleteRecourse A := fun z ↦ ⟨z.ofLp, by simp [A, mem_recoursePrimalFeasible_iff]⟩
  have hd : (dualPolyhedron A b).Nonempty := ⟨b, by
    rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
    exact ⟨by simp [A], fun i ↦ by fin_cases i <;> norm_num [b]⟩⟩
  have hS₀ : S₀.PosSemidef := .one
  have hS₀_ne : S₀ ≠ 0 := fun h ↦ zero_ne_one (congrFun (congrFun h 0) 0).symm
  let G₃₃ := Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one
  obtain ⟨ν, t, _, hG_pd⟩ := posDef_dualSDPBlockMatrix_of_lower_bound (G₃₃ := G₃₃)
    (by simpa [G₃₃, Matrix.SymmFrobenius.toMatrix_ofIsSymm] using Matrix.PosDef.one)
  let Λ := Matrix.SymmFrobenius.ofIsSymm (t • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (Matrix.isSymm_one.smul t)
  have hsum : G₃₃.toMatrix = ∑ i : Fin 2, (1 : ℝ) • rankOneRow A i := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [G₃₃, A, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Fin.sum_univ_two]
  have hsl : ∃ α β ν γ g₃ Λ G₃₃, PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃ ∧
      (dualSDPBlockMatrix ν ((1 / 2 : ℝ) • γ) g₃ Λ.toMatrix
        (-(1 / 2 : ℝ) • 1) G₃₃.toMatrix).PosDef :=
    ⟨0, fun _ ↦ 1, ν, 0, fun _ ↦ -1, Λ, G₃₃, persistencyDualFeasibleLiteral_iff.mpr
      ⟨fun _ ↦ by simp, hsum, by simpa [Λ, Matrix.SymmFrobenius.toMatrix_ofIsSymm] using
        hG_pd.posSemidef⟩, by simpa [Λ, Matrix.SymmFrobenius.toMatrix_ofIsSymm] using hG_pd⟩
  exact ⟨hcr, hd, hS₀, hS₀_ne, hsl, sInf_ppcaPrimalObj_eq_sInf_literal hcr hd hS₀ hsl 1 1⟩

/-- Whenever `LinearMap.ker Aᵀ.mulVecLin ≠ ⊥`, `PersistencyDualFeasibleLiteral A` admits no
feasible solutions. -/
theorem literal_prop4_infeasible_of_ker_transpose_ne_bot {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m ℝ} (hker : LinearMap.ker Aᵀ.mulVecLin ≠ ⊥) :
    ¬ ∃ α β ν γ g₃ Λ G₃₃, PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃ := by
  rintro ⟨_, _, _, _, _, _, _, hdual⟩
  exact hker (ker_transpose_eq_bot_of_persistencyDualFeasibleLiteral hdual)

/-- Concrete `2 × 1` counterexample (`A = Matrix.of fun _ _ ↦ 1`, `b = ![1]`): complete recourse
and dual feasibility hold, `persistencyBound A b 0 0 = 0`, and `persistencyBound A b 0 1 ≤ 3 / 2`,
whereas `PersistencyDualFeasibleLiteral A` has zero feasible solutions and the `X`-sign-relaxed
primal `PersistencyMomentFeasibleNoNonnegX A b 0 1` is unbounded above (`Y.trace ≥ t` for every
`t : ℝ`). -/
theorem literal_prop4_counterexample_two_by_one :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1; let b : Fin 1 → ℝ := ![1]
    IsCompleteRecourse A ∧ (dualPolyhedron A b).Nonempty ∧
      persistencyBound A b 0 0 = 0 ∧ persistencyBound A b 0 1 ≤ 3 / 2 ∧
      (¬ ∃ α β ν γ g₃ Λ G₃₃, PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃) ∧
      ∀ t : ℝ, ∃ p Y X, PersistencyMomentFeasibleNoNonnegX A b 0 1 p Y X ∧ t ≤ Y.trace := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1; let b : Fin 1 → ℝ := ![1]
  have hcr : IsCompleteRecourse A := fun z ↦ ⟨fun _ ↦ max (z.ofLp 0) (z.ofLp 1), by
    rw [mem_recoursePrimalFeasible_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
    intro i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]⟩
  have hd : (dualPolyhedron A b).Nonempty := ⟨![1, 0], by
    rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
    exact ⟨by ext j; fin_cases j; simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> norm_num⟩⟩
  have hquad_k {S p Y X} (hM : (persistencyMomentMatrix 0 S p Y X).PosSemidef) (s : ℝ)
      (k : Fin 2) : 0 ≤ s * (S k k * s) - 2 * (s * Y k k) + X k k := by
    have hv := hM.dotProduct_mulVec_nonneg
      (Sum.elim (fun _ : Unit ↦ 0) (Sum.elim (s • Pi.single k 1) (-Pi.single k 1)))
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      Pi.neg_apply, Pi.single_apply, smul_eq_mul, zero_mul, mul_zero, zero_add, ite_mul, one_mul,
      neg_mul, mul_ite, mul_one, mul_neg, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, persistencyMomentMatrix_inr_inl_inr_inl,
      persistencyMomentMatrix_inr_inl_inr_inr, persistencyMomentMatrix_inr_inr_inr_inl,
      persistencyMomentMatrix_inr_inr_inr_inr] at hv; linarith
  have hpb0 : persistencyBound A b 0 0 = 0 := by
    refine le_antisymm ?_ (exists_persistencyMomentFeasible_zero_of_posSemidef hcr hd .zero).2
    obtain ⟨p₀, Y₀, X₀, hf₀⟩ :=
      (exists_persistencyMomentFeasible_zero_of_posSemidef hcr hd .zero).1
    rw [persistencyBound_apply]; refine csSup_le ⟨Y₀.trace, p₀, Y₀, X₀, hf₀, rfl⟩ ?_
    rintro _ ⟨p, Y, X, hf, rfl⟩; have hM := (persistencyMomentFeasible_iff.mp hf).2.2.2.2
    have hY0 (k : Fin 2) : Y k k ≤ 0 := by
      by_contra! hk; have hv := hquad_k hM ((X k k + 1) / (2 * Y k k)) k
      have hs : 2 * ((X k k + 1) / (2 * Y k k) * Y k k) = X k k + 1 := by field_simp [hk.ne']
      simp only [Matrix.zero_apply, zero_mul, mul_zero] at hv; linarith
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; linarith [hY0 0, hY0 1]
  have hpb1 : persistencyBound A b 0 1 ≤ 3 / 2 := by
    obtain ⟨p₀, Y₀, X₀, hf₀⟩ := (exists_persistencyMomentFeasible_zero_of_posSemidef hcr hd .one).1
    rw [persistencyBound_apply]; refine csSup_le ⟨Y₀.trace, p₀, Y₀, X₀, hf₀, rfl⟩ ?_
    rintro _ ⟨p, Y, X, hf, rfl⟩
    obtain ⟨_, hAXA, _, hX_nn, hM⟩ := persistencyMomentFeasible_iff.mp hf; have hsumX := hAXA 0
    simp only [A, b, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Fin.sum_univ_two, one_mul, mul_one, one_pow] at hsumX
    have h0 := hquad_k hM 1 0; have h1 := hquad_k hM 1 1
    simp only [Matrix.one_apply_eq, one_mul, mul_one] at h0 h1
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    linarith [hsumX, h0, h1, hX_nn 0 1, hX_nn 1 0]
  have hker : LinearMap.ker Aᵀ.mulVecLin ≠ ⊥ := by
    intro hbot; let u : Fin 2 → ℝ := ![1, -1]
    have hu : u ∈ LinearMap.ker Aᵀ.mulVecLin := by
      rw [LinearMap.mem_ker]; ext j; fin_cases j
      simp [A, u]
      dsimp [Matrix.vecHead, Matrix.vecTail]
      norm_num
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℝ).mp (hbot ▸ hu) : u = 0) 0)
  have hunb (t : ℝ) : ∃ p Y X, PersistencyMomentFeasibleNoNonnegX A b 0 1 p Y X ∧ t ≤ Y.trace := by
    let c : ℝ := max t 0; let u : Fin 2 → ℝ := ![1, -1]; let p : Fin 2 → ℝ := ![1, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := (c / 2) • Matrix.vecMulVec u u
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec p p + (c ^ 2 / 2) • Matrix.vecMulVec u u
    refine ⟨p, Y, X, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · ext j; fin_cases j; simp [A, b, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro j; fin_cases j; simp [A, b, X, p, u, Matrix.mul_apply, Fin.sum_univ_two]
    · intro k; fin_cases k <;> norm_num [p]
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_persistencyMomentMatrix p Y Matrix.isSymm_one
          (by ext r s; simp [X, Matrix.vecMulVec_apply, mul_comm]))) fun v ↦ ?_
      simp only [star_trivial]
      have hquad : v ⬝ᵥ (persistencyMomentMatrix 0 1 p Y X) *ᵥ v =
          (v (.inl ()) + v (.inr (.inr 0))) ^ 2 +
            (1 / 2 : ℝ) * (v (.inr (.inl 0)) + v (.inr (.inl 1))) ^ 2 +
            (1 / 2 : ℝ) * ((v (.inr (.inl 0)) - v (.inr (.inl 1))) +
              c * (v (.inr (.inr 0)) - v (.inr (.inr 1)))) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_two,
          persistencyMomentMatrix_inl_inl, persistencyMomentMatrix_inl_inr_inl,
          persistencyMomentMatrix_inl_inr_inr, persistencyMomentMatrix_inr_inl_inl,
          persistencyMomentMatrix_inr_inl_inr_inl, persistencyMomentMatrix_inr_inl_inr_inr,
          persistencyMomentMatrix_inr_inr_inl, persistencyMomentMatrix_inr_inr_inr_inl,
          persistencyMomentMatrix_inr_inr_inr_inr, p, Y, X, u, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Matrix.one_apply, Pi.zero_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]; norm_num; ring
      rw [hquad]; positivity
    · have htr : Y.trace = c := by simp [Y, u, Matrix.trace, Fin.sum_univ_two]
      exact htr ▸ le_max_left t 0
  exact ⟨hcr, hd, hpb0, hpb1, literal_prop4_infeasible_of_ker_transpose_ne_bot hker, hunb⟩

/-- On the two-node transshipment instance `sampleTransshipmentProblem`, complete recourse and dual
feasibility hold and `PersistencyDualFeasibleRepaired` is feasible with zero duality gap, whereas
`LinearMap.ker (transshipmentMatrix (Fin 2))ᵀ.mulVecLin ≠ ⊥` and
`PersistencyDualFeasibleLiteral (transshipmentMatrix (Fin 2))` has zero feasible solutions. -/
theorem literal_prop4_counterexample_transshipment :
    let A := transshipmentMatrix (Fin 2)
    let b := transshipmentCost sampleTransshipmentProblem.cbar sampleTransshipmentProblem.p
    IsCompleteRecourse A ∧ (dualPolyhedron A b).Nonempty ∧
      (∃ α β ν γ g₃ Λ G₃₃, PersistencyDualFeasibleRepaired A α β ν γ g₃ Λ G₃₃) ∧
      LinearMap.ker Aᵀ.mulVecLin ≠ ⊥ ∧
      ¬ ∃ α β ν γ g₃ Λ G₃₃, PersistencyDualFeasibleLiteral A α β ν γ g₃ Λ G₃₃ := by
  let A := transshipmentMatrix (Fin 2)
  let b := transshipmentCost sampleTransshipmentProblem.cbar sampleTransshipmentProblem.p
  have hcr : IsCompleteRecourse A := isCompleteRecourse_sampleTransshipmentProblem
  have hd : (dualPolyhedron A b).Nonempty := nonempty_dualPolyhedron_sampleTransshipmentProblem
  have hker : LinearMap.ker Aᵀ.mulVecLin ≠ ⊥ := by
    intro hbot; let u : Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ Fin 2) → ℝ :=
      Sum.elim (fun _ ↦ 1) (Sum.elim 0 (fun _ ↦ -1))
    have hu : u ∈ LinearMap.ker Aᵀ.mulVecLin := by
      rw [LinearMap.mem_ker]; ext col
      rcases col with ⟨i, j⟩ | i <;> fin_cases i <;> try fin_cases j
      all_goals simp [A, u, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℝ).mp (hbot ▸ hu) : u = 0) (Sum.inl 0))
  exact ⟨hcr, hd, exists_persistencyDualFeasibleRepaired hcr, hker,
    literal_prop4_infeasible_of_ker_transpose_ne_bot hker⟩
end LiteralProp4
end Papers.arxiv_2306_02223
