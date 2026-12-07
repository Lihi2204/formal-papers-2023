module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2301_13203.CriticalPoints
public import Papers.arxiv_2301_13203.LeibnizVarieties
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Critical Types, Rationality, and Eigenvalue Positivity

Formalization of Section 4.1 and the opening of Section 4.2 (`main.tex`, lines 370--461) of Zhiqi
Chen, Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz algebras*
(`arXiv:2301.13203v3`), proved in Lean with standard axioms.

## Main declarations

- `HasCriticalType`, `hasCriticalType_def`, `HasCriticalType.isCriticalPoint`,
  `HasCriticalType.eq_zero_iff`, `hasCriticalType_zero_iff_momentOp_eq`,
  `HasCriticalType.sum_kd_pos`:
  critical type $(k_1 < \dots < k_r; d_1, \dots, d_r)$ (Definition 4.3).
- `exists_hasCriticalType_of_isCriticalPoint`, `trace_leftMulOp_eigenvector`,
  `trace_rightMulOp_eigenvector`, `eigenvalue_nonneg_of_isSymLeibnizAlg`,
  `derivation_isPosSemidef_of_isSymLeibnizAlg`, `hasCriticalType_nonneg_of_isSymLeibnizAlg`,
  `exists_hasCriticalType_nonneg_of_isSymLeibnizAlg`:
  rationality of critical eigenvalues on $\mathbb{P}V_n$ and nonnegativity on $S_n$
  (Theorem 4.1).
- `eigenvalue_pos_of_isNilpotent`, `derivation_posDef_of_isNilpotent`,
  `hasCriticalType_pos_of_isNilpotent`, `exists_pnatGrading_of_isNilpotent`:
  strict positive definiteness of $D_\mu$ and induced $\mathbb{N}^+$-grading for nilpotent
  critical points in $S_n$ (Theorem 4.2).
- `negEigenspace`, `zeroEigenspace`, `posEigenspace`,
  `negEigenspace_sup_zeroEigenspace_sup_posEigenspace_eq_top`,
  `leftMulOp_eq_zero_of_mem_negEigenspace`,
  `rightMulOp_not_mem_derivation_and_not_normal_of_mem_negEigenspace`:
  spectral decomposition $\mathfrak{l} = \mathfrak{l}_- \oplus \mathfrak{l}_0 \oplus
  \mathfrak{l}_+$ and non-derivation / non-normality of $R_X^\mu$ on $\mathfrak{l}_-$ for
  critical points in $L_n$ (Remark 4.2.1).
- `momentNormSq_eq_of_hasCriticalType_zero`, `momentNormSq_eq_of_hasCriticalType_ne_zero`,
  `hasCriticalType_zero_iff_momentNormSq_eq_four_div`,
  `isCriticalPoint_and_hasCriticalType_zero_iff_momentNormSq_eq_four_div`:
  critical-value formulas in terms of critical type and characterization of the minimum value
  $4/n$ (Lemma 4.4 `\label{CV}` and Lemma 4.5 `\label{4/n}`).

## Source correspondence

- `main.tex`, lines 370--461:
  - Theorem 4.1: `exists_hasCriticalType_of_isCriticalPoint`,
    `eigenvalue_nonneg_of_isSymLeibnizAlg`, `exists_hasCriticalType_nonneg_of_isSymLeibnizAlg`.
  - Theorem 4.2: `derivation_posDef_of_isNilpotent`,
    `hasCriticalType_pos_of_isNilpotent`, `exists_pnatGrading_of_isNilpotent`.
  - Remark 4.2.1: `negEigenspace`, `zeroEigenspace`, `posEigenspace`,
    `rightMulOp_not_mem_derivation_and_not_normal_of_mem_negEigenspace`.
  - Definition 4.3: `HasCriticalType`.
  - Lemma 4.4: `momentNormSq_eq_of_hasCriticalType_zero`,
    `momentNormSq_eq_of_hasCriticalType_ne_zero`.
  - Lemma 4.5: `hasCriticalType_zero_iff_momentNormSq_eq_four_div`,
    `isCriticalPoint_and_hasCriticalType_zero_iff_momentNormSq_eq_four_div`,
    `four_div_le_momentNormSq`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2301_13203

noncomputable section

section SpectralHelpers

variable {n : ℕ}

private theorem isSymmetric_of_adjoint_eq {D : Module.End ℂ (Cn n)}
    (hD : LinearMap.adjoint D = D) : D.IsSymmetric := fun x y ↦ by
  rw [← LinearMap.adjoint_inner_right, hD]

private theorem inner_self_re_eq_norm_sq (x : Cn n) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private theorem orthonormal_inner_self (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (i : Fin n) :
    ⟪b i, b i⟫_ℂ = 1 := by
  rw [orthonormal_iff_ite.mp b.orthonormal i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private theorem orthonormal_inner_ne (b : OrthonormalBasis (Fin n) ℂ (Cn n)) {i j : Fin n}
    (hij : i ≠ j) : ⟪b i, b j⟫_ℂ = 0 := by
  rw [orthonormal_iff_ite.mp b.orthonormal i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij]

private theorem trace_mul_adjoint_eq_sum_norm_sq (A : Module.End ℂ (Cn n)) :
    LinearMap.trace ℂ (Cn n) (A * LinearMap.adjoint A) =
      ((∑ i : Fin n, ‖A (stdBasis n i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [← endInner_def, endInner_eq_sum_orthonormalBasis (stdBasis n) A A, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (A (stdBasis n i))).trans (by norm_cast)

private theorem trace_mul_adjoint_re_nonneg (A : Module.End ℂ (Cn n)) :
    0 ≤ (LinearMap.trace ℂ (Cn n) (A * LinearMap.adjoint A)).re := by
  rw [trace_mul_adjoint_eq_sum_norm_sq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem trace_mul_adjoint_re_pos_iff (A : Module.End ℂ (Cn n)) :
    0 < (LinearMap.trace ℂ (Cn n) (A * LinearMap.adjoint A)).re ↔ A ≠ 0 := by
  rw [trace_mul_adjoint_eq_sum_norm_sq, Complex.ofReal_re]
  refine ⟨fun hpos h0 ↦ by subst h0; simp at hpos, fun hne ↦
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm fun h0 ↦ hne ?_)⟩
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.zero_apply, ← (stdBasis n).sum_repr' x, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : ‖A (stdBasis n i)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)
  rw [map_smul, norm_eq_zero.mp (sq_eq_zero_iff.mp hi), smul_zero]

private theorem trace_momentOp_commutator_eq_derivation_commutator {μ : AlgSpace n} {c : ℝ}
    {D : Module.End ℂ (Cn n)}
    (hmom : momentOp μ = (c : ℂ) • (1 : Module.End ℂ (Cn n)) + D) (A : Module.End ℂ (Cn n)) :
    LinearMap.trace ℂ (Cn n) ((D * A - A * D) * LinearMap.adjoint A) =
      LinearMap.trace ℂ (Cn n)
        (momentOp μ * (A * LinearMap.adjoint A - LinearMap.adjoint A * A)) := by
  have hcomm : momentOp μ * A - A * momentOp μ = D * A - A * D := by
    rw [hmom, add_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]; abel
  rw [← hcomm, sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc]
  congr 1; rw [LinearMap.trace_mul_comm (R := ℂ) A (momentOp μ * LinearMap.adjoint A), mul_assoc]

private theorem inner_momentOp_nonneg_of_mulOp_eq_zero {μ : AlgSpace n} {X : Cn n}
    (hL : leftMulOp μ X = 0) (hR : rightMulOp μ X = 0) :
    0 ≤ (⟪momentOp μ X, X⟫_ℂ).re := by
  rw [inner_momentOp_apply (stdBasis n) μ X X]
  have h1 (i : Fin n) : μ (stdBasis n i) X = 0 := by
    simpa [rightMulOp_apply] using LinearMap.congr_fun hR (stdBasis n i)
  have h2 (i : Fin n) : μ X (stdBasis n i) = 0 := by
    simpa [leftMulOp_apply] using LinearMap.congr_fun hL (stdBasis n i)
  simp only [h1, h2, inner_zero_left, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [Complex.re_sum]; refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _

private theorem leftMulOp_smul_right' (μ : AlgSpace n) (c : ℂ) (x : Cn n) :
    leftMulOp μ (c • x) = c • leftMulOp μ x := LinearMap.ext fun y ↦ by simp [leftMulOp_apply]

private theorem rightMulOp_smul_right' (μ : AlgSpace n) (c : ℂ) (x : Cn n) :
    rightMulOp μ (c • x) = c • rightMulOp μ x := LinearMap.ext fun y ↦ by simp [rightMulOp_apply]

private theorem finrank_eigenspace_of_orthonormalBasis {T : Module.End ℂ (Cn n)}
    (hT_symm : T.IsSymmetric) (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (ev : Fin n → ℝ)
    (hTb : ∀ i : Fin n, T (b i) = (ev i : ℂ) • b i) (lam : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace T lam) =
      (Finset.univ.filter fun m : Fin n ↦ (ev m : ℂ) = lam).card := by
  classical
  have hspan :
      Module.End.eigenspace T lam = Submodule.span ℂ (b '' {m : Fin n | (ev m : ℂ) = lam}) := by
    refine le_antisymm ?_ ?_
    · intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      rw [← b.sum_repr' v]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : (ev i : ℂ) = lam
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have h1 := congrArg (⟪b i, ·⟫_ℂ) hv
        rw [← hT_symm (b i) v, hTb i, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal] at h1
        have hsub : ((ev i : ℂ) - lam) * ⟪b i, v⟫_ℂ = 0 := by linear_combination h1
        rw [(mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hi), zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hTb i, hi]
  rw [hspan]
  let S : Set (Fin n) := {m : Fin n | (ev m : ℂ) = lam}
  have hli : LinearIndependent ℂ (fun m : S ↦ b m.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [← show Set.range (fun m : S ↦ b m.1) = b '' S by ext x; simp [S], finrank_span_eq_card hli]
  simp [S, Fintype.card_subtype]

private theorem trace_eq_sum_eigenvalues {D : Module.End ℂ (Cn n)} (hD_symm : D.IsSymmetric) :
    LinearMap.trace ℂ (Cn n) D =
      ∑ m : Fin n, (hD_symm.eigenvalues finrank_euclideanSpace_fin m : ℂ) := by
  let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  have hDb (m : Fin n) : D (b m) = (hD_symm.eigenvalues finrank_euclideanSpace_fin m : ℂ) • b m :=
    hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin m
  rw [LinearMap.trace_eq_sum_inner D b]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hDb m, inner_smul_right, orthonormal_inner_self b m, mul_one]

private theorem trace_sq_eq_sum_eigenvalues_sq {D : Module.End ℂ (Cn n)}
    (hD_symm : D.IsSymmetric) :
    LinearMap.trace ℂ (Cn n) (D * D) =
      ∑ m : Fin n, (hD_symm.eigenvalues finrank_euclideanSpace_fin m : ℂ) ^ 2 := by
  let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  have hDb (m : Fin n) : D (b m) = (hD_symm.eigenvalues finrank_euclideanSpace_fin m : ℂ) • b m :=
    hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin m
  rw [LinearMap.trace_eq_sum_inner (D * D) b]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_apply_eq_comp, hDb m, map_smul, hDb m, smul_smul, inner_smul_right,
    orthonormal_inner_self b m, mul_one, sq]

private theorem isSymmetric_smul_real {D : Module.End ℂ (Cn n)} (c : ℝ)
    (hD_symm : D.IsSymmetric) : ((c : ℂ) • D).IsSymmetric := fun x y ↦ by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hD_symm x y]

private theorem inner_self_apply_re_eq_sum_eigenvalues {D : Module.End ℂ (Cn n)}
    (hD_symm : D.IsSymmetric) (x : Cn n) :
    let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
    let ev := hD_symm.eigenvalues finrank_euclideanSpace_fin
    (⟪x, D x⟫_ℂ).re = ∑ i : Fin n, ev i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  intro b ev
  have hDb (i : Fin n) : D (b i) = (ev i : ℂ) • b i :=
    hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  have hDx : D x = ∑ i : Fin n, ((ev i : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hDb i, smul_smul, mul_comm]
  have hinner : ⟪x, D x⟫_ℂ = ∑ i : Fin n, ((ev i * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hDx, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm x (b i), mul_assoc, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [hinner, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

private theorem norm_sq_momentOpHerm_eq {μ : AlgSpace n} (hμ : μ ≠ 0) :
    ‖momentOpHerm μ‖ ^ 2 = -2 * critScalar μ * ‖μ‖ ^ 2 := by
  have hμ_ne : ‖μ‖ ≠ 0 := norm_ne_zero_iff.mpr hμ
  rw [critScalar_def]; field_simp [hμ_ne]

end SpectralHelpers

/-! ### 1. Critical Types (Definition 4.3) -/

section CriticalTypeSection

variable {n : ℕ}

/-- Critical type predicate: a nonzero algebra structure $\mu \in V_n$ has critical type
$(k_1 < \dots < k_r; d_1, \dots, d_r)$ if $\mu \neq 0$, $r > 0$, $k_1 < \dots < k_r$ are integers
(either all zero, or with $\gcd(|k_1|, \dots, |k_r|) = 1$), $d_i > 0$ with $\sum_i d_i = n$, and
there exist $c > 0$ and $D \in \mathrm{Der}(\mu)$ with $\mathrm{M}_\mu = c_\mu I + D$ such that
$\dim_{\mathbb{C}} \ker(c D - k_i I) = d_i$ for all $i$. -/
def HasCriticalType (μ : AlgSpace n) (r : ℕ) (k : Fin r → ℤ) (d : Fin r → ℕ) : Prop :=
  μ ≠ 0 ∧ 0 < r ∧ StrictMono k ∧ (∀ i : Fin r, 0 < d i) ∧ (∑ i : Fin r, d i = n) ∧
    ((∀ i : Fin r, k i = 0) ∨ Finset.univ.gcd (fun i : Fin r ↦ (k i).natAbs) = 1) ∧
    ∃ (c : ℝ) (D : Module.End ℂ (Cn n)),
      0 < c ∧ D ∈ derivationSubalgebra μ ∧
      momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D ∧
      ∀ i : Fin r, Module.finrank ℂ (Module.End.eigenspace ((c : ℂ) • D) (k i : ℂ)) = d i

theorem hasCriticalType_def (μ : AlgSpace n) (r : ℕ) (k : Fin r → ℤ) (d : Fin r → ℕ) :
    HasCriticalType μ r k d ↔
      μ ≠ 0 ∧ 0 < r ∧ StrictMono k ∧ (∀ i : Fin r, 0 < d i) ∧ (∑ i : Fin r, d i = n) ∧
      ((∀ i : Fin r, k i = 0) ∨ Finset.univ.gcd (fun i : Fin r ↦ (k i).natAbs) = 1) ∧
      ∃ (c : ℝ) (D : Module.End ℂ (Cn n)),
        0 < c ∧ D ∈ derivationSubalgebra μ ∧
        momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D ∧
        ∀ i : Fin r, Module.finrank ℂ (Module.End.eigenspace ((c : ℂ) • D) (k i : ℂ)) = d i :=
  Iff.rfl

theorem HasCriticalType.ne_zero {μ : AlgSpace n} {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (h : HasCriticalType μ r k d) : μ ≠ 0 := h.1
theorem HasCriticalType.pos_r {μ : AlgSpace n} {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (h : HasCriticalType μ r k d) : 0 < r := h.2.1
theorem HasCriticalType.strictMono {μ : AlgSpace n} {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (h : HasCriticalType μ r k d) : StrictMono k := h.2.2.1
theorem HasCriticalType.pos_d {μ : AlgSpace n} {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (h : HasCriticalType μ r k d) (i : Fin r) : 0 < d i := h.2.2.2.1 i
theorem HasCriticalType.sum_d {μ : AlgSpace n} {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (h : HasCriticalType μ r k d) : ∑ i : Fin r, d i = n := h.2.2.2.2.1
theorem HasCriticalType.coprime {μ : AlgSpace n} {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (h : HasCriticalType μ r k d) :
    (∀ i : Fin r, k i = 0) ∨ Finset.univ.gcd (fun i : Fin r ↦ (k i).natAbs) = 1 :=
  h.2.2.2.2.2.1
theorem HasCriticalType.exists_decomp {μ : AlgSpace n} {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (h : HasCriticalType μ r k d) :
    ∃ (c : ℝ) (D : Module.End ℂ (Cn n)),
      0 < c ∧ D ∈ derivationSubalgebra μ ∧
      momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D ∧
      ∀ i : Fin r, Module.finrank ℂ (Module.End.eigenspace ((c : ℂ) • D) (k i : ℂ)) = d i :=
  h.2.2.2.2.2.2

/-- Having a critical type implies criticality of $[\mu] \in \mathbb{P}V_n$ for $F_n$. -/
theorem HasCriticalType.isCriticalPoint {μ : AlgSpace n} {r : ℕ} {k : Fin r → ℤ}
    {d : Fin r → ℕ} (h : HasCriticalType μ r k d) :
    IsCriticalPoint (Projectivization.mk ℂ μ h.ne_zero) := by
  obtain ⟨_, D, _, hD, hmom, _⟩ := h.exists_decomp
  exact (isCriticalPoint_mk_iff_exists_derivation h.ne_zero).mpr ⟨critScalar μ, D, hD, hmom⟩

private theorem hasCriticalType_spectral_data {μ : AlgSpace n} {r : ℕ} {k : Fin r → ℤ}
    {d : Fin r → ℕ} (h : HasCriticalType μ r k d) :
    ∃ (c : ℝ) (D : Module.End ℂ (Cn n)),
      0 < c ∧ D ∈ derivationSubalgebra μ ∧ LinearMap.adjoint D = D ∧
      momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D ∧
      c * (LinearMap.trace ℂ (Cn n) D).re = ∑ i : Fin r, (k i : ℝ) * (d i : ℝ) ∧
      c ^ 2 * (LinearMap.trace ℂ (Cn n) (D * D)).re = ∑ i : Fin r, (k i : ℝ) ^ 2 * (d i : ℝ) ∧
      critScalar μ * (LinearMap.trace ℂ (Cn n) D).re +
        (LinearMap.trace ℂ (Cn n) (D * D)).re = 0 ∧
      (∀ i : Fin r, ∃ v : Cn n, v ≠ 0 ∧ D v = (((k i : ℝ) / c : ℝ) : ℂ) • v) ∧
      (⨆ i : Fin r, Module.End.eigenspace ((c : ℂ) • D) (k i : ℂ) = ⊤) := by
  classical
  obtain ⟨c, D, hc, hD, hmom, hdim⟩ := h.exists_decomp
  have hD_herm : LinearMap.adjoint D = D := (criticalPoint_decomposition_eq h.ne_zero hD hmom).1
  have hcD_symm : ((c : ℂ) • D).IsSymmetric :=
    isSymmetric_smul_real c (isSymmetric_of_adjoint_eq hD_herm)
  let b := hcD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let ev := hcD_symm.eigenvalues finrank_euclideanSpace_fin
  let fiber : Fin r → Finset (Fin n) := fun i ↦
    Finset.univ.filter fun m : Fin n ↦ (ev m : ℂ) = (k i : ℂ)
  have hcard (i : Fin r) : (fiber i).card = d i := by
    rw [← hdim i]
    exact (finrank_eigenspace_of_orthonormalBasis hcD_symm b ev
      (hcD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin) (k i : ℂ)).symm
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) fiber := by
    intro i _ j _ hij; change Disjoint (fiber i) (fiber j); rw [Finset.disjoint_left]
    intro m hmi hmj
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hmi hmj
    exact hij (h.strictMono.injective (Int.cast_injective (hmi.symm.trans hmj)))
  have hbiUnion : Finset.univ.biUnion fiber = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion (fun i hi j hj hij ↦ hdisj hi hj hij)]
    simp_rw [hcard]; rw [h.sum_d, Fintype.card_fin]
  have hsum_pow (p : ℕ) :
      ∑ m : Fin n, (ev m : ℂ) ^ p = ((∑ i : Fin r, (k i : ℝ) ^ p * (d i : ℝ) : ℝ) : ℂ) := by
    rw [← hbiUnion, Finset.sum_biUnion (fun i hi j hj hij ↦ hdisj hi hj hij), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm, hcard i]; push_cast; rfl
  have htr1 : c * (LinearMap.trace ℂ (Cn n) D).re = ∑ i : Fin r, (k i : ℝ) * (d i : ℝ) := by
    have hc1 : LinearMap.trace ℂ (Cn n) ((c : ℂ) • D) =
        ((∑ i : Fin r, (k i : ℝ) * (d i : ℝ) : ℝ) : ℂ) := by
      rw [trace_eq_sum_eigenvalues hcD_symm]
      simpa only [pow_one] using hsum_pow 1
    have hre := congrArg Complex.re hc1
    rwa [map_smul, smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
  have htr2 :
      c ^ 2 * (LinearMap.trace ℂ (Cn n) (D * D)).re = ∑ i : Fin r, (k i : ℝ) ^ 2 * (d i : ℝ) := by
    have hc2 := (trace_sq_eq_sum_eigenvalues_sq hcD_symm).trans (hsum_pow 2)
    have hmul : ((c : ℂ) • D) * ((c : ℂ) • D) = ((c : ℂ) ^ 2) • (D * D) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
    have hre := congrArg Complex.re (hmul ▸ hc2)
    rwa [map_smul, smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
      at hre
  have hrel_re : critScalar μ * (LinearMap.trace ℂ (Cn n) D).re +
      (LinearMap.trace ℂ (Cn n) (D * D)).re = 0 := by
    have hrel : (critScalar μ : ℂ) * LinearMap.trace ℂ (Cn n) D +
        LinearMap.trace ℂ (Cn n) (D * D) = 0 := by
      have hM := trace_momentOp_mul_eq_zero_of_derivation hD hD_herm
      rwa [hmom, add_mul, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul] at hM
    have h1 := congrArg Complex.re hrel
    rwa [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at h1
  have heig (i : Fin r) : ∃ v : Cn n, v ≠ 0 ∧ D v = (((k i : ℝ) / c : ℝ) : ℂ) • v := by
    have hpos : 0 < Module.finrank ℂ (Module.End.eigenspace ((c : ℂ) • D) (k i : ℂ)) :=
      hdim i ▸ h.pos_d i
    have hne : Module.End.eigenspace ((c : ℂ) • D) (k i : ℂ) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply] at hv_mem
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hdv := congrArg (fun w : Cn n ↦ (c : ℂ)⁻¹ • w) hv_mem
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_smul] at hdv
    refine ⟨v, hv0, by rw [hdv]; congr 1; push_cast; field_simp [hc0]⟩
  have hsup : ⨆ i : Fin r, Module.End.eigenspace ((c : ℂ) • D) (k i : ℂ) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    rw [← b.sum_repr' x]
    refine Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hbiUnion.symm ▸ Finset.mem_univ m)
    refine Submodule.mem_iSup_of_mem i ?_
    rw [Module.End.mem_eigenspace_iff, ← (Finset.mem_filter.mp hi).2]
    exact hcD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin m
  exact ⟨c, D, hc, hD, hD_herm, hmom, htr1, htr2, hrel_re, heig, hsup⟩

/-- Characterization of the zero critical type `(0; n)`: all integers $k_i$ vanish if and only if
$\mathrm{M}_\mu = c_\mu I$ (equivalently $D_\mu = 0$). -/
theorem HasCriticalType.eq_zero_iff {μ : AlgSpace n} {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (h : HasCriticalType μ r k d) :
    (∀ i : Fin r, k i = 0) ↔
      momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) := by
  obtain ⟨c, D, hc, _, hD_herm, hmom, _, htr2, _, heig, _⟩ := hasCriticalType_spectral_data h
  refine ⟨fun hk0 ↦ ?_, fun hM i ↦ ?_⟩
  · have htr_D2 : (LinearMap.trace ℂ (Cn n) (D * D)).re = 0 :=
      (mul_eq_zero.mp (by rw [htr2]; simp [hk0])).resolve_left (pow_ne_zero 2 hc.ne')
    have hnorm0 : ‖(⟨D, hD_herm⟩ : HermitianEnd n)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, hermitianEnd_inner_def]; exact htr_D2
    have hD0 : D = 0 := congrArg HermitianEnd.val (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    rw [hmom, hD0, add_zero]
  · have hD0 : D = 0 := add_left_cancel ((hmom.symm.trans hM).trans (add_zero _).symm)
    obtain ⟨v, hv0, hdv⟩ := heig i
    rw [hD0, LinearMap.zero_apply] at hdv
    have hkr : (k i : ℝ) / c = 0 :=
      Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hdv.symm).resolve_right hv0)
    exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp hkr).resolve_right hc.ne')

/-- A nonzero $\mu \in V_n$ has critical type $(0; n)$ if and only if
$\mathrm{M}_\mu = c_\mu I$. -/
theorem hasCriticalType_zero_iff_momentOp_eq {μ : AlgSpace n} (hμ : μ ≠ 0) :
    HasCriticalType μ 1 (fun _ ↦ 0) (fun _ ↦ n) ↔
      momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) := by
  refine ⟨fun h ↦ h.eq_zero_iff.mp fun _ ↦ rfl, fun hM ↦ ?_⟩
  refine ⟨hμ, Nat.zero_lt_one, fun i j hij ↦ absurd hij (by omega),
    fun _ ↦ pos_of_algSpace_ne_zero hμ, by simp, Or.inl (fun _ ↦ rfl),
    1, 0, zero_lt_one, zero_mem _, by rw [hM, add_zero], fun _ ↦ ?_⟩
  have htop :
      Module.End.eigenspace (((1 : ℝ) : ℂ) • (0 : Module.End ℂ (Cn n))) ((0 : ℤ) : ℂ) = ⊤ := by
    ext v; simp
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

/-- For every non-scalar critical point (not of type $(0; n)$), both $\sum_i k_i d_i$ and
$\sum_i k_i^2 d_i$ are strictly positive. -/
theorem HasCriticalType.sum_kd_pos {μ : AlgSpace n} {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (h : HasCriticalType μ r k d) (hne : ¬ ∀ i : Fin r, k i = 0) :
    0 < ∑ i : Fin r, (k i : ℝ) * (d i : ℝ) ∧
      0 < ∑ i : Fin r, (k i : ℝ) ^ 2 * (d i : ℝ) := by
  obtain ⟨c, D, hc, _, _, _, htr1, htr2, hrel_re, _, _⟩ := hasCriticalType_spectral_data h
  have hsum_k2_pos : 0 < ∑ i : Fin r, (k i : ℝ) ^ 2 * (d i : ℝ) := by
    push Not at hne; obtain ⟨i0, hi0⟩ := hne
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      ⟨i0, Finset.mem_univ i0, mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hi0))
        (Nat.cast_pos.mpr (h.pos_d i0))⟩
  have hscaled : critScalar μ * c * (∑ i : Fin r, (k i : ℝ) * (d i : ℝ)) +
      ∑ i : Fin r, (k i : ℝ) ^ 2 * (d i : ℝ) = 0 := by
    rw [← htr1, ← htr2]; linarith [congrArg (c ^ 2 * ·) hrel_re]
  have hneg : critScalar μ * c < 0 := mul_neg_of_neg_of_pos (critScalar_neg h.ne_zero) hc
  exact ⟨by nlinarith, hsum_k2_pos⟩

end CriticalTypeSection

/-! ### 2. Theorem 4.1: Rationality and Nonnegativity -/

section Theorem41

variable {n : ℕ}

private def diagOp (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (v : Fin n → ℝ) :
    Module.End ℂ (Cn n) where
  toFun x := ∑ i : Fin n, ((v i : ℂ) * ⟪b i, x⟫_ℂ) • b i
  map_add' x y := by simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, inner_smul_right, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; ring

private theorem diagOp_apply_basis (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (v : Fin n → ℝ)
    (j : Fin n) : diagOp b v (b j) = (v j : ℂ) • b j := by
  change (∑ i : Fin n, ((v i : ℂ) * ⟪b i, b j⟫_ℂ) • b i) = (v j : ℂ) • b j
  rw [Finset.sum_eq_single j]
  · rw [orthonormal_inner_self b j, mul_one]
  · intro i _ hij; rw [orthonormal_inner_ne b hij, mul_zero, zero_smul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem adjoint_diagOp (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (v : Fin n → ℝ) :
    LinearMap.adjoint (diagOp b v) = diagOp b v := by
  refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_right, ← b.sum_repr' x, ← b.sum_repr' y]
  simp only [map_sum, map_smul, diagOp_apply_basis, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : j = i
  · subst hij; ring
  · rw [orthonormal_inner_ne b hij]; ring

private theorem diagOp_mem_derivationSubalgebra_iff (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (μ : AlgSpace n) (v : Fin n → ℝ) :
    diagOp b v ∈ derivationSubalgebra μ ↔
      ∀ i j l : Fin n, ⟪b l, μ (b i) (b j)⟫_ℂ ≠ 0 → v l = v i + v j := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def]
  have hinner_diag (l : Fin n) (z : Cn n) :
      ⟪b l, diagOp b v z⟫_ℂ = (v l : ℂ) * ⟪b l, z⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_left, adjoint_diagOp, diagOp_apply_basis, inner_smul_left,
      Complex.conj_ofReal]
  constructor
  · intro h i j l hne
    have h1 := congrArg (⟪b l, ·⟫_ℂ) (h (b i) (b j))
    rw [hinner_diag l, diagOp_apply_basis, diagOp_apply_basis, AlgSpace.map_smul_left,
      AlgSpace.map_smul_right, inner_add_right, inner_smul_right, inner_smul_right] at h1
    have h2 : ((v l : ℂ) - ((v i : ℂ) + (v j : ℂ))) * ⟪b l, μ (b i) (b j)⟫_ℂ = 0 := by
      linear_combination h1
    exact Complex.ofReal_injective <| by
      simpa [Complex.ofReal_add] using sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hne)
  · intro h x y
    have hbasis (i j : Fin n) :
        diagOp b v (μ (b i) (b j)) = μ (diagOp b v (b i)) (b j) + μ (b i) (diagOp b v (b j)) := by
      rw [diagOp_apply_basis, diagOp_apply_basis, AlgSpace.map_smul_left, AlgSpace.map_smul_right]
      apply b.repr.injective; ext l
      simp only [OrthonormalBasis.repr_apply_apply, hinner_diag, inner_add_right, inner_smul_right]
      by_cases hne : ⟪b l, μ (b i) (b j)⟫_ℂ = 0
      · simp [hne]
      · rw [h i j l hne, Complex.ofReal_add]; ring
    conv_lhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
    conv_rhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
    change diagOp b v (μ.toBilin (∑ i, ⟪b i, x⟫_ℂ • b i) (∑ j, ⟪b j, y⟫_ℂ • b j)) =
      μ.toBilin (diagOp b v (∑ i, ⟪b i, x⟫_ℂ • b i)) (∑ j, ⟪b j, y⟫_ℂ • b j) +
        μ.toBilin (∑ i, ⟪b i, x⟫_ℂ • b i) (diagOp b v (∑ j, ⟪b j, y⟫_ℂ • b j))
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add]; congr 1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add]; congr 1; exact hbasis i j

private theorem linearIndependent_rat_cast_real {α : Type*} [Finite α] {m : ℕ}
    (u : Fin m → (α → ℚ)) (hu : LinearIndependent ℚ u) :
    LinearIndependent ℝ (fun a : Fin m ↦ (fun i : α ↦ (u a i : ℝ))) := by
  classical
  let _ := Fintype.ofFinite α
  let V : Matrix α (Fin m) ℚ := Matrix.of fun i a ↦ u a i
  have hV_inj : LinearMap.ker (Matrix.mulVecLin V) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    refine funext ((Fintype.linearIndependent_iff.mp hu) c <| funext fun i ↦ ?_)
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, V, mul_comm] using congrFun hc i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin V) hV_inj
  let L : Matrix (Fin m) α ℚ := Matrix.toLin'.symm g
  have hLV : L * V = 1 := by
    ext i j
    have hij := congrFun (LinearMap.congr_fun hg (Pi.single j 1)) i
    have hmul : (L * V).mulVec (Pi.single j (1 : ℚ)) i = (L * V) i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h1 : (L * V).mulVec (Pi.single j (1 : ℚ)) = g (V.mulVec (Pi.single j 1)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.toLin'_apply L, Matrix.toLin'.apply_symm_apply g]
    rw [← hmul, h1]; simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hij
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  have hLV_R : L.map f * V.map f = 1 := by
    rw [← Matrix.map_mul, hLV, Matrix.map_one f (map_zero f) (map_one f)]
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have hmul : (V.map f).mulVec c = 0 := funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, V, f, mul_comm] using congrFun hc i
  have hc0 : c = 0 := by
    rw [← Matrix.one_mulVec c, ← hLV_R, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  exact congrFun hc0 a

private theorem exists_rat_eigenvalues_proportional {μ : AlgSpace n} (hμ : μ ≠ 0)
    {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D) :
    have hD_symm : D.IsSymmetric :=
      isSymmetric_of_adjoint_eq (criticalPoint_decomposition_eq hμ hD hmom).1
    ∃ q : Fin n → ℚ, ∀ i : Fin n,
      hD_symm.eigenvalues finrank_euclideanSpace_fin i = (-critScalar μ) * (q i : ℝ) := by
  classical
  have hD_symm : D.IsSymmetric :=
    isSymmetric_of_adjoint_eq (criticalPoint_decomposition_eq hμ hD hmom).1
  let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let ev := hD_symm.eigenvalues finrank_euclideanSpace_fin
  have hDb (i : Fin n) : D (b i) = (ev i : ℂ) • b i :=
    hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  let Idx := Fin n × Fin n × Fin n
  let P : Idx → Prop := fun t ↦ ⟪b t.2.2, μ (b t.1) (b t.2.1)⟫_ℂ ≠ 0
  let A : Matrix Idx (Fin n) ℚ := Matrix.of fun t s ↦
    if P t then
      (if s = t.2.2 then (1 : ℚ) else 0) - (if s = t.1 then 1 else 0) - (if s = t.2.1 then 1 else 0)
    else 0
  have hker {K : Type} [Field K] [CharZero K] (v : Fin n → K) :
      v ∈ LinearMap.ker (Matrix.mulVecLin (A.map (Rat.castHom K))) ↔
        ∀ i j l : Fin n, ⟪b l, μ (b i) (b j)⟫_ℂ ≠ 0 → v l = v i + v j := by
    have hrow (t : Idx) :
        Matrix.mulVecLin (A.map (Rat.castHom K)) v t =
          if P t then v t.2.2 - v t.1 - v t.2.1 else 0 := by
      change (∑ s : Fin n, Rat.castHom K (A t s) * v s) = _
      by_cases ht : P t
      · have hcast (s0 : Fin n) :
            ∑ s : Fin n, Rat.castHom K (if s = s0 then (1 : ℚ) else 0) * v s = v s0 := by
          rw [Finset.sum_eq_single s0]
          · simp
          · intro s _ hs; simp [hs]
          · intro hs; exact absurd (Finset.mem_univ s0) hs
        simp only [A, Matrix.of_apply, ht, ↓reduceIte, map_sub, sub_mul, Finset.sum_sub_distrib,
          hcast]
      · simp [A, ht]
    rw [LinearMap.mem_ker, funext_iff]
    refine ⟨fun h i j l hne ↦ ?_, fun h ⟨i, j, l⟩ ↦ ?_⟩
    · have ht := h (i, j, l); rw [hrow (i, j, l)] at ht
      change (if ⟪b l, μ (b i) (b j)⟫_ℂ ≠ 0 then v l - v i - v j else 0) = 0 at ht
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hne h', sub_sub] at ht; exact sub_eq_zero.mp ht
    · rw [hrow (i, j, l)]
      change (if ⟪b l, μ (b i) (b j)⟫_ℂ ≠ 0 then v l - v i - v j else 0) = 0
      split_ifs with hne
      · rw [h i j l hne]; ring
      · rfl
  let TQ : (Fin n → ℚ) →ₗ[ℚ] (Idx → ℚ) := Matrix.mulVecLin (A.map (Rat.castHom ℚ))
  let TR : (Fin n → ℝ) →ₗ[ℝ] (Idx → ℝ) := Matrix.mulVecLin (A.map (Rat.castHom ℝ))
  let m := Module.finrank ℚ (LinearMap.ker TQ)
  let rk := Module.finrank ℚ (LinearMap.range TQ)
  let bK : Module.Basis (Fin m) ℚ (LinearMap.ker TQ) := Module.finBasis ℚ (LinearMap.ker TQ)
  let bR : Module.Basis (Fin rk) ℚ (LinearMap.range TQ) := Module.finBasis ℚ (LinearMap.range TQ)
  let u : Fin m → (Fin n → ℚ) := fun a ↦ (bK a).1
  let uR : Fin m → (Fin n → ℝ) := fun a i ↦ (u a i : ℝ)
  have hu_li : LinearIndependent ℚ u :=
    bK.linearIndependent.map' (LinearMap.ker TQ).subtype (Submodule.ker_subtype _)
  have huR_li : LinearIndependent ℝ uR := linearIndependent_rat_cast_real u hu_li
  have huR_mem (a : Fin m) : uR a ∈ LinearMap.ker TR :=
    (hker (uR a)).mpr fun i j l hne ↦ by
      change (u a l : ℝ) = (u a i : ℝ) + (u a j : ℝ)
      exact_mod_cast (hker (u a)).mp (bK a).2 i j l hne
  let w : Fin rk → (Idx → ℚ) := fun a ↦ (bR a).1
  have hwR_li : LinearIndependent ℝ (fun a t ↦ (w a t : ℝ)) :=
    linearIndependent_rat_cast_real w
      (bR.linearIndependent.map' (LinearMap.range TQ).subtype (Submodule.ker_subtype _))
  have hwR_mem (a : Fin rk) : (fun t ↦ (w a t : ℝ)) ∈ LinearMap.range TR := by
    obtain ⟨x, hx⟩ := (bR a).2
    refine ⟨fun i ↦ (x i : ℝ), funext fun t ↦ ?_⟩
    have hxt : ∑ i : Fin n, A t i * x i = w a t := by
      simpa [TQ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using congrFun hx t
    change (∑ i : Fin n, (A t i : ℝ) * (x i : ℝ)) = (w a t : ℝ)
    exact_mod_cast hxt
  have hle_ker : m ≤ Module.finrank ℝ (LinearMap.ker TR) := by
    have hli : LinearIndependent ℝ (fun a : Fin m ↦ (⟨uR a, huR_mem a⟩ : LinearMap.ker TR)) :=
      huR_li.of_comp (LinearMap.ker TR).subtype
    simpa using hli.fintype_card_le_finrank
  have hle_rng : rk ≤ Module.finrank ℝ (LinearMap.range TR) := by
    have hli : LinearIndependent ℝ
        (fun a : Fin rk ↦ (⟨fun t ↦ (w a t : ℝ), hwR_mem a⟩ : LinearMap.range TR)) :=
      hwR_li.of_comp (LinearMap.range TR).subtype
    simpa using hli.fintype_card_le_finrank
  have hrnQ : rk + m = n := by
    simpa [rk, m, Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker TQ
  have hrnR : Module.finrank ℝ (LinearMap.range TR) + Module.finrank ℝ (LinearMap.ker TR) = n := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker TR
  have huR_span : Submodule.span ℝ (Set.range uR) = LinearMap.ker TR :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr <| by rintro _ ⟨a, rfl⟩; exact huR_mem a)
      (by rw [finrank_span_eq_card huR_li, Fintype.card_fin]; omega)
  let G : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun a b' ↦ ∑ i : Fin n, u a i * u b' i
  have hG_inj : Function.Injective (Matrix.mulVecLin G) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hsum_sq : ∑ i : Fin n, (∑ a : Fin m, x a * u a i) ^ 2 = 0 := by
      have heq : ∑ i : Fin n, (∑ a : Fin m, x a * u a i) ^ 2 =
          ∑ a : Fin m, x a * (Matrix.mulVecLin G x a) := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G, Matrix.of_apply,
          Finset.mul_sum, Finset.sum_mul, sq]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq]; simp [hx]
    refine funext ((Fintype.linearIndependent_iff.mp hu_li) x <| funext fun i ↦ ?_)
    simpa using sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sq_nonneg _).mp hsum_sq i (Finset.mem_univ i))
  obtain ⟨α, hα⟩ := (LinearMap.injective_iff_surjective.mp hG_inj) (fun a ↦ ∑ i : Fin n, u a i)
  let q : Fin n → ℚ := fun i ↦ ∑ b' : Fin m, α b' * u b' i
  have hq_memQ : q ∈ LinearMap.ker TQ := by
    rw [show q = ∑ b' : Fin m, α b' • u b' by ext i; simp [q]]
    exact Submodule.sum_mem _ fun b' _ ↦ Submodule.smul_mem _ _ (bK b').2
  have hq_memR : (fun i : Fin n ↦ (q i : ℝ)) ∈ LinearMap.ker TR :=
    (hker _).mpr fun i j l hne ↦ by exact_mod_cast (hker q).mp hq_memQ i j l hne
  have hq_orth_u (a : Fin m) : ∑ i : Fin n, (1 - (q i : ℝ)) * uR a i = 0 := by
    have hq_rat : ∑ i : Fin n, (1 - q i) * u a i = 0 := by
      have ha := congrFun hα a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G, Matrix.of_apply,
        Finset.sum_mul] at ha
      have h1 : ∑ i : Fin n, q i * u a i = ∑ i : Fin n, u a i := by
        simp only [q, Finset.sum_mul]; rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun b' _ ↦
          Finset.sum_congr rfl fun i _ ↦ by ring).trans ha
      simpa [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr h1.symm
    change ∑ i : Fin n, (1 - (q i : ℝ)) * (u a i : ℝ) = 0; exact_mod_cast hq_rat
  have hq_orth_R : ∀ v ∈ LinearMap.ker TR, ∑ i : Fin n, (1 - (q i : ℝ)) * v i = 0 := by
    intro v hv; rw [← huR_span] at hv
    induction hv using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨a, rfl⟩; exact hq_orth_u a
    | zero => simp
    | add _ _ _ _ hx hy =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul r x _ hx =>
      calc ∑ i : Fin n, (1 - (q i : ℝ)) * (r • x) i
          = r * ∑ i : Fin n, (1 - (q i : ℝ)) * x i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
        _ = 0 := by rw [hx, mul_zero]
  have htr_diag (v : Fin n → ℝ) (hv : v ∈ LinearMap.ker TR) :
      ∑ i : Fin n, (critScalar μ + ev i) * v i = 0 := by
    have htr0 : LinearMap.trace ℂ (Cn n) (momentOp μ * diagOp b v) = 0 :=
      trace_momentOp_mul_eq_zero_of_derivation
        ((diagOp_mem_derivationSubalgebra_iff b μ v).mpr ((hker v).mp hv)) (adjoint_diagOp b v)
    rw [LinearMap.trace_eq_sum_inner _ b] at htr0
    have hterm (i : Fin n) :
        ⟪b i, (momentOp μ * diagOp b v) (b i)⟫_ℂ = (((critScalar μ + ev i) * v i : ℝ) : ℂ) := by
      rw [mul_apply_eq_comp, diagOp_apply_basis, map_smul, hmom, LinearMap.add_apply,
        LinearMap.smul_apply, one_apply_eq_self, hDb i, ← add_smul, smul_smul,
        inner_smul_right, orthonormal_inner_self b i, mul_one]; push_cast; ring
    simp_rw [hterm, ← Complex.ofReal_sum] at htr0; exact Complex.ofReal_eq_zero.mp htr0
  have hev_memR : ev ∈ LinearMap.ker TR := by
    have hD_eq : D = diagOp b ev := LinearMap.ext fun x ↦ by
      rw [← b.sum_repr' x, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, diagOp_apply_basis, hDb i]
    exact (hker ev).mpr ((diagOp_mem_derivationSubalgebra_iff b μ ev).mp (hD_eq ▸ hD))
  let diff : Fin n → ℝ := fun i ↦ ev i - (-critScalar μ) * (q i : ℝ)
  have hdiff_memR : diff ∈ LinearMap.ker TR :=
    Submodule.sub_mem _ hev_memR (Submodule.smul_mem _ (-critScalar μ) hq_memR)
  have hdiff_sq : ∑ i : Fin n, (diff i) ^ 2 = 0 := by
    have heq : ∑ i : Fin n, (diff i) ^ 2 = (∑ i : Fin n, (critScalar μ + ev i) * diff i) -
        critScalar μ * (∑ i : Fin n, (1 - (q i : ℝ)) * diff i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [diff]; ring
    rw [heq, htr_diag diff hdiff_memR, hq_orth_R diff hdiff_memR, mul_zero, sub_zero]
  exact ⟨q, fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hdiff_sq i (Finset.mem_univ i)))⟩

/-- Every critical point $[\mu] \in \mathbb{P}V_n$ of $F_n$ admits a rational (scaled coprime
integer) critical type $(k_1 < \dots < k_r; d_1, \dots, d_r)$. -/
theorem exists_hasCriticalType_of_isCriticalPoint {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hcrit : IsCriticalPoint (Projectivization.mk ℂ μ hμ)) :
    ∃ (r : ℕ) (k : Fin r → ℤ) (d : Fin r → ℕ), HasCriticalType μ r k d := by
  classical
  have hD : momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) ∈
      derivationSubalgebra μ := (isCriticalPoint_mk_iff_sub_mem_derivation hμ).mp hcrit
  let D : Module.End ℂ (Cn n) := momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n))
  have hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D := by simp [D]
  have hD_symm : D.IsSymmetric :=
    isSymmetric_of_adjoint_eq (criticalPoint_decomposition_eq hμ hD hmom).1
  let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let ev := hD_symm.eigenvalues finrank_euclideanSpace_fin
  have hDb (i : Fin n) : D (b i) = (ev i : ℂ) • b i :=
    hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  obtain ⟨q, hq_raw⟩ := exists_rat_eigenvalues_proportional hμ hD hmom
  have hq (i : Fin n) : ev i = (-critScalar μ) * (q i : ℝ) := hq_raw i
  let M : ℕ := ∏ i : Fin n, (q i).den
  have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ (q i).pos
  let z : Fin n → ℤ := fun i ↦ (q i).num * ((M / (q i).den : ℕ) : ℤ)
  have hMq (i : Fin n) : (M : ℝ) * (q i : ℝ) = (z i : ℝ) := by
    have hq_rat : (M : ℚ) * q i = (z i : ℚ) := by
      have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).pos.ne'
      have hdiv : ((M / (q i).den : ℕ) : ℚ) * ((q i).den : ℚ) = (M : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      rw [← Rat.num_div_den (q i)]; simp only [z, Int.cast_mul, Int.cast_natCast]
      field_simp [hden_ne]; rw [← hdiv]; ring
    exact_mod_cast hq_rat
  by_cases hz0 : ∀ i : Fin n, z i = 0
  · have hD0 : D = 0 := LinearMap.ext fun x ↦ by
      rw [LinearMap.zero_apply, ← b.sum_repr' x, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hqi0 : (q i : ℝ) = 0 :=
        (mul_eq_zero.mp (by rw [hMq i, hz0 i, Int.cast_zero])).resolve_left
          (Nat.cast_ne_zero.mpr hM_pos.ne')
      rw [map_smul, hDb i, hq i, hqi0, mul_zero, Complex.ofReal_zero, zero_smul, smul_zero]
    exact ⟨1, fun _ ↦ 0, fun _ ↦ n,
      (hasCriticalType_zero_iff_momentOp_eq hμ).mpr (by rw [hmom, hD0, add_zero])⟩
  · push Not at hz0; obtain ⟨i0, hi0⟩ := hz0
    let g : ℕ := Finset.univ.gcd (fun i : Fin n ↦ (z i).natAbs)
    have hg_ne : g ≠ 0 := fun hg0 ↦
      hi0 (Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (hg0 ▸ Finset.gcd_dvd (Finset.mem_univ i0))))
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
    let z' : Fin n → ℤ := fun i ↦ z i / (g : ℤ)
    have hz_eq (i : Fin n) : z i = (g : ℤ) * z' i := by
      have hdvd_i : (g : ℤ) ∣ z i := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
      exact (Int.mul_ediv_cancel' hdvd_i).symm
    have hgcd_z' : Finset.univ.gcd (fun i : Fin n ↦ (z' i).natAbs) = 1 := by
      have hmul_dvd : g * Finset.univ.gcd (fun i : Fin n ↦ (z' i).natAbs) ∣ g :=
        Finset.dvd_gcd fun i _ ↦ by
          have h1 : (z i).natAbs = g * (z' i).natAbs := by
            simpa [Int.natAbs_mul] using congrArg Int.natAbs (hz_eq i)
          rw [h1]; exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd (Finset.mem_univ i))
      exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left hg_pos).mp (by simpa using hmul_dvd))
    let c : ℝ := (M : ℝ) / ((g : ℝ) * (-critScalar μ))
    have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr hM_pos)
      (mul_pos (Nat.cast_pos.mpr hg_pos) (neg_pos.mpr (critScalar_neg hμ)))
    have hcev (i : Fin n) : c * ev i = (z' i : ℝ) := by
      have hcμ_ne : critScalar μ ≠ 0 := (critScalar_neg hμ).ne
      have hg_r_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne
      calc c * ev i = ((M : ℝ) * (q i : ℝ)) / (g : ℝ) := by
            rw [hq i]; dsimp [c]; field_simp [hcμ_ne, hg_r_ne]
        _ = (z i : ℝ) / (g : ℝ) := by rw [hMq i]
        _ = (z' i : ℝ) := by
            rw [hz_eq i, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hg_r_ne]
    let S : Finset ℤ := Finset.univ.image z'
    have hS_ne : S.Nonempty := ⟨z' i0, Finset.mem_image_of_mem z' (Finset.mem_univ i0)⟩
    let r : ℕ := S.card
    let k : Fin r → ℤ := fun j ↦ S.orderEmbOfFin rfl j
    let d : Fin r → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin n ↦ z' i = k j).card
    have hk_img : Finset.univ.image k = S := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem S rfl j, fun ha ↦ ?_⟩
      have ha' : a ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin S rfl]; exact ha
      exact ha'
    have hgcd_k : Finset.univ.gcd (fun j : Fin r ↦ (k j).natAbs) = 1 := by
      have h1 : S.gcd Int.natAbs = Finset.univ.gcd (fun j : Fin r ↦ (k j).natAbs) := by
        rw [← hk_img, Finset.gcd_image]; rfl
      have h2 : S.gcd Int.natAbs = Finset.univ.gcd (fun i : Fin n ↦ (z' i).natAbs) := by
        rw [Finset.gcd_image]; rfl
      rw [← h1, h2, hgcd_z']
    have hsum_d : ∑ j : Fin r, d j = n := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := Finset.univ.image k) (f := z') fun i _ ↦
          hk_img.symm ▸ Finset.mem_image_of_mem z' (Finset.mem_univ i)
      rw [Finset.card_univ, Fintype.card_fin, Finset.sum_image fun a _ b' _ hab ↦
        (S.orderEmbOfFin rfl).injective hab] at hfib
      exact hfib.symm
    have hpos_d (j : Fin r) : 0 < d j := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl j)
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hdim (j : Fin r) :
        Module.finrank ℂ (Module.End.eigenspace ((c : ℂ) • D) (k j : ℂ)) = d j := by
      have hcDb (i : Fin n) : ((c : ℂ) • D) (b i) = ((z' i : ℝ) : ℂ) • b i := by
        rw [LinearMap.smul_apply, hDb i, smul_smul, ← Complex.ofReal_mul, hcev i]
      rw [finrank_eigenspace_of_orthonormalBasis (isSymmetric_smul_real c hD_symm) b
        (fun i ↦ (z' i : ℝ)) hcDb (k j : ℂ)]
      congr 1; ext i; simp [Int.cast_inj]
    exact ⟨r, k, d, hμ, Finset.card_pos.mpr hS_ne, (S.orderEmbOfFin rfl).strictMono, hpos_d,
      hsum_d, Or.inr hgcd_k, c, D, hc_pos, hD, hmom, hdim⟩

/-- Left-multiplication eigenvector trace identity: for a critical decomposition
$\mathrm{M}_\mu = c I + D$ and an eigenvector $D X = \lambda X$,
$\lambda\,\mathrm{tr}(L_X^\mu (L_X^\mu)^*) = \mathrm{tr}(\mathrm{M}_\mu [L_X^\mu, (L_X^\mu)^*])$.
-/
theorem trace_leftMulOp_eigenvector {μ : AlgSpace n} {c : ℝ} {D : Module.End ℂ (Cn n)}
    (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (c : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {X : Cn n} {lam : ℂ} (hX : D X = lam • X) :
    lam * LinearMap.trace ℂ (Cn n) (leftMulOp μ X * LinearMap.adjoint (leftMulOp μ X)) =
      LinearMap.trace ℂ (Cn n)
        (momentOp μ *
          (leftMulOp μ X * LinearMap.adjoint (leftMulOp μ X) -
            LinearMap.adjoint (leftMulOp μ X) * leftMulOp μ X)) := by
  have hbr : D * leftMulOp μ X - leftMulOp μ X * D = lam • leftMulOp μ X := by
    rw [show D * leftMulOp μ X - leftMulOp μ X * D = ⁅D, leftMulOp μ X⁆ from rfl,
      lieBracket_derivation_leftMulOp hD X, hX, leftMulOp_smul_right']
  rw [← trace_momentOp_commutator_eq_derivation_commutator hmom (leftMulOp μ X), hbr,
    smul_mul_assoc, map_smul, smul_eq_mul]

/-- Right-multiplication eigenvector trace identity: for a critical decomposition
$\mathrm{M}_\mu = c I + D$ and an eigenvector $D X = \lambda X$,
$\lambda\,\mathrm{tr}(R_X^\mu (R_X^\mu)^*) = \mathrm{tr}(\mathrm{M}_\mu [R_X^\mu, (R_X^\mu)^*])$.
-/
theorem trace_rightMulOp_eigenvector {μ : AlgSpace n} {c : ℝ} {D : Module.End ℂ (Cn n)}
    (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (c : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {X : Cn n} {lam : ℂ} (hX : D X = lam • X) :
    lam * LinearMap.trace ℂ (Cn n) (rightMulOp μ X * LinearMap.adjoint (rightMulOp μ X)) =
      LinearMap.trace ℂ (Cn n)
        (momentOp μ *
          (rightMulOp μ X * LinearMap.adjoint (rightMulOp μ X) -
            LinearMap.adjoint (rightMulOp μ X) * rightMulOp μ X)) := by
  have hbr : D * rightMulOp μ X - rightMulOp μ X * D = lam • rightMulOp μ X := by
    rw [show D * rightMulOp μ X - rightMulOp μ X * D = ⁅D, rightMulOp μ X⁆ from rfl,
      lieBracket_derivation_rightMulOp hD X, hX, rightMulOp_smul_right']
  rw [← trace_momentOp_commutator_eq_derivation_commutator hmom (rightMulOp μ X), hbr,
    smul_mul_assoc, map_smul, smul_eq_mul]

private theorem center_eigenvector_ge_neg_critScalar {μ : AlgSpace n}
    {D : Module.End ℂ (Cn n)}
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {X : Cn n} (hX0 : X ≠ 0) {lam : ℝ} (hX : D X = (lam : ℂ) • X)
    (hL : leftMulOp μ X = 0) (hR : rightMulOp μ X = 0) :
    -critScalar μ ≤ lam := by
  have hnonneg := inner_momentOp_nonneg_of_mulOp_eq_zero hL hR
  have hMX : momentOp μ X = ((critScalar μ + lam : ℝ) : ℂ) • X := by
    rw [hmom, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hX, ← add_smul,
      Complex.ofReal_add]
  rw [hMX, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
    inner_self_re_eq_norm_sq X] at hnonneg
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hX0)]

/-- For any critical point $[\mu] \in S_n$ (a symmetric Leibniz algebra) with
$\mathrm{M}_\mu = c_\mu I + D$, every real eigenvalue of $D$ is nonnegative. -/
theorem eigenvalue_nonneg_of_isSymLeibnizAlg {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {X : Cn n} (hX0 : X ≠ 0) {lam : ℝ} (hX : D X = (lam : ℂ) • X) :
    0 ≤ lam := by
  by_cases hL : leftMulOp μ X ≠ 0
  · have htr := congrArg Complex.re (trace_leftMulOp_eigenvector hD hmom hX)
    rw [Complex.re_ofReal_mul] at htr
    nlinarith [(trace_momentOp_commutator_adjoint_nonneg
        (leftMulOp_mem_derivationSubalgebra hsym.isLeibnizAlg X)).1,
      (trace_mul_adjoint_re_pos_iff (leftMulOp μ X)).mpr hL]
  · push Not at hL
    by_cases hR : rightMulOp μ X ≠ 0
    · have htr := congrArg Complex.re (trace_rightMulOp_eigenvector hD hmom hX)
      rw [Complex.re_ofReal_mul] at htr
      nlinarith [(trace_momentOp_commutator_adjoint_nonneg
          (rightMulOp_mem_derivationSubalgebra hsym X)).1,
        (trace_mul_adjoint_re_pos_iff (rightMulOp μ X)).mpr hR]
    · push Not at hR
      linarith [center_eigenvector_ge_neg_critScalar hmom hX0 hX hL hR, critScalar_neg hμ]

/-- Positive semidefiniteness of $D_\mu$ for any critical point $[\mu] \in S_n$. -/
theorem derivation_isPosSemidef_of_isSymLeibnizAlg {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D) (x : Cn n) :
    0 ≤ (⟪x, D x⟫_ℂ).re := by
  have hD_symm : D.IsSymmetric :=
    isSymmetric_of_adjoint_eq (criticalPoint_decomposition_eq hμ hD hmom).1
  rw [inner_self_apply_re_eq_sum_eigenvalues hD_symm x]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
  exact eigenvalue_nonneg_of_isSymLeibnizAlg hμ hsym hD hmom
    ((hD_symm.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.ne_zero i)
    (hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i)

/-- Every critical type of a critical point $[\mu] \in S_n$ consists of nonnegative integers. -/
theorem hasCriticalType_nonneg_of_isSymLeibnizAlg {μ : AlgSpace n} (hsym : IsSymLeibnizAlg μ)
    {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ} (h : HasCriticalType μ r k d) (i : Fin r) :
    0 ≤ k i := by
  obtain ⟨c, D, hc, hD, _, hmom, _, _, _, heig, _⟩ := hasCriticalType_spectral_data h
  obtain ⟨v, hv0, hdv⟩ := heig i
  have hnonneg := eigenvalue_nonneg_of_isSymLeibnizAlg h.ne_zero hsym hD hmom hv0 hdv
  have hkr : 0 ≤ (k i : ℝ) := (div_nonneg_iff.mp hnonneg).elim (fun h1 ↦ h1.1)
    (fun h2 ↦ absurd h2.2 (not_le.mpr hc))
  exact_mod_cast hkr

/-- Every critical point $[\mu] \in S_n$ admits a critical type
$(k_1 < \dots < k_r; d_1, \dots, d_r)$ with all $k_i \ge 0$. -/
theorem exists_hasCriticalType_nonneg_of_isSymLeibnizAlg {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hcrit : IsCriticalPoint (Projectivization.mk ℂ μ hμ)) (hsym : IsSymLeibnizAlg μ) :
    ∃ (r : ℕ) (k : Fin r → ℤ) (d : Fin r → ℕ),
      HasCriticalType μ r k d ∧ ∀ i : Fin r, 0 ≤ k i := by
  obtain ⟨r, k, d, h⟩ := exists_hasCriticalType_of_isCriticalPoint hμ hcrit
  exact ⟨r, k, d, h, hasCriticalType_nonneg_of_isSymLeibnizAlg hsym h⟩

end Theorem41

/-! ### 3. Theorem 4.2: Strict Positivity for Nilpotent Critical Points -/

section Theorem42

variable {n : ℕ}

private theorem eq_zero_of_maps_flag_succ_of_adjoint_maps_flag
    (F : ℕ → Submodule ℂ (Cn n)) (hF1 : F 1 = ⊤) (hFanti : Antitone F)
    {p : ℕ} (hFp : F p = ⊥) {A : Module.End ℂ (Cn n)}
    (hA : ∀ k : ℕ, 1 ≤ k → ∀ v ∈ F k, A v ∈ F (k + 1))
    (hAadj : ∀ k : ℕ, 1 ≤ k → ∀ v ∈ F k, LinearMap.adjoint A v ∈ F k) :
    A = 0 := by
  have hind : ∀ m k : ℕ, 1 ≤ k → p ≤ k + m → ∀ v ∈ F k, A v = 0 := by
    intro m
    induction m with
    | zero =>
      intro k _ hpk v hv
      have hv0 : v = 0 := (Submodule.mem_bot ℂ).mp (hFp ▸ hFanti (by omega : p ≤ k) hv)
      rw [hv0, map_zero]
    | succ m ih =>
      intro k hk hpk v hv
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := F (k + 1)) v
      have hv₂_Fk : v₂ ∈ F k := by
        rw [show v₂ = v₁ + v₂ - v₁ by abel]
        exact Submodule.sub_mem (F k) hv (hFanti (Nat.le_succ k) hv₁)
      have hAv₁ : A v₁ = 0 := ih (k + 1) (by omega) (by omega) v₁ hv₁
      have hAAv₂ : LinearMap.adjoint A (A v₂) ∈ F (k + 1) :=
        hAadj (k + 1) (by omega) (A v₂) (hA k hk v₂ hv₂_Fk)
      have hAv₂ : A v₂ = 0 := inner_self_eq_zero.mp <| by
        rw [← LinearMap.adjoint_inner_right, Submodule.inner_left_of_mem_orthogonal hAAv₂ hv₂]
      rw [map_add, hAv₁, hAv₂, add_zero]
  exact LinearMap.ext fun v ↦ hind p 1 le_rfl (by omega) v (hF1.symm ▸ Submodule.mem_top)

/-- For any nilpotent critical point $[\mu] \in S_n$ with $\mathrm{M}_\mu = c_\mu I + D$, every
real eigenvalue of $D$ is strictly positive. -/
theorem eigenvalue_pos_of_isNilpotent {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ)
    (hnil : let _ := BracketAlg.toLeftLeibnizRing hsym.isLeibnizAlg
      IsNilpotentLeibniz (BracketAlg μ))
    {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {X : Cn n} (hX0 : X ≠ 0) {lam : ℝ} (hX : D X = (lam : ℂ) • X) :
    0 < lam := by
  refine lt_of_le_of_ne (eigenvalue_nonneg_of_isSymLeibnizAlg hμ hsym hD hmom hX0 hX)
    (Ne.symm fun hlam0 ↦ ?_)
  subst hlam0
  have hLadj_der : LinearMap.adjoint (leftMulOp μ X) ∈ derivationSubalgebra μ := by
    rw [← trace_momentOp_commutator_adjoint_eq_zero_iff
      (leftMulOp_mem_derivationSubalgebra hsym.isLeibnizAlg X),
      ← trace_leftMulOp_eigenvector hD hmom hX]; simp
  have hRadj_der : LinearMap.adjoint (rightMulOp μ X) ∈ derivationSubalgebra μ := by
    rw [← trace_momentOp_commutator_adjoint_eq_zero_iff
      (rightMulOp_mem_derivationSubalgebra hsym X),
      ← trace_rightMulOp_eigenvector hD hmom hX]; simp
  let _instRing := BracketAlg.toLeftLeibnizRing hsym.isLeibnizAlg
  let _instAlg := BracketAlg.toLeftLeibnizAlgebra hsym.isLeibnizAlg
  obtain ⟨p, _, hp_bot⟩ :=
    (bracketAlg_isNilpotent_iff_exists_leftPowerSeries_eq_bot hsym.isLeibnizAlg).mp hnil
  let F : ℕ → Submodule ℂ (Cn n) := fun k ↦
    (leftPowerSeries ℂ (BracketAlg μ) k).map (BracketAlg.linearEquiv (μ := μ)).toLinearMap
  have hmemF (k : ℕ) (v : Cn n) :
      v ∈ F k ↔ (⟨v⟩ : BracketAlg μ) ∈ leftPowerSeries ℂ (BracketAlg μ) k := by
    refine ⟨fun ⟨w, hw, hweq⟩ ↦ ?_, fun hv ↦ ⟨⟨v⟩, hv, BracketAlg.linearEquiv_apply ⟨v⟩⟩⟩
    have hval : w.val = v := (BracketAlg.linearEquiv_apply w).symm.trans hweq
    rwa [← hval, BracketAlg.eta]
  have hF1 : F 1 = ⊤ := by ext v; simp [hmemF, leftPowerSeries_one]
  have hFp : F p = ⊥ := by
    ext v; simp only [hmemF, hp_bot, Submodule.mem_bot]
    exact ⟨fun h ↦ congrArg BracketAlg.val h, fun h ↦ BracketAlg.ext h⟩
  have hFanti : Antitone F := fun a b hab v hv ↦ by
    rw [hmemF, ← idealLeftPowerSeries_top_eq hsym.isLeibnizAlg] at hv ⊢
    exact idealLeftPowerSeries_antitone isLeibnizIdeal_top hab hv
  have hder_maps {A : Module.End ℂ (Cn n)} (hA : A ∈ derivationSubalgebra μ) :
      ∀ k : ℕ, 1 ≤ k → ∀ v ∈ F k, A v ∈ F k := by
    rw [mem_derivationSubalgebra_iff, isAlgDerivation_def] at hA
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      rcases k with _ | k
      · intro _ v _; rw [hF1]; exact Submodule.mem_top
      · intro _ v hv
        have hgen : ∀ w ∈ leftPowerSeries ℂ (BracketAlg μ) (k + 2),
            (⟨A w.val⟩ : BracketAlg μ) ∈ leftPowerSeries ℂ (BracketAlg μ) (k + 2) := by
          intro w hw; rw [leftPowerSeries_succ_succ] at hw ⊢
          induction hw using Submodule.span_induction with
          | mem _ h =>
            rcases h with ⟨a, _, b', hb', rfl⟩
            change (⟨A (μ a.val b'.val)⟩ : BracketAlg μ) ∈ _; rw [hA a.val b'.val]
            have hb'_A : (⟨A b'.val⟩ : BracketAlg μ) ∈ leftPowerSeries ℂ (BracketAlg μ) (k + 1) :=
              (hmemF (k + 1) _).mp (ih (by omega) b'.val ((hmemF (k + 1) _).mpr hb'))
            exact add_mem
              (lie_mem_leibnizProduct (x := (⟨A a.val⟩ : BracketAlg μ)) Submodule.mem_top hb')
              (lie_mem_leibnizProduct (x := a) Submodule.mem_top hb'_A)
          | zero => change (⟨A 0⟩ : BracketAlg μ) ∈ _; rw [map_zero]; exact Submodule.zero_mem _
          | add u w _ _ hu hw =>
            change (⟨A (u.val + w.val)⟩ : BracketAlg μ) ∈ _; rw [map_add]; exact add_mem hu hw
          | smul c u _ hu =>
            change (⟨A (c • u.val)⟩ : BracketAlg μ) ∈ _
            rw [map_smul]; exact Submodule.smul_mem _ c hu
        exact (hmemF _ _).mpr (hgen ⟨v⟩ ((hmemF _ _).mp hv))
  have hL_maps (k : ℕ) (hk : 1 ≤ k) (v : Cn n) (hv : v ∈ F k) :
      leftMulOp μ X v ∈ F (k + 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hmemF] at hv ⊢; rw [leftPowerSeries_succ_succ]
    exact lie_mem_leibnizProduct (x := (⟨X⟩ : BracketAlg μ)) (y := (⟨v⟩ : BracketAlg μ))
      Submodule.mem_top hv
  have hR_maps (k : ℕ) (hk : 1 ≤ k) (v : Cn n) (hv : v ∈ F k) :
      rightMulOp μ X v ∈ F (k + 1) := by
    rw [hmemF, ← idealLeftPowerSeries_top_eq hsym.isLeibnizAlg] at hv ⊢
    exact leibnizProduct_idealLeftPowerSeries_le (R := ℂ) (⊤ : Submodule ℂ (BracketAlg μ))
      k 1 hk le_rfl (lie_mem_leibnizProduct (x := (⟨v⟩ : BracketAlg μ)) (y := (⟨X⟩ : BracketAlg μ))
        hv Submodule.mem_top)
  have hL0 := eq_zero_of_maps_flag_succ_of_adjoint_maps_flag F hF1 hFanti hFp hL_maps
    (hder_maps hLadj_der)
  have hR0 := eq_zero_of_maps_flag_succ_of_adjoint_maps_flag F hF1 hFanti hFp hR_maps
    (hder_maps hRadj_der)
  linarith [center_eigenvector_ge_neg_critScalar hmom hX0 hX hL0 hR0, critScalar_neg hμ]

/-- For any nilpotent critical point $[\mu] \in S_n$ with $\mathrm{M}_\mu = c_\mu I + D$, the
derivation $D$ is strictly positive definite: $\mathrm{Re}\,\langle x, D x \rangle > 0$ for every
$0 \neq x \in \mathbb{C}^n$. -/
theorem derivation_posDef_of_isNilpotent {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ)
    (hnil : let _ := BracketAlg.toLeftLeibnizRing hsym.isLeibnizAlg
      IsNilpotentLeibniz (BracketAlg μ))
    {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {x : Cn n} (hx : x ≠ 0) :
    0 < (⟪x, D x⟫_ℂ).re := by
  have hD_symm : D.IsSymmetric :=
    isSymmetric_of_adjoint_eq (criticalPoint_decomposition_eq hμ hD hmom).1
  let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  have hev_pos (i : Fin n) : 0 < hD_symm.eigenvalues finrank_euclideanSpace_fin i :=
    eigenvalue_pos_of_isNilpotent hμ hsym hnil hD hmom (b.orthonormal.ne_zero i)
      (hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i)
  have hex : ∃ i : Fin n, ⟪b i, x⟫_ℂ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (by rw [← b.sum_repr' x]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_smul])
  obtain ⟨i0, hi0⟩ := hex
  rw [inner_self_apply_re_eq_sum_eigenvalues hD_symm x]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hev_pos i).le (sq_nonneg _))
    ⟨i0, Finset.mem_univ i0, mul_pos (hev_pos i0) (sq_pos_of_pos (norm_pos_iff.mpr hi0))⟩

/-- Every critical type of a nilpotent critical point $[\mu] \in S_n$ consists of strictly positive
integers. -/
theorem hasCriticalType_pos_of_isNilpotent {μ : AlgSpace n} (hsym : IsSymLeibnizAlg μ)
    (hnil : let _ := BracketAlg.toLeftLeibnizRing hsym.isLeibnizAlg
      IsNilpotentLeibniz (BracketAlg μ))
    {r : ℕ} {k : Fin r → ℤ} {d : Fin r → ℕ}
    (h : HasCriticalType μ r k d) (i : Fin r) : 0 < k i := by
  obtain ⟨c, D, hc, hD, _, hmom, _, _, _, heig, _⟩ := hasCriticalType_spectral_data h
  obtain ⟨v, hv0, hdv⟩ := heig i
  have hpos := eigenvalue_pos_of_isNilpotent h.ne_zero hsym hnil hD hmom hv0 hdv
  have hkr : 0 < (k i : ℝ) := (div_pos_iff.mp hpos).elim (fun h1 ↦ h1.1)
    (fun h2 ↦ absurd h2.2 (not_lt.mpr hc.le))
  exact Int.cast_pos.mp hkr

/-- Every nilpotent critical point $[\mu] \in S_n$ admits an $\mathbb{N}^+$-grading by eigenspaces
of $c D_\mu$. -/
theorem exists_pnatGrading_of_isNilpotent {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hcrit : IsCriticalPoint (Projectivization.mk ℂ μ hμ))
    (hsym : IsSymLeibnizAlg μ)
    (hnil : let _ := BracketAlg.toLeftLeibnizRing hsym.isLeibnizAlg
      IsNilpotentLeibniz (BracketAlg μ)) :
    ∃ g : ℕ+ → Submodule ℂ (Cn n),
      iSupIndep g ∧ (⨆ m : ℕ+, g m = ⊤) ∧
      ∀ (a b : ℕ+) {x y : Cn n}, x ∈ g a → y ∈ g b → μ x y ∈ g (a + b) := by
  obtain ⟨r, k, d, htype⟩ := exists_hasCriticalType_of_isCriticalPoint hμ hcrit
  obtain ⟨c, D, _, hD, _, _, _, _, _, _, hsup⟩ := hasCriticalType_spectral_data htype
  have hk_pos (i : Fin r) : 0 < k i := hasCriticalType_pos_of_isNilpotent hsym hnil htype i
  let T : Module.End ℂ (Cn n) := (c : ℂ) • D
  let g : ℕ+ → Submodule ℂ (Cn n) := fun m ↦ Module.End.eigenspace T ((m : ℕ) : ℂ)
  refine ⟨g, (Module.End.eigenspaces_iSupIndep T).comp fun a b hab ↦
      PNat.eq (Nat.cast_injective hab), ?_, ?_⟩
  · refine eq_top_iff.mpr (hsup ▸ iSup_le fun i ↦ ?_)
    let m : ℕ+ := ⟨(k i).toNat, Int.lt_toNat.mpr (by simpa using hk_pos i)⟩
    have hm_eq : ((m : ℕ) : ℂ) = (k i : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (hk_pos i).le
    exact le_iSup_of_le m (by rw [show g m = Module.End.eigenspace T ((m : ℕ) : ℂ) from rfl, hm_eq])
  · intro a b x y hx hy
    have hT_der : T ∈ derivationSubalgebra μ := Submodule.smul_mem _ (c : ℂ) hD
    rw [mem_derivationSubalgebra_iff, isAlgDerivation_def] at hT_der
    rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
    rw [hT_der x y, hx, hy, AlgSpace.map_smul_left, AlgSpace.map_smul_right, ← add_smul]; simp

end Theorem42

/-! ### 4. Remark 4.2.1: Negative Eigenspace for Critical Points in $L_n$ -/

section Remark421

variable {n : ℕ}

/-- Negative eigenspace $\mathfrak{l}_-$ of an endomorphism $D$, defined as the supremum of all
eigenspaces with strictly negative real eigenvalue. -/
def negEigenspace (D : Module.End ℂ (Cn n)) : Submodule ℂ (Cn n) :=
  ⨆ (lam : ℝ) (_ : lam < 0), Module.End.eigenspace D (lam : ℂ)

/-- Zero eigenspace $\mathfrak{l}_0 = \ker(D)$ of an endomorphism $D$. -/
def zeroEigenspace (D : Module.End ℂ (Cn n)) : Submodule ℂ (Cn n) :=
  Module.End.eigenspace D 0

/-- Positive eigenspace $\mathfrak{l}_+$ of an endomorphism $D$, defined as the supremum of all
eigenspaces with strictly positive real eigenvalue. -/
def posEigenspace (D : Module.End ℂ (Cn n)) : Submodule ℂ (Cn n) :=
  ⨆ (lam : ℝ) (_ : 0 < lam), Module.End.eigenspace D (lam : ℂ)

theorem negEigenspace_def (D : Module.End ℂ (Cn n)) :
    negEigenspace D = ⨆ (lam : ℝ) (_ : lam < 0), Module.End.eigenspace D (lam : ℂ) := (rfl)
theorem zeroEigenspace_def (D : Module.End ℂ (Cn n)) :
    zeroEigenspace D = Module.End.eigenspace D 0 := (rfl)
theorem posEigenspace_def (D : Module.End ℂ (Cn n)) :
    posEigenspace D = ⨆ (lam : ℝ) (_ : 0 < lam), Module.End.eigenspace D (lam : ℂ) := (rfl)

/-- Spectral decomposition $\mathbb{C}^n = \mathfrak{l}_- \oplus \mathfrak{l}_0 \oplus
\mathfrak{l}_+$ for a Hermitian endomorphism $D$: spanning and pairwise orthogonality. -/
theorem negEigenspace_sup_zeroEigenspace_sup_posEigenspace_eq_top {D : Module.End ℂ (Cn n)}
    (hD_herm : LinearMap.adjoint D = D) :
    negEigenspace D ⊔ zeroEigenspace D ⊔ posEigenspace D = ⊤ ∧
      (∀ x ∈ negEigenspace D, ∀ y ∈ zeroEigenspace D, ⟪x, y⟫_ℂ = 0) ∧
      (∀ x ∈ negEigenspace D, ∀ y ∈ posEigenspace D, ⟪x, y⟫_ℂ = 0) ∧
      (∀ x ∈ zeroEigenspace D, ∀ y ∈ posEigenspace D, ⟪x, y⟫_ℂ = 0) := by
  have hD_symm : D.IsSymmetric := isSymmetric_of_adjoint_eq hD_herm
  let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let ev := hD_symm.eigenvalues finrank_euclideanSpace_fin
  have horth {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) {x y : Cn n}
      (hx : x ∈ Module.End.eigenspace D (lam₁ : ℂ))
      (hy : y ∈ Module.End.eigenspace D (lam₂ : ℂ)) : ⟪x, y⟫_ℂ = 0 := by
    rw [Module.End.mem_eigenspace_iff] at hx hy
    have h1 := hD_symm x y
    rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    exact (mul_eq_zero.mp (by linear_combination h1 :
      ((lam₁ : ℂ) - lam₂) * ⟪x, y⟫_ℂ = 0)).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))
  have horth_iSup_left {P : ℝ → Prop} {lam₂ : ℝ} (hP : ∀ lam₁, P lam₁ → lam₁ ≠ lam₂)
      {x y : Cn n} (hx : x ∈ ⨆ (lam : ℝ) (_ : P lam), Module.End.eigenspace D (lam : ℂ))
      (hy : y ∈ Module.End.eigenspace D (lam₂ : ℂ)) : ⟪x, y⟫_ℂ = 0 := by
    have hle : (⨆ (lam : ℝ) (_ : P lam), Module.End.eigenspace D (lam : ℂ)) ≤
        LinearMap.ker (InnerProductSpace.toDual ℂ (Cn n) y).toLinearMap :=
      iSup₂_le fun lam hlam v hv ↦ by
        change ⟪y, v⟫_ℂ = 0; rw [← inner_conj_symm, horth (hP lam hlam) hv hy, map_zero]
    rw [← inner_conj_symm, show ⟪y, x⟫_ℂ = 0 from hle hx, map_zero]
  have horth_iSup_both {P Q : ℝ → Prop} (hPQ : ∀ a b, P a → Q b → a ≠ b)
      {x y : Cn n} (hx : x ∈ ⨆ (a : ℝ) (_ : P a), Module.End.eigenspace D (a : ℂ))
      (hy : y ∈ ⨆ (b : ℝ) (_ : Q b), Module.End.eigenspace D (b : ℂ)) : ⟪x, y⟫_ℂ = 0 :=
    (iSup₂_le fun lam hlam v hv ↦ horth_iSup_left (fun a ha ↦ hPQ a lam ha hlam) hx hv :
      (⨆ (b : ℝ) (_ : Q b), Module.End.eigenspace D (b : ℂ)) ≤
        LinearMap.ker (InnerProductSpace.toDual ℂ (Cn n) x).toLinearMap) hy
  refine ⟨eq_top_iff.mpr fun x _ ↦ ?_,
    fun x hx y hy ↦ horth_iSup_left (fun _ h ↦ h.ne) hx (by simpa [zeroEigenspace_def] using hy),
    fun x hx y hy ↦ horth_iSup_both (fun _ _ ha hb ↦ (ha.trans hb).ne) hx hy,
    fun x hx y hy ↦ by
      rw [← inner_conj_symm,
        horth_iSup_left (fun _ h ↦ h.ne') hy (by simpa [zeroEigenspace_def] using hx), map_zero]⟩
  rw [← b.sum_repr' x]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  have hbi : b i ∈ Module.End.eigenspace D (ev i : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr (hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i)
  rcases lt_trichotomy (ev i) 0 with hlt | heq | hgt
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_iSup_of_mem (ev i) (Submodule.mem_iSup_of_mem hlt hbi)))
  · rw [heq, Complex.ofReal_zero] at hbi; exact Submodule.mem_sup_left (Submodule.mem_sup_right hbi)
  · exact Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem (ev i) (Submodule.mem_iSup_of_mem hgt hbi))

private theorem inner_eigenvectorBasis_eq_zero_of_mem_negEigenspace {D : Module.End ℂ (Cn n)}
    (hD_herm : LinearMap.adjoint D = D) {X : Cn n} (hX : X ∈ negEigenspace D) (i : Fin n)
    (hi : 0 ≤ (isSymmetric_of_adjoint_eq hD_herm).eigenvalues finrank_euclideanSpace_fin i) :
    ⟪(isSymmetric_of_adjoint_eq hD_herm).eigenvectorBasis finrank_euclideanSpace_fin i, X⟫_ℂ =
      0 := by
  have hD_symm := isSymmetric_of_adjoint_eq hD_herm
  have hdecomp := negEigenspace_sup_zeroEigenspace_sup_posEigenspace_eq_top hD_herm
  have hbi : hD_symm.eigenvectorBasis finrank_euclideanSpace_fin i ∈
      Module.End.eigenspace D (hD_symm.eigenvalues finrank_euclideanSpace_fin i : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr (hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i)
  rw [← inner_conj_symm]
  rcases eq_or_lt_of_le hi with h0 | hpos
  · rw [← h0, Complex.ofReal_zero] at hbi; rw [hdecomp.2.1 X hX _ hbi, map_zero]
  · rw [hdecomp.2.2.1 X hX _ (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hpos hbi)),
      map_zero]

private theorem trace_mul_adjoint_eq_zero_of_commutator_eigen {D A B : Module.End ℂ (Cn n)}
    (hD_herm : LinearMap.adjoint D = D) {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂)
    (hA : D * A - A * D = (lam₁ : ℂ) • A) (hB : D * B - B * D = (lam₂ : ℂ) • B) :
    LinearMap.trace ℂ (Cn n) (A * LinearMap.adjoint B) = 0 := by
  have hBadj : LinearMap.adjoint B * D - D * LinearMap.adjoint B =
      (lam₂ : ℂ) • LinearMap.adjoint B := by
    have h1 := congrArg LinearMap.adjoint hB
    rwa [map_sub, Module.End.mul_eq_comp, LinearMap.adjoint_comp, Module.End.mul_eq_comp,
      LinearMap.adjoint_comp, hD_herm, map_smulₛₗ, Complex.conj_ofReal] at h1
  have htr : (lam₁ : ℂ) * LinearMap.trace ℂ (Cn n) (A * LinearMap.adjoint B) =
      (lam₂ : ℂ) * LinearMap.trace ℂ (Cn n) (A * LinearMap.adjoint B) := by
    calc (lam₁ : ℂ) * LinearMap.trace ℂ (Cn n) (A * LinearMap.adjoint B)
          = LinearMap.trace ℂ (Cn n) ((D * A - A * D) * LinearMap.adjoint B) := by
            rw [hA, smul_mul_assoc, map_smul, smul_eq_mul]
      _ = LinearMap.trace ℂ (Cn n) (A * (LinearMap.adjoint B * D - D * LinearMap.adjoint B)) := by
            rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc]; congr 1
            rw [LinearMap.trace_mul_comm (R := ℂ) D (A * LinearMap.adjoint B), mul_assoc]
      _ = (lam₂ : ℂ) * LinearMap.trace ℂ (Cn n) (A * LinearMap.adjoint B) := by
            rw [hBadj, mul_smul_comm, map_smul, smul_eq_mul]
  exact (mul_eq_zero.mp (by linear_combination htr :
      ((lam₁ : ℂ) - lam₂) * LinearMap.trace ℂ (Cn n) (A * LinearMap.adjoint B) = 0)).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

private theorem negEigenspace_commutator_trace_nonpos {μ : AlgSpace n} (hμ : μ ≠ 0)
    {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    (f : Cn n →ₗ[ℂ] Module.End ℂ (Cn n))
    (hf : ∀ x : Cn n, D * f x - f x * D = f (D x))
    {X : Cn n} (hX : X ∈ negEigenspace D) :
    (LinearMap.trace ℂ (Cn n)
        (momentOp μ * (f X * LinearMap.adjoint (f X) - LinearMap.adjoint (f X) * f X))).re ≤ 0 ∧
      ((LinearMap.trace ℂ (Cn n)
          (momentOp μ * (f X * LinearMap.adjoint (f X) - LinearMap.adjoint (f X) * f X))).re = 0 →
        f X = 0) := by
  classical
  have hD_herm : LinearMap.adjoint D = D := (criticalPoint_decomposition_eq hμ hD hmom).1
  have hD_symm : D.IsSymmetric := isSymmetric_of_adjoint_eq hD_herm
  let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let ev := hD_symm.eigenvalues finrank_euclideanSpace_fin
  have hDb (i : Fin n) : D (b i) = (ev i : ℂ) • b i :=
    hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  let S : Finset ℝ := (Finset.univ.image ev).filter (· < 0)
  let Xcomp : ℝ → Cn n := fun lam ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ev i = lam), ⟪b i, X⟫_ℂ • b i
  have hX_sum : X = ∑ lam ∈ S, Xcomp lam := by
    rw [← b.sum_repr' X]
    have hdisj : Set.PairwiseDisjoint (S : Set ℝ)
        (fun lam ↦ Finset.univ.filter (fun i : Fin n ↦ ev i = lam)) := by
      intro a _ b' _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
      intro i ha hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hab (ha.symm.trans hb)
    have hbiUnion : S.biUnion (fun lam ↦ Finset.univ.filter (fun i : Fin n ↦ ev i = lam)) =
        Finset.univ.filter (fun i : Fin n ↦ ev i < 0) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S,
        Finset.mem_image]
      exact ⟨fun ⟨_, ⟨_, hlt⟩, heqi⟩ ↦ heqi ▸ hlt, fun hlt ↦ ⟨ev i, ⟨⟨i, rfl⟩, hlt⟩, rfl⟩⟩
    rw [← Finset.sum_biUnion (fun a ha b' hb hab ↦ hdisj ha hb hab), hbiUnion]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rw [inner_eigenvectorBasis_eq_zero_of_mem_negEigenspace hD_herm hX i hi, zero_smul]
  have hDXcomp (lam : ℝ) : D (Xcomp lam) = (lam : ℂ) • Xcomp lam := by
    simp only [Xcomp, map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hDb i, (Finset.mem_filter.mp hi).2, smul_comm]
  have hf_comm (lam : ℝ) : D * f (Xcomp lam) - f (Xcomp lam) * D = (lam : ℂ) • f (Xcomp lam) := by
    rw [hf (Xcomp lam), hDXcomp lam, map_smul]
  have htr_eq : LinearMap.trace ℂ (Cn n)
        (momentOp μ * (f X * LinearMap.adjoint (f X) - LinearMap.adjoint (f X) * f X)) =
      ∑ lam ∈ S, (lam : ℂ) *
        LinearMap.trace ℂ (Cn n) (f (Xcomp lam) * LinearMap.adjoint (f (Xcomp lam))) := by
    rw [← trace_momentOp_commutator_eq_derivation_commutator hmom (f X), hf X]
    conv_lhs => rw [hX_sum]
    simp only [map_sum, hDXcomp, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc]
    refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    rw [Finset.sum_eq_single lam]
    · exact smul_eq_mul _ _
    · intro nu _ hne
      rw [smul_eq_mul,
        trace_mul_adjoint_eq_zero_of_commutator_eigen hD_herm hne (hf_comm nu) (hf_comm lam),
        mul_zero]
    · intro h; exact absurd hlam h
  have hre_eq : (LinearMap.trace ℂ (Cn n)
        (momentOp μ * (f X * LinearMap.adjoint (f X) - LinearMap.adjoint (f X) * f X))).re =
      ∑ lam ∈ S, lam *
        (LinearMap.trace ℂ (Cn n) (f (Xcomp lam) * LinearMap.adjoint (f (Xcomp lam)))).re := by
    rw [htr_eq, Complex.re_sum]
    exact Finset.sum_congr rfl fun lam _ ↦ Complex.re_ofReal_mul lam _
  have hterm_nonpos (lam : ℝ) (hlam : lam ∈ S) : lam * (LinearMap.trace ℂ (Cn n)
      (f (Xcomp lam) * LinearMap.adjoint (f (Xcomp lam)))).re ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp hlam).2.le
      (trace_mul_adjoint_re_nonneg (f (Xcomp lam)))
  refine ⟨by rw [hre_eq]; exact Finset.sum_nonpos hterm_nonpos, fun h0 ↦ ?_⟩
  rw [hre_eq] at h0; rw [hX_sum, map_sum]
  refine Finset.sum_eq_zero fun lam hlam ↦ ?_
  have hneg_sum : ∑ nu ∈ S, -(nu * (LinearMap.trace ℂ (Cn n)
      (f (Xcomp nu) * LinearMap.adjoint (f (Xcomp nu)))).re) = 0 := by
    rw [Finset.sum_neg_distrib, h0, neg_zero]
  have hterm0 : lam * (LinearMap.trace ℂ (Cn n)
      (f (Xcomp lam) * LinearMap.adjoint (f (Xcomp lam)))).re = 0 :=
    neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun nu hnu ↦
      neg_nonneg.mpr (hterm_nonpos nu hnu)).mp hneg_sum lam hlam)
  have htr0 := (mul_eq_zero.mp hterm0).resolve_left (Finset.mem_filter.mp hlam).2.ne
  by_contra hne
  exact ((trace_mul_adjoint_re_pos_iff (f (Xcomp lam))).mpr hne).ne' htr0

/-- For any critical point $[\mu] \in L_n$ (a left Leibniz algebra) with
$\mathrm{M}_\mu = c_\mu I + D$, left multiplication by every $X \in \mathfrak{l}_-$ vanishes:
$L_X^\mu = 0$. -/
theorem leftMulOp_eq_zero_of_mem_negEigenspace {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hleib : IsLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {X : Cn n} (hX : X ∈ negEigenspace D) :
    leftMulOp μ X = 0 := by
  let Lmap : Cn n →ₗ[ℂ] Module.End ℂ (Cn n) :=
    { toFun := leftMulOp μ
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by simp [leftMulOp_apply]
      map_smul' := fun c x ↦ leftMulOp_smul_right' μ c x }
  have ⟨hle, heq0⟩ := negEigenspace_commutator_trace_nonpos hμ hD hmom Lmap
    (fun x ↦ lieBracket_derivation_leftMulOp hD x) hX
  exact heq0 (le_antisymm hle
    (trace_momentOp_commutator_adjoint_nonneg (leftMulOp_mem_derivationSubalgebra hleib X)).1)

/-- For any critical point $[\mu] \in L_n$ with $\mathrm{M}_\mu = c_\mu I + D$ and any nonzero
$X \in \mathfrak{l}_-$, $R_X^\mu$ is neither a derivation of $\mu$ nor a normal operator
($[R_X^\mu, (R_X^\mu)^*] \neq 0$). -/
theorem rightMulOp_not_mem_derivation_and_not_normal_of_mem_negEigenspace {μ : AlgSpace n}
    (hμ : μ ≠ 0) (hleib : IsLeibnizAlg μ) {D : Module.End ℂ (Cn n)}
    (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {X : Cn n} (hX : X ∈ negEigenspace D) (hX0 : X ≠ 0) :
    rightMulOp μ X ∉ derivationSubalgebra μ ∧
      ⁅rightMulOp μ X, LinearMap.adjoint (rightMulOp μ X)⁆ ≠ 0 := by
  have hL0 := leftMulOp_eq_zero_of_mem_negEigenspace hμ hleib hD hmom hX
  let Rmap : Cn n →ₗ[ℂ] Module.End ℂ (Cn n) :=
    { toFun := rightMulOp μ
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by simp [rightMulOp_apply]
      map_smul' := fun c x ↦ rightMulOp_smul_right' μ c x }
  have ⟨hle, heq0⟩ := negEigenspace_commutator_trace_nonpos hμ hD hmom Rmap
    (fun x ↦ lieBracket_derivation_rightMulOp hD x) hX
  have hR_ne : rightMulOp μ X ≠ 0 := fun hR0 ↦ by
    have hnonneg := inner_momentOp_nonneg_of_mulOp_eq_zero hL0 hR0
    have hD_herm : LinearMap.adjoint D = D := (criticalPoint_decomposition_eq hμ hD hmom).1
    have hD_symm : D.IsSymmetric := isSymmetric_of_adjoint_eq hD_herm
    have hDX_nonpos : (⟪D X, X⟫_ℂ).re ≤ 0 := by
      rw [hD_symm X X, inner_self_apply_re_eq_sum_eigenvalues hD_symm X]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      by_cases hi : hD_symm.eigenvalues finrank_euclideanSpace_fin i < 0
      · exact mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _)
      · push Not at hi
        rw [inner_eigenvectorBasis_eq_zero_of_mem_negEigenspace hD_herm hX i hi]; simp
    have hM_re : (⟪momentOp μ X, X⟫_ℂ).re = critScalar μ * ‖X‖ ^ 2 + (⟪D X, X⟫_ℂ).re := by
      rw [hmom, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, inner_add_left,
        Complex.add_re, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
        inner_self_re_eq_norm_sq X]
    linarith [mul_neg_of_neg_of_pos (critScalar_neg hμ) (sq_pos_of_pos (norm_pos_iff.mpr hX0))]
  refine ⟨fun hR_der ↦ hR_ne (heq0 (le_antisymm hle
      (trace_momentOp_commutator_adjoint_nonneg hR_der).1)),
    fun hnorm ↦ hR_ne (heq0 ?_)⟩
  have hcomm0 : rightMulOp μ X * LinearMap.adjoint (rightMulOp μ X) -
      LinearMap.adjoint (rightMulOp μ X) * rightMulOp μ X = 0 := hnorm
  rw [show Rmap X = rightMulOp μ X from rfl, hcomm0, mul_zero, map_zero, Complex.zero_re]

end Remark421

/-! ### 5. Critical Values and Minimum $4/n$ (Lemmas 4.4 & 4.5) -/

section CriticalValues

variable {n : ℕ}

/-- If $[\mu] \in \mathbb{P}V_n$ has critical type $(0; n)$ (all $k_i = 0$), then
$F_n([\mu]) = 4/n$. -/
theorem momentNormSq_eq_of_hasCriticalType_zero {μ : AlgSpace n} {r : ℕ}
    {k : Fin r → ℤ} {d : Fin r → ℕ} (h : HasCriticalType μ r k d)
    (hk0 : ∀ i : Fin r, k i = 0) :
    momentNormSq n (Projectivization.mk ℂ μ h.ne_zero) = 4 / (n : ℝ) := by
  have hM : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) := h.eq_zero_iff.mp hk0
  have htr : LinearMap.trace ℂ (Cn n) (momentOp μ) = ((critScalar μ * (n : ℝ) : ℝ) : ℂ) := by
    rw [hM, map_smul, show (1 : Module.End ℂ (Cn n)) = LinearMap.id from rfl, LinearMap.trace_id,
      finrank_euclideanSpace_fin, smul_eq_mul]; push_cast; rfl
  have htr_re : -2 * ‖μ‖ ^ 2 = critScalar μ * (n : ℝ) :=
    Complex.ofReal_injective ((trace_momentOp μ).symm.trans htr)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_algSpace_ne_zero h.ne_zero).ne'
  have hμ_ne : ‖μ‖ ≠ 0 := norm_ne_zero_iff.mpr h.ne_zero
  rw [← rawMomentNormSq_eq_momentNormSq h.ne_zero, rawMomentNormSq_def,
    norm_sq_momentOpHerm_eq h.ne_zero]
  field_simp [hn_ne, hμ_ne]; linarith [htr_re]

/-- If $[\mu] \in \mathbb{P}V_n$ has non-scalar critical type
$(k_1 < \dots < k_r; d_1, \dots, d_r) \neq (0; n)$, then
$F_n([\mu]) = 4 \left(n - \frac{(\sum_i k_i d_i)^2}{\sum_i k_i^2 d_i}\right)^{-1}$. -/
theorem momentNormSq_eq_of_hasCriticalType_ne_zero {μ : AlgSpace n} {r : ℕ}
    {k : Fin r → ℤ} {d : Fin r → ℕ} (h : HasCriticalType μ r k d)
    (hne : ¬ ∀ i : Fin r, k i = 0) :
    momentNormSq n (Projectivization.mk ℂ μ h.ne_zero) =
      4 * ((n : ℝ) -
        (∑ i : Fin r, (k i : ℝ) * (d i : ℝ)) ^ 2 /
          (∑ i : Fin r, (k i : ℝ) ^ 2 * (d i : ℝ)))⁻¹ := by
  obtain ⟨c, D, hc, _, _, hmom, htr_D_re, htr_D2_re, hrel_re, _, _⟩ :=
    hasCriticalType_spectral_data h
  have ⟨_, hS2_pos⟩ := h.sum_kd_pos hne
  let S1 : ℝ := ∑ i : Fin r, (k i : ℝ) * (d i : ℝ)
  let S2 : ℝ := ∑ i : Fin r, (k i : ℝ) ^ 2 * (d i : ℝ)
  have htr_M_re : -2 * ‖μ‖ ^ 2 = (n : ℝ) * critScalar μ + (LinearMap.trace ℂ (Cn n) D).re := by
    have h1 : LinearMap.trace ℂ (Cn n) (momentOp μ) =
        (critScalar μ : ℂ) * (n : ℂ) + LinearMap.trace ℂ (Cn n) D := by
      rw [hmom, map_add, map_smul, show (1 : Module.End ℂ (Cn n)) = LinearMap.id from rfl,
        LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul]
    have h2 := congrArg Complex.re ((trace_momentOp μ).symm.trans h1)
    rw [Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul, Complex.natCast_re] at h2
    linarith
  have hμ_ne : ‖μ‖ ≠ 0 := norm_ne_zero_iff.mpr h.ne_zero
  have hcμ_ne : critScalar μ ≠ 0 := (critScalar_neg h.ne_zero).ne
  have hc_ne : c ≠ 0 := hc.ne'
  have hS2_ne : S2 ≠ 0 := hS2_pos.ne'
  have htrD_eq : (LinearMap.trace ℂ (Cn n) D).re = S1 / c := by
    dsimp only [S1]; rw [← htr_D_re, mul_div_cancel_left₀ _ hc_ne]
  have htrD2_eq : (LinearMap.trace ℂ (Cn n) (D * D)).re = S2 / c ^ 2 := by
    dsimp only [S2]; rw [← htr_D2_re, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc_ne)]
  have hdiv_eq : (LinearMap.trace ℂ (Cn n) D).re / critScalar μ = -(S1 ^ 2 / S2) := by
    have hcs : critScalar μ * c * S1 = -S2 := by
      have hr := hrel_re; rw [htrD_eq, htrD2_eq] at hr
      have hmul := congrArg (· * c ^ 2) hr; field_simp [hc_ne] at hmul; linarith
    rw [htrD_eq]; field_simp [hc_ne, hcμ_ne, hS2_ne]; nlinarith
  have hden_eq : (n : ℝ) - S1 ^ 2 / S2 = -2 * ‖μ‖ ^ 2 / critScalar μ := by
    rw [htr_M_re, add_div, mul_div_cancel_right₀ _ hcμ_ne, hdiv_eq]; ring
  rw [← rawMomentNormSq_eq_momentNormSq h.ne_zero, rawMomentNormSq_def]
  change ‖momentOpHerm μ‖ ^ 2 / ‖μ‖ ^ 4 = 4 * ((n : ℝ) - S1 ^ 2 / S2)⁻¹
  rw [hden_eq, norm_sq_momentOpHerm_eq h.ne_zero]; field_simp [hμ_ne, hcμ_ne]; norm_num

/-- For any nonzero $\mu \in V_n$, $[\mu]$ has critical type $(0; n)$ if and only if
$F_n([\mu]) = 4/n$. -/
theorem hasCriticalType_zero_iff_momentNormSq_eq_four_div {μ : AlgSpace n} (hμ : μ ≠ 0) :
    HasCriticalType μ 1 (fun _ ↦ 0) (fun _ ↦ n) ↔
      momentNormSq n (Projectivization.mk ℂ μ hμ) = 4 / (n : ℝ) := by
  refine ⟨fun h ↦ momentNormSq_eq_of_hasCriticalType_zero h fun _ ↦ rfl, fun hval ↦ ?_⟩
  have hnorm0 := norm_sq_momentMap_sub_trace_id hμ
  rw [hval, sub_self, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm0
  have hval_eq := congrArg HermitianEnd.val hnorm0
  rw [trace_momentMap_mk hμ, momentMap_mk hμ, HermitianEnd.smul_val, momentOpHerm_val,
    HermitianEnd.smul_val] at hval_eq
  have hM_scalar :
      momentOp μ = (((-2 / (n : ℝ)) * ‖μ‖ ^ 2 : ℝ) : ℂ) • (1 : Module.End ℂ (Cn n)) := by
    have h1 := congrArg (fun T : Module.End ℂ (Cn n) ↦ ((‖μ‖ ^ 2 : ℝ) : ℂ) • T) hval_eq
    simp only [smul_smul, ← Complex.ofReal_mul] at h1
    rw [mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hμ)), Complex.ofReal_one,
      one_smul] at h1
    rw [h1]; congr 1; simp only [Complex.neg_re, Complex.re_ofNat]; push_cast; ring
  have hc_eq : (-2 / (n : ℝ)) * ‖μ‖ ^ 2 = critScalar μ :=
    (criticalPoint_decomposition_eq hμ (zero_mem _) (by rw [hM_scalar, add_zero])).2.1
  rw [hasCriticalType_zero_iff_momentOp_eq hμ, hM_scalar, hc_eq]

/-- For any nonzero $\mu \in V_n$, $[\mu]$ is a critical point of $F_n$ with type $(0; n)$ if and
only if $F_n([\mu]) = 4/n$. -/
theorem isCriticalPoint_and_hasCriticalType_zero_iff_momentNormSq_eq_four_div {μ : AlgSpace n}
    (hμ : μ ≠ 0) :
    (IsCriticalPoint (Projectivization.mk ℂ μ hμ) ∧
        HasCriticalType μ 1 (fun _ ↦ 0) (fun _ ↦ n)) ↔
      momentNormSq n (Projectivization.mk ℂ μ hμ) = 4 / (n : ℝ) :=
  ⟨fun h ↦ (hasCriticalType_zero_iff_momentNormSq_eq_four_div hμ).mp h.2, fun h ↦ by
    have ht := (hasCriticalType_zero_iff_momentNormSq_eq_four_div hμ).mpr h
    exact ⟨ht.isCriticalPoint, ht⟩⟩

end CriticalValues

end

end Papers.arxiv_2301_13203
