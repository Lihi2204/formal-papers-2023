module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Romeo, Sathi P H, "Some ordered
   matrix semigroups", arXiv:2306.04603v1, https://arxiv.org/abs/2306.04603v1. Original paper
   copyright (c) 2023 P. G. Romeo, Sathi P H, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2306_04603.Preliminaries
public import TauCeti.Analysis.Matrix.GramFactorization
public import TauCeti.Analysis.Matrix.LDL
public import TauCeti.LinearAlgebra.Matrix.Minor

import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Bases

/-!
# Positive Semidefinite Matrices, Hadamard Subsemigroups, and Loewner Order

This module formalizes Subsections 2.3 and 2.4 of P. G. Romeo and Sathi P H, *Some ordered matrix
semigroups* (`arXiv:2306.04603v1`), covering quadratic-form characterizations of complex PSD and
positive-definite matrices, Properties (1)–(8) of PSD matrices, the Hermitian and PSD Hadamard
subsemigroups, the Loewner partial order, and Lemma 7 (with counterexample on all Hermitian
matrices and sharp positive result on the PSD cone).

## Main declarations

- `Papers.arxiv_2306_04603.posSemidef_iff_forall_dotProduct_nonneg`,
  `Papers.arxiv_2306_04603.posDef_iff_forall_dotProduct_pos`: quadratic-form characterizations
  over $\mathbb{C}$ showing Hermitian symmetry is automatic from $v^* A v \ge 0$.
- `Papers.arxiv_2306_04603.hermitian_not_posSemidef_counterexample`: witness that Hermitian
  matrices need not be PSD (`-1 : Matrix (Fin 2) (Fin 2) ℂ`).
- `Papers.arxiv_2306_04603.posSemidef_principalMinor_nonneg`,
  `Papers.arxiv_2306_04603.posSemidef_iff_exists_conjTranspose_mul_self`,
  `Papers.arxiv_2306_04603.posSemidef_iff_exists_upperTriangular_cholesky`,
  `Papers.arxiv_2306_04603.posSemidef_congruence_iff`,
  `Papers.arxiv_2306_04603.posSemidef_iff_exists_sq`,
  `Papers.arxiv_2306_04603.posSemidef_sq_unique`,
  `Papers.arxiv_2306_04603.posSemidef_hadamard_posSemidef`,
  `Papers.arxiv_2306_04603.posSemidef_mul_not_posSemidef_counterexample`,
  `Papers.arxiv_2306_04603.posSemidef_approx_posDef_tendsto`: Properties (2)–(8) of PSD
  matrices, including Cholesky factorization for general PSD matrices via regularized LDL limits.
- `Papers.arxiv_2306_04603.HermitianMatrix`,
  `Papers.arxiv_2306_04603.HermitianMatrix.instSemigroupHadamard`,
  `Papers.arxiv_2306_04603.psdConeSet`,
  `Papers.arxiv_2306_04603.PSDMatrix.instSemigroupHadamard`,
  `Papers.arxiv_2306_04603.LoewnerLE`,
  `Papers.arxiv_2306_04603.loewnerLE_hermitian_partialOrder`,
  `Papers.arxiv_2306_04603.loewnerLE_hermitian_hadamard_not_mono`,
  `Papers.arxiv_2306_04603.loewnerLE_psd_hadamard_mono`: Hermitian and PSD Hadamard
  subsemigroups, Loewner partial order, counterexample on $M_2^H$, and repaired Lemma 7
  for the PSD cone $(M_n^{\ge}, \circ, \preceq)$.

## Source correspondence

- `main.tex`, Subsections 2.3 and 2.4 (lines 211–252):
  - Positive semidefinite & positive definite definitions (lines 211–213):
    `posSemidef_iff_forall_dotProduct_nonneg`, `posDef_iff_forall_dotProduct_pos`.
  - Property (1) (line 216): `posSemidef_isHermitian`, `hermitian_not_posSemidef_counterexample`.
  - Property (2) (line 217): `posSemidef_submatrix`, `posSemidef_trace_nonneg`,
    `posSemidef_det_nonneg`, `posSemidef_principalMinor_nonneg`.
  - Property (3) (line 218): `posSemidef_iff_exists_conjTranspose_mul_self`.
  - Property (4) (line 219): `posSemidef_iff_exists_upperTriangular_cholesky`.
  - Property (5) (line 220): `posSemidef_congruence_iff`.
  - Property (6) (line 221): `posSemidef_iff_exists_sq`, `posSemidef_sq_unique`.
  - Property (7) (line 222): `posSemidef_hadamard_posSemidef`,
    `posSemidef_mul_not_posSemidef_counterexample`.
  - Property (8) (line 223): `posSemidef_approx_posDef_tendsto`.
  - Hermitian & PSD Hadamard subsemigroups (lines 226–234): `HermitianMatrix`,
    `HermitianMatrix.instSemigroupHadamard`, `psdConeSet`, `psdConeSet_eq`,
    `PSDMatrix`, `PSDMatrix.instSemigroupHadamard`.
  - Loewner partial order and Lemma 7 (lines 228–249): `LoewnerLE`,
    `loewnerLE_hermitian_partialOrder`, `loewnerLE_hermitian_hadamard_not_mono`,
    `loewnerLE_psd_hadamard_mono`.

## Formalization notes

- Property (1) (line 216) states "$A$ is PSD if and only if it is Hermitian"; the forward
  implication holds (`posSemidef_isHermitian`), whereas the converse fails, as shown by `-1`
  (`hermitian_not_posSemidef_counterexample`).
- Lemma 7 (lines 235–249) states that the Loewner partial order $\preceq$ is compatible with the
  Hadamard product on the full Hermitian space $M_n^H$. Compatibility fails on $M_2^H$ for
  negative matrices (`loewnerLE_hermitian_hadamard_not_mono`), and holds when restricted to the
  PSD cone $M_n^{\ge}$ (`loewnerLE_psd_hadamard_mono`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2306_04603

open scoped ComplexOrder Matrix MatrixOrder

section PositiveSemidefiniteProperties

private lemma isHermitian_of_forall_dotProduct_nonneg {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (h : ∀ v : n → ℂ, 0 ≤ star v ⬝ᵥ A *ᵥ v) : A.IsHermitian := by
  classical
  have him_zero : ∀ v : n → ℂ, (star v ⬝ᵥ A *ᵥ v).im = 0 := fun v ↦
    ((Complex.nonneg_iff.mp (h v)).2).symm
  have hdiff_self : ∀ v : n → ℂ, star v ⬝ᵥ (A - Aᴴ) *ᵥ v = 0 := fun v ↦ by
    have hsub : star v ⬝ᵥ Aᴴ *ᵥ v = star (star v ⬝ᵥ A *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, Matrix.star_dotProduct, star_star,
        dotProduct_comm]
    have hconj : star (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ v :=
      Complex.conj_eq_iff_im.mpr (him_zero v)
    rw [Matrix.sub_mulVec, dotProduct_sub, hsub, hconj, sub_self]
  let B : Matrix n n ℂ := A - Aᴴ
  have hB : ∀ v : n → ℂ, star v ⬝ᵥ B *ᵥ v = 0 := hdiff_self
  have hpol : ∀ x y : n → ℂ, star x ⬝ᵥ B *ᵥ y = 0 := fun x y ↦ by
    have h1 : star (x + y) ⬝ᵥ B *ᵥ (x + y) = 0 := hB (x + y)
    have h2 : star (x + Complex.I • y) ⬝ᵥ B *ᵥ (x + Complex.I • y) = 0 :=
      hB (x + Complex.I • y)
    have hx : star x ⬝ᵥ B *ᵥ x = 0 := hB x
    have hy : star y ⬝ᵥ B *ᵥ y = 0 := hB y
    have hcross1 : star x ⬝ᵥ B *ᵥ y + star y ⬝ᵥ B *ᵥ x = 0 := by
      have hexp :
          star (x + y) ⬝ᵥ B *ᵥ (x + y) =
            (star x ⬝ᵥ B *ᵥ x + star x ⬝ᵥ B *ᵥ y) +
              (star y ⬝ᵥ B *ᵥ x + star y ⬝ᵥ B *ᵥ y) := by
        simp only [Pi.star_def, star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        ring
      rw [hx, hy, zero_add, add_zero] at hexp
      exact hexp ▸ h1
    have hcross2 :
        Complex.I * (star x ⬝ᵥ B *ᵥ y) - Complex.I * (star y ⬝ᵥ B *ᵥ x) = 0 := by
      have hstarI : star (Complex.I • y) = (-Complex.I) • star y := by
        ext i
        simp
      have hcalc :
          star (x + Complex.I • y) ⬝ᵥ B *ᵥ (x + Complex.I • y) =
            star x ⬝ᵥ B *ᵥ x + Complex.I * (star x ⬝ᵥ B *ᵥ y) +
              ((-Complex.I) * (star y ⬝ᵥ B *ᵥ x) + star y ⬝ᵥ B *ᵥ y) := by
        have hstep :
            star (x + Complex.I • y) ⬝ᵥ B *ᵥ (x + Complex.I • y) =
              star x ⬝ᵥ B *ᵥ x + Complex.I * (star x ⬝ᵥ B *ᵥ y) +
                ((-Complex.I) * (star y ⬝ᵥ B *ᵥ x) +
                  (-Complex.I) * (Complex.I * (star y ⬝ᵥ B *ᵥ y))) := by
          simp only [Pi.star_def, star_add, hstarI, Matrix.mulVec_add, Matrix.mulVec_smul,
            dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          ring
        have hII : (-Complex.I) * Complex.I = (1 : ℂ) := by
          calc
            (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := neg_mul _ _
            _ = -(-1) := by rw [Complex.I_mul_I]
            _ = 1 := neg_neg 1
        rw [hstep]
        have hterm : (-Complex.I) * (Complex.I * (star y ⬝ᵥ B *ᵥ y)) = star y ⬝ᵥ B *ᵥ y := by
          rw [← mul_assoc, hII, one_mul]
        rw [hterm]
      rw [hx, hy, zero_add, add_zero] at hcalc
      simpa only [sub_eq_add_neg, neg_mul] using hcalc.symm.trans h2
    have hcombine :
        (2 * Complex.I) * (star x ⬝ᵥ B *ᵥ y) =
          Complex.I * (star x ⬝ᵥ B *ᵥ y + star y ⬝ᵥ B *ᵥ x) +
            (Complex.I * (star x ⬝ᵥ B *ᵥ y) - Complex.I * (star y ⬝ᵥ B *ᵥ x)) := by
      ring
    rw [hcross1, hcross2, mul_zero, add_zero] at hcombine
    have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact (mul_eq_zero.mp hcombine).resolve_left hne
  have hBzero : B = 0 := by
    ext i j
    have hij := hpol (Pi.single i 1) (Pi.single j 1)
    simpa [B, dotProduct, Matrix.mulVec, Pi.single_apply] using hij
  exact (sub_eq_zero.mp hBzero).symm

/-- Quadratic-form characterization of positive semidefinite complex matrices: the condition
`∀ v : n → ℂ, 0 ≤ star v ⬝ᵥ A *ᵥ v` automatically forces `A` to be Hermitian via polarization,
hence is equivalent to `A.PosSemidef`. -/
theorem posSemidef_iff_forall_dotProduct_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℂ} :
    (∀ v : n → ℂ, 0 ≤ star v ⬝ᵥ A *ᵥ v) ↔ A.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h v ↦ h.dotProduct_mulVec_nonneg v⟩
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_of_forall_dotProduct_nonneg h) h

/-- Quadratic-form characterization of positive definite complex matrices:
`(∀ v ≠ 0, 0 < star v ⬝ᵥ A *ᵥ v) ↔ A.PosDef`. -/
theorem posDef_iff_forall_dotProduct_pos {n : Type*} [Fintype n] {A : Matrix n n ℂ} :
    (∀ ⦃v : n → ℂ⦄, v ≠ 0 → 0 < star v ⬝ᵥ A *ᵥ v) ↔ A.PosDef := by
  refine ⟨fun h ↦ ?_, fun h _ hv ↦ h.dotProduct_mulVec_pos hv⟩
  have hnonneg : ∀ v : n → ℂ, 0 ≤ star v ⬝ᵥ A *ᵥ v := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; simp
    · exact (h hv).le
  exact Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_of_forall_dotProduct_nonneg hnonneg) h

/-- **Property (1), forward direction**: every positive semidefinite matrix is Hermitian. -/
theorem posSemidef_isHermitian {n : Type*} {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A.IsHermitian :=
  hA.isHermitian

/-- Counterexample to the converse of Property (1): `-(1 : Matrix (Fin 2) (Fin 2) ℂ)` is
Hermitian but not positive semidefinite. -/
theorem hermitian_not_posSemidef_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := -1
    A.IsHermitian ∧ ¬ A.PosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := -1
  refine ⟨Matrix.isHermitian_one.neg, fun hpsd ↦ ?_⟩
  have h00 := hpsd.diag_nonneg (i := 0)
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
  have hle : (-1 : ℝ) ≥ 0 := by
    have hr := (Complex.nonneg_iff.mp h00).1
    simpa using hr
  linarith

/-- **Property (2a)**: every principal submatrix of a PSD matrix is PSD. -/
theorem posSemidef_submatrix {m n : Type*} {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (e : m → n) : (A.submatrix e e).PosSemidef :=
  hA.submatrix e

/-- **Property (2b)**: the trace of a PSD matrix is nonnegative. -/
theorem posSemidef_trace_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : 0 ≤ A.trace :=
  hA.trace_nonneg

/-- **Property (2c)**: the determinant of a PSD matrix is nonnegative. -/
theorem posSemidef_det_nonneg {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : 0 ≤ A.det :=
  hA.det_nonneg

/-- **Property (2d)**: all principal minors of a PSD matrix are nonnegative. -/
theorem posSemidef_principalMinor_nonneg {n : Type*} [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (s : Finset n) : 0 ≤ A.principalMinor s := by
  rw [Matrix.principalMinor_def]
  exact (hA.submatrix Subtype.val).det_nonneg

/-- **Property (3)**: `A` is PSD if and only if `A = Mᴴ * M` for some `M : Matrix n n ℂ`. -/
theorem posSemidef_iff_exists_conjTranspose_mul_self {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} : A.PosSemidef ↔ ∃ M : Matrix n n ℂ, A = Mᴴ * M :=
  Matrix.posSemidef_iff_eq_conjTranspose_mul_self

private lemma posSemidef_cholesky_approx {n : Type*} [LinearOrder n] [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ P : Matrix n n ℂ, P.IsUpperTriangular ∧ (∀ i, 0 ≤ P i i) ∧ Pᴴ * P = A := by
  let _ : LocallyFiniteOrderBot n :=
    LocallyFiniteOrderBot.ofIic n (fun a ↦ Finset.univ.filter (· ≤ a)) (by simp)
  let seqA : ℕ → Matrix n n ℂ := fun k ↦
    A + ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ)
  have hseqA_pd : ∀ k : ℕ, (seqA k).PosDef := fun k ↦ by
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have h1 : ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        ((k : ℝ) + 1)⁻¹ • (1 : Matrix n n ℂ) := by
      ext i j
      simp [Complex.real_smul]
    dsimp only [seqA]
    rw [h1]
    exact Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul hk)
  have hchol : ∀ k : ℕ, ∃ P : Matrix n n ℂ,
      P.IsUpperTriangular ∧ (∀ i, 0 < P i i) ∧ Pᴴ * P = seqA k := fun k ↦
    (hseqA_pd k).exists_isUpperTriangular_conjTranspose_mul_self_eq
  choose P hPtri hPdiag hPeq using hchol
  let Rbound : ℝ := 1 + ∑ j : n, ‖A j j‖
  have hR_nonneg : 0 ≤ Rbound := by
    have : 0 ≤ ∑ j : n, ‖A j j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hbound : ∀ (k : ℕ) (i j : n), ‖P k i j‖ ≤ √Rbound := by
    intro k i j
    have hsum_col : ∑ r : n, ‖P k r j‖ ^ 2 = (seqA k j j).re := by
      have hj := congrArg (fun M : Matrix n n ℂ ↦ (M j j).re) (hPeq k)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hj
      have hterm : ∀ r : n, (star (P k r j) * P k r j).re = ‖P k r j‖ ^ 2 := fun r ↦ by
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp only [Complex.re_sum] at hj
      have hsum_eq : ∑ r : n, (star (P k r j) * P k r j).re = ∑ r : n, ‖P k r j‖ ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ hterm r
      exact hsum_eq.symm.trans hj
    have hsq_le : ‖P k i j‖ ^ 2 ≤ Rbound := by
      have hi_le : ‖P k i j‖ ^ 2 ≤ ∑ r : n, ‖P k r j‖ ^ 2 :=
        Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖P k r j‖) (Finset.mem_univ i)
      rw [hsum_col] at hi_le
      have hseq_re : (seqA k j j).re = (A j j).re + ((k : ℝ) + 1)⁻¹ := by
        dsimp only [seqA]
        rw [Matrix.add_apply, Complex.add_re, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, Complex.ofReal_re]
      have hAjj_le : (A j j).re ≤ ∑ r : n, ‖A r r‖ :=
        (Complex.re_le_norm (A j j)).trans
          (Finset.single_le_sum (fun r _ ↦ norm_nonneg (A r r)) (Finset.mem_univ j))
      have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ ?_
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      linarith
    exact Real.le_sqrt_of_sq_le hsq_le
  let K : Set (Matrix n n ℂ) := {M : Matrix n n ℂ |
    M.IsUpperTriangular ∧ (∀ i, 0 ≤ M i i) ∧ ∀ i j, ‖M i j‖ ≤ √Rbound}
  have hK_mem : ∀ k : ℕ, P k ∈ K := fun k ↦
    ⟨hPtri k, fun i ↦ (hPdiag k i).le, fun i j ↦ hbound k i j⟩
  have hK_eq : K = Set.pi Set.univ fun i : n ↦ Set.pi Set.univ fun j : n ↦
      (Metric.closedBall (0 : ℂ) (√Rbound) ∩ (if j < i then {0} else Set.univ)) ∩
        (if i = j then {z : ℂ | 0 ≤ z} else Set.univ) := by
    ext M
    simp only [K, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨htri, hdiag, hb⟩ i _ j _
      refine ⟨⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hb i j, ?_⟩, ?_⟩
      · split_ifs with hij
        · exact htri hij
        · trivial
      · split_ifs with heq
        · subst heq; exact hdiag i
        · trivial
    · intro h
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
      · have hij' := (h i (Set.mem_univ i) j (Set.mem_univ j)).1.2
        have hij0 : j < i := hij
        simpa [hij0] using hij'
      · have hii' := (h i (Set.mem_univ i) i (Set.mem_univ i)).2
        simpa using hii'
      · simpa only [Metric.mem_closedBall, dist_zero_right] using
          (h i (Set.mem_univ i) j (Set.mem_univ j)).1.1
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    refine isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ ?_
    refine IsCompact.inter_right ?_ ?_
    · refine (isCompact_closedBall (0 : ℂ) (√Rbound)).inter_right ?_
      · split_ifs
        · exact isClosed_singleton
        · exact isClosed_univ
    · split_ifs
      · have hset : {z : ℂ | 0 ≤ z} = Complex.re ⁻¹' Set.Ici 0 ∩ Complex.im ⁻¹' {0} := by
          ext z
          simp only [Set.mem_ofPred_eq, Complex.nonneg_iff, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_Ici, Set.mem_singleton_iff, eq_comm]
        rw [hset]
        exact (isClosed_Ici.preimage Complex.continuous_re).inter
          (isClosed_singleton.preimage Complex.continuous_im)
      · exact isClosed_univ
  have _ : FirstCountableTopology (Matrix n n ℂ) :=
    inferInstanceAs (FirstCountableTopology (n → n → ℂ))
  obtain ⟨P₀, hP₀mem, φ, hφ_mono, hφ_lim⟩ :=
    hK_compact.tendsto_subseq hK_mem
  refine ⟨P₀, hP₀mem.1, hP₀mem.2.1, ?_⟩
  have hlim_lhs :
      Filter.Tendsto (fun k ↦ (P (φ k))ᴴ * P (φ k)) Filter.atTop (nhds (P₀ᴴ * P₀)) :=
    ((continuous_id.matrix_conjTranspose.tendsto P₀).comp hφ_lim).mul hφ_lim
  have hinv_tendsto : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hscalar : Filter.Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      Filter.atTop (nhds (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hinv_tendsto
  have hlim_rhs : Filter.Tendsto (fun k ↦ seqA (φ k)) Filter.atTop (nhds A) := by
    have hsmul : Filter.Tendsto
        (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ))
        Filter.atTop (nhds ((0 : ℂ) • (1 : Matrix n n ℂ))) :=
      hscalar.smul_const (1 : Matrix n n ℂ)
    have hfull : Filter.Tendsto seqA Filter.atTop (nhds A) := by
      simpa only [seqA, zero_smul, add_zero] using hsmul.const_add A
    exact hfull.comp hφ_mono.tendsto_atTop
  have hlim_eq : (fun k ↦ (P (φ k))ᴴ * P (φ k)) = (fun k ↦ seqA (φ k)) :=
    funext fun k ↦ hPeq (φ k)
  rw [hlim_eq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Property (4), Cholesky factorization for complex PSD matrices**: `A` is PSD if and only if
`A = Pᴴ * P` for some upper triangular matrix `P` with nonnegative real diagonal entries. -/
theorem posSemidef_iff_exists_upperTriangular_cholesky {n : Type*} [LinearOrder n] [Fintype n]
    {A : Matrix n n ℂ} :
    A.PosSemidef ↔
      ∃ P : Matrix n n ℂ, P.IsUpperTriangular ∧ (∀ i, 0 ≤ P i i) ∧ Pᴴ * P = A := by
  refine ⟨posSemidef_cholesky_approx, ?_⟩
  rintro ⟨P, -, -, rfl⟩
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- **Property (5)**: Congruence by an invertible matrix preserves positive semidefiniteness. -/
theorem posSemidef_congruence_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A C : Matrix n n ℂ} (hC : IsUnit C) :
    (Cᴴ * A * C).PosSemidef ↔ A.PosSemidef := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.IsUnit.posSemidef_star_left_conjugate_iff (x := A) hC

/-- **Property (6a)**: `A` is PSD if and only if `A = B ^ 2` for some PSD matrix `B`. -/
theorem posSemidef_iff_exists_sq {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} :
    A.PosSemidef ↔ ∃ B : Matrix n n ℂ, B.PosSemidef ∧ B ^ 2 = A := by
  refine ⟨fun hA ↦ ?_, fun ⟨B, hB, hBsq⟩ ↦ ?_⟩
  · refine ⟨CFC.sqrt A, Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A), ?_⟩
    rw [pow_two, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  · rw [← hBsq, pow_two]
    simpa [hB.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self B

/-- **Property (6b)**: the positive semidefinite square root `B = A^{1/2}` is unique. -/
theorem posSemidef_sq_unique {n : Type*} [Fintype n] [DecidableEq n]
    {A B₁ B₂ : Matrix n n ℂ} (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (h1 : B₁ ^ 2 = A) (h2 : B₂ ^ 2 = A) : B₁ = B₂ := by
  have hb1 : B₁ * B₁ = A := by simpa [pow_two] using h1
  have hb2 : B₂ * B₂ = A := by simpa [pow_two] using h2
  exact (CFC.sqrt_unique hb1 hB₁.nonneg).symm.trans (CFC.sqrt_unique hb2 hB₂.nonneg)

/-- **Property (7a), Schur product theorem**: the Hadamard product of two PSD matrices is PSD. -/
theorem posSemidef_hadamard_posSemidef {n : Type*} {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊙ B).PosSemidef :=
  hA.hadamard hB

/-- **Property (7b)**: the ordinary matrix product `A * B` of two PSD matrices need not be
Hermitian or PSD. -/
theorem posSemidef_mul_not_posSemidef_counterexample :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ ¬ (A * B).PosSemidef := by
  let u : Fin 2 → ℂ := ![1, 0]
  let v : Fin 2 → ℂ := ![1, 1]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec u (star u)
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec v (star v)
  refine ⟨A, B, Matrix.posSemidef_vecMulVec_self_star u,
    Matrix.posSemidef_vecMulVec_self_star v, fun hAB ↦ ?_⟩
  have hsym := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hAB.isHermitian.eq
  simp only [A, B, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Fin.sum_univ_two, u, v] at hsym
  norm_num at hsym

/-- **Property (8)**: for any PSD matrix `A`, the sequence `A_k = A + (k + 1)⁻¹ • 1` consists of
positive definite (hence PSD) matrices converging to `A` as `k → ∞`. -/
theorem posSemidef_approx_posDef_tendsto {n : Type*} [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    let seq : ℕ → Matrix n n ℂ := fun k ↦ A + ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • 1
    (∀ k : ℕ, (seq k).PosDef ∧ (seq k).PosSemidef) ∧
      Filter.Tendsto seq Filter.atTop (nhds A) := by
  let seq : ℕ → Matrix n n ℂ := fun k ↦ A + ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • 1
  have hpd : ∀ k : ℕ, (seq k).PosDef := fun k ↦ by
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have h1 : ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        ((k : ℝ) + 1)⁻¹ • (1 : Matrix n n ℂ) := by
      ext i j; simp [Complex.real_smul]
    dsimp only [seq]
    rw [h1]
    exact Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul hk)
  refine ⟨fun k ↦ ⟨hpd k, (hpd k).posSemidef⟩, ?_⟩
  have hinv_tendsto : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hscalar : Filter.Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      Filter.atTop (nhds (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hinv_tendsto
  have hsmul : Filter.Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ))
      Filter.atTop (nhds ((0 : ℂ) • (1 : Matrix n n ℂ))) :=
    hscalar.smul_const (1 : Matrix n n ℂ)
  simpa only [seq, zero_smul, add_zero] using hsmul.const_add A

end PositiveSemidefiniteProperties

section LoewnerAndHadamardSubsemigroups

/-- Wrapper type for `n × n` complex Hermitian matrices `M_n^H`. -/
@[ext]
structure HermitianMatrix (n : Type*) where
  /-- The underlying square complex matrix. -/
  val : Matrix n n ℂ
  /-- Hermiticity condition `valᴴ = val`. -/
  isHermitian : val.IsHermitian

/-- Coercion from `HermitianMatrix n` to `Matrix n n ℂ`. -/
instance {n : Type*} : Coe (HermitianMatrix n) (Matrix n n ℂ) := ⟨HermitianMatrix.val⟩

/-- Hadamard (entrywise) product equips `HermitianMatrix n` with a semigroup structure,
representing the subsemigroup `M_n^H ⊂ M_n(ℂ)` under `⊙`. -/
@[instance_reducible]
def HermitianMatrix.instSemigroupHadamard (n : Type*) : Semigroup (HermitianMatrix n) where
  mul A B := ⟨A.val ⊙ B.val, A.isHermitian.hadamard B.isHermitian⟩
  mul_assoc A B C := by
    ext i j
    exact mul_assoc (A.val i j) (B.val i j) (C.val i j)

@[simp]
theorem HermitianMatrix.mul_val {n : Type*} (A B : HermitianMatrix n) :
    let _ : Semigroup (HermitianMatrix n) := HermitianMatrix.instSemigroupHadamard n
    (A * B).val = A.val ⊙ B.val :=
  rfl

/-- The PSD cone `M_n^≥ = {K : Matrix n n ℂ | ∃ L, K = L * Lᴴ}`. -/
def psdConeSet (n : Type*) [Fintype n] : Set (Matrix n n ℂ) :=
  {K : Matrix n n ℂ | ∃ L : Matrix n n ℂ, K = L * Lᴴ}

/-- Membership in `psdConeSet n` coincides with `Matrix.PosSemidef`. -/
theorem psdConeSet_eq (n : Type*) [Fintype n] :
    psdConeSet n = {K : Matrix n n ℂ | K.PosSemidef} := by
  ext K
  simp only [psdConeSet, Set.mem_ofPred_eq]
  rw [Matrix.posSemidef_iff_eq_conjTranspose_mul_self]
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨Lᴴ, by simpa using hL⟩, fun ⟨M, hM⟩ ↦ ⟨Mᴴ, by simpa using hM⟩⟩

/-- Wrapper type for `n × n` complex positive semidefinite matrices `M_n^≥`. -/
@[ext]
structure PSDMatrix (n : Type*) where
  /-- The underlying square complex matrix. -/
  val : Matrix n n ℂ
  /-- Positive semidefiniteness property. -/
  posSemidef : val.PosSemidef

/-- Coercion from `PSDMatrix n` to `HermitianMatrix n`. -/
def PSDMatrix.toHermitian {n : Type*} (A : PSDMatrix n) : HermitianMatrix n :=
  ⟨A.val, A.posSemidef.isHermitian⟩

/-- Hadamard (entrywise) product equips `PSDMatrix n` with a semigroup structure (`M_n^≥` under
`⊙`). -/
@[instance_reducible]
def PSDMatrix.instSemigroupHadamard (n : Type*) : Semigroup (PSDMatrix n) where
  mul A B := ⟨A.val ⊙ B.val, A.posSemidef.hadamard B.posSemidef⟩
  mul_assoc A B C := by
    ext i j
    exact mul_assoc (A.val i j) (B.val i j) (C.val i j)

@[simp]
theorem PSDMatrix.mul_val {n : Type*} (A B : PSDMatrix n) :
    let _ : Semigroup (PSDMatrix n) := PSDMatrix.instSemigroupHadamard n
    (A * B).val = A.val ⊙ B.val :=
  rfl

/-- The Loewner order `A ⪯ B ↔ (B - A).PosSemidef` on `HermitianMatrix n`. -/
def LoewnerLE {n : Type*} (A B : HermitianMatrix n) : Prop :=
  (B.val - A.val).PosSemidef

/-- Definitional formula for `LoewnerLE`. -/
theorem loewnerLE_def {n : Type*} (A B : HermitianMatrix n) :
    LoewnerLE A B ↔ (B.val - A.val).PosSemidef :=
  Iff.rfl

/-- Equivalence characterization for `LoewnerLE` in terms of `MatrixOrder`. -/
@[simp, grind =]
theorem loewnerLE_iff_matrix_le {n : Type*} {A B : HermitianMatrix n} :
    LoewnerLE A B ↔ A.val ≤ B.val :=
  Matrix.le_iff.symm

/-- `LoewnerLE` defines a `PartialOrder` on `HermitianMatrix n`. -/
@[instance_reducible]
def loewnerLE_hermitian_partialOrder (n : Type*) : PartialOrder (HermitianMatrix n) where
  le := LoewnerLE
  le_refl A := by simp [LoewnerLE, sub_self, Matrix.PosSemidef.zero]
  le_trans A B C hAB hBC := by
    simpa only [loewnerLE_iff_matrix_le] using
      (loewnerLE_iff_matrix_le.mp hAB).trans (loewnerLE_iff_matrix_le.mp hBC)
  le_antisymm A B hAB hBA := by
    ext1
    exact le_antisymm (loewnerLE_iff_matrix_le.mp hAB) (loewnerLE_iff_matrix_le.mp hBA)

/-- Counterexample to Lemma 7 on the full Hermitian space `M_n^H`: for `n = 2`, take
`A = B = -1`, `C = 0`, `D = 1` in `HermitianMatrix (Fin 2)`. Then `A ⪯ B` and `C ⪯ D`, yet
`(B ⊙ D) - (A ⊙ C) = -1` is not PSD, so `¬ LoewnerLE (A ⊙ C) (B ⊙ D)`. -/
theorem loewnerLE_hermitian_hadamard_not_mono :
    let _ : Semigroup (HermitianMatrix (Fin 2)) :=
      HermitianMatrix.instSemigroupHadamard (Fin 2)
    let _ : PartialOrder (HermitianMatrix (Fin 2)) :=
      loewnerLE_hermitian_partialOrder (Fin 2)
    ¬ MulLeftMono (HermitianMatrix (Fin 2)) := by
  dsimp only
  intro hl
  let _ : Semigroup (HermitianMatrix (Fin 2)) :=
    HermitianMatrix.instSemigroupHadamard (Fin 2)
  let _ : PartialOrder (HermitianMatrix (Fin 2)) :=
    loewnerLE_hermitian_partialOrder (Fin 2)
  let negOne : HermitianMatrix (Fin 2) := ⟨-1, Matrix.isHermitian_one.neg⟩
  let zeroH : HermitianMatrix (Fin 2) := ⟨0, Matrix.isHermitian_zero⟩
  let oneH : HermitianMatrix (Fin 2) := ⟨1, Matrix.isHermitian_one⟩
  have hle : zeroH ≤ oneH := by
    change LoewnerLE zeroH oneH
    rw [loewnerLE_iff_matrix_le]
    simp [zeroH, oneH]
  have hmul : negOne * zeroH ≤ negOne * oneH := hl.elim negOne hle
  change LoewnerLE (negOne * zeroH) (negOne * oneH) at hmul
  have hdiff : ((negOne * oneH).val - (negOne * zeroH).val).PosSemidef := hmul
  have hdiag := hdiff.diag_nonneg (i := 0)
  simp only [HermitianMatrix.mul_val, negOne, zeroH, oneH, Matrix.sub_apply, Matrix.hadamard_apply,
    Matrix.neg_apply, Matrix.one_apply_eq, Matrix.zero_apply] at hdiag
  have hr := (Complex.nonneg_iff.mp hdiag).1
  norm_num at hr

/-- **Lemma 7 (repaired for the PSD cone)**: restricted to `PSDMatrix n` (`M_n^≥`) under the
Hadamard product `⊙`, the Loewner partial order is compatible with left and right Hadamard
multiplication, making `(M_n^≥, ⊙, ⪯)` an ordered matrix semigroup. -/
theorem loewnerLE_psd_hadamard_mono (n : Type*) :
    let _ : Semigroup (PSDMatrix n) := PSDMatrix.instSemigroupHadamard n
    let _ : PartialOrder (PSDMatrix n) :=
      @PartialOrder.lift (PSDMatrix n) (HermitianMatrix n)
        (loewnerLE_hermitian_partialOrder n) PSDMatrix.toHermitian
        (fun _ _ h ↦ PSDMatrix.ext (congrArg HermitianMatrix.val h))
    MulLeftMono (PSDMatrix n) ∧ MulRightMono (PSDMatrix n) := by
  let _ : Semigroup (PSDMatrix n) := PSDMatrix.instSemigroupHadamard n
  let _ : PartialOrder (PSDMatrix n) :=
    @PartialOrder.lift (PSDMatrix n) (HermitianMatrix n)
      (loewnerLE_hermitian_partialOrder n) PSDMatrix.toHermitian
      (fun _ _ h ↦ PSDMatrix.ext (congrArg HermitianMatrix.val h))
  have hleft : ∀ C A B : PSDMatrix n, A ≤ B → C * A ≤ C * B := by
    intro C A B hAB
    change LoewnerLE (C * A).toHermitian (C * B).toHermitian
    rw [loewnerLE_def]
    dsimp only [PSDMatrix.toHermitian]
    rw [PSDMatrix.mul_val, PSDMatrix.mul_val]
    have hdiff : C.val ⊙ B.val - C.val ⊙ A.val = C.val ⊙ (B.val - A.val) := by
      ext i j
      simp [Matrix.hadamard_apply, mul_sub]
    rw [hdiff]
    exact C.posSemidef.hadamard hAB
  have hright : ∀ C A B : PSDMatrix n, A ≤ B → A * C ≤ B * C := by
    intro C A B hAB
    change LoewnerLE (A * C).toHermitian (B * C).toHermitian
    rw [loewnerLE_def]
    dsimp only [PSDMatrix.toHermitian]
    rw [PSDMatrix.mul_val, PSDMatrix.mul_val]
    have hdiff : B.val ⊙ C.val - A.val ⊙ C.val = (B.val - A.val) ⊙ C.val := by
      ext i j
      simp [Matrix.hadamard_apply, sub_mul]
    rw [hdiff]
    exact hAB.hadamard C.posSemidef
  exact ⟨⟨hleft⟩, ⟨hright⟩⟩

/-- **Joint compatibility on `PSDMatrix n`**: if `A ⪯ B` and `C ⪯ D` in `M_n^≥`, then
`A ⊙ C ⪯ B ⊙ D`. -/
theorem loewnerLE_psd_hadamard_mul_le_mul {n : Type*} {A B C D : PSDMatrix n}
    (hAB : LoewnerLE A.toHermitian B.toHermitian)
    (hCD : LoewnerLE C.toHermitian D.toHermitian) :
    let _ : Semigroup (PSDMatrix n) := PSDMatrix.instSemigroupHadamard n
    LoewnerLE (A * C).toHermitian (B * D).toHermitian := by
  let _ : Semigroup (PSDMatrix n) := PSDMatrix.instSemigroupHadamard n
  change (B.val ⊙ D.val - A.val ⊙ C.val).PosSemidef
  have hid :
      B.val ⊙ D.val - A.val ⊙ C.val =
        B.val ⊙ (D.val - C.val) + (B.val - A.val) ⊙ C.val := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.add_apply]
    ring
  rw [hid]
  exact (B.posSemidef.hadamard hCD).add (hAB.hadamard C.posSemidef)

end LoewnerAndHadamardSubsemigroups

end Papers.arxiv_2306_04603
